import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def s37371 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506557) (lf 8559955857719852957704) (lf 57349)) (node (lf 1044928033423917192) (lf 92369445961756) (lf 129756868476998) (lf 1044928033423917192)) (node (lf 12249124497688531386436) (lf 1144037461929738336) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 132507057856689) (lf 1144046261780856928) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1188989884648439812) (lf 123156241842206) (lf 1153051256375050252) (lf 1188989884648439812)) (node (lf 11879702697) (lf 9297978754052024352796) (lf 11879702697) (lf 11879702697)) (node (lf 2056413) (lf 7379508373079091216430) (lf 2056413) (lf 2056413)) (node (lf 140753999036632) (lf 140754333827084) (lf 140753999036632) (lf 140753999036632))) (node (node (lf 12013707411) (lf 900827139535339566) (lf 9076861015148939018260) (lf 12013707411)) (node (lf 1564861) (lf 900815587817930782) (lf 1564861) (lf 1564861)) (node (lf 1990851) (lf 1080973873811882036) (lf 1990851) (lf 1990851)) (node (lf 3178761) (lf 90168208523300) (lf 3178761) (lf 3178761))) (node (node (lf 1843357) (lf 1135014321366990912) (lf 1107975676206120996) (lf 1843357)) (node (lf 680003) (lf 864785697729937452) (lf 680003) (lf 680003)) (node (lf 7315742795) (lf 9371846814931498893376) (lf 7315742795) (lf 7315742795)) (node (lf 3162439) (lf 140750642249755) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1597575) (lf 819740898585133084) (lf 8560172030501967134728) (lf 1597575)) (node (lf 59926672416781) (lf 810740302372831260) (lf 140753059381352) (lf 59926672416781)) (node (lf 15973564558) (lf 7527082324569524437036) (lf 15973564558) (lf 15973564558)) (node (lf 68727329300565) (lf 1130511267736879112) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 42333143932939) (lf 98967322124340) (lf 1153018271159943182) (lf 42333143932939)) (node (lf 3691421747) (lf 9371846795140289593372) (lf 3691421747) (lf 3691421747)) (node (lf 14832738461) (lf 9371765740242601426990) (lf 14832738461) (lf 14832738461)) (node (lf 9445872513900345000124) (lf 1130493676355878932) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 810733704834072708) (lf 918833285130780707) (lf 882787995034877974) (lf 810733704834072708)) (node (lf 4362575925) (lf 1135006070465789982) (lf 4362575925) (lf 4362575925)) (node (lf 15638241477) (lf 9298122882434240004148) (lf 15638241477) (lf 15638241477)) (node (lf 3440925) (lf 1130511269750145062) (lf 3440925) (lf 3440925))) (node (node (lf 10773348927598900822020) (lf 112155823800387) (lf 140748629000230) (lf 10773348927598900822020)) (node (lf 918844288368394372) (lf 819754099502661684) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 132507057873069) (lf 1080987068756918336) (lf 132507057873069) (lf 132507057873069)) (node (lf 3539285) (lf 138005084799046) (lf 3539285) (lf 3539285)))) (node (node (node (lf 4630683653) (lf 131951864864796) (lf 972855594232954892) (lf 4630683653)) (node (lf 26941189349415) (lf 7527046286976412385308) (lf 26941189349415) (lf 26941189349415)) (node (lf 64327135043605) (lf 7896071249239915102252) (lf 64327135043605) (lf 64327135043605)) (node (lf 13798700558169410289718) (lf 1130538755527983112) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 13758603405) (lf 139649252352126) (lf 675621312663830548) (lf 13758603405)) (node (lf 134702322458773) (lf 9371954881531346681884) (lf 134702322458773) (lf 134702322458773)) (node (lf 1843297) (lf 9298077843139431333934) (lf 1843297) (lf 1843297)) (node (lf 141304359002353) (lf 1130533258775068692) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 117657878806662) (lf 878307492667850806) (lf 140751985098774) (lf 117657878806662)) (node (lf 16980091061) (lf 1135012667535654942) (lf 16980091061) (lf 16980091061)) (node (lf 7449927719) (lf 900819986669961270) (lf 7449927719) (lf 7449927719)) (node (lf 3211559) (lf 96767425691696) (lf 3211559) (lf 3211559))) (node (node (lf 1368103) (lf 16107462740) (lf 118759067615280) (lf 1368103)) (node (lf 57729796874309) (lf 1135007172930797622) (lf 57729796874309) (lf 57729796874309)) (node (lf 8855504637150434525356) (lf 9298167929425630068808) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 3539297) (lf 17181139024) (lf 3539297) (lf 3539297)))) (node (node (node (lf 2617319431) (lf 98966985670686) (lf 1153018271025725452) (lf 2617319431)) (node (lf 7010555477762724118670) (lf 9297942725255005323292) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1108004270019068054) (lf 1008900880974118956) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 135805189939383) (lf 85221546967052) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 11745222795) (lf 107213927120940) (lf 1153018271562596372) (lf 11745222795)) (node (lf 1107989974220161190) (lf 139649252048926) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 942187) (lf 7896026217641687826484) (lf 942187) (lf 942187)) (node (lf 17248952513) (lf 1130531059885998102) (lf 17248952513) (lf 17248952513))) (node (node (lf 33537050976269) (lf 918839888039215168) (lf 1153018272636338212) (lf 33537050976269)) (node (lf 12953575599) (lf 16106815518) (lf 12953575599) (lf 12953575599)) (node (lf 197919140249672) (lf 8265105215404137693238) (lf 197919140249672) (lf 197919140249672)) (node (lf 3391803) (lf 107762541969476) (lf 3391803) (lf 3391803))) (node (node (lf 8486322024707362447522) (lf 131956429054048) (lf 1044942872669454404) (lf 8486322024707362447522)) (node (lf 12175328511995280900106) (lf 112161461010508) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 16175194287) (lf 9372081008709192351820) (lf 16175194287) (lf 16175194287)) (node (lf 3178869) (lf 1108015258624950299) (lf 3178869) (lf 3178869))))) (node (node (node (node (lf 90119) (lf 3408255) (lf 972859992011096072) (lf 90119)) (node (lf 3154485291) (lf 819740897712521244) (lf 1108013059601662022) (lf 3154485291)) (node (lf 130306960629957) (lf 6641611587432091074604) (lf 130306960629957) (lf 130306960629957)) (node (lf 9445818464107210014896) (lf 698134917183275016) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 13490004101) (lf 16107462686) (lf 6124994650483552600078) (lf 13490004101)) (node (lf 16174686383) (lf 864776895999770652) (lf 16174686383) (lf 16174686383)) (node (lf 2056415) (lf 8264952088618760306734) (lf 2056415) (lf 2056415)) (node (lf 2072827) (lf 85221681184782) (lf 2072827) (lf 2072827))) (node (node (lf 7748434236364146507923) (lf 1008901984982138926) (lf 7231862349700968775702) (lf 7748434236364146507923)) (node (lf 2056381) (lf 1008901980485435422) (lf 2056381) (lf 2056381)) (node (lf 7315726437) (lf 7896125296833490157620) (lf 7315726437) (lf 7315726437)) (node (lf 3326217) (lf 1044925281758674980) (lf 3326217) (lf 3326217))) (node (node (lf 303139) (lf 918844280247222307) (lf 140751985213476) (lf 303139)) (node (lf 1613893) (lf 963864889532268588) (lf 1613893) (lf 1613893)) (node (lf 16040943819) (lf 1080976073640476736) (lf 16040943819) (lf 16040943819)) (node (lf 3342663) (lf 10402529350) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1335443) (lf 900805692213190684) (lf 1044909887320539144) (lf 1335443)) (node (lf 90673421238059478307651596) (lf 918826693429919772) (lf 9076861061328427384936) (lf 90673421238059478307651596)) (node (lf 53331750395977) (lf 1080962878158569516) (lf 53331750395977) (lf 53331750395977)) (node (lf 16443662517) (lf 85221278613512) (lf 16443662517) (lf 16443662517))) (node (node (lf 9887652997285959254020) (lf 107215269986368) (lf 1044913185855422478) (lf 9887652997285959254020)) (node (lf 16308936883) (lf 9298077833243826683932) (lf 16308936883) (lf 16308936883)) (node (lf 6510338135) (lf 7896071250339426730030) (lf 6510338135) (lf 6510338135)) (node (lf 14093884496544902398014) (lf 882790749048438804) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 810733704834072708) (lf 963869282075574307) (lf 8707745990788493377558) (lf 810733704834072708)) (node (lf 4094074925) (lf 918834384642424862) (lf 4094074925) (lf 4094074925)) (node (lf 15906676901) (lf 9371954894725486215220) (lf 15906676901) (lf 15906676901)) (node (lf 3359007) (lf 138003206160422) (lf 3359007) (lf 3359007))) (node (node (lf 125905692598437) (lf 1008918477656555596) (lf 1153049059096592422) (lf 125905692598437)) (node (lf 56630687899719) (lf 98967321477172) (lf 56630687899719) (lf 56630687899719)) (node (lf 139104396091621) (lf 1144046259633373248) (lf 139104396091621) (lf 139104396091621)) (node (lf 3539287) (lf 17180876870) (lf 3539287) (lf 3539287)))) (node (node (node (lf 11074084997) (lf 1135014318951071772) (lf 6051207673089068548108) (lf 11074084997)) (node (lf 61026184060967) (lf 1080958479038251036) (lf 61026184060967) (lf 61026184060967)) (node (lf 1531287650685190164) (lf 9371810775139363586092) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 17114783975) (lf 698139315498287116) (lf 17114783975) (lf 17114783975))) (node (node (lf 112711552966797) (lf 810742501865848876) (lf 8707538824106122330132) (lf 112711552966797)) (node (lf 1098977826827436180) (lf 94569274638366) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 193520556818512) (lf 1080981569990737966) (lf 193520556818512) (lf 193520556818512)) (node (lf 17249067233) (lf 1130537656821645332) (lf 17249067233) (lf 17249067233))) (node (node (lf 1543675913) (lf 963877534855512118) (lf 7231871364596804927524) (lf 1543675913)) (node (lf 1564735) (lf 963880277192015902) (lf 1564735) (lf 1564735)) (node (lf 16040927463) (lf 9298059833138968330294) (lf 16040927463) (lf 16040927463)) (node (lf 3326247) (lf 118759068229680) (lf 3326247) (lf 3326247))) (node (node (lf 10847144912192639614982) (lf 138546787287107) (lf 1062968271127281712) (lf 10847144912192639614982)) (node (lf 12101424440460528091144) (lf 105564391243840) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 1957999) (lf 9372081006510169096264) (lf 1957999) (lf 1957999)) (node (lf 3309923) (lf 138005085618292) (lf 3309923) (lf 3309923)))) (node (node (node (lf 4764852231) (lf 100060054863902) (lf 1153029266142167052) (lf 4764852231)) (node (lf 8781505959783715618958) (lf 7527082315773431414812) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 15101272279) (lf 8265105209906579554348) (lf 15101272279) (lf 15101272279)) (node (lf 16577896665) (lf 118757658820620) (lf 16577896665) (lf 16577896665))) (node (node (lf 1171593) (lf 131952939393068) (lf 8560172037099036901396) (lf 1171593)) (node (lf 9076653868811560468630) (lf 864785690750451742) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1892581) (lf 9371765743541136310324) (lf 1892581) (lf 1892581)) (node (lf 3187075) (lf 1130537656955863062) (lf 3187075) (lf 3187075))) (node (node (lf 1279055281468424204) (lf 105558753960000) (lf 8560172045895129923620) (lf 1279055281468424204)) (node (lf 17114325167) (lf 131955757334558) (lf 17114325167) (lf 17114325167)) (node (lf 15638257865) (lf 1080987068085829686) (lf 15638257865) (lf 15638257865)) (node (lf 3350935) (lf 138001863278660) (lf 3350935) (lf 3350935))) (node (node (lf 97318121824421) (lf 1135030259721961539) (lf 1062968272469459012) (lf 97318121824421)) (node (lf 1925323) (lf 1135019267558703180) (lf 1925323) (lf 1925323)) (node (lf 17114718439) (lf 131956428505172) (lf 17114718439) (lf 17114718439)) (node (lf 3211639) (lf 140754334613612) (lf 3211639) (lf 3211639))))) (node (node (node (node (lf 1106053) (lf 85766403506204) (lf 738665111048454152) (lf 1106053)) (node (lf 11745452171) (lf 85767544356892) (lf 129756868477008) (lf 11745452171)) (node (lf 1062962225558880396) (lf 783720898799976492) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1153054011597586608) (lf 1130484879457419272) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 1006739467) (lf 138546787147806) (lf 6125057700878335901710) (lf 1006739467)) (node (lf 132504104607917) (lf 9298023790048298139676) (lf 132504104607917) (lf 132504104607917)) (node (lf 1728667) (lf 7084369475098456277038) (lf 1728667) (lf 1728667)) (node (lf 2072701) (lf 1130531059349127182) (lf 2072701) (lf 2072701))) (node (node (lf 46731190509587) (lf 1144009971319816227) (lf 8560027923010472411158) (lf 46731190509587)) (node (lf 2056383) (lf 819754091852234782) (lf 2056383) (lf 2056383)) (node (lf 7852630117) (lf 9371864822732938641460) (lf 7852630117) (lf 7852630117)) (node (lf 3162383) (lf 1071946881670430756) (lf 3162383) (lf 3162383))) (node (node (lf 1351843) (lf 963880277192015907) (lf 1153051257985663012) (lf 1351843)) (node (lf 97926090784102505085681668) (lf 810743601713020974) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 68726792478797) (lf 1008911876090396736) (lf 68726792478797) (lf 68726792478797)) (node (lf 3457357) (lf 16846094406) (lf 3457357) (lf 3457357)))) (node (node (node (lf 872488965) (lf 89620667334684) (lf 140746615816200) (lf 872488965)) (node (lf 130303739076749) (lf 131952670900252) (lf 130303739076749) (lf 130303739076749)) (node (lf 1513262256791060552) (lf 819749695819005996) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 16443547829) (lf 1044920334828765192) (lf 16443547829) (lf 16443547829))) (node (node (lf 10537246859) (lf 13087604820) (lf 140751985033230) (lf 10537246859)) (node (lf 1482805) (lf 131951865004060) (lf 1482805) (lf 1482805)) (node (lf 6376054815) (lf 9371810776238875213870) (lf 6376054815) (lf 6376054815)) (node (lf 141304358887615) (lf 85222083919892) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 3691241495) (lf 1008913530995081268) (lf 1044917583901933590) (lf 3691241495)) (node (lf 8389107757) (lf 1135007169977434142) (lf 8389107757) (lf 8389107757)) (node (lf 9003074085041038983332) (lf 7379562420672666271798) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3522847) (lf 1130533259983028262) (lf 3522847) (lf 3522847))) (node (node (lf 99517413499013) (lf 1144026466477916236) (lf 882802289357127728) (lf 99517413499013)) (node (lf 12027736550504384708614) (lf 1135006073419169844) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 139104396091565) (lf 9371864833728054919240) (lf 139104396091565) (lf 139104396091565)) (node (lf 3473755) (lf 127553751547984) (lf 3473755) (lf 3473755)))) (node (node (node (lf 13221601413) (lf 11274575902) (lf 738667310071709708) (lf 13221601413)) (node (lf 61026049810447) (lf 6715398554930970476572) (lf 61026049810447) (lf 61026049810447)) (node (lf 65426780905495) (lf 1080973873275011116) (lf 65426780905495) (lf 65426780905495)) (node (lf 16577781943) (lf 738675560435449868) (lf 16577781943) (lf 16577781943))) (node (node (lf 1215988393071165446) (lf 864785690951942188) (lf 738671707447132180) (lf 1215988393071165446)) (node (lf 7986405427) (lf 105564391079966) (lf 7986405427) (lf 7986405427)) (node (lf 15101305049) (lf 9298167915131978907694) (lf 15101305049) (lf 15101305049)) (node (lf 141304358772929) (lf 1130493676490096662) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 153933104447496) (lf 131954483052598) (lf 8560036937906308562980) (lf 153933104447496)) (node (lf 8523358271) (lf 1144024264971190302) (lf 8523358271) (lf 8523358271)) (node (lf 16040911015) (lf 8265060179407863906358) (lf 16040911015) (lf 16040911015)) (node (lf 3457327) (lf 1062946279485440048) (lf 3457327) (lf 3457327))) (node (node (lf 100616656707719) (lf 1008923977362178134) (lf 1153056756349190192) (lf 100616656707719)) (node (lf 128107668906121) (lf 1144019869743693888) (lf 128107668906121) (lf 128107668906121)) (node (lf 140203907735787) (lf 8265105227498765598796) (lf 140203907735787) (lf 140203907735787)) (node (lf 3309929) (lf 1130533264412213352) (lf 3309929) (lf 3309929)))) (node (node (node (lf 9597689991) (lf 107215269134366) (lf 140746884169740) (lf 9597689991)) (node (lf 1369129474381430828) (lf 9297969746852769595420) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 778323) (lf 1080987067414741036) (lf 778323) (lf 778323)) (node (lf 17248985321) (lf 1062934733606715404) (lf 17248985321) (lf 17248985321))) (node (node (lf 11879424137) (lf 1144021519279570988) (lf 1044916484390305812) (lf 11879424137)) (node (lf 532533) (lf 963864884028997662) (lf 532533) (lf 532533)) (node (lf 1876131) (lf 7896071253637961613364) (lf 1876131) (lf 1876131)) (node (lf 3293443) (lf 747687708499165220) (lf 3293443) (lf 3293443))) (node (node (lf 121506572181645) (lf 1008911880586788928) (lf 1044925280483328036) (lf 121506572181645)) (node (lf 12953575601) (lf 1135030259721961502) (lf 12953575601) (lf 12953575601)) (node (lf 15638241481) (lf 1144046258962284598) (lf 15638241481) (lf 15638241481)) (node (lf 3506497) (lf 1130531062973005892) (lf 3506497) (lf 3506497))) (node (node (lf 128104984289447) (lf 138554572562556) (lf 1153049061109858372) (lf 128104984289447)) (node (lf 44535388921869) (lf 16107503700) (lf 44535388921869) (lf 44535388921869)) (node (lf 9372026984762366017710) (lf 139654083887188) (lf 9372026984762366017710) (lf 9372026984762366017710)) (node (lf 3449251) (lf 1130538762775740532) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1597573) (lf 783715955829489692) (lf 972874285662470152) (lf 1597573)) (node (lf 24741897609229) (lf 1134992876326076444) (lf 140753058463824) (lf 24741897609229)) (node (lf 16040681615) (lf 9371729710346070769708) (lf 16040681615) (lf 16040681615)) (node (lf 16443662547) (lf 1130494775062216712) (lf 16443662547) (lf 16443662547))) (node (node (lf 11476787339) (lf 94569274638371) (lf 972867688995258382) (lf 11476787339)) (node (lf 16174686377) (lf 7896107269240841109532) (lf 16174686377) (lf 16174686377)) (node (lf 15101305037) (lf 7896026214343152943150) (lf 15101305037) (lf 15101305037)) (node (lf 141304224719085) (lf 698140415546802196) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 29139004465157) (lf 864790095440904244) (lf 8781397859094644441110) (lf 29139004465157)) (node (lf 1400987) (lf 98961684070430) (lf 1400987) (lf 1400987)) (node (lf 7852564517) (lf 1135006070466052148) (lf 7852564517) (lf 7852564517)) (node (lf 3375385) (lf 140754334023716) (lf 3375385) (lf 3375385))) (node (node (lf 1351717) (lf 131954818703432) (lf 972885282792177702) (lf 1351717)) (node (lf 125907840344261) (lf 1008901985317683246) (lf 125907840344261) (lf 125907840344261)) (node (lf 13429788191944845590604) (lf 8265105220901695832128) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3375445) (lf 138004547862598) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1409392645) (lf 1008895937198424092) (lf 9076861008551869251592) (lf 1409392645)) (node (lf 8707709976289488486540) (lf 6641602571436743295004) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14430134419) (lf 9297978762848117375020) (lf 14430134419) (lf 14430134419)) (node (lf 69826975260759) (lf 1071941932593037320) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 10537246853) (lf 123158389915744) (lf 6051207677487115059220) (lf 10537246853)) (node (lf 7852171285) (lf 9298122869240100470812) (lf 7852171285) (lf 7852171285)) (node (lf 17114603743) (lf 9298059828740921819182) (lf 17114603743) (lf 17114603743)) (node (lf 9445881521099733975230) (lf 138003206012948) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 84023517546408279781031942) (lf 1144013272338382900) (lf 1062931982679932950) (lf 84023517546408279781031942)) (node (lf 12953559197) (lf 105558753935390) (lf 12953559197) (lf 12953559197)) (node (lf 7047274567) (lf 8265006136212335362102) (lf 7047274567) (lf 7047274567)) (node (lf 3260709) (lf 1130538757541249062) (lf 3260709) (lf 3260709))) (node (node (lf 8412526040113757855906) (lf 117660831105108) (lf 118759067533360) (lf 8412526040113757855906)) (node (lf 40136939708425) (lf 918834390816620598) (lf 40136939708425) (lf 40136939708425)) (node (lf 130307497500845) (lf 1144024264971288648) (lf 130307497500845) (lf 130307497500845)) (node (lf 3408225) (lf 130852286480464) (lf 3408225) (lf 3408225)))) (node (node (node (lf 7231862348606289805445) (lf 107213926793246) (lf 1153012773467504652) (lf 7231862348606289805445)) (node (lf 131403519221927) (lf 783712102706954268) (lf 131403519221927) (lf 131403519221927)) (node (lf 135804250415255) (lf 8265060173910305767468) (lf 135804250415255) (lf 135804250415255)) (node (lf 135805995245751) (lf 792718755963994124) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1171595) (lf 918828892922937388) (lf 8707601874500905631764) (lf 1171595)) (node (lf 65424633258007) (lf 117659019165726) (lf 65424633258007) (lf 65424633258007)) (node (lf 843877) (lf 9372080992216517935150) (lf 843877) (lf 843877)) (node (lf 141304224686305) (lf 137998776188950) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 1286299) (lf 1144014369366499382) (lf 792723699068698660) (lf 1286299)) (node (lf 4228243487) (lf 1135019264605519902) (lf 4228243487) (lf 4228243487)) (node (lf 197919140266084) (lf 1008906378532257846) (lf 197919140266084) (lf 197919140266084)) (node (lf 3195187) (lf 1130538758212337712) (lf 3195187) (lf 3195187))) (node (node (lf 127005875364007) (lf 1135024764781297750) (lf 1062957271447289924) (lf 127005875364007)) (node (lf 1044953874296242312) (lf 1008916278968844360) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 16175194343) (lf 1080987069562224716) (lf 16175194343) (lf 16175194343)) (node (lf 3309933) (lf 1130538761970434152) (lf 3309933) (lf 3309933)))) (node (node (node (lf 11208351879) (lf 13086916638) (lf 1044953870201847820) (lf 11208351879)) (node (lf 106114751783085) (lf 7527091322972686172188) (lf 106114751783085) (lf 106114751783085)) (node (lf 12765696389844098957338) (lf 1144046258291195948) (lf 12765696389844098957338) (lf 12765696389844098957338)) (node (lf 1153056760913527000) (lf 1098963530625744908) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 1204243) (lf 878301994572759086) (lf 1044953870738718740) (lf 1204243)) (node (lf 1007677) (lf 1144008871808172062) (lf 1007677) (lf 1007677)) (node (lf 1892515) (lf 9371810779537410097204) (lf 1892515) (lf 1892515)) (node (lf 3449251) (lf 882795697320525860) (lf 3449251) (lf 3449251))) (node (node (lf 10551960982613777399830) (lf 131954280783936) (lf 118758262308900) (lf 10551960982613777399830)) (node (lf 1153027620231151792) (lf 1144052852273938462) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 132506789159081) (lf 7896107289032050409536) (lf 132506789159081) (lf 132506789159081)) (node (lf 3195205) (lf 1130534361507938372) (lf 3195205) (lf 3195205))) (node (node (lf 128104984289417) (lf 139654083887171) (lf 14496170054) (lf 128104984289417)) (node (lf 59928820162629) (lf 1135024765116842070) (lf 59928820162629) (lf 59928820162629)) (node (lf 141303419363561) (lf 1135039061855010902) (lf 141303419363561) (lf 141303419363561)) (node (lf 3391869) (lf 7231790284410349322248) (lf 3391869) (lf 3391869)))))) (node (node (node (node (node (lf 155653) (lf 3539325) (lf 6124994647185017716744) (lf 155653)) (node (lf 1044931881915957384) (lf 774704900767727644) (lf 17181638726) (lf 1044931881915957384)) (node (lf 12248998395249496195084) (lf 138554572603516) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 141303419347121) (lf 9372081019704308629600) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 11342520455) (lf 123151745310750) (lf 1153052355886694412) (lf 11342520455)) (node (lf 132503030849705) (lf 9371765730346996776988) (lf 132503030849705) (lf 132503030849705)) (node (lf 1810587) (lf 7527082325669036064814) (lf 1810587) (lf 1810587)) (node (lf 140753864818904) (lf 738675560569667598) (lf 140753864818904) (lf 140753864818904))) (node (node (lf 14161191059) (lf 918829986595848227) (lf 1153055654958497812) (lf 14161191059)) (node (lf 1548467) (lf 918829986595848222) (lf 1548467) (lf 1548467)) (node (lf 1990819) (lf 9298059832039456702516) (lf 1990819) (lf 1990819)) (node (lf 3211529) (lf 138003206144036) (lf 3211529) (lf 3211529))) (node (node (lf 15101075613) (lf 1144019869408149568) (lf 140748494864420) (lf 15101075613)) (node (lf 1614019) (lf 900814494748966956) (lf 1614019) (lf 1614019)) (node (lf 16040960235) (lf 918839882737614912) (lf 16040960235) (lf 16040960235)) (node (lf 3211591) (lf 140750642962500) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1204363) (lf 864780749122306076) (lf 1153029265873731592) (lf 1204363)) (node (lf 33538124849165) (lf 819747501627588636) (lf 1108015265201700972) (lf 33538124849165)) (node (lf 130856783528078) (lf 810742496564248620) (lf 130856783528078) (lf 130856783528078)) (node (lf 68727329169461) (lf 74771488530440) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 24740957888517) (lf 100066833752118) (lf 972885281181564942) (lf 24740957888517)) (node (lf 92487031301390908245950482) (lf 7896125283639350624284) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 16980353181) (lf 7379562416274619760686) (lf 16980353181) (lf 16980353181)) (node (lf 9445872513899808129212) (lf 747682760227078164) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 85771907383428) (lf 918841538447507508) (lf 882787995705966614) (lf 85771907383428)) (node (lf 4362575917) (lf 1144013269854748702) (lf 4362575917) (lf 4362575917)) (node (lf 15638241445) (lf 9371909858729212428340) (lf 15638241445) (lf 15638241445)) (node (lf 3473693) (lf 91269867552806) (lf 3473693) (lf 3473693))) (node (node (lf 88255274414894044026257412) (lf 112163272949836) (lf 118758396526630) (lf 88255274414894044026257412)) (node (lf 8412634141899923931268) (lf 864790095776448564) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 139104127639757) (lf 9298167925027583557696) (lf 139104127639757) (lf 139104127639757)) (node (lf 3359063) (lf 135250333057094) (lf 3359063) (lf 3359063)))) (node (node (node (lf 4630814725) (lf 131954482839580) (lf 5534689831825006821388) (lf 4630814725)) (node (lf 26941189349391) (lf 774704903452196892) (lf 26941189349391) (lf 26941189349391)) (node (lf 1531287650685304900) (lf 8265006130714777223212) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 17114783987) (lf 140747891343368) (lf 17114783987) (lf 17114783987))) (node (node (lf 13758734477) (lf 139649252048963) (lf 675621313334919188) (lf 13758734477)) (node (lf 846776247694688404) (lf 1135039057962696732) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 193520556818512) (lf 9371864819434403758126) (lf 193520556818512) (lf 193520556818512)) (node (lf 141304359002337) (lf 1071941933398343700) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 117659959222418) (lf 900827140072210486) (lf 1153049058022850582) (lf 117659959222418)) (node (lf 12684992669) (lf 1144019866924613662) (lf 12684992669) (lf 12684992669)) (node (lf 7986798663) (lf 7896107283534492270646) (lf 7986798663) (lf 7986798663)) (node (lf 3227943) (lf 138000521019440) (lf 3227943) (lf 3227943))) (node (node (lf 10846928735012479320070) (lf 16106815555) (lf 1044931877553176624) (lf 10846928735012479320070)) (node (lf 44535120437257) (lf 1144014372185554998) (lf 44535120437257) (lf 44535120437257)) (node (lf 9298240007368015970476) (lf 9371954905720602493000) (lf 9298240007368015970476) (lf 9298240007368015970476)) (node (lf 3162467) (lf 17181925456) (lf 3162467) (lf 3162467)))) (node (node (node (lf 4764803079) (lf 98960543219742) (lf 882782497476739084) (lf 4764803079)) (node (lf 8781505959783715651750) (lf 9371729701549977747484) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1108007568621101206) (lf 131952938745900) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 9372058511608756486326) (lf 137998105100300) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 11745222791) (lf 1008900885470511148) (lf 882786895523250196) (lf 11745222791)) (node (lf 1107989974220161174) (lf 783720896249823262) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 876611) (lf 8264961099116549947444) (lf 876611) (lf 876611)) (node (lf 17248821441) (lf 1062934734277804054) (lf 17248821441) (lf 17248821441))) (node (node (lf 10478020865789331144716) (lf 918839882200670272) (lf 882795691616272420) (lf 10478020865789331144716)) (node (lf 17114341567) (lf 138546787287070) (lf 17114341567) (lf 17114341567)) (node (lf 16175145191) (lf 1080981570527608886) (lf 16175145191) (lf 16175145191)) (node (lf 3473723) (lf 138001863196740) (lf 3473723) (lf 3473723))) (node (node (lf 8486285992611741450374) (lf 131956428505155) (lf 1062957271447371844) (lf 8486285992611741450374)) (node (lf 1679563) (lf 963882481718313036) (lf 1679563) (lf 1679563)) (node (lf 17114718443) (lf 131955757334612) (lf 17114718443) (lf 17114718443)) (node (lf 3195253) (lf 1108015261108060268) (lf 3195253) (lf 3195253))))) (node (node (node (node (lf 548871) (lf 3506559) (lf 8559964864919107715080) (lf 548871)) (node (lf 11745468587) (lf 864776894657314844) (lf 140753058463814) (lf 11745468587)) (node (lf 130305886822541) (lf 6715398563727063498796) (lf 130305886822541) (lf 130305886822541)) (node (lf 1085498367919587504) (lf 1130480481410842632) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 110512261111941) (lf 16106676254) (lf 6493929531958414721038) (lf 110512261111941)) (node (lf 11879686313) (lf 7896071240443822080028) (lf 11879686313) (lf 11879686313)) (node (lf 1826971) (lf 1080962878292787246) (lf 1826971) (lf 1826971)) (node (lf 2089211) (lf 137998239318030) (lf 2089211) (lf 2089211))) (node (node (lf 1220629) (lf 1008913530592428078) (lf 738672806958759958) (lf 1220629)) (node (lf 1564851) (lf 131953072652318) (lf 1564851) (lf 1564851)) (node (lf 7852597349) (lf 8265060178308352278580) (lf 7852597349) (lf 7852597349)) (node (lf 3195149) (lf 1130531060825522212) (lf 3195149) (lf 3195149))) (node (node (lf 319523) (lf 918844288233209928) (lf 9076843009546522525732) (lf 319523)) (node (lf 46734412161093) (lf 1008900885806055468) (lf 46734412161093) (lf 46734412161093)) (node (lf 16040943787) (lf 9298077853035035983936) (lf 16040943787) (lf 16040943787)) (node (lf 3375433) (lf 16844980294) (lf 3375433) (lf 3375433)))) (node (node (node (lf 1597587) (lf 900827138327379996) (lf 140746615734280) (lf 1597587)) (node (lf 103915728511141) (lf 92369446404124) (lf 9076870070726705397868) (lf 103915728511141)) (node (lf 184723389907016) (lf 9297969755648862617644) (lf 184723389907016) (lf 184723389907016)) (node (lf 139104664576181) (lf 137997836746760) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 9887797112474035109892) (lf 109964250382408) (lf 140747018387470) (lf 9887797112474035109892)) (node (lf 12282388627) (lf 9371864809538799108124) (lf 12282388627) (lf 12282388627)) (node (lf 8523620447) (lf 8265006131814288850990) (lf 8523620447) (lf 8523620447)) (node (lf 14093884496544365527102) (lf 1130511268542185492) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 98966516703364) (lf 963869287243235380) (lf 1153029266813255702) (lf 98966516703364)) (node (lf 4094074909) (lf 100061195714590) (lf 4094074909) (lf 4094074909)) (node (lf 16443547845) (lf 1135039059573309492) (lf 16443547845) (lf 16443547845)) (node (lf 3408159) (lf 1044926383417786406) (lf 3408159) (lf 3408159))) (node (node (lf 99517145063557) (lf 1008918479804039244) (lf 9076861025044543668262) (lf 99517145063557)) (node (lf 12027664485213765386246) (lf 963869287578779700) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 132507057823949) (lf 9372081002112122585152) (lf 132507057823949) (lf 132507057823949)) (node (lf 3359067) (lf 17181925446) (lf 3359067) (lf 3359067)))) (node (node (node (lf 13221568645) (lf 1144003926019784732) (lf 972859992279531532) (lf 13221568645)) (node (lf 34637904994319) (lf 9297933718055750565916) (lf 34637904994319) (lf 34637904994319)) (node (lf 1761367) (lf 7527172396562072010796) (lf 1761367) (lf 1761367)) (node (lf 17114783959) (lf 1130484879725854732) (lf 17114783959) (lf 17114783959))) (node (node (lf 7527046286980775231620) (lf 810742495423397932) (lf 1153003977911222292) (lf 7527046286980775231620)) (node (lf 9002857884217955877012) (lf 95668786282526) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 23623114832) (lf 9298122879135705120814) (lf 23623114832) (lf 23623114832)) (node (lf 17249067201) (lf 1130538756333289492) (lf 17249067201) (lf 17249067201))) (node (node (lf 188437) (lf 1008906378532118582) (lf 747687702794911780) (lf 188437)) (node (lf 4362592311) (lf 1008916274136809502) (lf 4362592311) (lf 4362592311)) (node (lf 16577798375) (lf 9371846809433940754486) (lf 16577798375) (lf 16577798375)) (node (lf 3375405) (lf 138003206242352) (lf 3375405) (lf 3375405))) (node (node (lf 88859811120685952352403462) (lf 139646433132611) (lf 140751985311792) (lf 88859811120685952352403462)) (node (lf 128107668906181) (lf 1008911880922333248) (lf 128107668906181) (lf 128107668906181)) (node (lf 69826438324271) (lf 963882476215369804) (lf 69826438324271) (lf 69826438324271)) (node (lf 3178857) (lf 138005219836022) (lf 3178857) (lf 3178857)))) (node (node (node (lf 2617434119) (lf 107214597963806) (lf 118756651614220) (lf 2617434119)) (node (lf 8781505959233624260750) (lf 7896017197248293535772) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14564384969) (lf 1080981569856520236) (lf 14564384969) (lf 14564384969)) (node (lf 17249001705) (lf 138003205947404) (lf 17249001705) (lf 17249001705))) (node (node (lf 11879440521) (lf 1135001675037114412) (lf 8707745989688981749780) (lf 11879440521)) (node (lf 4362526773) (lf 900814488306286622) (lf 4362526773) (lf 4362526773)) (node (lf 1925349) (lf 7379562419573154644020) (lf 1925349) (lf 1925349)) (node (lf 3195139) (lf 1130538756467507222) (lf 3195139) (lf 3195139))) (node (node (lf 10537312397) (lf 963875884313002048) (lf 1153029267752779812) (lf 10537312397)) (node (lf 1144019871287656622) (lf 1135024762163740702) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 15638257833) (lf 9298167919530025418806) (lf 15638257833) (lf 15638257833)) (node (lf 3375425) (lf 118760410406980) (lf 3375425) (lf 3375425))) (node (node (lf 92919941079177) (lf 1135030264486920288) (lf 1098997069488488516) (lf 92919941079177)) (node (lf 1663115) (lf 1144026466813460556) (lf 1663115) (lf 1663115)) (node (lf 140203773452463) (lf 1135030259721961556) (lf 140203773452463) (lf 140203773452463)) (node (lf 3252619) (lf 1130537662861443182) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1138821) (lf 107212852936732) (lf 747672309632122888) (lf 1138821)) (node (lf 15772016811) (lf 963856087935860764) (lf 134154915053648) (lf 15772016811)) (node (lf 1062970472097464460) (lf 7895990184446622285868) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1990771) (lf 1130485978969063432) (lf 1990771) (lf 1990771))) (node (node (lf 5033271307) (lf 138551552344094) (lf 7231862345302922264590) (lf 5033271307)) (node (lf 16174686381) (lf 9371810766343270563868) (lf 16174686381) (lf 16174686381)) (node (lf 2056395) (lf 7379517380278345973806) (lf 2056395) (lf 2056395)) (node (lf 1711436586065756220) (lf 1062934733740933134) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 3557007381) (lf 1144009973803499566) (lf 1153011674626949142) (lf 3557007381)) (node (lf 1466539) (lf 864790088797028382) (lf 1466539) (lf 1466539)) (node (lf 7315693637) (lf 963869282075836468) (lf 7315693637) (lf 7315693637)) (node (lf 3211535) (lf 1130537657895387172) (lf 3211535) (lf 3211535))) (node (node (lf 1368227) (lf 963880284506996808) (lf 1153052357497307172) (lf 1368227)) (node (lf 97926681079912863791333380) (lf 819750800967778350) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 68726792478765) (lf 131954280923200) (lf 68726792478765) (lf 68726792478765)) (node (lf 3178833) (lf 127553751547974) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1409359877) (lf 85767544659996) (lf 1044953869933412360) (lf 1409359877)) (node (lf 6936768500368374268044) (lf 1134999475544096796) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1728595) (lf 7896026213243641315372) (lf 1728595) (lf 1728595)) (node (lf 139104664461493) (lf 1130531058946473992) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 11610988683) (lf 117659019796566) (lf 9076861011850404134926) (lf 11610988683)) (node (lf 3557187605) (lf 1144000075715477532) (lf 3557187605) (lf 3557187605)) (node (lf 8523603999) (lf 900815588623450158) (lf 8523603999) (lf 8523603999)) (node (lf 140204310388927) (lf 137998642053140) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 5838725143) (lf 131953476263988) (lf 140747555258390) (lf 5838725143)) (node (lf 8389107741) (lf 1144014369366392862) (lf 8389107741) (lf 8389107741)) (node (lf 1892455) (lf 7527136373262611120182) (lf 1892455) (lf 1892455)) (node (lf 3178789) (lf 1071947981182058534) (lf 3178789) (lf 3178789))) (node (node (lf 125906229502117) (lf 1144026463994478659) (lf 972885283463266352) (lf 125906229502117)) (node (lf 1646665) (lf 1144013272673927220) (lf 1646665) (lf 1646665)) (node (lf 132507057627309) (lf 1008916274136907848) (lf 132507057627309) (lf 132507057627309)) (node (lf 3539291) (lf 138004279394384) (lf 3539291) (lf 3539291)))) (node (node (node (lf 11074183301) (lf 11275624478) (lf 972867688861040652) (lf 11074183301)) (node (lf 34637770711055) (lf 7084333436405832597532) (lf 34637770711055) (lf 34637770711055)) (node (lf 12617996332616565440534) (lf 9298059827641410191404) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 16577650871) (lf 1130493675819008012) (lf 16577650871) (lf 16577650871))) (node (node (lf 1215997189164187654) (lf 878307491996762156) (lf 738671708118220820) (lf 1215997189164187654)) (node (lf 3691307031) (lf 109962437656606) (lf 3691307031) (lf 3691307031)) (node (lf 17248821469) (lf 9371954891426951331886) (lf 17248821469) (lf 17248821469)) (node (lf 17249050865) (lf 1130494776001740822) (lf 17249050865) (lf 17249050865))) (node (node (lf 1269787) (lf 1135007172595253302) (lf 8781397866791225835556) (lf 1269787)) (node (lf 4228309039) (lf 112155823800350) (lf 4228309039) (lf 4228309039)) (node (lf 16577781927) (lf 1080976072969388086) (lf 16577781927) (lf 16577781927)) (node (lf 3178801) (lf 1130533260654116912) (lf 3178801) (lf 3178801))) (node (node (lf 127005875314855) (lf 131955757965398) (lf 107757508804676) (lf 127005875314855)) (node (lf 127557845983428) (lf 918844286421270600) (lf 127557845983428) (lf 127557845983428)) (node (lf 16175194347) (lf 1080981572004003916) (lf 16175194347) (lf 16175194347)) (node (lf 3342697) (lf 1071984265065775208) (lf 3342697) (lf 3342697)))) (node (node (node (lf 10134560903) (lf 109964249595934) (lf 118756651696140) (lf 10134560903)) (node (lf 167129056133164) (lf 9371756723147742019612) (lf 167129056133164) (lf 167129056133164)) (node (lf 1007711) (lf 9298167914032467279916) (lf 1007711) (lf 1007711)) (node (lf 17248985305) (lf 1130533258238197772) (lf 17248985305) (lf 17248985305))) (node (node (lf 1450125) (lf 810743601377476654) (lf 118757188567060) (lf 1450125)) (node (lf 171528109342772) (lf 1008900880973791262) (lf 171528109342772) (lf 171528109342772)) (node (lf 1925351) (lf 8265006135112823734324) (lf 1925351) (lf 1925351)) (node (lf 3326211) (lf 1130494776941264932) (lf 3326211) (lf 3326211))) (node (node (lf 8117414155484147122316) (lf 1008911876090257472) (lf 1062939679261245476) (lf 8117414155484147122316)) (node (lf 17248559295) (lf 1144037459110920222) (lf 17248559295) (lf 17248559295)) (node (lf 15638241449) (lf 9372080996614564446262) (lf 15638241449) (lf 15638241449)) (node (lf 3522881) (lf 1062957274601717828) (lf 3522881) (lf 3522881))) (node (node (lf 128104447402121) (lf 138554572243011) (lf 9076861041537218084932) (lf 128104447402121)) (node (lf 59928551710789) (lf 138549740404820) (lf 59928551710789) (lf 59928551710789)) (node (lf 132507192107241) (lf 1080987070233313366) (lf 132507192107241) (lf 132507192107241)) (node (lf 3187075) (lf 140754334679156) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1138823) (lf 810733698323603484) (lf 882780298453483528) (lf 1138823)) (node (lf 59926403964941) (lf 1144000075715035164) (lf 1108015258624950352) (lf 59926403964941)) (node (lf 16040845455) (lf 6715425585324827770924) (lf 16040845455) (lf 16040845455)) (node (lf 9224480056519836713138) (lf 792718755695558664) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 7453250302387237781643) (lf 94569275613228) (lf 8560027918612425900046) (lf 7453250302387237781643)) (node (lf 16174817457) (lf 8265042150715703230492) (lf 16174817457) (lf 16174817457)) (node (lf 16980386013) (lf 8264961095818015064110) (lf 16980386013) (lf 16980386013)) (node (lf 141304224653501) (lf 675621316220600340) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 46732801187861) (lf 864790088998453300) (lf 1153012774138593302) (lf 46732801187861)) (node (lf 2056363) (lf 963869282075574302) (lf 2056363) (lf 2056363)) (node (lf 6778560549) (lf 1144013269855010868) (lf 6778560549) (lf 6778560549)) (node (lf 3424537) (lf 792724804284579878) (lf 3424537) (lf 3424537))) (node (node (lf 10773132750418740527108) (lf 1135017070347386952) (lf 1153029267886997542) (lf 10773132750418740527108)) (node (lf 112713432342661) (lf 131953073651758) (lf 112713432342661) (lf 112713432342661)) (node (lf 13429720636300764741676) (lf 1080981571198697536) (lf 13429720636300764741676) (lf 13429720636300764741676)) (node (lf 3391829) (lf 130852286480454) (lf 3391829) (lf 3391829)))) (node (node (node (lf 2483134469) (lf 1008892084880957468) (lf 1153051256106614792) (lf 2483134469)) (node (lf 8707709974640019669132) (lf 6715389547731715719196) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 16309182611) (lf 9371765739143089799212) (lf 16309182611) (lf 16309182611)) (node (lf 65428660084791) (lf 1130534357481406472) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 11610988677) (lf 16107503779) (lf 6124994653782087483412) (lf 11610988677)) (node (lf 64324987297813) (lf 9371909845535072895004) (lf 64324987297813) (lf 64324987297813)) (node (lf 1827031) (lf 9371846805035894243374) (lf 1827031) (lf 1827031)) (node (lf 9445881521099197104318) (lf 1044920335634071572) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 118209782145171) (lf 1144013269854871604) (lf 140747555340310) (lf 118209782145171)) (node (lf 16980123837) (lf 963875879145439262) (lf 16980123837) (lf 16980123837)) (node (lf 7047274535) (lf 1080969475899523126) (lf 7047274535) (lf 7047274535)) (node (lf 3309861) (lf 140754334040102) (lf 3309861) (lf 3309861))) (node (node (lf 8412490009117514285188) (lf 123156241842260) (lf 1044931877553094704) (lf 8412490009117514285188)) (node (lf 57729796874311) (lf 963870387090407478) (lf 57729796874311) (lf 57729796874311)) (node (lf 139104127393965) (lf 8265105225299742343240) (lf 139104127393965) (lf 139104127393965)) (node (lf 3440993) (lf 138004682096720) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1105927) (lf 95668450738206) (lf 792710504929165324) (lf 1105927)) (node (lf 131404458762415) (lf 7895990175650529263644) (lf 131404458762415) (lf 131404458762415)) (node (lf 1108007568621101266) (lf 1080976072298299436) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 140204310323415) (lf 1130500272888872972) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 11745222791) (lf 918841537910636588) (lf 1153011674492731412) (lf 11745222791)) (node (lf 65424633159703) (lf 123156577386526) (lf 65424633159703) (lf 65424633159703)) (node (lf 827459) (lf 7084369478396991160372) (lf 827459) (lf 827459)) (node (lf 141304224686273) (lf 118757658902550) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 1269907) (lf 1144021519950659638) (lf 792723699739787300) (lf 1269907)) (node (lf 8523341871) (lf 1144026463994478622) (lf 8523341871) (lf 8523341871)) (node (lf 1621353597059760200) (lf 131953609834550) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3277107) (lf 140749300785200) (lf 3277107) (lf 3277107))) (node (node (lf 127005338427527) (lf 1135024762163740739) (lf 1071964470836248644) (lf 127005338427527)) (node (lf 127557845983368) (lf 131954818482248) (lf 127557845983368) (lf 127557845983368)) (node (lf 132507192058031) (lf 9371954907919625748556) (lf 132507192058031) (lf 132507192058031)) (node (lf 3260783) (lf 140754334580840) (lf 3260783) (lf 3260783)))) (node (node (node (lf 11208417415) (lf 117658683621406) (lf 1062968268711362572) (lf 11208417415)) (node (lf 11879702701) (lf 7896026204447548293148) (lf 11879702701) (lf 11879702701)) (node (lf 1827037) (lf 9372080991117006307372) (lf 1827037) (lf 1827037)) (node (lf 140753999134952) (lf 1130537656284774412) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 1543675923) (lf 864786796906020910) (lf 140751985082388) (lf 1543675923)) (node (lf 516123) (lf 810743593928343582) (lf 516123) (lf 516123)) (node (lf 1990891) (lf 7527172400960118521908) (lf 1990891) (lf 1990891)) (node (lf 3514795) (lf 90170355925028) (lf 3514795) (lf 3514795))) (node (node (lf 10551960982613777399822) (lf 131954483134528) (lf 1044925280483409956) (lf 10551960982613777399822)) (node (lf 565315) (lf 783720904437121068) (lf 565315) (lf 565315)) (node (lf 15638012073) (lf 8265042170506912530496) (lf 15638012073) (lf 15638012073)) (node (lf 3227973) (lf 1098986071620747332) (lf 3227973) (lf 3227973))) (node (node (lf 792726454291169416) (lf 139654084452478) (lf 127550328799302) (lf 792726454291169416)) (node (lf 44535388872717) (lf 1144031964371599446) (lf 44535388872717) (lf 44535388872717)) (node (lf 132507192074417) (lf 1144046261109768278) (lf 132507192074417) (lf 132507192074417)) (node (lf 3416479) (lf 666607516339306504) (lf 3416479) (lf 3416479)))))) (node (node (node (node (node (lf 286725) (lf 3359103) (lf 675614715594063880) (lf 286725)) (node (lf 1044931881915941000) (lf 783712100156686364) (lf 1062977062656868422) (lf 1044931881915941000)) (node (lf 130305886871749) (lf 139654084231294) (lf 130305886871749) (lf 130305886871749)) (node (lf 141303419314353) (lf 1144052859924365436) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 13490004103) (lf 123158389325854) (lf 6051198666989325418510) (lf 13490004103)) (node (lf 12953460911) (lf 7379562406379015110684) (lf 12953460911) (lf 12953460911)) (node (lf 1827027) (lf 810743596075876398) (lf 1827027) (lf 1827027)) (node (lf 1024123) (lf 1130494775464869902) (lf 1024123) (lf 1024123))) (node (node (lf 12013723795) (lf 963865983540813870) (lf 6125057705276382412822) (lf 12013723795)) (node (lf 1548459) (lf 95663149137950) (lf 1548459) (lf 1548459)) (node (lf 8929278100447367282850) (lf 9371846808334429126708) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3227913) (lf 1044925280483049499) (lf 3227913) (lf 3227913))) (node (node (lf 1843393) (lf 1144019866924638272) (lf 1044953871812460580) (lf 1843393)) (node (lf 1663171) (lf 918828893258481708) (lf 1663171) (lf 1663171)) (node (lf 15906726091) (lf 7896125303430559924288) (lf 15906726091) (lf 15906726091)) (node (lf 3227975) (lf 140750642700356) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1335435) (lf 864776894858919964) (lf 74772159971336) (lf 1335435)) (node (lf 59926403915789) (lf 864783497901375516) (lf 140753327816812) (lf 59926403915789)) (node (lf 15973728398) (lf 7896017206044386557996) (lf 15973728398) (lf 15973728398)) (node (lf 13724904574675183108148) (lf 85221278531592) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 42333143932933) (lf 105564391891008) (lf 1153029266276384782) (lf 42333143932933)) (node (lf 12282405043) (lf 8265060165114212745244) (lf 12282405043) (lf 12282405043)) (node (lf 1135030266232406172) (lf 7527136368864564609070) (lf 1135030266232406172) (lf 1135030266232406172)) (node (lf 9335178535360133824700) (lf 1130494775867523092) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 98966516703378) (lf 98966985932852) (lf 972885281718435862) (lf 98966516703378)) (node (lf 4362575901) (lf 864791188308672542) (lf 4362575901) (lf 4362575901)) (node (lf 16443613413) (lf 1080987067951611956) (lf 16443613413) (lf 16443613413)) (node (lf 3490077) (lf 137999849930790) (lf 3490077) (lf 3490077))) (node (node (lf 99517413531813) (lf 963882476215304259) (lf 140748629082150) (lf 99517413531813)) (node (lf 1026930679425286276) (lf 900818892795478068) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 139104127639725) (lf 9371954901322555981888) (lf 139104127639725) (lf 139104127639725)) (node (lf 3408215) (lf 138005219033158) (lf 3408215) (lf 3408215)))) (node (node (node (lf 9463472261) (lf 1134996726765027356) (lf 7231790286609372577804) (lf 9463472261)) (node (lf 61026184060971) (lf 7895981168451274506268) (lf 61026184060971) (lf 61026184060971)) (node (lf 1531270608053633044) (lf 1080969475228434476) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 16577880279) (lf 140754333794312) (lf 16577880279) (lf 16577880279))) (node (node (lf 95118293049477) (lf 139651064332414) (lf 972859992816402452) (lf 95118293049477)) (node (lf 1098981675319574692) (lf 1144046257217454108) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 193520556818512) (lf 1144009971320127534) (lf 193520556818512) (lf 193520556818512)) (node (lf 141304359002305) (lf 1130534358286712852) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 963870385950048390) (lf 100066497560630) (lf 9076861016248450646038) (lf 963870385950048390)) (node (lf 16980091053) (lf 918844280247222302) (lf 16980091053) (lf 16980091053)) (node (lf 7986798631) (lf 8265042165009354391606) (lf 7986798631) (lf 7986798631)) (node (lf 3260711) (lf 96767425773616) (lf 3260711) (lf 3260711))) (node (node (lf 10847144912193109418018) (lf 16107724884) (lf 1062946276331094064) (lf 10847144912193109418018)) (node (lf 57729259970569) (lf 900825489865244736) (lf 57729259970569) (lf 57729259970569)) (node (lf 9298226494919463764140) (lf 1135039060915486792) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 3195235) (lf 138004280311912) (lf 3195235) (lf 3195235)))) (node (node (node (lf 1543626759) (lf 107214463729694) (lf 882782498147827724) (lf 1543626759)) (node (lf 8781442908838841073806) (lf 7084360458003596869660) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1108007568553951382) (lf 1135001672419541036) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 17249001717) (lf 85221547048972) (lf 17249001717) (lf 17249001717))) (node (node (lf 9597722761) (lf 1008900880973979692) (lf 882786896194338836) (lf 9597722761)) (node (lf 1107986125593821334) (lf 810742494416699422) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 942147) (lf 1080963978207084596) (lf 942147) (lf 942147)) (node (lf 9482770506746634698944) (lf 1130533258909286422) (lf 9482770506746634698944) (lf 9482770506746634698944))) (node (node (lf 1279038238836817932) (lf 918841539252813888) (lf 882795692287361060) (lf 1279038238836817932)) (node (lf 12819292335) (lf 139646433132574) (lf 12819292335) (lf 12819292335)) (node (lf 132506789404873) (lf 9298122883533751631926) (lf 132506789404873) (lf 132506789404873)) (node (lf 3506491) (lf 107757508788251) (lf 3506491) (lf 3506491))) (node (node (lf 8486322021408760414342) (lf 131956429316192) (lf 140750642348100) (lf 8486322021408760414342)) (node (lf 15772262603) (lf 1008918477992099916) (lf 15772262603) (lf 15772262603)) (node (lf 140203773485231) (lf 1135024762163740756) (lf 140203773485231) (lf 140203773485231)) (node (lf 3277173) (lf 1108015258960576620) (lf 3277173) (lf 3277173))))) (node (node (node (node (lf 548883) (lf 3539327) (lf 8707538817509052563464) (lf 548883)) (node (lf 11611234443) (lf 900805692213149724) (lf 1108015258624950342) (lf 11611234443)) (node (lf 1062970472097464516) (lf 7084333445201925619756) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1153054011731837104) (lf 698136016694919176) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 13490266249) (lf 16107724830) (lf 972859992413749262) (lf 13490266249)) (node (lf 132503030833321) (lf 8265006121918684200988) (lf 132503030833321) (lf 132503030833321)) (node (lf 1728715) (lf 9297969756748374245422) (lf 1728715) (lf 1728715)) (node (lf 2056435) (lf 137998239399950) (lf 2056435) (lf 2056435))) (node (node (lf 1946329107) (lf 131953073610798) (lf 738672807629848598) (lf 1946329107)) (node (lf 1564843) (lf 1135002771930857502) (lf 1564843) (lf 1564843)) (node (lf 7047258181) (lf 1080976072835170356) (lf 7047258181) (lf 7047258181)) (node (lf 3244301) (lf 1062939682415673380) (lf 3244301) (lf 3244301))) (node (node (lf 352291) (lf 109956800512067) (lf 1153049058962374692) (lf 352291)) (node (lf 46734143692805) (lf 131952939434028) (lf 46734143692805) (lf 46734143692805)) (node (lf 9224444023324234301610) (lf 9371864829330008408128) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3195211) (lf 14496088091) (lf 3195211) (lf 3195211)))) (node (node (node (lf 7158066364012550996100) (lf 918823944650850332) (lf 118756383260680) (lf 7158066364012550996100)) (node (lf 97318390243469) (lf 963862689703706652) (lf 9076897092324469669996) (lf 97318390243469)) (node (lf 184724396580940) (lf 9371756731943835041836) (lf 184724396580940) (lf 184724396580940)) (node (lf 16980549861) (lf 118757658787848) (lf 16980549861) (lf 16980549861))) (node (node (lf 9887797121270128132100) (lf 112161461657676) (lf 118756785913870) (lf 9887797121270128132100)) (node (lf 16308953267) (lf 963856087936303132) (lf 16308953267) (lf 16308953267)) (node (lf 6510338079) (lf 1080969475362652206) (lf 6510338079) (lf 6510338079)) (node (lf 115457101795695841518534718) (lf 85222083837972) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1237015) (lf 1008905283517022260) (lf 82468741365782) (lf 1237015)) (node (lf 8389107765) (lf 1008906378532012062) (lf 8389107765) (lf 8389107765)) (node (lf 16443547813) (lf 1144046258828066868) (lf 16443547813) (lf 16443547813)) (node (lf 3440927) (lf 1130531060959739942) (lf 3440927) (lf 3440927))) (node (node (lf 125906229469349) (lf 131955086876748) (lf 1153051258119880742) (lf 125906229469349)) (node (lf 12027736542807803314182) (lf 1008905283852566580) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 132507057823917) (lf 8265060189303468556360) (lf 132507057823917) (lf 132507057823917)) (node (lf 3391835) (lf 14496784464) (lf 3391835) (lf 3391835)))) (node (node (node (lf 10000375941) (lf 1144000075715338268) (lf 6493992581253686394892) (lf 10000375941)) (node (lf 61026184060943) (lf 9371720694350722990108) (lf 61026184060943) (lf 61026184060943)) (node (lf 65426781003847) (lf 900814489111822380) (lf 65426781003847) (lf 65426781003847)) (node (lf 17114783927) (lf 698140415009931276) (lf 17114783927) (lf 17114783927))) (node (node (lf 1171471) (lf 819749701120606252) (lf 6125057704176870785044) (lf 1171471)) (node (lf 1098981675319459988) (lf 98967321215006) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 15101321433) (lf 9371909855430677545006) (lf 15101321433) (lf 15101321433)) (node (lf 141304358904033) (lf 140754333892628) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 188425) (lf 1008913531129298998) (lf 747687703466000420) (lf 188425)) (node (lf 4362592303) (lf 131954817695774) (lf 4362592303) (lf 4362592303)) (node (lf 15638257831) (lf 918834385179476022) (lf 15638257831) (lf 15638257831)) (node (lf 3391789) (lf 1044931880975925296) (lf 3391789) (lf 3391789))) (node (node (lf 100617059377319) (lf 139651063988308) (lf 9076861030542101807152) (lf 100617059377319)) (node (lf 119310502109321) (lf 131954281611328) (lf 119310502109321) (lf 119310502109321)) (node (lf 69826438291503) (lf 1008918473160163404) (lf 69826438291503) (lf 69826438291503)) (node (lf 3211625) (lf 17181925592) (lf 3211625) (lf 3211625)))) (node (node (node (lf 4764917767) (lf 105564055535646) (lf 1044912086343794700) (lf 4764917767)) (node (lf 1450033) (lf 8264952078723155656732) (lf 1450033) (lf 1450033)) (node (lf 15101272265) (lf 9298122878036193493036) (lf 15101272265) (lf 15101272265)) (node (lf 17249001689) (lf 1044920335097200652) (lf 17249001689) (lf 17249001689))) (node (node (lf 1450127) (lf 1135014320024813612) (lf 1153029266679037972) (lf 1450127)) (node (lf 450613) (lf 918828887084204062) (lf 450613) (lf 450613)) (node (lf 1990885) (lf 7527136372163099492404) (lf 1990885) (lf 1990885)) (node (lf 3219847) (lf 140747554906134) (lf 3219847) (lf 3219847))) (node (node (lf 14832345237) (lf 963875879145463872) (lf 90165322760228) (lf 14832345237)) (node (lf 1581121) (lf 1144031961552699422) (lf 1581121) (lf 1581121)) (node (lf 16175145189) (lf 9371954895824997842998) (lf 16175145189) (lf 16175145189)) (node (lf 3408193) (lf 138003206406212) (lf 3408193) (lf 3408193))) (node (node (lf 128104447402149) (lf 1144037459110920259) (lf 1108004268743245892) (lf 128104447402149)) (node (lf 1679437) (lf 117659019165780) (lf 1679437) (lf 1679437)) (node (lf 16040911023) (lf 1144037459110920276) (lf 16040911023) (lf 16040911023)) (node (lf 3277175) (lf 1130538762373087342) (lf 3277175) (lf 3277175))))) (node (node (node (node (lf 1204357) (lf 92369916755996) (lf 1153012773199069192) (lf 1204357)) (node (lf 8633859947400709554314) (lf 1008892084880654364) (lf 135254426697808) (lf 8633859947400709554314)) (node (lf 8707854107422429315212) (lf 1080959579623637036) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7986913395) (lf 738675560167014408) (lf 7986913395) (lf 7986913395))) (node (node (lf 9597722763) (lf 139646432993310) (lf 738668408912248846) (lf 9597722763)) (node (lf 12953460905) (lf 7527172387765978988572) (lf 12953460905) (lf 12953460905)) (node (lf 1663131) (lf 7527091332868290822190) (lf 1663131) (lf 1663131)) (node (lf 1711436586065690684) (lf 1130538755930636302) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 5704491029) (lf 1144021519413788718) (lf 6494001593950499291158) (lf 5704491029)) (node (lf 1466523) (lf 900818886352863262) (lf 1466523) (lf 1466523)) (node (lf 7315693605) (lf 1008905279020630068) (lf 7315693605) (lf 7315693605)) (node (lf 3244303) (lf 1130538757407031332) (lf 3244303) (lf 3244303))) (node (node (lf 1400995) (lf 1008916280780783688) (lf 9076590809066900946982) (lf 1400995)) (node (lf 97926681115941660810297348) (lf 864786797241565230) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 68726792429645) (lf 1135012667535818816) (lf 68726792429645) (lf 68726792429645)) (node (lf 3211601) (lf 138004279394374) (lf 3211601) (lf 3211601)))) (node (node (node (lf 2483101701) (lf 963859940924637212) (lf 140751984984072) (lf 2483101701)) (node (lf 8707709976289488486564) (lf 1144006674798854172) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5839167571) (lf 8264961094718503436332) (lf 5839167571) (lf 5839167571)) (node (lf 1135041812513980596) (lf 1062934733338279944) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 13758472331) (lf 123156577935456) (lf 1153051256509267982) (lf 13758472331)) (node (lf 3557072917) (lf 8265105201110486532124) (lf 3557072917) (lf 3557072917)) (node (lf 15101321431) (lf 8265042160611307880494) (lf 15101321431) (lf 15101321431)) (node (lf 9445881521099734106334) (lf 118757658886164) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 5838921751) (lf 1135006073083625524) (lf 118757322784790) (lf 5838921751)) (node (lf 12953559221) (lf 900825483422728222) (lf 12953559221) (lf 12953559221)) (node (lf 7449944167) (lf 864791189650931766) (lf 7449944167) (lf 7449944167)) (node (lf 3195173) (lf 1130534359494672422) (lf 3195173) (lf 3195173))) (node (node (lf 125906229436549) (lf 1144026468625399884) (lf 1153029268558086192) (lf 125906229436549)) (node (lf 44535120453701) (lf 864791195288076342) (lf 44535120453701) (lf 44535120453701)) (node (lf 139104127590605) (lf 131954817794120) (lf 139104127590605) (lf 139104127590605)) (node (lf 3318163) (lf 129752774836304) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13221666949) (lf 13087604766) (lf 8560027917512914272268) (lf 13221666949)) (node (lf 61026049777679) (lf 7379481341585722294300) (lf 61026049777679) (lf 61026049777679)) (node (lf 12618104422856248672278) (lf 9371846803936382615596) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 140204310421719) (lf 747682759690207244) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 1215997190170861574) (lf 900814494413422636) (lf 972867689397911572) (lf 1215997190170861574)) (node (lf 7986405415) (lf 112161460944926) (lf 7986405415) (lf 7986405415)) (node (lf 17248821465) (lf 1135039059170656302) (lf 17248821465) (lf 17248821465)) (node (lf 17249050849) (lf 1130511268676403222) (lf 17249050849) (lf 17249050849))) (node (node (lf 237595) (lf 1135007169977540662) (lf 1153012775078117412) (lf 237595)) (node (lf 4228309023) (lf 963882476215304222) (lf 4228309023) (lf 4228309023)) (node (lf 1108016365787996326) (lf 9371864823832450269238) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 3211569) (lf 1130534360165761072) (lf 3211569) (lf 3211569))) (node (node (lf 127004935774343) (lf 131955757334595) (lf 118760409710660) (lf 127004935774343)) (node (lf 118760746287240) (lf 109962437754952) (lf 118760746287240) (lf 118760746287240)) (node (lf 132507192090799) (lf 9298122895628379537484) (lf 132507192090799) (lf 132507192090799)) (node (lf 3195245) (lf 1130534363923857512) (lf 3195245) (lf 3195245)))) (node (node (node (lf 11208302727) (lf 112163272884254) (lf 1062926485121794060) (lf 11208302727)) (node (lf 167130062790700) (lf 7084369465202851627036) (lf 167130062790700) (lf 167130062790700)) (node (lf 778267) (lf 9371954890327439704108) (lf 778267) (lf 778267)) (node (lf 16443580633) (lf 1071941932861472780) (lf 16443580633) (lf 16443580633))) (node (node (lf 1450121) (lf 819750793317302307) (lf 1044916484390387732) (lf 1450121)) (node (lf 516157) (lf 131952938418206) (lf 516157) (lf 516157)) (node (lf 1990887) (lf 1080969475765305396) (lf 1990887) (lf 1990887)) (node (lf 3350935) (lf 792723704772952100) (lf 3350935) (lf 3350935))) (node (node (lf 10551816850382935736334) (lf 1008913531800387648) (lf 1098968476817080356) (lf 10551816850382935736334)) (node (lf 17248559293) (lf 138554572242974) (lf 17248559293) (lf 17248559293)) (node (lf 16175145161) (lf 7527172407557188288576) (lf 16175145161) (lf 16175145161)) (node (lf 3547567) (lf 1130533261996294212) (lf 3547567) (lf 3547567))) (node (node (lf 128104984289445) (lf 138554572824700) (lf 1153051260133146692) (lf 128104984289445)) (node (lf 42336231399437) (lf 1008923975550238806) (lf 42336231399437) (lf 42336231399437)) (node (lf 141303419363565) (lf 9298167937122211463254) (lf 141303419363565) (lf 141303419363565)) (node (lf 3219847) (lf 140754334695542) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1204359) (lf 810737553593761820) (lf 882780299124572168) (lf 1204359)) (node (lf 26941055082509) (lf 774711505353801756) (lf 140753326932048) (lf 26941055082509)) (node (lf 15973728458) (lf 7084360466799689891884) (lf 15973728458) (lf 15973728458)) (node (lf 2007157) (lf 1130500272620437512) (lf 2007157) (lf 2007157))) (node (node (lf 1155085) (lf 107213927809068) (lf 8707601871202370748430) (lf 1155085)) (node (lf 8855301943827497320616) (lf 1080973872201269276) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 15101304989) (lf 1080963977804431406) (lf 15101304989) (lf 15101304989)) (node (lf 9445872513900345131228) (lf 1130485979774369812) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 99516339626131) (lf 900818892459933748) (lf 8781442895090918227990) (lf 99516339626131)) (node (lf 9224227824150015983770) (lf 1008905279020367902) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 15906709733) (lf 8265105214304626065460) (lf 15906709733) (lf 15906709733)) (node (lf 3375389) (lf 1130500274633703462) (lf 3375389) (lf 3375389))) (node (node (lf 10773348927599370608674) (lf 1144024264971190339) (lf 118758396444710) (lf 10773348927599370608674)) (node (lf 125907840311429) (lf 1135002774884286510) (lf 125907840311429) (lf 125907840311429)) (node (lf 139104396091627) (lf 9298122889031309770816) (lf 139104396091627) (lf 139104396091627)) (node (lf 3424597) (lf 138004682096710) (lf 3424597) (lf 3424597)))) (node (node (node (lf 4630618117) (lf 1008913529384468508) (lf 1153052355618258952) (lf 4630618117)) (node (lf 8707709976289488437388) (lf 7084324429206577840156) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1089988771729391762) (lf 7379562415175108132908) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 69826975162455) (lf 1098963530357309448) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 13758472325) (lf 16107724968) (lf 6493929535256949604372) (lf 13758472325)) (node (lf 99517816152213) (lf 1080987066340999196) (lf 99517816152213) (lf 99517816152213)) (node (lf 17114587351) (lf 7896125293534955274286) (lf 17114587351) (lf 17114587351)) (node (lf 9408965512754617893054) (lf 1130531059751780372) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 118209782145159) (lf 864791188308672547) (lf 1044953870872936470) (lf 118209782145159)) (node (lf 12685058221) (lf 1008911876090232862) (lf 12685058221) (lf 12685058221)) (node (lf 7986864231) (lf 9298023804341949300790) (lf 7986864231) (lf 7986864231)) (node (lf 3326245) (lf 882802294390292528) (lf 3326245) (lf 3326245))) (node (node (lf 8412526037914533249156) (lf 123151745450051) (lf 1062946276331012144) (lf 8412526037914533249156)) (node (lf 44535120453641) (lf 1008906383364194358) (lf 44535120453641) (lf 44535120453641)) (node (lf 9298240007368016167116) (lf 9298122893429356281928) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3490145) (lf 134150821412944) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1006706695) (lf 107214061027358) (lf 792710505600253964) (lf 1006706695)) (node (lf 131403384971431) (lf 8264925057125391384604) (lf 131403384971431) (lf 131403384971431)) (node (lf 999917878962176150) (lf 9298077842039919706156) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 140204310323383) (lf 882790748511567884) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 1171591) (lf 94568939421740) (lf 972874286467776532) (lf 1171591)) (node (lf 135801968320663) (lf 16107503646) (lf 135801968320663) (lf 135801968320663)) (node (lf 827427) (lf 7379517383576880857140) (lf 827427) (lf 827427)) (node (lf 141304224555201) (lf 118757323137046) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 1269899) (lf 900825489529700416) (lf 972874287541518372) (lf 1269899)) (node (lf 8523341855) (lf 117653516222494) (lf 8523341855) (lf 8523341855)) (node (lf 1621353597059760200) (lf 1135007169977679926) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3277113) (lf 140754334122032) (lf 3277113) (lf 3277113))) (node (node (lf 127005875298439) (lf 1144031961552699459) (lf 140750642266180) (lf 127005875298439)) (node (lf 1044953874296242312) (lf 1135017068535447624) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 17114734831) (lf 1135039061183922252) (lf 17114734831) (lf 17114734831)) (node (lf 3285391) (lf 1130534364192292972) (lf 3285391) (lf 3285391)))) (node (node (node (lf 747680011046158471) (lf 117653516083230) (lf 140751985016844) (lf 747680011046158471)) (node (lf 132503030849709) (lf 8264961085922410414108) (lf 132503030849709) (lf 132503030849709)) (node (lf 1810643) (lf 6715425586424339398702) (lf 1810643) (lf 1810643)) (node (lf 140753999134936) (lf 1107970729880502284) (lf 140753999134936) (lf 140753999134936))) (node (node (lf 3422740499) (lf 878307492130979886) (lf 1153049057888632852) (lf 3422740499)) (node (lf 1007679) (lf 819750793317302302) (lf 1007679) (lf 1007679)) (node (lf 1925315) (lf 900818887158333492) (lf 1925315) (lf 1925315)) (node (lf 3547567) (lf 137999715713060) (lf 3547567) (lf 3547567))) (node (node (lf 86441664369572064459407374) (lf 1135012670153392192) (lf 1062939679261327396) (lf 86441664369572064459407374)) (node (lf 581699) (lf 810742502201393196) (lf 581699) (lf 581699)) (node (lf 8855486620552901755048) (lf 1080973874617188416) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3293509) (lf 1130537660042870852) (lf 3293509) (lf 3293509))) (node (node (lf 1044931881915957412) (lf 1144052852273938499) (lf 17180524614) (lf 1044931881915957412)) (node (lf 59928820162573) (lf 131956429095008) (lf 59928820162573) (lf 59928820162573)) (node (lf 141303419363505) (lf 9372081014206750490710) (lf 141303419363505) (lf 141303419363505)) (node (lf 3441021) (lf 666607517010395144) (lf 3441021) (lf 3441021)))))) (node (node (node (node (node (lf 548869) (lf 3383707) (lf 675614716265152520) (lf 548869)) (node (lf 1400875) (lf 810733698323562524) (lf 1071984262045827142) (lf 1400875)) (node (lf 112713566560397) (lf 1144052855092527228) (lf 112713566560397) (lf 112713566560397)) (node (lf 1153054011731837160) (lf 96767426125872) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 11342520453) (lf 16106414110) (lf 6051207674188580175886) (lf 11342520453)) (node (lf 132504104607919) (lf 7527136358968959959068) (lf 132504104607919) (lf 132504104607919)) (node (lf 1827019) (lf 7896017207143898185774) (lf 1827019) (lf 1827019)) (node (lf 1040507) (lf 1130511268139532302) (lf 1040507) (lf 1040507))) (node (node (lf 14161207443) (lf 963877534318641198) (lf 6493992586751244533782) (lf 14161207443)) (node (lf 1548443) (lf 963865983540641822) (lf 1548443) (lf 1548443)) (node (lf 1876069) (lf 918833285667848244) (lf 1876069) (lf 1876069)) (node (lf 3293449) (lf 1044925283906158628) (lf 3293449) (lf 3293449))) (node (node (lf 15033958556) (lf 1144021520621748288) (lf 1062968270321975332) (lf 15033958556)) (node (lf 1728707) (lf 94569274966060) (lf 1728707) (lf 1728707)) (node (lf 15906726059) (lf 8265060184905422045248) (lf 15906726059) (lf 15906726059)) (node (lf 3293511) (lf 140754334285892) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1597579) (lf 878307490923020316) (lf 118756383178760) (lf 1597579)) (node (lf 90673421238059478307651620) (lf 900812294920405020) (lf 140753864687732) (lf 90673421238059478307651620)) (node (lf 130856783528078) (lf 8264952087519248678956) (lf 130856783528078) (lf 130856783528078)) (node (lf 16980549875) (lf 137997836664840) (lf 16980549875) (lf 16980549875))) (node (node (lf 42334217805837) (lf 105564391104576) (lf 118756785831950) (lf 42334217805837)) (node (lf 12148170899) (lf 1080976071224557596) (lf 12148170899) (lf 12148170899)) (node (lf 1826911) (lf 864786791604420654) (lf 1826911) (lf 1826911)) (node (lf 2089087) (lf 792718756500865044) (lf 2089087) (lf 2089087))) (node (node (lf 98966046916740) (lf 107214463991860) (lf 8560172038198548529174) (lf 98966046916740)) (node (lf 8389140541) (lf 900819985864507422) (lf 8389140541) (lf 8389140541)) (node (lf 15906676933) (lf 9298167918430513791028) (lf 15906676933) (lf 15906676933)) (node (lf 3522845) (lf 91269867634726) (lf 3522845) (lf 3522845))) (node (node (lf 95119098552453) (lf 963882483530252364) (lf 140751985229862) (lf 95119098552453)) (node (lf 1026932878448541828) (lf 918833291304992820) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 130307900154029) (lf 1135039060378615872) (lf 130307900154029) (lf 130307900154029)) (node (lf 3424599) (lf 17181139014) (lf 3424599) (lf 3424599)))) (node (node (node (lf 10000343173) (lf 1134992876326379548) (lf 972858892767887372) (lf 10000343173)) (node (lf 26941189316623) (lf 8264916049926136627228) (lf 26941189316623) (lf 26941189316623)) (node (lf 1531287650685304852) (lf 9298023798844391161900) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 16577880247) (lf 1130481581190922252) (lf 16577880247) (lf 16577880247))) (node (node (lf 112710479093893) (lf 783720896249823267) (lf 8559964871516177481748) (lf 112710479093893)) (node (lf 1098981675319574676) (lf 9372080982320913285148) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 23623114846) (lf 8265105211006091182126) (lf 23623114846) (lf 23623114846)) (node (lf 17249067249) (lf 1098963531162615828) (lf 17249067249) (lf 17249067249))) (node (node (lf 117659959222406) (lf 963870381587324982) (lf 1153051257046138902) (lf 117659959222406)) (node (lf 16980091037) (lf 109956800512030) (lf 16980091037) (lf 16980091037)) (node (lf 6912794663) (lf 1080973873946099766) (lf 6912794663) (lf 6912794663)) (node (lf 3309863) (lf 138000521101360) (lf 3309863) (lf 3309863))) (node (node (lf 10847144907794593103878) (lf 138549404860500) (lf 140749300170800) (lf 10847144907794593103878)) (node (lf 57729796874249) (lf 918839888374759488) (lf 57729796874249) (lf 57729796874249)) (node (lf 9298240007367613317292) (lf 1144046260170244168) (lf 9298240007367613317292) (lf 9298240007367613317292)) (node (lf 3260771) (lf 138004548747372) (lf 3260771) (lf 3260771)))) (node (node (node (lf 2617368583) (lf 100066497314846) (lf 972885281047347212) (lf 2617368583)) (node (lf 8781505959783715651726) (lf 7379508363183486566428) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 123709622509769) (lf 1144008871808499756) (lf 123709622509769) (lf 123709622509769)) (node (lf 16577896681) (lf 137998105182220) (lf 16577896681) (lf 16577896681))) (node (node (lf 1171597) (lf 1008913530458210348) (lf 972885281584218132) (lf 1171597)) (node (lf 1107989974220062870) (lf 819749693805658142) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 106994141370981130044981282) (lf 9297978767246163886132) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3162371) (lf 1071941933532561430) (lf 3162371) (lf 3162371))) (node (node (lf 1279055281468424212) (lf 105564055699520) (lf 972885282657959972) (lf 1279055281468424212)) (node (lf 17114325175) (lf 1008923970718318622) (lf 17114325175) (lf 17114325175)) (node (lf 132506789404841) (lf 9371909859828724056118) (lf 132506789404841) (lf 132506789404841)) (node (lf 3522875) (lf 107762542051396) (lf 3522875) (lf 3522875))) (node (node (lf 8486322024707295297670) (lf 1135030262339436640) (lf 1044953873959944260) (lf 8486322024707295297670)) (node (lf 13758980235) (lf 131955086917708) (lf 13758980235) (lf 13758980235)) (node (lf 16040943791) (lf 1144031961552699476) (lf 16040943791) (lf 16040943791)) (node (lf 3162487) (lf 1130538762238869612) (lf 3162487) (lf 3162487))))) (node (node (node (node (lf 77978150488493595035746308) (lf 89620666892316) (lf 1153003977105915912) (lf 77978150488493595035746308)) (node (lf 15772000427) (lf 918820090991067164) (lf 127557845188688) (lf 15772000427)) (node (lf 990904631520952460) (lf 7527055302971760164908) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1153054011731804336) (lf 698139315229851656) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 900812293645844612) (lf 138549404860446) (lf 8781325797102559870990) (lf 900812293645844612)) (node (lf 12953460909) (lf 1080969474154692636) (lf 12953460909) (lf 12953460909)) (node (lf 2056403) (lf 9371756733043346669614) (lf 2056403) (lf 2056403)) (node (lf 2056427) (lf 138003205963790) (lf 2056427) (lf 2056427))) (node (node (lf 29139004465171) (lf 1135002774548742190) (lf 972867689532129302) (lf 29139004465171)) (node (lf 1564827) (lf 1144009971319816222) (lf 1564827) (lf 1564827)) (node (lf 7047258149) (lf 9298077846437966217268) (lf 7047258149) (lf 7047258149)) (node (lf 3293453) (lf 1130533259848810532) (lf 3293453) (lf 3293453))) (node (node (lf 417827) (lf 109964249694280) (lf 9076861023945032040484) (lf 417827)) (node (lf 46734412128261) (lf 1144008874627416108) (lf 46734412128261) (lf 46734412128261)) (node (lf 1941613) (lf 963875879145603136) (lf 1941613) (lf 1941613)) (node (lf 3391821) (lf 14496784454) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1089541) (lf 918820090991370268) (lf 1044909887320621064) (lf 1089541)) (node (lf 130304007577765) (lf 1008898685977493532) (lf 1153056760375722092) (lf 130304007577765)) (node (lf 184724396580936) (lf 7084369473998944649260) (lf 184724396580936) (lf 184724396580936)) (node (lf 16980549813) (lf 138003205914632) (lf 16980549813) (lf 16980549813))) (node (node (lf 9887797121271134789642) (lf 112163273637964) (lf 140747018469390) (lf 9887797121271134789642)) (node (lf 16308920467) (lf 1008892084881096732) (lf 16308920467) (lf 16308920467)) (node (lf 8523604055) (lf 9298023799943902789678) (lf 8523604055) (lf 8523604055)) (node (lf 141304358953199) (lf 137998641971220) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 2080563219) (lf 1008905279020490804) (lf 118757322702870) (lf 2080563219)) (node (lf 4094009373) (lf 131953609588766) (lf 4094009373) (lf 4094009373)) (node (lf 15369543845) (lf 9372080995515052818484) (lf 15369543845) (lf 15369543845)) (node (lf 3490079) (lf 1062940781927301158) (lf 3490079) (lf 3490079))) (node (node (lf 125905424130181) (lf 131955087138892) (lf 1153052357631524902) (lf 125905424130181)) (node (lf 98531217821732469624815622) (lf 131953476304948) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 139104396091597) (lf 1080976074177347656) (lf 139104396091597) (lf 139104396091597)) (node (lf 3440987) (lf 16846094416) (lf 3440987) (lf 3440987)))) (node (node (node (lf 11074117765) (lf 1144021518205829148) (lf 738667309400621068) (lf 11074117765)) (node (lf 25841409253391) (lf 6641611578635998052380) (lf 25841409253391) (lf 25841409253391)) (node (lf 65427317907527) (lf 8265042159511796252716) (lf 65427317907527) (lf 65427317907527)) (node (lf 16577781975) (lf 1130485979237498892) (lf 16577781975) (lf 16577781975))) (node (node (lf 25840603750407) (lf 864785697394393132) (lf 6493992585651732906004) (lf 25840603750407)) (node (lf 1499191) (lf 100066832859166) (lf 1499191) (lf 1499191)) (node (lf 17248821471) (lf 1080987067548958766) (lf 17248821471) (lf 17248821471)) (node (lf 141304358904001) (lf 738675561106538518) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 172041) (lf 131953610481718) (lf 972868789983297572) (lf 172041)) (node (lf 4362592287) (lf 1135017065582231582) (lf 4362592287) (lf 4362592287)) (node (lf 16577847527) (lf 7896125297933001785398) (lf 16577847527) (lf 16577847527)) (node (lf 3457325) (lf 1130531061630828592) (lf 3457325) (lf 3457325))) (node (node (lf 96218610196615) (lf 1008923970718318659) (lf 1153052358302613552) (lf 96218610196615)) (node (lf 128106595131529) (lf 1135012670488936512) (lf 128106595131529) (lf 128106595131529)) (node (lf 1648378493627318318) (lf 131955086229580) (lf 1648378493627318318) (lf 1648378493627318318)) (node (lf 3228009) (lf 1062977065811017832) (lf 3228009) (lf 3228009)))) (node (node (node (lf 4765048839) (lf 105557613084702) (lf 1062926485121712140) (lf 4765048839)) (node (lf 35737416622125) (lf 1080962877084827676) (lf 35737416622125) (lf 35737416622125)) (node (lf 123159866687688) (lf 9371909854331165917228) (lf 123159866687688) (lf 123159866687688)) (node (lf 16577798361) (lf 1130531059214909452) (lf 16577798361) (lf 16577798361))) (node (node (lf 1155209) (lf 1144008874291871788) (lf 81369229738004) (lf 1155209)) (node (lf 532535) (lf 94563637493790) (lf 532535) (lf 532535)) (node (lf 1876163) (lf 864790090139303988) (lf 1876163) (lf 1876163)) (node (lf 3227907) (lf 140754333909014) (lf 3227907) (lf 3227907))) (node (node (lf 103914386137229) (lf 963877535526600768) (lf 118758262226980) (lf 103914386137229)) (node (lf 1441187619047702576) (lf 131956428505118) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 132506789388457) (lf 1135039059707527222) (lf 132506789388457) (lf 132506789388457)) (node (lf 3473729) (lf 1044942876092203076) (lf 3473729) (lf 3473729))) (node (node (lf 97318121824393) (lf 1144037463741677664) (lf 140751985475652) (lf 97318121824393)) (node (lf 44535388921925) (lf 123156577386580) (lf 44535388921925) (lf 44535388921925)) (node (lf 17114718383) (lf 138554572243028) (lf 17114718383) (lf 17114718383)) (node (lf 3342711) (lf 140754334629998) (lf 3342711) (lf 3342711))))) (node (node (node (node (lf 1335429) (lf 774708756574732316) (lf 792708306576998408) (lf 1335429)) (node (lf 1417261) (lf 131951864561692) (lf 17181638736) (lf 1417261)) (node (lf 1062970472097415308) (lf 9297942734051098345516) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 16577896691) (lf 747682759421771784) (lf 16577896691) (lf 16577896691))) (node (node (lf 11476770955) (lf 139651063988254) (lf 738668409583337486) (lf 11476770955)) (node (lf 132504104607913) (lf 900805693018800156) (lf 132504104607913) (lf 132504104607913)) (node (lf 9224371956932425629850) (lf 819750795330633774) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 14020088513050675347516) (lf 140754333843470) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 5704687637) (lf 819754099167117364) (lf 747680006213517334) (lf 5704687637)) (node (lf 2056371) (lf 918833285130780702) (lf 2056371) (lf 2056371)) (node (lf 7852564549) (lf 131953475616820) (lf 7852564549) (lf 7852564549)) (node (lf 3326231) (lf 140748495478820) (lf 3326231) (lf 3326231))) (node (node (lf 1466531) (lf 131954818441288) (lf 1153018272770555942) (lf 1466531)) (node (lf 97926681115943859833552900) (lf 963865989043896366) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 68726792233005) (lf 1144019866924777536) (lf 68726792233005) (lf 68726792233005)) (node (lf 3244369) (lf 129752774836294) (lf 3244369) (lf 3244369)))) (node (node (node (lf 4630585349) (lf 963856087936163868) (lf 1153049057083326472) (lf 4630585349)) (node (lf 8707655931444491223180) (lf 6420241642551826022428) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 16309215443) (lf 1080963977670213676) (lf 16309215443) (lf 16309215443)) (node (lf 2023543) (lf 1130533257969762312) (lf 2023543) (lf 2023543))) (node (node (lf 112710479093899) (lf 123156577386563) (lf 1153052356020912142) (lf 112710479093899)) (node (lf 7852171301) (lf 1080981568782778396) (lf 7852171301) (lf 7852171301)) (node (lf 1843423) (lf 1080973873409228846) (lf 1843423) (lf 1843423)) (node (lf 9445881521099734106302) (lf 118757188919316) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 47832447049751) (lf 1135006070465912884) (lf 1044917583902015510) (lf 47832447049751)) (node (lf 12953559213) (lf 918839882200645662) (lf 12953559213) (lf 12953559213)) (node (lf 7986815079) (lf 7896071254737473241142) (lf 7986815079) (lf 7986815079)) (node (lf 3227941) (lf 1130537658029604902) (lf 3227941) (lf 3227941))) (node (node (lf 6641602578041397330052) (lf 117653516222531) (lf 96762392526896) (lf 6641602578041397330052)) (node (lf 57729259987013) (lf 900819992307105846) (lf 57729259987013) (lf 57729259987013)) (node (lf 139104127590573) (lf 1135017065582329928) (lf 139104127590573) (lf 139104127590573)) (node (lf 3375457) (lf 138004547862608) (lf 3375457) (lf 3375457)))) (node (node (node (lf 13221798021) (lf 94568939094046) (lf 1153011673955860492) (lf 13221798021)) (node (lf 91277957943850287122169870) (lf 7527055294175667142684) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 119311441748119) (lf 918828887621337132) (lf 119311441748119) (lf 119311441748119)) (node (lf 140204310421687) (lf 1130494775330652172) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 11745222795) (lf 900827139401121836) (lf 8560027921910960783380) (lf 11745222795)) (node (lf 7986405399) (lf 11274977310) (lf 7986405399) (lf 7986405399)) (node (lf 1153045214564942040) (lf 1144046258425413678) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 17249050817) (lf 85222218055702) (lf 17249050817) (lf 17249050817))) (node (node (lf 253979) (lf 1144014371850010678) (lf 7231916400593078714404) (lf 253979)) (node (lf 8523341879) (lf 131955086163998) (lf 8523341879) (lf 8523341879)) (node (lf 1908841) (lf 963870381587464246) (lf 1908841) (lf 1908841)) (node (lf 3244337) (lf 1130537658700693552) (lf 3244337) (lf 3244337))) (node (node (lf 100617059360903) (lf 131955758227542) (lf 1044942872669372484) (lf 100617059360903)) (node (lf 127556839309448) (lf 963880282695057480) (lf 127556839309448) (lf 127556839309448)) (node (lf 140203907735783) (lf 9371909871923351961676) (lf 140203907735783) (lf 140203907735783)) (node (lf 3244397) (lf 1130537662458789992) (lf 3244397) (lf 3244397)))) (node (node (node (lf 10134610055) (lf 5637693470) (lf 140746884251660) (lf 10134610055)) (node (lf 97318524526761) (lf 7379517370382741323804) (lf 97318524526761) (lf 97318524526761)) (node (lf 680011) (lf 1135039059036438572) (lf 680011) (lf 680011)) (node (lf 17248887001) (lf 1130534357749841932) (lf 17248887001) (lf 17248887001))) (node (node (lf 96766553849992) (lf 819750800632234030) (lf 140747421122580) (lf 96766553849992)) (node (lf 499739) (lf 1135001672419213342) (lf 499739) (lf 499739)) (node (lf 1892547) (lf 9298023803242437673012) (lf 1892547) (lf 1892547)) (node (lf 3416479) (lf 1130500274499485732) (lf 3416479) (lf 3416479))) (node (node (lf 10551960965571011592206) (lf 131954281570368) (lf 140748494782500) (lf 10551960965571011592206)) (node (lf 17248559281) (lf 139654083887134) (lf 17248559281) (lf 17248559281)) (node (lf 16175145129) (lf 900825484228100160) (lf 16175145129) (lf 16175145129)) (node (lf 3178821) (lf 1071964473856475204) (lf 3178821) (lf 3178821))) (node (node (lf 128104447385737) (lf 139654084190334) (lf 1153052359644790852) (lf 128104447385737)) (node (lf 59928551710733) (lf 131955758006358) (lf 59928551710733) (lf 59928551710733)) (node (lf 132507192107185) (lf 9371954913417183887446) (lf 132507192107185) (lf 132507192107185)) (node (lf 3375485) (lf 972854494452875272) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 1335431) (lf 819744752848519196) (lf 972885280778911752) (lf 1335431)) (node (lf 59926672416805) (lf 783718704608559132) (lf 140753461166160) (lf 59926672416805)) (node (lf 14899822734) (lf 7379508371979579588652) (lf 14899822734) (lf 14899822734)) (node (lf 68727329415253) (lf 882790748243132424) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 24740957888523) (lf 95668787241006) (lf 1153012773601722382) (lf 24740957888523)) (node (lf 1466419) (lf 9298059818845317169180) (lf 1466419) (lf 1466419)) (node (lf 16980353229) (lf 9297978763947629002798) (lf 16980353229) (lf 16980353229)) (node (lf 9445872513900345131196) (lf 738675560972320788) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 99516339626117) (lf 900827139937992756) (lf 9076590800270807924758) (lf 99516339626117)) (node (lf 1548349) (lf 131953475354654) (lf 1548349) (lf 1548349)) (node (lf 16443580645) (lf 1080981570393391156) (lf 16443580645) (lf 16443580645)) (node (lf 3391773) (lf 882796796832153638) (lf 3391773) (lf 3391773))) (node (node (lf 10773348923200854310916) (lf 1144024269602144328) (lf 1044926379994955814) (lf 10773348923200854310916)) (node (lf 1026932878649893058) (lf 1144009974139043886) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 132507057873101) (lf 9371909865326282195008) (lf 132507057873101) (lf 132507057873101)) (node (lf 3473749) (lf 134150821412934) (lf 3473749) (lf 3473749)))) (node (node (node (lf 2483200005) (lf 131952335355932) (lf 6051171644292049518604) (lf 2483200005)) (node (lf 1433647) (lf 7379472334386467536924) (lf 1433647) (lf 1433647)) (node (lf 64327135158293) (lf 864785692092792876) (lf 64327135158293) (lf 64327135158293)) (node (lf 69826975031351) (lf 1130537656016338952) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 11611119757) (lf 138549740724348) (lf 7231799298206673846292) (lf 11611119757)) (node (lf 103915996881045) (lf 9298167905236374257692) (lf 103915996881045) (lf 103915996881045)) (node (lf 2089183) (lf 1080976072432517166) (lf 2089183) (lf 2089183)) (node (lf 17249067261) (lf 1062934734143586324) (lf 17249067261) (lf 17249067261))) (node (node (lf 100065692762246) (lf 864791194952532022) (lf 1062968269382451222) (lf 100065692762246)) (node (lf 12685058205) (lf 131954280759326) (lf 12685058205) (lf 12685058205)) (node (lf 7449927751) (lf 9371810780636921724982) (lf 7449927751) (lf 7449927751)) (node (lf 3162407) (lf 1130511270421233712) (lf 3162407) (lf 3162407))) (node (node (lf 8412526040113556504708) (lf 123158389325908) (lf 140749300088880) (lf 8412526040113556504708)) (node (lf 57729259986953) (lf 131953610522678) (lf 57729259986953) (lf 57729259986953)) (node (lf 9298240007368016167084) (lf 9371909869724328706120) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3514795) (lf 138005084799056) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1543577607) (lf 98959536447518) (lf 972874285930905612) (lf 1543577607)) (node (lf 131403384938639) (lf 1080959578549895196) (lf 131403384938639) (lf 131403384938639)) (node (lf 9076798002144061571222) (lf 9371864818334892130348) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 140204310192311) (lf 1130511268005314572) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1433743) (lf 94563637682220) (lf 9002803822876323872788) (lf 1433743)) (node (lf 855784546461073558) (lf 138549740404766) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 843843) (lf 7527091336166825705524) (lf 843843) (lf 843843)) (node (lf 17248952545) (lf 138003206029334) (lf 17248952545) (lf 17248952545))) (node (node (lf 1286173) (lf 900827140743299136) (lf 8560081973902582349860) (lf 1286173)) (node (lf 12953575607) (lf 123151745450014) (lf 12953575607) (lf 12953575607)) (node (lf 197919140266056) (lf 1144014369366638646) (lf 197919140266056) (lf 197919140266056)) (node (lf 3359035) (lf 107756837699611) (lf 3359035) (lf 3359035))) (node (node (lf 6715398561535624495238) (lf 1144031966183538774) (lf 118760409792580) (lf 6715398561535624495238)) (node (lf 1663051) (lf 1144024267790205000) (lf 1663051) (lf 1663051)) (node (lf 140203907735727) (lf 1144046260438679628) (lf 140203907735727) (lf 140203907735727)) (node (lf 3482023) (lf 1130537662727225452) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1122313) (lf 117660831105054) (lf 9076861010750892507148) (lf 1122313)) (node (lf 106114751783081) (lf 1080963976596471836) (lf 106114751783081) (lf 106114751783081)) (node (lf 1810635) (lf 7084360467899201519662) (lf 1810635) (lf 1810635)) (node (lf 135256306680024) (lf 1130538755796418572) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 10134659219) (lf 900815587817930787) (lf 9003074038853966594068) (lf 10134659219)) (node (lf 94905178124558540946620442) (lf 864786790262095902) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1925283) (lf 8265042163909842763828) (lf 1925283) (lf 1925283)) (node (lf 3383707) (lf 90165322481691) (lf 3383707) (lf 3383707))) (node (node (lf 1581213) (lf 1135012667535679552) (lf 1098968476817162276) (lf 1581213)) (node (lf 614467) (lf 819749701456150572) (lf 614467) (lf 614467)) (node (lf 7449976939) (lf 9298059838636526469184) (lf 7449976939) (lf 7449976939)) (node (lf 3342661) (lf 1130538759554515012) (lf 3342661) (lf 3342661))) (node (node (lf 8560081976655523119240) (lf 1144052856904466556) (lf 127557845188678) (lf 8560081976655523119240)) (node (lf 59928551661581) (lf 1135030262674980960) (lf 59928551661581) (lf 59928551661581)) (node (lf 141303419347177) (lf 1135039062526099552) (lf 141303419347177) (lf 141303419347177)) (node (lf 3473789) (lf 972858892499451912) (lf 3473789) (lf 3473789)))))))
set_option maxRecDepth 524288 in
private def p37371 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f743ed52b789564ada9d6c7f50fa94eae1f18496884b07cc04744218842121c21253a98096023a388c7f30e214e9e110851307fe4dda9d2c3ed01554e8e3a98272a743011c047539b84424e6a3afc8070ebe0bfa9cfd10d029a40429cec5730a094e6e0779050a7331fe48b2539781e608ea9abc18b26ad4e5625b84d68e2f1da438b53938a3a160c2f985c0a72313641d6538f88822ea29c6c2d326b54da62a293050c2a19049b48748a717194c172535380de4d4c982538981ea456a9c3c33704654e161c183a4a707034c38a8784a7031234243845aa6ff03a484b47538ea61cfa9bec2d303914dee246845aa6e70e0c0289372a6f30f8c211530583164c129bbc57f0b354dd61be82db26724d6c9a6d34d0f0d4dce20583a2a6e312ec24b5353a6a61d229b7c53f07594db603183aca6d7190c282536789b24baa8bdd36722f54da63b487ee8f8b1fd43e284e683cb064c0f247e78c821f843f987e6a6cf45e433b9182a6b314849ac53658046032a9b1c18b00c24c162a29304a6c30dec01b8394a6bf112c1678144a6b30e0c9ac535d8e3e1caa97ac21306391de697a8778825305bc094535980aa4d629adc18b0a8e07229acc3cb07494d5e12381c6a6ab1e1c9a681c6a6a71da43c486b0a6a305ac02692cea54f096495347d38fa61d22924c011004249229a7c011003a048a9a6c7b50e8d4cee99d8080a69714242ae53498aba4d1e1d69345a5ba1f2a99dc03321a603fc99d802f268705ac09153418492071a231c7090ed21e241d643ab86fa0eaa230c461090a118a99fc52b0ff14cf61c19248859b0b6c16647d38ed21f4c2ac533b806a00c482853398a8611441d747078f6a1c1a173c073011d0b96172830b05cd4b460c492d0859b062c166533783160b540e492ef0abd4cd63a187158fd61c52999c015002204fa998c01102810b3629d806b03910b26166830305914cbe0ab868709560d74354924102f14cb625d845aa65712fc2ee86b4a5070da49415329a65233dc1988c1ca6530c9c19083231855051e240847b06ce1ae20a1c147003a050a954c64d255106de0c8804f036d4c9e1a784ad25854c961f1841e8b8f03fc09045c38b8e13ac2e147ff84521ffc3a7c7df0e9d4c8e29c855ca64314bc0df531f8b0617c298ec36505bd4c6e07f8140a63313a427585f0a62f1da43e953158a4e49ba989c7f30f020eb20cfc189007608940cf531181fe049a0f3c1930aa6079a95fc361257d4c3e1c18499074d1d9e17f87750ecd4c361c1852f074d4c2e3fa87e2a6130654106802ca60f1abc2f852eb80c64baa982c2d503914c0e00f85048d63151c1d6c37d0759096e12d86b10be14c061be806f075d1f963ee87e4a5ff0a9418e52fd80aa048a97dc1930aa2141297cc7730e014bde25b841e8e6b020439a92f58fea1c0a979c7cf25e31fac3ab52ef8ee61f2a3a9c7f30ea54bb696e8792a5d70df41d692e981021e043f98700a5cf0f1c1dd8e26a5cb082c13052e3856a3b22970c4430fe31ff43cec7f10f391fe61c183cd00960e9237bc7f90dee4b7e3dc84c687270dec1c952dd8fe61e0296dc483092a103a96cc2d5176d4b5e0c4819e8c331a3430c52d586f614341e08392a5a71c3439b46198c32125a968c2b50a1e00fc0d052cf81fe048a961d2c3098d4b3634584bd0cbe1ae2965c15706aa04c40bc52c98aea1842950c34d25414b1e19885970d294b1626492c386de4b063de87bf0ee14afe105827904cd4af61b186ba88ab115437c872c8d47127c35152bb87d21a3c25f85e30d760c342c6412b8d121a8435186170a4a1412092c125002a04aa376c05507411bae00786ed0dd54ae634586430d72121430d52b789921aac95ac8050f6d1c6e3f8871aa5670da435e52b18a420e7a957c52303da15f2956c5350abd4aae287819ea5530d9c35b52a7832615340f881e2a54b0ab418e52a3854a0b82950c32706dd4a7e02a8126a53b1fcc3e547a782b21e9a35ec68b0d791d763ee875ca5370e0c0c8805700594a6694a87cca52f14bc02b83a28efb1ed43be52958fea1cd2949c10106394a4607f80530e7b0b0409346f58dea1cf204dc15d01351e9e24b830902e51ca63d38728a51f1264946c3e3081d4a169428728a517172413346ff8e521bfc3db84c8a513064c0f3528781fe04fa942c8070f6d4a0e34584bf0bde1aea940c77b0e1b1fac38647d78fd61f5a93fc499081d49f634486a2a4f71fd43bc47a3900e1e8a93cc71f0f711d363fd874c8f4f201c3fb46f98df21e9a93bc27f06f149d63be87b50e7549ce19b92608d6f1a2c35b52718ef21fd43e6526f8b0616fa936c20b04c549ae37d8800a4d302742c79260a4cf20143fb526585d20c4c1355263832a065c18e5261841608e292fc689068a16ec35246938d0a1a4a92ec76d0e3f1fec38f525b834a0cf41195259864e0c8c6295257870a0e1c24b5255886a1152929c2a5249d49461938325153d493e105833d063949360aa8166a497491c3b652498a560e923e1c7330ee71fcc39f46fd8dfa1dca374c6e90f86139a3a8c7df0ea1491e3fd87f8a48b1dac921c8070e514906405872f8f7e1cba402c807100948fe04e8238a47b0c0c170523b867a08d291cc805100e1daa37dc6fb0e4948de0aa832502cd48d60ab84ad069e05e2919c58d0632125a918c3e90839) (ReplayFast.packedGroup 6 0xed484953698ef64d7e3cb842a828b01cc0a280150281034603486b10f0a1c5406880d50122091c826535b87f62f4a9aad27124794bbe977923c82c305848b883c122c54cd691e850d00821f3493d8394a61b0fb421552b180ce4eea957c53b038d48f6286855aa307426c1dd9094a2eb45641dd915ea1af019c12381c7266a0352784c6b1269a45e2782d23d06f13bfe1fd92d493231a0c30b868090530bbc671416187760ed48b4414580e6023c03992af02c207e40f980ef028a10842a492c72619051698d81450de73bfc84c915d2466453a227c0692465092e8c186b082c301cc98d92b100e6000c95780f501de07f43f9917502c20b740a14161a13a0df4096915f21363c14784918b20aa435c0348543012200e41d687850f121c5406980d10486092c0a080f90de6063c4c8844f02f21cac377831f02c205cc414509d8a72157c3e587cf25ba1e5c1d6842b00d20fb481f83fb07fa424c995909ca6730eb49a293b6a2eb45c4868904f00724cdc21587950f2e49ec3e792d522c64cfc8ba850b0ac14cde1f683fb07fa458c8b9932b8a4e0e8a990c0390dd54ac6957916f230a14e42af87cb25ba0eb40349098a55f01cc95892c708421524957930d88de133420f814302820e141f482ab00524b362b9866f0cea186c28252c7890a123420f52bd86ca0b820a2d159212a452c868904f0316091c03380390122034c38987150e86070c0e382cf09be051407c86eaa5634abc00192b1077611bc26a918ca5634abc23784d522ed4abe0019253100e4aae2909384a53b02c40165297859e198a92fc0d3266a071a929d16f07764612919c6b10a8e091c8c1c7890e92071a8c0c25922ff15440f14807a2de0ed48b347f388f61fca3fdc4b726491fd616781428fe711fc20f47ed8a764cda3f5c53b27951f7e29f93548fbb0f2c9d447c980ae4c323e3c68f24651efe02e93ba8f7b0b549b447b580de4dd23d9c37d26711ec6037938c84b717f412d47af83124aaa3bac685258d05d60ab817482f7055c0bd46978d0a1a5a0cec1890339068e0c481a2833706240cd41a1831206820b4c15502d1058e0aa816282cb05540b2439186f60e421cbc37b072d05f60ab817c82f3055c0bc417782ae05da0e5c18b0395070e0c581c2875f0df41d741c78316071a0e2c18b03891ab634386ac8d531a1c35443b186fa0ec234ac6850d291aae34386aa8e631dd439847278eea1c9a3b4c7bf0f791bce3b486f28e131da438446f18f6a1bc23c3c7b50f0d1c3e3da870e8f231f7c3c847618ff61d82377c7fb0ddd1e3e3fd878e8ec7201c3b142a38fba0a8a3d6c7dd0fd91e5e3f5879687c31fd41f0470b8fea1c2a373c7f30dcd139e3e484e68f571f1c27344798f6611e23c6c7af08f11d963d884788ec71eac23c47618f5a11e21f0c78d07c10bfe3b282fe8eb71d8c17f46ef8ec20bfa151c75b0545003e377800e8dcf1b9c00746f18de2003a379c6f3001d45f627d85bea2f701a49b7517980de4d6a8b6c1912641067e28a819ea2cb1a2c99546b180de1ac2351c6890d451bb61c186eca2b71a2c95e514d87064ac2886c54d255d04260ad81088c371a3430d4215832a085235ac68b0d691ae634586b88d771a2c35d41e38326078a0f0c19303c105ce0ac8172837f06440df41bd832206f20dcc191037106ee0c881ba83bf064c0ef43a187060e821d3c383074d1636347858c8d431a24350469f8d121a7a34ec6890d3910f61c3843c8d4b1a2435250d386661a4a1d1c38307450e7e1c1839ea12f12fc9d8505186ce4b32808c383252d3c0624f925e9dff01a403790908fc70c4c18682e0800740448b6800300d24dfa3eac02d09ee078a3acc6150c491d5e34d86e4839314ec0c593c9039108f6158815f024908de11b830504791cfe23f84228e4b178430544e181ea07f21d2c5390e7e4a749914003800645e20b3c52726e500161b29252800740449c49399000607048bd916d0a724d7c1db910d22c9000e8bd916d0a7240448a6807527a60ecc1db917922ca4e64025933f011e45fc0f7915b0006434c15c80ef01d2414484b8091230619b48c08615000a1fd4057c7cd0ab1001601c83830e161f8c3128115274a0e82001d01100960e0c9cc917b1e023bfc08583a50742149c1f6917d0ab21f343e787f50fd603bc07487d50e161d643ab9051212e4e6c04882210496090c0578275015a166c19282f105de001400184e102ce0a8c39282ff0f7e1d929ebc0e908414f4e8bc935fa73245ec9e9916c8f03060409247498ed21d2239fc18b06fa1cfc3c081c926be0eba9eac44b028944368bd914d2022155c13681fd0ab24f3c3e5910d0fe61cfc9be539ba0224e6c13953d38a724d229ccd01122f6141c2869398a7a30f8c20953cf80960f3417353cd8b0648c2959c4bd25654f2e98293c9a5de15729e3c48d08c94cee1f1841ca02340448bd933b077e45b29e2c7b90f371fec3cd439586f60e529e1c18b03914df60c5853b26f94cee99d916ca6ab062c9b7825526a94e7e29c8462a6774044031939f27861da4384933aa7871e248bd93c18a720eb29dfc16b02414ef6070802ca683062c9a053bb8a764d5a9dcc50d0a6a156a9dbc50b26454d1e29c9346a76b49c499153178e124c5c2ad53b3a62e1c229d8c5ef25654ebe24c93aaa6d301849b447db8fda)) (q (ReplayFast.packedGroup 6 0x4d6488053d380a24aaa9e5c08125f2071a9e4c53f25d54eee1e1921aa76f1e1c1d653b5829a45128c1c07b23054e968c6814d20714e4607991cca71b0ef490d53898776156a919c06724654e0e01d821d25ad46368c6922f24514dd603582d327854636906937523191e363ce878ca6fb14b40de522fa44619dc91753758776486a9b7c043076e068494c9322a6ab0a941b282e2a5e709cc979855ea69b11ec22f53378092023a990c4e903754bbe19e9260a5db030c20852b180ea023a940c5230375463629c80e9216601a49dd518ba52a1f342ad51858fa2157a8c1c54d0a4645d60f281e3037a00140dd51698a5e06f28b1c30d0471455e29781baa20f08b40dd456189764de220bc53b0ac11046208847f082d426e2a3806f0492092a84cc50d276a3bfa849d28d07c611ec20e505584be40fe2a892888863097c8bf442fa6aa3bfa0e5c2b102490516313850481a303440a2800321320ecc1e883cd03950ec63db84c68397426c84980ef039640fa068c0d1086207cc03a80ef0a9a078c11f8145079e0f441d98003076201a48b3905301220fec01e842e876310c41d881448f270fb42de4431800605141d98431220e0f348ab916900d21e4c0779054a2bf0d7c1bc4793807a0fec3c94795898e1d843dc479388561e543c9927b25ba4dd28abc06927914546293914f88160e9a883d1072309452e034917b049a4e0a8a4c0ff253d441e218814500d20ecc9e450cf854a0b0a389c55303c510c60a283b300061c4c21880ef0396413a84ac2130a094246242848d084541369c483ac8feb4bb41d647498916125420f4715849a173a379c58b012f025c10a4431a2e20ec61e8916e83973bfc1fd936881ab0fbc3b140d181a242440018145212a0ecc0e5909b079e424c35887850f2e10ac1fd80d483970ecc21840d581de40fa068c14507660ec403480d1229e0f441e691512292034e29c850d269103461d88069028a0ecc35887890e92151c068824703961e1438a80d502620ec4034814507661ac43c487490a8e034412387850e2a034c04887f50de503461d880f5028a0ecc867910722960f3c8ab80ef0d621e0c0c5806906fa03448268091007a04bc375514b828a0ecc1d886b10f121d243c287150a8e01a407a914b048e03540e587f502624eda8a5c0f5028a0ecc1d886b10f121d248af8069219e4df49db50d187da0e9a867c6b10f06062c034837d00e603bc82680912636050486780f926410ec61d8914a8e23144c048803d044202b494083928763000c0a280f507620f3c8b191590766434412380670e210ec61d983b08e2302441fd80d30e221e4c21551118982061a3fac7f503950ec68ac83b122e1442e1fc92d48e271c4c8b7510987c6103286dc3670639435e24d869ca13b1fcc9ca50878e3e48da842c527074d41263b1871c8e270f348b14561a5de4ac2218c3ab0abd0ec62b092b087571f2c0e1d2dd0d61058628681c8828b000c0a28161038601d41d590870862023c02383b0886307cc84d855f0f9a1f3c93d8797213203bc81f8eff2126012c23783a109820fb421843ab800605140b081c300ea0eac0f9808f005e012c022854d03c608fc3898047210a19dc0a590da8e27442c884904900d202441fd842f8e26034a1d5c161028a435c8668003028a058486b9111010e03bc8c18065213a45d41d587850f2e10bc260846ea2eb11448ba5183a13a46128bad18b0cda46328b5c50b0ab9444688891709dff00f477f5111810e03bc827933708561e5c3e7855ea1af442c03491108a0f0de418182de8387070c283909502c2000c077903f271a0fb41fd90d72125441628b83948de703bc82441c38a0e03d40a28161038644149d886f30cee45520e1d10b22964564123806505a6070c3a1871501a60244868c0ef209d2d268688b490262350a868c13502662c9a283c161028a43448439091213601ac29d850717ae04d49e185618ee61582283d0d12122058484d85070005443e9e1934d075d141e29d8087212a1ac43c292dd0f2e1f2c215923d0ab60fb42839092a1a305840a284e101ea4edc866cbd702662b4a842c14b21a905860a28161210e000c887918326de4d641d8c14b21090586887814500060ec403a816103e6023c9d0804b274a19dc8b5814b21a10586887800302c2012c23793d307410ec6001910f22ea051433b911322ee0ed41d8914926b2052c86643b1a21e0ec48ba400f801e034a1d8c0f5076145de33b9176a1af012c3d8c52107450ec633b8145222601948bb85470f621d1c3c383b122c204cc86b5175828a000c9ec939127b6019407780f5279648cc8ba53db8a76151c8b853d9a2960eec8a853d3899a4c929e5d0550776413a919c091048e497a887c0032466443c84c5233900e012c03a808f03e6494a887c14501ea4574887806522de453c2a387b121ae1d1c3c381330761441603492332209141e28383a2a22344449e4c53927770eb49a2855ea76f4414033910b246748cc88353b185a63c229d4c4d907254e9688583b52211003e38a800ea30307bc03a91808ac31f2c2afc56109b2157a9cdc52727a14e661f3809a9dfb3bec77e8496a72344441dd910aa4cb0d94932538da1221ac49c4d35f0f094dfe1fd83928e271c4c38a927b0f0a4dd69c88392a6e714742f9857ca2d70ed48b5536fa12a) (q (ReplayFast.packedGroup 6 0x511e0bd9445a50a131aa21c2832885109e402924306ba507c0bd85c9019a109a9e3c4bb278e109a8fdc4ab095a2d0a817d1e1205e0ee48fd5443839a0992a20c0dd08411fc631186970fe250f2a1fc3470d4150f621a8446a877128ca0b542f864609bca1754398a5a06fa1f7c47707de1112a1bc5ef04c909a632584bd0d710996134830d04c950d606f85e10512099aa19c6c70c964592a18c64b212d44168828774a85f0824114542d8b5e1032a15c1cd05c9509636685df284950a60e694278fc6098aa12c3690d7507862a981e0a84710e40845421867649f2a03c07903bd1ff6a0387fca83f0d7425986aa87d70fac04d541d8a5206ea8a2c10b22894a2e066928a837314a40dc541b8c9a1ae2a0cc6870d0a3722a0bc34724f9505636394138bbe4aa2a08c5e101be108aa07c5770409503636a940b8c5e1a82a04c5c90d55501e3ce8446a7f70fac06c809aa7eb075c98e53f18cae19749eec5ad0b4214129edc3510d514f6619686230d25443e1a2910ea76b02ec9da53bb841609ec06f85ef06d2099a9dac0b300594ec614581a503f54e9615282c6a723121c209538d881e4d662939384a54f18dc09682e4a45b492c34a522b868a1b54914c49b0d41443e24d910ea44715440f0521b900a1aaa906c1d701b609828f9c7270f41443e36c910ea39b08cc8d5c5290379463e199918d8b1e1a528c1c1a50589451630e82c6a22f01e4016475189da1d42887c5b124f9441640091018ed2130a868c5b3018608e2859c35b06ba2c0283fc35d0d524156920817aa073044c9265013862608d2801c30d04693f9e2cb8ac29fcb18fc3544fe38a9a07827f0c52d03711efe119820f0b791d6e02a932a8ea313ec2de4463825a18dc171444f839a09820f4c5230371017e02f81e900de01b480141e980be404c035900480bf017c0308063222d05c628d938281571d44227918d207202ac0178035006e463c8f98523270902ae055920d231a40e490d83bd08c60202055d0d101561d44906918d2072486c1de84190836118c22781e91fce3f8c381870124f64a5496e86b1075a46ac26c819300f207c40f691cd231e4e0c01a93e725ae068483f922d042e0ad404a9101009a4cf48f9839307da032c0b89257092e040c01641c78a8e071a3a8c44f0af607a22aec7352705118e8c693fb2071113e8c6903927f648349148539231a40e41df8463005e00dc8f98033220200c483f83ad231a40e491483bf0a721e1c3e8844f231e14bc914916b0ab9118e8c6903924520efc29c846327e11d2e953831c8e7b01e482a444fa31a40e4914920d04a70efc29c8252886300d439a93fe84af14ec03092af27860a841a982570ea21d6a129c03525d507a68c6903903d24e3490641e9a41a463481c81e9220200cc86880ab039646ac127c54725d508f6220910483d343440f480ab039646ac11e80ff0a8e463481c806102824a1c22582cf221d08f686880ab039646ac9d8914483d302ac03b93a4839701e421840ab839608f48c69039216601740f491f3006e0204381870b27ba057c0b5907f012202ac1fd921a839708f48c69039216601740f491f3006e0204381929527ba093c029918f0a36072c0d0424fa31a40e49ee814d259e451211ec1e923e646349dd903883d34f740f491ab231a40e4859805d1fc23f9411e922326b248a4227918f006a1cf428780350a7601743818701252a1dcc3d781a10f7e4abc9e182a10652093c129875f0e9608a2227c1e923564f7402a823d20fe42cc2979385241a0ecc22793908abb48ac916423da30648a49ee80550aba4cf4916850b231a40e48598091006201749c283a10a5e0fb48c7823d0e061cf69fa8080847b463481c80310e164a54055823d034115760f491ab231a40e48c192290a7642cc1d993fd0e021dcc02e93c30e0e1f440f491ab0a764f7402a82d3228a157407f850f0a16463c39e922ca3074f749ac9222a09b013c0dd41e9a31a40e49da918d207207a48e69183231e00d48269229216601749ec8703252a053c911910126b247cc9a8851b270641fa8c1d18d207241349148fe71fc607b49d2918300a64f6a094c04d02515016029852d058206f2826d04d2419500e02883a0a7d302048c2c7072309413685993e9209a47ca9f4c539231a40e41df93e8a09b463481c805d245e463c29c83bf0f920fb4826921aa80314ac1d353ff8a1e4e0a917c539077e00d4287922ea54f162c10a41e9a1a207a491492a700f64e969d2914483d342cc8c6903927fe4fd48c6903900ba07a48c78035010107a686882590aa2463481c81e903c601ec9da53ffa31a40e4859805d0e024b7490683bf2781462e287853523164e0a9fec03100ba02029fdc06324194fe6297805727094fde0188080a62f00c429a922fa62e0202868d22f2452463481c90d127eb0f1c90d53f387da0e4a9f8d18d010240e2868d0d1241948ae16083a7018606fa868d22b245e48a429a918d2072018c1d692eb0f0a00bc01a80370f2e463c8f9852f2436434421553ef8a6a4d229f6c2b503354fae02a933ca7d300dc97553418a824d029f3c2b727cd4f668c69039010248348c6903907724f629f3c51903414f961dc83aca6ff146c9bf53e38a7e00c497553e187ca16329efc2a505c54f76880918d029e40e29edc14f22014f660a791f32446) (ReplayFast.packedGroup 6 0x8e424a815909060c540f48199031214549c187330a7e104c741837d00c615741dc83bd1ece3ef402a82cb1d620aec51c8c21014204343734e839f1e19dc7d3453f8a2a4e0c39b870d044200bc29f80ad0012157433a8e799f1e0ef47d6453f8a2a00bc1fe8f970a7e0ecc2ae80631f1114fe1f6914c83d308840ff8307063208e424a815b0906057429f81e91cf24a6c02981ab082a3a0c78b83ff28dd3c5e0ac8a411842044c33a8eb49d07120c24a8415060e05643528f971842290462e8c570c46046c7634e7980fe07ea309c779010107a6110842d060e0c6411c81e91e2e17e45c641e983fe0c1c18c8239092a056c241815d2536014c0f4841504420c1c18a8e788a7f088421681ff060e0c6411c849502b6120c18a815d0c2614fc94d805303d2105473cc2c7170a19c41ff8f828a7f072c29f461383fe07b430987050f2e000c77d83fd1ceb0ef4215453f9d060244110802f0c261c0c38580ad07fe14fa388c3ff0e211f663ec877d072510b618c830f085a037c1334c0981d2099a5bdce790596110415d8c229197232c02b804b1c29232e70f80491df1166e0a78eac8a7f3be402a814f1d3d10b6a348fb90b3614fc70a8307063208e40ff8e752626125424186130e0a4bc43cb947d04ea09cc1a6841300060ff42168aed0f8f12b4a234613805e125424584830922184c04080631df9184e0a78e9f00aa3be41dc8efa8b37145429f8fb9060e0c6411c81ff28d239d42bf9313033e1cdc3eb859b07fa38a429f8307063208e40ff94691cea15fc9898515033e1cdc3eb859b07fa3e5c0ff8055029e3ac229fcfb9060e0c6411c81ff28d239d498984830916125424887c7005e3944704851525ae1ccc3b98b7b0a7e395403093408a7f15fc7288515005e4b5c94a87cd0e66062400b8019060e0c54a3d8e6d0a9a4a244658e5d06f614fc37486130a0a147c2b78e79058a0adc614453f8a7e3982465ce510312005c00c8307062a01542908e490586141415a861311963024374853d0b9a39f432b8c2ca8f714d42ad83bf1cc12dee183831904722dec5c6947b1ca93ee61838319047207fca348e7526263ee47288515009615fc017947f25ad3ee6241849503fe012c20a8307063208e4a348e750afe4c4c7dc8515033e51fe39b87d71f2e166aa3ec24d04e53ee60258ef91d870ffc0438b849ceb4c4c78885151cea067c39d877d1f72012c02a8e39029e3b0a7dcce75005e12540ac8483082a3ddc1ff8a4107260e5c7dc8e39008e04547614fb987863ee2a34c1ff060e0c6411c849502b60564241815d2536014c20a94691eee39d476183ff044229045c281ab28f3044c610546d8a9a078aa34c483092a05740ad929b082a07fc024802f060e0c6411c946d28d20884a3c83ff0a264e9c6078c5b0fb209243be839328f6385c1e18f26a8f7078c2a6860aa8f3088470f8b7b1e3e078c2a68f611ede018c1df8509262d2dee1248b7aa8db014c024815d02b64a6c01781ab28d251b470f946f829e3aa2a36c22102b20ffc28993a7181e290461087d904921df41c9839702363a8c70781ed078a3aeaa35c063276702049d9923ca76f1254245841ca6274c4ca358e70a62708741108f0c83ff0c1c18c8239092a120c0ff8f511cb24c4c2098ef5044a3f3c1fe8f44a62739647a88307063208e424a815b090605740c8929b1e5e00b420a8f3d07fe144c01e8f412626262c1c9808d0efe386c384946ea6270edc1dc8f4d03ee386a797c15b02ba4eda0ffcf2f060e0c6411c946d092a120c209815b02ba07fc1108fcf1f2e0ff41c1929b1e4e3e2401680030a8e01bc278819f07461ccc1d9931283ff056c0ae94791ca2087c7e78f97070600b428184f109f213fc44d88e9074602340ff54799cc239940ad815d03224a6c0168e5d1f2e0ed445789af28e6262aa3ac08d07ad51ce046857907ad51c697c8080a76f06ec0c884ef00593f3e0ad815d11b2236c0164f979f2e0ff41fc8e5c9f2f39941ff8f669e5f0c1c18c823928da056c0ae8f2f1f9e00b49db8f731f2e151c73881911e1a087444d803b09e251c41d183b325d6023471a5471892a120c20953b7860e0c6411c81911e1a39c410e849509060e2420a947111b13f3e1838319047251b4738849509060e0c20a8f731f9e51cc7864fcf9e5e3e5c2a383831ee600f427781bb276e3f3c0fb8e3507724baa9dbcf2f1f2e01bc2a383831ee60edc28693b70a8e1f449c48fb4a8db12540ad848302ba064c016838309de1054a368e711ee63e5c01e94751e1a06ec0f581ed1c6a3f3c1e294778a724baaa3ac3831ee651ce10e88db28e30fec7da546f80c60202a36c483092a0e0c20a946d090612541c18415043e236ca378e5d07f23992a37c38328dd51b6277838328da088446d946f87fe0ff47b3546d82b6056472881bb03d638240a781231c9151ae10f8e50a8d301240298e09029e3922a33c13302ed5196053816883ff15e40ff8191005a06bc282459f8b3e16ac2825463870e1172a0bc6d3282d51863698347094650fc93e862728a916263478589092d517e0ca819304c15176255868702aa1d82a2dc2c1287151661088266a8af0e0c1c2840ca8ab16a42ce85048c6718ac3198504a8a712a42558d9ea8a349e4263544f82e64fac208544d8aca0f4aa25c52b27d64e14a24c0c702e5)))) (q (q (ReplayFast.packedGroup 6 0x1ac41d693a91e3d027e4c4870125ba1dcc381808b043a085c018810d085e0e4428e86eb013e4f8c26e8f110b0617cc9c98c4b8b7e4b6c54a86b11de12a561c1830709060c542488f1725f5137610b849502b6122c241815d2536103c088d3930839027e93d821d042e12540ad81590906057477d929b081e3d849c9837b07263e6c26e851726823e7c7918daf03da3ab4514809f02211bae045842f0dd60e424c4c08b043a085c217839127ee1bae03180611e463bec0f68f2f00a6166a1c8c49502b60564241815d1cda38c47d88f9300620ef41be80631eb6312c10e8f0703224a6c20783d71ede2a544c4898b013e00b40298ebb02221c0c0404111a4f61bac0888390989739b47188fb11f263d6c1de849502b60564241815d1ee63c1c0c8929b081e0f5c54a8c4b131600b402981b11d76044c67d4f7380c60ef40188f509eb7018c1de803102b605741fd8f6f25363c1c7a8d3670ab93c361e18f0c9e93189c30d4f45829a393279ec4b320fd3c6e04092f926813c5e313861b0cd61a82786c17124ea4dfa77ac14f1d753b0e01880371cb902b696980ac83470c1c24181a29d0700d40188e509b5f014ca2d443188620ee47418f9288633dbc7b586771f0510be217815b02ba10c494d8c5198a20f141e38f6698a338a41e08e1e886310bc04581590862382470a821d27fe1cdc71692f104ea0db40c384d51c8510c61e383bf1f1110be6288daf18a210bc2184e398a1a020438387d1264510c60458c511c72155c24a848b0906124477e84312316018402e8f9b1e463a2410281ca9d7f3d841298ef8885f00c42ab849502b6120c0ae929b081e0f5c2178eb1a8ee3d82217c031085e3e2429c946a885f06440ad815902ba0fec217898b17a62a5429c802d0356014c67d81131d593a9e27d85c49b5f056c0ae8e611b5e14e4031929b1cba00dc9d94e39806251da6d7ce5104a63982628cdaf1c7214d46288e1f1c1210bc7144e598122452a6d7c10d1c8617d46288e1f1c12155c24a84831c52103c1fd83d71b5d3146704808b021a0c640ad830702ba4a6c1198e15043a462c71c858318a217d47214c518a4e0e0c0ad815d0b8231444748e1b873600b2703c5f50b7d303e03183ae84af056c0ac80530245088e3e6855e83ff160c97d41539f463e9c3328f9e811707fc7a681530116088c70d83c71e89088e0258f3d07823d12045c1ff1e9a054c607802f1cb212540ac84830446012c02480471e7a3bd47538f45081e3bfc1fd877f0dea06840898a2901162a52111c1ff1e9a054c0178e591c36088c12b8080981f14342878f3d00ae3bd2520c1b10465095e381929524f6095c79e8eff1e89095e02b80551dea4b44753422380c63d020a9c1531e9108660ad81590245054e0ff8f4d1c0e39640ad815302ba29040168191032613c477a8f1b0076143c29d8c0f1d62156c3e687cb0fa24a543b9870725ae068411182190ff2386c7a093e327fa095a758c4f118af0ecc9c24c0f9e8a396479e8b7b878210ba520cf4503fe3d3472c83831e7a232e77f877b0f2e0fec1e0842a834719d40d1477d85aa245a216c4f30b8907fe2168f48834719dc350410d83fe04347a88e5903463cf47a480571dea08940258e1b005e067c39b873b0e1a1c1c3be8f4d1e8a0ff41e380ad001202023bec3cb092a120c209914c885b19dc7ad41a3821a39647a881ff034608942168ef4834704340ff81a3085b01240298e1b029e3a9a0d1c483092a0e2420a810d1cb23d441ff851303fe00bc18383190472068c70d8ef507fe144c0cf873b0efa0e4c1e18f4483473bd40ac8a41005e011c753811302b2068c39d877d1d860e5a086c10d03fe10b471a8049060e0c6411c88cb1ee639c498980471d7e3ed42418495082a0fec607442d821a07fc4658f73005e39c45bd8f0d00a610b25bdc1710e761df45bd937f1f692dee1e18fb49197012c02a8e35085b053c75f410d83fe0c1c18c8239021a10b446584830096011c24a841516f6088475883ff18ae3ad40ac8ec3822a2902758c04b1ed5232e216810d1c59145604880ac885b0c1c18c823903fe10b40868b7b044200bc24a84831d62104c71483fd18b63b0c4658e1f0a2a312c71283bb1c6217e472145158a2a0f2c7188e250a724e2494c819e9d8708841fe85131d860ecc29f4ec398960ed47124eb196f61254241804b082a3ac402580471d5208847cb8c0e9d63120c24a804b082a08847614c5982b2290408a8c56981f0564520804700920c1c18a82c328f12dee0178e09009601240238e5d262639446078e6d16f619d47344b7b9c92394472e8307062a2dea607c7af0e761df48858e648a7f4da41c9410d821a398408681ff0a7e0ef4732453f805e018c040870324f64a546078e510a2a14fa607c02f02b6057494d8e5d0a263e5c1c9453fa6264b5c72841e987fe0f141c9410d83d204341fe8f88821b07a424a8483082604340ff8307063208e47c4822100fe303c625853f07ad303e1e38f928a7f01540ac8a4118ae0aee08a8eac83d312542418413021a088403f842d03fe0c1c18c823903d22bb407b80cd05760ef462d8c4b0c220f6c26a8c59095a511c1ac835d181e177c62f42bb80c601fc0ad815d1f6248bc1df800318964a6c1eb41e980c60ff47cb8fb100ae48bc001410d844207fc01783070632) (ReplayFast.packedGroup 6 0xcf480982c49c9b0cf40d29013230539262f486490d6938f60b4872710061a5271ac05526b138c62dd86a29c4b178c28246ff8dfe05ea628c3690bbe1ada625c64926d51f7e05f8343034a496c10283130106021c161811d261110262028409092d05be29281fe825301340b7936502511ed602a83a68577056c0ae82ba8f5f01bc9f7479385a6072239acf8f1ed60ed47d64703818616f2017c735005e1c0c62547359c4a387a10cc06f0431124603787de885703bc0fd43158086146c96b402f8e0600ba086c021260500be045802f021a4edc00f80210a3a160c2f985490a0a10ac245830f062a124432186b90ce2186a215c495091610ac2f84703892a122c2cdc0e7083d10ae071841e872b039c045424b81be098210cc547049500be03f810d043200bc1d9816718a200bc10c810d0766059c7b783c31f610aee0c8804f005900be0178219072a3dbc01b810d02b205747c9806308563c1c118804f01960fb415d442b80c610ac0268ef488570e547b7851b006e05640ae80810e6a1c0c10b927b27e6032a1cac10d049f149c028914e806714ec2ad402f843204341ca8001005e00dc01a8033049e14e4215840b1d7e3aa4118945b26723dea215c15902ba032c11890851df10e561ca94771f110e561ca842b0e060204031805d01ce3a22215c10d092a056424584830922057493d929508563ac496a83ed0196085c11887af28ee3bf2215d15102190e56027804d00a20e54381808100c6166a1cacebf252a49ec286839528ee3ab477d81170341093e24a81590916120c248815d1dfa3d84205823101950866045874900f20864718824f1caa3c8c9f18f32849f022c3a48079043238c412780771cba14ec045805b01021c043b992af085609249758f408857022c03b814d1dcd093e045805b1e9a39b47958fd300623c6a10cc08b0e9201e471882191f2639b47958031049d0866718808b00b6004421587470e0e0204018803304323922215c7491c6a38c4726810d0b06022c03b807900b6007c01083070906398429c92eb075a3b0c01887850a4e39943da87970a9e38f40958793085539863a48e4d021a022c03b80791e463b5c1668fa30a9e38f47d34e4d81b6022a3dace6d1c9a395473e83bf0f6938d6045874900ee38d472ec0311e8938d6045874900f204342fa8fa71ca238d41278f2a9ca314e41df92ea9c8714341c94e3d8b061abc2fa85f09c6338c41df8e35877a3ec2718cf93078e3e22714c04f1c5138b602b8e169c5314a411881ba9c4b01c43a44e1f81de022a70bc22f2839316602381228e6b146c021873525ad262603c841e821b1254245841f021a039c738410d9c2e38d44c48e93013a043403b8c58821b03b40864e1793123a4c04e8e168a8309542a0925e9c3712cc0bd4e1780e203ac0864e1580a63cba706c3330d2938261e3850f262d1dbe3a7876e99f70ef49f14c59829a3b8a625c08b131203747064a9584924e8c9a04989819a1d2244ec3f50ec51fc628e857c885f192c22d41718086146c21781708e0b14ec91946eb97060e2c5c3455d876e10c629c923c885f49d41c943918396107a0d1c1170fe1054e35f86a082231784131408b81161254245809f81d2107a045c09f1c523e2403181a3011639942178391092a122c20e841f0222093c793855d1ea2000a088c09f1f1238a4045842f0722043418c815b060e057473c83b902a63d9c94d8232813f0434045842f0722125418c815b060e122c0ae809f07da04440d1841d083e4e4c119929b0862157437583fb1ec2093c78f46eb9cc2093c72a41a382b60574741929b1d85044604f83ed011610bc1c8810d092a0c640ad83070916057470483fb1c3e4a6c1198110813f0434045842f0722147424a815b0916120c0ae809f1c1238940d18e152536103c70f803d076a4edc2c185f30b7a107c72186991c7a145c1c9877725ba1ac470b855d83da072a26ec0df01ed068e04f8495091610741838319033208cc045810d085e0e4428e85830be615249c985bf25b62a540d183cb1c59068e0fd857c82a714740d1409f821a022c21783910a3a0c640ad830702ba027c1de83c31cf23d8494d823302a63e6c0d1c5830be6068c2df4153892a122c2e4841c813f027c730806302b605740a98e5125363b0c72e82bb81021c0c93d93670725054e031803501024d7c382409f811610bc1c8810d092a0c6418384830062054c0cc8f0d0466027c2078f6127264f8c7bb409f813e022c0a983070632066411984dd05763f3c02a8c590dd63ab215dc383060e0c640cc82330116043421783910a3a056c0ae82bb005a064c27f88d50af216fc37580311e463e9c03086990aba14647cf42bb860e0c640cc82330116056402a839b147e313415d86eb8062018c7a844dd82b6057444d8b85113a2e0c70d92da82a7022c2178391021a125418c83070916120c248815304663bf403180310a3a4f8c0408f110e02160c2f9939325ba312a0a9c09f0062022c2178391092a056c241815d2536103c26e8f610dd607b4791806101021c0c380927b0ee60e4c982851702a51bae0ae815b032205645c28a29115e00b402981b11d5a044c5d344dd8062018c974806302ba056c94d8031011610bc1c880810e0649ec37581ed09b91bae07b849509161ac41d684d9083a0e4c0e58f1e89bb)) (q (ReplayFast.packedGroup 6 0x9842a881e482a70d043178152aa4718bc35f8f10a6ff128419f937eaa4310e424b5239a472546aa8fc2d702a1547627e802caa370c8c1b755198322065c16255178c3a042ca1e5515935226ac016504daa264134161446389660d74921880508c5506e1b3941aaa270b0c29682c6aa2318dc232550f8cf61a0c329846ea9df0f8c21185d329dd543639782feaa170b1429492b2aa13202c356550783fa081403a9288aa0b040c0915503893e16bc352474f90161cbc73c42298e9e08a2a80c35106dd53fe32682e2a9fb15d434154fb8aee4a02925d24b06dd53e631886291f6153de37d880aa9eb0d8c3678378a9e715dc30854f186b20d6c5b954eb86c653aaa77c4230bb214142cf852b081953b62eb86b6a9d71b3c9d954e98aa619ea22ac43509621152a73c32529cb045492654e3821a4a22801d00306f1538608a943ca9bf0e9c3e48051046552ae19e81b12955537600c802b0245536e25f86bb0d72178c88354d989660d7415282e12992516e31b812d28b5535e2e4941ea9ab187416254d38ac61a02a68c54d0409533e21b86450c524ada93ad3dd24ea1412a66c5ef04d5513e1ae84b3289e507aa65c3b72049529e1ae94a6a9930a9416f54c7a486527271ec3331c7953164028ec2a98717e421054c189761072a5fc313046552f609182c2a977154c03c81e2a97317242104e25897e392471286baa96f12c41ae8ec3026e513a15ec2bd063952d640086fb1dcd52ce3548ef5101152c619e81b1023e0b0aa57c2a50c9a0b82a56c671040152ae0228232a95318dc35654a78416098493680cd0b9249069208e1a83cf08140fe807503cd40fe03a903ea4834904a0f45eb86d217aaa52c389088903260649480a94717749d454a189760d9c32f948aa93f0d9c9d9549d89664b2aa4dc3fd0d29526603d93c6a92f0324a4ac4a127a1524e963845ca9070a949ff80050d1a520aa48c2ef1779523e1938692a91b197c35e548b8bba1af2a44c62f290f1b4c78854858b621b4c73054678b92519aa41c2a5000a0d943478fd2a90306941468236a45f15d41ed45eb8bd61794917547f8d7e19340a386a0a8fb18c40d682c8a8f716cc11b5479a4ae04aaa3bc58f0d32089c0cc82c4a8df18dc8b253b38bba4ecaa35c4bf26f151a62d786a2a8cf03349bc5465839a0b8272ec30b06263972a2dcef9289f49040bc44639df2118c0bc544b8aee1822a24c76d06dd50fe0cb925ea85f0764936528ba83e4a2c70d539188f64e42a0bc68f041e0c729ffc33d03664fce31882c4a7df17240668560a7db172430553e58c9a4ba28c5c0c923154f8e98b924ca77b18a416353b78c620b229d9c4bf0d754ea636392a8a747163c30e8e54a73749140bc53938aee0a340d281fca713491c34a40e381c64ef2153c15b054e493a9b7c33326de49329bfc11f28914dbe93590d2a6d750bc3a7c74f0e454da619e85ad036608ea9b3cef50e554d9603d81e2a6bf047408f802ca6af0d9c15285750d8e4a6c954864d247a41442e885d705c20b8c08692fb0056050298ec47b02e54c5e92e836ea6270cf418982bd04654c0e2bd928088c311ac23052f986ce4ba625f86b8a12b0c4c182831921294b6e189830505894ae66b0813316594ade154861aa5670b1416380530375238e47188e70a094abe4f089e50a094a6e154862925714a6632592b2a4eb0fa42c6525f854e00b291ec6310cf548be19e924f24c60aa4282518b894205ca883c65d220d460e131918304cd425693190950639460e03c81e4a2db0aa418e51579f7a0b2a8a8c31d24c6083c282514f870a10728a5c1b3046d026604c8214a28b06c411b51178bd61412883c6570a0943463639282a12f193484b5099896205ea842c34f02f541fe0279106a07304dc2588178a02706b41024fe5851a39327e9c5051f6a07641704fcf854a3d427dec31304753ee630f87c49f6b191c32885049f63174c2ec85049f4706941024f9f8976108a2eac5d50bb614127cdc4a1289d3e5e1da93469f271a1c95b4e7d896e39f23d7c3bb0f5d150603385409f1f14ec9a54f898a364dba7bdc3bb21313dde29c9388882f0f0420b40d3876e034a758c52b1d613a4e1f18e929ee712a492a4f6f80c64f920d1c32d03453dae25894669ec30cac81c4f5b852643427a8c33d230500fe01f93ec9e9b01dc0a04f4580764dfa7a0c06726ad0a8e0c782a287c30dfc1f04f33865e519277cc4b31df13b0e1ab8ec29e5f12dc9bc4f2b896e3a0a730c3411cc13c9e19981689c9312fc7244f2389324f420e3c06f038d3c7e2519416847b010411e4f1b80e64c6a3d9c06d0f651ed629587b49e2f015c8ab4f11894650fa786c05722d93c1e1ae9243100a12cc77c81790c6e04b422f4efda022059c1194efb89661fdc4019243100a1bf40bd941f049a4a8277cc35d0d513bd6199871f248e49348a290d29dcf0454771c33324993b5e0e6931c9d8712bc7f24ebf8c8e19442cf4ebb89720d9c35c4eb1873e1284a254ead8966490c402817905ae1aa2754c4ab098d3a4e9cd840e9cbb0a9c72e47df852615dc3ef4e89826248d2735c4a9098d39a67358e69092d3a0e24c84d688ab11540bc4e7d884611fc26b4e79896204cc0bc4e7187c6127c2dd84129cdb131c732d2b50d51113e1b2844e9cc318bc34f4e5d84c6099c04a91169cab) (q (ReplayFast.packedGroup 6 0xcfc00b9549036a59761548fb0acb701843f6565989560d4496248a991525954462564583225912b2bc4a30d4959561a88f92aca71224249841caca30d44ac4564f82460b22b26d43f0589592e33982c6ac933bd43dc5647864a05a2b20d64123ce0ee48ff5645832a08d2b21c3b7204d59061df83c523a958fe3ba8b0caa030c9ca80563d8a521712b1dd3f90821042619f935f287e042283ac21f043a41d2b1cd011073e1bb429582c882db05b492b935eac6f147c29182c4ac6b04b422e563386a2492ab02c0572c0958c65cf95f315c158be1a086330d4957ee23d95fa9cdb12ac736562d893e1032753c4ed1d4d58ae19f943f058e0b140c8935eac530d64b0356278322064c10056138322584ab12c58f0c15588e5748f331415588605e802cac3f0d645ca4473ac162b2456884731595587627884ff0b8910b6274842c82ef12b4a228176ac370d3c1b75151867a4542b0cc3010d79585e38f8168ac2b34f481c8d9cac27064c0fd56118e3e3ccab07d1f9241e0efc816537ba6f61072b06c527073d417eafc905eac1757b45685609864a0c8c1938a4aa50b4a140bc5607895a51140bc50db8d160a9486d5605867a014402a9156ac070f4c29385c4ac030c8c19388eaabff10a488255fd867e056492fd26324be0c72a4bc5b3292d57ee23f841ca4970c9c925948eabf31f1ca2395ef86b20d54648505fabde2b4280cc2ef15f92d168e4905f238240648d983fd07862d128aed05f044a4572afbc4ad069e1bfa04cc33f02b213ec04c916cabeb12b48824473869a0c8c104951b08e64b0aaf9c3590f8d11d6256817688e71dac23984750ebd57c61a692a12a362bda084c173005a11f408455efa88e57b6565826f1591511e256834f288d57aeaae95e9a6ba40e2ac4cf3324ba546a95dce49097e56242d192baabcf0d441a78b72ab130514ac483010d7157961ac8e78abc714942e041b79e2e06e40db8410a22f2ff488b928302fe578c69255a78ae6569aaf1cabd16de333c17683592bc635a2acdc3330e3e491c7938695013a566aaf1d0511be6577e73c935d1ec1445eaef817f157a2dbc6928d69222e1cac38f955d1bd1577e14a915f06be0c0c19c95deabc307341255267a4ce1a52aefce01157a2dbc6928f6108c61c72aeec2a12b59576e98d82e4abb31474292867aa8f30564a3c52b9aa764ae2a3cc4a328f149be28e926eabaf07343f1844e837f14a40df474b80460aac3a555d5897a1aeaae9c1970052007c0a082e8aba316dcae7c62d0d3d3f867f081b90d395736096817cab970ad48b0518b8686462aae4c173280a08caa97c3572a5d55960899564aad30d94ab455ab808e56aaae3c6530281571619d95c386be5642ae0c255232d56fe081929eab7b014c11955bb864e1a52adac6452b6956e6322843708b556de322864f27b956d6327859eab67116433155b1822e50f2ad7c35506ba35b2ad6c20906521bbaad5c01d024d56a61968696ab4f13a42949506ab4b03140b95265819a4992a2dc365039a0d742598ed728b60b82ac6d26f0b065632718c3451c61568e1a286270d4156861a2831c835306a411b559f8a5216f2accc367097e56642f186bcab3b193435e559b8b1e08daaccc4bf0a0a441c2f486bcaacf09e41b083372acd529e13b81cd06ca529a39fc47b0e7d10ee21d861aa517490c402928aaa5f12bca97559787161122acad55d24d64f62ac9c191032607f2ac8c6d706f1563e3708378ab1b13a42f8558b8b5e1a72ac2d243100a386ca0f80cd2b095626625948d893e5232ab9c1fd2ae6080aac3c4b11bed499609686370b924992ac2c5c904d549de1b09276a91b16d4316869c8d470d9ca464145893e1a8c35085a30b6a0512ac1c49f0b5e4f42ac0c30305c555fe21a8444aafb15cc101557b8af6080aa13c365039a09fcabd872f10163be4a0f86370b92509aabdc27f06ba12cc70d8179019a04b4abad575089d55e61b3864d2aef1b2c35c4f0586be1b2c3268f04a7cb0d9c9f2557586263b5a974c3670c9a1b2c97454438bc2510aab9c049287155c63659282aadf187433d556b846614a4ab5556d8a4606f2ab5c049037955a6921880508c60c4c9455567841649a4404872b2515559608b8aaeaac7148c11b55618b1e1042aafc61d0cf95576195811b249949a6199871f248e49a2945c35d251540e61aa9038a4d33c9c9348694aab71c7c926516980ae45a2aacc28706c20de2aabc2510ebd555613c8378aaa7200437d8f60a6fb08e411a804f26f955462598178aa9f013c02682c2a22f527470042278646089a2f2c5e5222d15e62bc8204aa9b143c0d0554b8682542c3525549858e014c162504d82d64132aa3d50b0d3d551616281ad0b81550e259835d02f1386e1ae8e1aaa83012c2085491a9222f2aa9fc5e126f154f612c92a88bdf0f8c2f78422816f084405b9398a92712eca49553b826a04c45b355398b92033413255378a4a16fa0dac11f036a0b22a74c56329d10fae10883eaaa6b075c9fa807704c94156a0f835d09664152a99c2c32a2606eaa98c5290b7d54be31f86acaa5b0a9431886291fa54bd634792f48bcf179c2f68504840f2014a6b868706aa055c92188051c3654a4066875f040e099aa95c2c500a64b3aa94c35709663be416c8178a2db1a348b65527809a013c164552584ce) (ReplayFast.packedGroup 6 0x4d2e9a5916b1fbd5a0629c853b1e4959b67ca8f71077238ca7a0c50d0a163df218ac5471e821f0c18a46dd86761b72829c21f20a559a63709558accb0ed41fc8513075a00041c9565f8a9217e42be565d8b661832b28c34f095a4b122f5c68b0bd504a6094854b0af950361a0849b281959363b8961d8ed2131aabbc1151dc64d0693c8e6a98af0d8cabb473b80e64e82387c03b043a14543a1870f09b21cec9c147439e82145438687428ea719ac337875318ae01540259035029e43ea62bc66f0cd60e361c692028ea719bc3358c57071a5872138c06f04924d043a98270ac630304208561d8cde19ac9014c578252315aafec8a3114a0bac45053a7845a3c5a980c061010146262a393008fb30ffc01e87d9274d0e361c691ee8e9f0d743a78ef89a870c9c9f145738ae6194c3268dbe8ae7350c3258d4a825315cc2b6857117b619ac3378521025247ba1c6c3b5242d04a6335866f0252462481a41298ae615b41c68bcd0cce148c0949661059215c402382ef177e023c03980752991489e38f8ee2825315b42b98129175d4406255910127b504a6335866f0cce15c42b6851d0a4215cc09495fd17e2188c9134129a876398421d869f291a2f6c5188baf17e22e345f3811b014e0e2c873812920cd57f62b9856d180557e625684c9256a3be2ae8cc630b2e373aab0c48509ad549e19a966106f1546607784109ccb12ac7324e5580ea078a1c6c5730a3a15b429186670cde19aca8c8e551e560e32801c337200548960bf8122a3130ee4901438d8cd619bc33385710a4615b429085732a320db45ed8bfd23de2fc41c69189244e188c9f387390eba0bcca7c8adc9cab2f9c9129189244e165c15b8b8d175e0a3c72a55198ae6199c28e866b0ada300c19d869ea9f304c41aa9606a9c71b5478846dd8dba1a828abc33d034a455aa62c7b90e3e491c7938e0d013a55829aecee326ba05e272ec2a90bce3972a40c6d728414ede31794e2a5771afc95d52cd86761b6ca34525d86d21ada809c5a327c11ff69ec86230ff93bee195924c972b01e4a36417d86ba05f2392c35b1cd91bce3f4864088770d14ae843eb81c20faa157c2af08750c6618c802f0b1e0c1c11c43a580de0e92213c4bb083d1066259842682db15ac966407d8d8e01f419e8293083217242fa85e12c8a1c940ac80bf01ee08e406680dd01b2106c18d816d0de659725a2c6e1030d106620c807d05261c9405f80f701ba037c2ff948128da0cf411c8313046e06c406c80cd02fe1b1c33b866b0ce21f8cb1582c7250e0e1c8a7966b094e131cafc87b710d6225ca62887e883301f414987250c1601f42d880bf0b1e0a4c7d180f701be03340bf86c72d0258c426384190f721f1c9238ad12b762b7a392c6e122210e8e073842080fb1b4c5a285fd0bc217e42e486c700fa589c1019013040a06ac1d180cd01ba036439e86f3054a174ca7c8fb51f6210ec01646f38de62454af988968de711cc1ae835b10b90e8e5a285f900fa589c2fe90130de60cfc07b816b0d8e05fc92e80c1040a06ac10185e1258e2e541d187252c823bea92ed4f91f620aa41634efb9336262c480895f133e21cc46b877511530d3477d47258bfa17e42fa86730cda0b1c95b82a50e491bce5a285fd01ee01f42fc82050356404cb1384c1030e178437985f5066a0dcc45480cb0fe64c94a2b848b2cd122a6013815d2cd101f626086e1168a17e403e88a901ba03640c383db07ae0cfc33983831e2e597cb2648a980fa2d142fe85f901ee549c454816b01822e569db83d691532d1436386e10bfa03dc2f0809d0b9222a4239841986a20d6c5ca407d8dc22d142f086c700fa033420c841b2cd922a65e88b8f180e2e7c51a8f2704de4974950447389565994263407d968a130436386e10bfa03dca9385e10de617240c3833f01620304826829f06160c5c1529223115257f403e812d2a3211cca8e9606a6f712ec9bd4b45968a03b421055ff902a22b444d88a52ca22302a8ec351069a0d2c650551997a22f3c5c08bc5178e12acaff4b458da61b842608421030e57ec19f80e702e6047c08e80d901ba5a1c9178b452a324d6431890930b8a5874a8e4b458dc2130421081872bf60cfc0738173023e037c06696870c164f4419f922f0aee15b433883a125660a945a2568b858a4fac161568986621a4ab43c6e12d0a108426086d30ce65466afd80d901ba039c0c3833f02e654649af838309de13f484985c4ad0b19dc3055683865e05a2b36d6812c62131c3db87c1084e1bf4b05966caa4f006400b94f92a4d5a0625584ad15c159fe18082e2915322ac4578429115159f65928ec3168559ee9508b0eacf3264c4a1899f296e21ca9c4c3272711417e00d801101952d1682f95f916891f560c987d4acef12ac25684a916d9405e8d89017077246dab3ad26b0ee959ce1a78e78ace301ec98d566f8e3e3c9c04e833d04720c4c77a523f9dea3c9c189923eacdb2b2c56f92a115a159ae25d845cacbb0cf4b2294f92cb94a1694284c8a76f1f249db83a6acd345b47d8565d867a591472a82c703665972298c6310a61590eb0283a08a6306cc29852758a0a083c93a5641ac82407cb219032accf0cbc92654e386821a92880d1011015399673284c88e4b182c39285d90ba6538ab32d21b0f6d598e25593daacc30c2c18082c4acbf))))) (q (q (q (ReplayFast.packedGroup 6 0x102e1d993f9075f00042498481081e38a420643ad9f2238bc1de8fae87570ebc71383b71c410e969738e2b077e3e2a11ec23d00e20bce2448493083d0b067ca8f71076a3eca11ec3b300024cda0f6cf6d1f220ed47d7405f8002124c2408e2d274e104a019c3c31f65000602f8001006607b4b468e271f2a0f1c7c5405f80be00047c541afa4e208f202fc2c10002017c0a68ed9029e4a44757405f80be163c17982c1000200cc0f68f9526961f3493d814d1db2053c75781af1ec600dc88541af892612043e493510825017e16080010066017cb4381d303aa053476c814f250e3aba02fc3a505e60b0402f8529035e06b47ba8fdf26961f3493d823d029a3b049888ee480bf0e9417982c100021a3c3448fa11ec645ac01b8b7b0f9a398c93d92d507da017c7cc43a5800200cc0f68f9485e7000401981ed1f2a00cc0f68001058214ccb43968d03220bcc347868d0a6e14d41d285290a0a0f5c7ce89990bea3eaa1d2c0ab029a3f1c0f48ee485e73d8c26c803707f214fa160c0012d1a389a0e1d3ad1f721662000d68d03860e9471080011c5507a622c81e8800300cc0f6968d038638cc28682c10a723ddc5bd87cd0f96382c93d92dd2cca00042948e36800314e43478689278259940008e371c8608c417943a580661a3c249868d09120e0c29792fb08390b0601981ed2d1a070c71983b32d39070e01981ed2d1a070c160803303da070c1d283ab0f0a1e5c7d9930d0f910eae1d296870a664db21d2c03303da070c0318f71006e0e9438092dd0816018c1d6854307563f62205c1c3006607b47e243a5806607b41d242f387da17120f4c68d0d16154c16e866280bf08c42e24033806607a4796805f08163f649b187470e0e01841798f71006e0e92179c1e90066017cb4682031e5a102c7ec93630e8e3f1438380612d0e155424882f3045a39bc01883a485e73f649b187450eba0b54344868b1e1a0ac4179814f06da3af46d7867b09aa1b92248c28d0bfa19ec6d7821888173f141d5c66d1fb50e96b46808105830eccb504219829e3af20f4c56b0322148c0fa805f0d1e1a34b43850503d23d8c01b821904470f0c7c54219843219ac7d542199e4a01847d2947126c507a624483110d160c5c24781e90772088c17082190af6267c4a182d50c7e3cec4c9867708b5086679c8f5906360c442bb857b0432098c7f682491201088e335866f1f9907a67b686771f0d017e019968d1c6615acb438e2100be39043358e4480bf389c70c82d51e12389c1da8e2a80675a34019805f1c323884b468e270a1a14ecb46806f076e1fac72081e922d638fc3328e4483d30edc037934680bf017c0e1c3bf0abe0efc031934680bf00cc7b183c500be49ec111405f80be053c757405f8a1a00dc1e2839307da017c347868900a603fc0938123035a06942e28f9902d607a47314057a6c63c92019c6030f7a015c160805f038603fc79483ab0066142c7e44033877e00cc3e88707074a4ff403b8e8e87575a342ab820307565a1c34485090a1639ec7ef822d081610b21d5c6030f7a015c79483bf075600ca160c52f0d1a1a2431a82c10387053c75c40578c061ef41df806300ae070c79b86731e75070eb4385332671015e3de86032d0e017c3e9854f0cd25a1c2998057077e3bac0a78ec880af0efcb4385330a5e015c07f83a703863eec7df84910a163a3403b83a483870efc0e187cb22d63fac67d8f8f1cf6102c7ef47d38c061ef41df96870a661f4c7098ff11dd70eac8b54e138ce63fd23e9c3bf26a51ef6301968d1c321ef43e986731c891f4eb43968d1c7e142c9fc806f07661fac7158e410f5e153c71d47bdad1a38ba301d68d1c4e5a342ab82030f7a0b367cc82cd0c063eaa3dec5092d0e14cc79287bd2d1e3e923dec7d326c50866347868b0be208fc10c41e9806214240f4406b87fe0e4a02fc7bd03ea017c03581610f7a017c0358e130abe0ecc1e383c527f23da2709c7cb0ee64d8cb4b42cd8d1e1a24775406b83ea5a347198e191c260b343b987cb00d614ecb4687ed0ab20ecc286969a9dd708bca984161829a3b8202fc7bd03ea0c5c18882df2d1a4f0cb43805f2cda05841d7c3bf078a3d8a0b0d68d2d3e389a02fc05f075e3bac7198e191c420b4c0b04eeb829a0ebe346868b1dc23bac76c8ed52d02198c22583af268a15729e1d68d27863864b4bc14d1da54f0eb4693c30a9e39040a68eeaa78714ccb46805f0f7a07d42aa93c305a6384c7708ed9077e4d1cb4b56a1a7f259b2b4fc3b32d1a38ccb4ec3b72d374fe471053c3a7865a3eb478f90a78714cc9e187730f9607d4b4696972d36053471983bb1c555a6eb46855f029a38cab4bce131dc20efc8b58eef0cca3ba23ded68d040615ac3de54639f0e0ee472247bd83220c5c18882df2d1a080c29194630d1e1a34244848f2d0e141423296970cea19dc2bd969b2d3a5a7c7d596a107723b547be84510f795a8670982d508a22522b4fce411f4a0ee47bf569d9c323c941dc8f20ad2f5a5c2bd969b8912123c232831706220b7c34589431326267cb4cc63f1e720b4c77556979c5e3e441dc8f6ca8c71a3c34684890d16152c33185050cde518ab4acf9107763ebab49d69307760f047b156939f160edc7b456919f220edc7b6568f8cda3eaab46c4930912027ab43c68f0d1a06441c1852f0a09) (ReplayFast.packedGroup 6 0x72e28687d90e2208b47ce81cb1d1506be0208f6303760ebc11180011c5206bc7318217007a0fec77f877b24f61c343e685151d1608b40e593b91f3908b6b408b7a837b01849e541bb80823e2a0d7c68f0d1258f20c5c0df083d01b62498489072101a634786892b3d010611180010082062c755940500da3dc429c8f41035e397c2ad87cb25ba01a40738e8680d301a49e041af808200040c58eab00a63da41d781af1e7e385c7ba83fd17ce3e1c2fe9652835f027403680010082062c755940500a6088c0d78217044250747ba41af84da3df418d83091ee214e47a0916b0f964b747c381af17b6594c5c185f5047106be7b883d307ae19b42358f7f09221ecc03a931b1da9062e02083af0d1e1a240c58f750a5216f4b2985f51f0d062e0208f69075e088c000868f0d1a1a2434581910b1e01b47b885390a12156c3e581af11562f745e98bdb0b2e0ff45c18e5f045a182c0dd853525f63dfc0c58f208377088c00086890a5a06cc26c8f7c835f01040368f710a1214e4111855b0f961dcc085868d0d160f4c0d784e903763dfc0de8f2122f211ac94b41bd83d2052c76a41bb808201b47b885090a72088c2ad87cb075e000424984890d121a2c0c5965307223c820d7c06d07ae01241e980411ee2142429c82230ab61f2c2c783af00021a3c34683090d121a2c18b81bd035e3dfcb29818b1e42460497d88bd2c9618420c5d2dd0ee60df40c59179231218ec31f86e9180e16445f541af808201b47b885091ed21a3c3468191035e14142a9854f1e421ebc7bc41af80da0f4c0208f690b1e0ebc00088af117a0ff472f907f0cda1842036c22300020644291806d0d1e1a34455850501631524b29406d8a460004347868d032201ae2ba88bd047901061d7822300021a3c346819101620104291806b07f2157c5e9406b8a7e0106058806d00820ebc111800100d614b40d7853903763efc22093348377442c9388430835f3ecc7eb83f908822f82035c0b1075e000403581af03763eca0d7c06b01620ebc00081af03770fe45f341af8a7201ac036822300022f6c99a83d3088206ba035c0b10a26163c0368041044600040dd85390ab601ac99a87cd20fe110493d861122163ebc3398fbe837702c4289806d00820ebc11180010d1a06447d983f917a622bc1c983d70ef601243eb81bb042e4ddc7d88fd480d7144c29c855b0f9a49ec885806b1ccd02c603683af04461a3c34480b11f6e14a42de85431f6614e499a84411f5e06be7df80f18ce63f0a058c3af044600040c880b101e214b40d7868f0d1a1a247e38fc50b7a158c2ba88ab0a0906be0008493091212042478f7b1f8e38a473440f180da02c4111800101e2155c1e98bd508823f22078c06d01620ebc11180010aba03c42208bd511620f541e985650c0502c603683af0446000430981af0aba03c428b844117aa22c42b28fd10c0602c22b2c0010d1e1a3434481911c5214a473785050aca16f22aec10b00020c24240809d07f605cc5f08115145106be036861304463dec2ae81af01e1184e33986751fb63dec7f480011c523a022ccd2fb2ca503c60008fdf1c5239ea058c223000202c47148e3700c600dc309936080db088c03680f11c56018c01b853f1c723eca2afc8af047914fe7d786771f8503c6036853f0e023d1c2af80f11ccd157e03683af0a7e16647db8001280a3efc28b822307fe01ac5e9927b0abe1f341e8855d1f651c061d7826d0b320004a02805304460c6c18487011f664a0407782388e033edc7df85170a724d2c3e6927b00d603bc733406b807a01aa2ccc00100a61a3c3448e290a52385c2de8e671e8e16647dd85f51f8516661118e5901d23a322a1c5ff1f8501b629f83af0d1e1a242a183f907f601b429185990c0616f42f996528c07148c11180010d1e1a340c88e7320fe3d4c30185050a9a152479886b1a1363f72301c8ab07a23f1a2ccc05300024a0429182230d1e1a340c880b11c5238dc01b93c91fba1524282802b017e048a058c52304461a3c3448e0b1ce600dc2de85f3279239da036c3fb07f202c403685991cde382c0318f970ab916660008e291c6e05349a88ee480db000439d806c81630fe41fd805307ae166405892cf00db03bc727806d01a639ba058c3fb0002501402980b109de06ec05f80e91cde391c03480d28b33014c00081bd0a5203bc7394543875e00045f0853f0abe0ebc00088af0d122fa41118bd3280a014c347868d032216643118ba708d611b45f18be52aee28a4301854307ad180e45780b18636124c042962b016203a404d45998a7e00041d78223280a16647eb85390c063f7c7148b7b1cf5180e28685390ab61f343e5927b25ba59922ccc001115e1a3c3468311062e064429185050a9a152c1708f371fe20b545dc455f80020ebc457822317a61a3c346819107a6150e291823c8a7f0ebc759853f1d72150c3398ecc8a873acc11180010d1e1a341848689062e064476482c709b206f400c8049009e141470883d71c9633ec2a48ec48a7f00041848689062e14a429695131d823b241fc8be117d2188c5d34535a5ba1a3c34688ab0a0a154c3588f2089b32f745ea862317491246790806f0fd5102e1bb86e4847b15a42824223876608f42059011044612441de83b91ed1124671583b51c41088e11e83b30816404471382231ec5)) (q (ReplayFast.packedGroup 6 0x3b9a06ac3352cd1024e166839708ea024c4df815f00560064091811521e5024e1cb8475137e04541cb8475137e024c16680d502be0554342802b00320e0c771871d0e4e11ac40189d10246383421a841721ee163c3b1867707e60f5ca8c89aa88eb0b3423a849189aa13342688fc11f86495a23ac2cd09223ebc7d68475242d124616684d3242d11d62679256889b0a9477a442f8516069411b43e1870e10ba1cbc2cd09960f841cb838329890f8604983e10f7210fe38f92471e4e0ffc70643e1859a132a1e5c38710fe10bc44b4397859a132c04987b9035e268a049c2cd01aa0ccc1c180930796477a049c2cd0706474c7b38f69072e03540af81550d221a1423a84c90f6e1ee492188050e3e491c7718f2721a6383404e858f0822129492b84bf097610fc226876307ee024c2c083e110ea26d43c18e1b22f6507a226c435089a21e477c89cc887f269c4dc83f7087e1d8a23ac387094e12b425484ab10fe225c235842e88b7027c1ea4441870651ca1cbc38323ca3da47b38392872313548f242cd81aa0ccc166839707220f2e235846d13a20f2c4df443186b2221220bc4b111090f2e21a94e5022a0ebe390879d08890e46166839103760eba1c8c2cd07220ebe3dc846b04790e461c1871f248e0e421cbc383045a0e5c1d789bf07961ee438f92471e4e383404e858f0822268a1e5c4c7095a21e21d7c3cb13450e5e11680d5059a0ccc27e84f709de14041c181af0f720e5c235823d1356539439388031c1a163c20892af0aea03bc1eb423d847a131a1cbc46d059b0e0c1e98575059a0e0c1ea8397075e0f2e24c80b0875f057c015801902461a4427e84ef070616f44d789c5045a045487580ef07fa41121cbc4fd09ee13bc28092ae8727133c2699256859b0e0c16684c70f721c7c92381bb07233c9c706809d0b1e104477389a2859b129c1c3823d08b612ac1c183d5011a192c462423d895212b443f41bb86661c7c9238171a9363c9a06ac171132a03541c3823d0376132425384a90956264c217899e847b08f419983830e3e491c7938e0d013a526c2c78411131508f60b8899501aa0e141c3872b0f7239ac4c984bb2cd6107c09680cd08ea21ca116c3fb07f238f2111d26b1c1906f62ee841c835f1c7c9238ee30882434a0b8c0d5131e0e1c0c2895f10e63b9c38e92432ce6264c17784b51e0e15cc22d40f18c3a042c9b740d5933206f4078898b02e2057c0aa8685005600641c181af131e10d40918ee7022a1b7c38e90ed01aa43da0e5c68b0972495a0d7c0f1131605c40d741bd81e2262c0b8899308d206be4ca84c70f721c7c9238ee31e4e3ccc8698e0d0216027446b861d0b1e3d8448f9157115505c60d7899308d205c20d7c4b110e503c60d780f083771ee438f8ee3022a263a0d7c0b1093205c64ca84ad10e503c61c180b109322654a6284c681cb53944c740b1870a0e0ca2b840f0b1e027471e40ab88820e5a054c0f501de41cc001821d238101ae27484f30b8101a608b8113145501865d481151441017e12787b502e5015e10e803b07fa067c969851480830fec0b84037a4fa50ec24d81868013126c36e4001800200247d740318c9e116a004c031000200247d94031806e0f2c9fc4009800200c47df850b001100c600080f08013000401b96870a6614bc1118f8b0ff238ac031934880035a3402b8e2700be015c0208001006e3c5c10b96870a5e0e0c111868f0d1a01842a692fb1f323e547a18f9d1c52398c95680310f9a1f3c3e8870b25e21c1c13a808106da00247d58f91015213540af818680c3017c02b8001006e3c5c10b968700d23e547a18f250a92018454a8f9c80d3017c02b8041006e5a1c299822300023e647148e631e863c9401881bd00c21fb41248fa50a9e3e7202fc05700820b3202bc03700ae1a3c01b83830d1a14bc2cc8041006e5a1c00080690162017c7a98f4f1c52152472d8cfb1ea9017e11180372d0e01a405880410a66000403585490a9e3f44714805f25d501ae0558041006e14bc0008f1704461a3c346819121363f747ea806b202216cc5ed40b1816238ca034c22300d2039470e8e19213638ea072c0410002088c03180ab230a020401880e51c521ac47a940e59cb6426c73b40ab808200047988f351c5233ec72b40698aae010401b96870002088c2a7806900c602ac7988e2900be4fa2055c03700c65a1c2a780410156018c11180e5260102ae2ab82230002017c71487ed01550396111939e80bf088c018805e80d300dcb43854f04463864720806f0fd9017e7378e572cb639fa02bc05f0f91010600080371e2e1f2424984810b1e030c209403781ca01fc0dd83af0082088c0008f63006e0f5c02b8f991c524d6c731405780823d8c01b81bb01ca01fc1eb83af044600041fc8bd2806f03940208f63006e01fc0dd83af04461a3c34681910a4601a47cc851307f20e4c3bd87d700ae085c9bb8f9d0a9214144c58fab0cee0f5202bc0411ec606ec0348f9907f2039401b82230a260e4c3bb87730a460004347868d03224a0400c85050a96153402b8fa481cb06ec1d78041032203942918f6300d23e641fc96530d1e1a342a48505135e17e47d5406980820ebc03485ff1f5503960208e2701ea06ec0208f631f2a06bc7cc822300023d0c0e58e63045a3c9420b80e51d1508b6b29800100d9) (q (ReplayFast.packedGroup 6 0x27bc45c8295066a057c252802b0032242c218870122be0de44a6830b110a12cc098935d13d6048c387474591720a5419a836306f21b140fc474386c20a1438083788c0703d41bc44a58e861d1425286030aae0e0c3f980e907ad1d1627e84f709de140495784a5132a02ac237847b2866453c3f989ef0b92033482a8884894b0564301855702160e141c18387137e045c498833f02e603bc1eb8995094a0e949b8846e8c071d143ae810b070a180c41e833f01de05cc23d809e8ebb1d0c3ae88b909fa13dc277850102fe25d43bb8441255d1dde08589bf022e24c419f877b135626541c587768ef7128406081728eef26fc08b8931067e053c085838320420bbc33a93a512991d761c180ab07aa26523a3c34702e51d164988117137d1d0e301883c8e6b0cd49d24711893e054a387c62f06820b1a385c2a506ce53fa383c5dd0c191c0636b81f88deb1a240ac84a324ad1b768f283ff20ed1ac61af82de8c7727ac2cb88e68c2749e42654603822a26fa2ccc5770cf516061ad84728acb0d4473643cb894e12ac25684a9079508560d281cd042915161b394ae8a8702341ec40e58a8a150c2ba80e48abf0e141c1942c8abb00f44274543896e02ac27e84f7070a0e0c20f809301be17c436484d701d20f542a1455b893612e436184d68a9709e4939454587060f4c072c0ab01ca06144af40e581560e1425b8093083e172406680e502b212740e58873133e0d3c92040e581560e1425b841f10560c9406684b701560e1c439834f01ca1c74921967302ea58d44c940e5815603922a1c49b093a266c01e882a8a8318d43414535a37a4564112905a8a2700f44c0438d86c24b920fcc03d13d506be25a84d681570e0c2528545035e14d40f980ab233207dc2a081f90a86144c8f740ab870606bc2a284a50a6a07dc2a081f3076a010c8d1806f071a1d4c3389215242602ac98241af894a0e0c8ea8545035e46740f9854a8aa703bc83541af870647542a9916f0a8a12948fc83c123fe07e48dc80ef035e0fec8354553870647542a284a503ee152e8ff83c123f1151625283b3004200640474543a3820ed48d945418706201c001453f843a41ea29ac53523be0edc907453587760ed48f34533a78a1112296c131026a21fa28bc4bd092d142619a94f489a70a0406f95d687c312fc1f044a58706129480f9027076a40b2252c383094a0ef41e191d4894b0e0c8ef83b923f110fe256835525090e4e24c9456812712dc8a7403d812600f40f6c43f070a0e1c0f6849109aa133426883b51f4e3eac24b41ed870607b439a839283db0e0c0f6439387060e4c1c6443f870a0e0c1c380b1071a134c26781ed0e6a125a058c38309aa13342688f871f06495a055c7c327cd00f628480930d2202c405583c3045a0ed41e0843f0a5a0f041da84fd09de03bc074853f094a07dc0f590a920da482c8cf80910a8200f49038517042e088470392048a2f1d0c2a2866d241112961da83c10a7e03a407785330086146c25281f30a2d12961da83c10a6614fc25285348a7f03d48df8677237514d68d08677233d14ce8bb9170894b0ed42524517a15241b4048821d015a4e0a252c0f501d203bc0fe867721561c3c838443f8162024c05583c1076a08b41e185090706409c8ff81f703e607e4403919d237206be07780e920d61c3c85340ab8162142404980ab035e47e41dc83b7205a483c0fb81f303f2000c8d191c101d202a418a90ac835f024c1c181af01de109c817843f077219dc818443f8cee47f2213c3c5299506be049802b004200641c18027137e0e2ca8a84110b1e067ea5a8e0c8157024c1c184cb0f721c7c92381af087e3b8c79390d31c1a00e404e85170b1e1044055877f0dea067c0018f611246069446d89c504420a648db9017076e07dc8e140b1870602c48f291d323be024c21380ef0949109e1c180b123ca474c8ef8093084e129680e83bf0cee4782213c383016247940748427094a17d421044a5884e0e0c05880f5236241948f2850923c6088425284cb0f721c7c92390d30c3a0e0c83291b123c6088428483331ec253944708e4d124d12962528532884f02c427e84f709de140429a871f0f72109a29ac3330a7d14ce27e84f709de1404471842f1261109e26592ae8163024c1998383084e477429991d7078e406c07780e90162163c70688010df614d429fd4e5138914d61c194b90bea476a058c38320c647748ec83fd016114ce213838323aa19dc8ee44278a12024c1c183bd0776109c81191f101de07cc0fc80e920d2466c8da90a50a8e48ca213c09307760ef41c18533204203a421384290163057c3f980b1030e1b844d74427805600841c28383084e22140a089d10266449a299c0930a1219dc1dd83bd07060e3480f91e703ee07cc0fc8807233246cc289c06f070619c43a991eb23da14649828741252a4e0c286c0ef20cd142604983b30042006404780930a1a0e0c289902d203a40c481283b70a11144e28983b50782409c296d02b0cee40a2289c3832046407c80d83bb0cee4082286c093070622e428687b909960f0c1de83c723ba475433b91d68a1b0e0c38f92470a1a3c9c706809d0b1e1044457450d81260e0c0dd843f23ca474c1df91df0a1319dc817422384463b8a252c6e108eb0bc44ba4417acea3cca1cbc18d031e1bba166c7b90e3e) (ReplayFast.packedGroup 6 0x225c7b589de81630d4490d403d886a045c3fe401990f207e40c08019016221e40fc83930b66157c0f68383070a126420785f70b1e00bc0e5809d0b9200f20f6c1ed003202c443c81f9072616cc24c85f70b1e00bc0e5855f0b92209c424884f102658241a884b324ce1aaa058c0b103db21e40c281f8816300642ee80b110e2261c43c81f90032209c0f68719221e144a0f6c87903f21c749218e1b019a07b2058c0b1092107b61c292f6816322ac43c81f901ca17240f680b108da267c4c5882b10e60fec192941f29ee05a2457c66f0c2122ae2ee801887df10d408a83ef0ec5124643c81f909220392449c15505fd21e643c80190b921784449858110b9224e43c85c90a59221682183fb217d1dde251877690f300643ae85e1122a225c1ac887890ff03343e34879912e0e143e39607019a04cc20f886b8976277a421d1e523fa0ee481847ed866a457a3eac21f20ad1ece3098f6089fb408c27e902a8eff033482a445ba4ce507a01ec15f0efe116ca0f803d101223b438f9682872b03b41ca4719904e234c799896489fb0edc81b4387908600f44fa40198032009c00c838709720e1420f802101ce13440e580ed011513be061928e8033006427b84fd0be2172427783850706037c3f9841f081e103425384bb096e027406080c303f216fc38c889713be23c4427832f02d21c749219039030e03ccae2895a8e3311cc29684c705ea204cb0b87b8803313dc27e85f1070a00640c5c4b70315106e0008234803300640fc84f709fa17c42e4838501be107c253841b02fe1dfc22d852d86ba11ca20dc7b303f100661c387d5097612dc00c83b308dd006627e84f70faa12dc0fc841b0976129c245847b0be20e1c2e4886b0dae0062015c10b013a059200cc1f910d61a2427e84f709de00ac01080190cda19cc43c86a50b82082c0c3814104f602fc119817301ee042c03f887f011a049c8ba935504c20d2429681510e32490c40287ed0d56225a43fc0210032267c4399679294e023a43cc347030d21ae3d984fd09de0d8419d94212aaa17023d9c4c70f6e20144fd8473283e1eca432c34128151f5627b84fd0be20e140c543ab875659b23d9c35110e11576197822102d1116e2ae89fe87c312ac2568896804f009c0fc43cb86761b141bc438781ca07e405585c909fa13dc1c180270be20f841c3899f07a615ec4624387911a507c405872f06ba03940fc83cb070e05e4096966b12f659cc4eb43e181ca07e41e58027070a037c0bf841f097608f43db87b92486201438f845b112e204c43c83e10d55116ea0f89df109e273473c83e185ea539212bc49f0b7d034e0a790c4813f0c9c96140278eba1ecc013888512f5009e9f2875d111a130484b802b0042027c0a0864d09ee0e0c06980270cee0b940f18215a8ea11ba013c0ab004e04cc4c940278056008400c8383004e0f5404687d505c9034e25687b3212e034a04fc64d013e1ecc1c384bd08ca04b484b8215095a034ea2280d2842b2194178887081a712b491a817906b223f204fc7b30982027c19f8186813f034c04f868b09fa13dc277802b0042006401383670c9a1c2c95182a502820f8433982c7058a095c8ba821521b5027e260802b004204fc43f84bf08b619dc23783850706027c1eb445b897e0e141c180ab08b6250ca7c887281a71ecc06983670eba21ac442c2ef12a121fe1c384bd0c961192435c87129f22502069c269250612fc35c802109ee00ac0a0870b251214b4015802102820e0c88d9133225601bc06991430cde450241ec4c1107914b62968949026621aa41ed523030d1fb696587ed069e2502403c33506f11ece01084f700561b2c1b1826902824ba49419289097e315c1c187b310d614b440388930dea21e440994dd022a42fc86290c1217619bc03780d3218d201e01e817f10251ece365928325d2201c1aa87b2900f12b4365836304d251143f6d2cb1cf225223f5c3272ca11f661df901c8faf0db40c347d38266581a3a1c3690e851f46360949e8f9f0c94262927929c91f0e38f94e48eff1dfc40947bd860a53d23d9c35911f11e5e26292791ec11e161b3864d2b02457a3c1c3592bbd1dfe01e88928ebb0e140dec4bf03791d1625f85018be21082252c5b11e3d11d62d78f1e83f3140423a883d03f225d4a6e84a48e030d142d8869e88eb1c04498817f08e91c064f294890a01157e24f855e8c770c049d94543aaba47cc2234501917227943ae85770f061d144ba8543126211bc280890b05de25340e683650f09140628089e50e8a25d43bf875d126227ac193802b00420064013803d24964a8441e861d0eda1c0492395150d2a163c7f2863a8a0327943ae85770f061d144ba854312620a644f5832709fa13dc27785010f2e242c13788e3034a541c1528f510c3a19cc2379051110a27bc45486928f2f1d144ba875d126227942bb87830a860bbc4a681cd06ca11bc3c2c65325451e0e1c194748a870e0c055854313291dfe1a788848eef049c0b9475d8e8a11d2380c38507061c023a2c1f902fe20f2380c4a10182103a252c2ef05e225344988431854a1c3a0fcc1f913d61b5c2528431222d129614d81f913d60cec218893106561294380924d0e3a490c3a2470188621c0488b47458dc253d48af89ef129a527444241f98d2207e23a1c5df04cd10c619a87430e8a)))) (q (q (ReplayFast.packedGroup 6 0xadc15a8fd727d63af210cc389058100ce0008f0b06120c5c719820504320b147eb82b7174a00cc1d5cf4f00023c2c0e38b7d043e087422c41619e5a0f843328fd8806700cc7b8406381ea38cc0318160843319cc7e240639c66018c0008309062e0eac10c93eb058a4a7a1d5c0ff0431018e7198f9500c63dc41d5814f1d7a144c9a88e6e8a2700047858fb30a173d143bc93f688b339bc0b38fd088a30004287850b1e25110671783c71f5d0b06b4982c087ff3d3c7a383bb1e85079610f8fc68393144c7db41a1800207240d08f0e8393087c10e8e72838f000418d83090466059c20d41a18442394a057c04b05cd01be3c487092601016e0378e45038e3f6c02d8fab00023c642878035077e4c8c3e68fcd252a068202dc0011e32071c7ed850f015e016c0378e451fea14dc7d583bf264605340a787cb1dde3b3496e80ff27aa303a0e3cfcd038e19bc7fa41c7803202bc02d80011e3201bc72280350d1e0c5c24786751fe64f9c399877326c63cec0c9854d02da0792057cfab003202bc0c9806f00023c64347831b0d1a0c2418b81c91fb6153428281c70a3e148428e963703e23fcca318fe91eba08d415b821f183d07260378e4507fe07220d0c44103410ffe29c80011e32143c0378e45077e016c991814f0f963b3496e80ff181e112c0a040af859e000478c806f1c8a00d418883171e761144170405b80023c640378e45006a016c16780af07fe3cec228cfab22f21d0494a93e71fe63f3433384412a9a3f6a1ffc05b00023c640378e45006a1a3c34681d103ba3eac08681c71ca23f6a0e3c0011e3201bc18483170a3e1484b1b8ff328c60adc5d240af86220c5c170807b05c5016e0378e4500b601ec0e4405b9f563cec2a3805b1fea000478c806f1c8a00d4346868b1f9a19a47f993e70e661dcc0e393751dde01dc22c8e970cc609542a78fee80b73cec02d80011e3201bc722803505aa4c143a0929527ce3fcc7d580af1e1107260a68eee815f4924a31406f863612241888317091e03d47ae806f00e201d40398e9704c23cec7d58eef05be091c16981c91fea11942288c9880df0004184831109020c5c7e6806f07fe02bc337867505c20b8c16281f305ce4e840228ecd02e601821ffc0011e320adc33a8ff2815f01bc7e6800106120c5c33a8ff3058a02bc9d087dd1d9a4e3c7c340af803219bc7fa868f062e123c0f9816d0efa3cea037c0191f9a000478c80f50d1a0c2434583171fb602bc7d5844107fe19a47c482c51f863e1c1dd806f0096340448e8f3b29d2184433195b5265511060008f19056e19a47f943ff80323f6c7e680af1f56000478c80f506120c5c3348f89058a3f0c7c383bb0096340448e86111d7e4caa057cfdb1f9a000478c80f506120c441bc83171fea19ec99f8f87015e0b8c1ff8f891f550ffe0008f1905620ad47668047262102be99f8f870a6e000478c8f5d06361a34184868907fe3b3402380af056218d4093852501fe3fa411a8eef043e0b5c1788c2e815f000478c80430a1e02bc0d043ff80023c6428792d1015f4a5405741c980022e4c649875303cd01be0008f190a1e1a343458fab00de1ebc7f7854f03921e4c16795b31ddd0f8618883170c6e0b8496c4393822a05921c3c20b089e0d9418e8ed7005e01dc2c7827104690e16189830505850e0e00c80b52c4101a600c80b92539018603480608577006429481fe84e3006415d808a847b005499841f983f208f483983f920cd08f61fe83ff23bd07e6908907b07f647a20e5c26d2ad10396369867a81570a94231409f8c6e3dca049c6d328d1009e1a884ab013d008684387b8803300841c981f90eba009c1388019019a037c1f0823d0f6e490c1c38855088221ca013c393076602ac237801980320e14a6040218032008401380e509aa134426681cb061e1aea013c02700430064049802112f60e0c01081f9030e1bd442e8897069e581c099886a90bb07e475487b7248607e41f0801908420334462438383f20e0c0108385130e12ac26387b710e2490c1ae8e7911a625ba1c1c1f907060f844fd89f5111a0d4419384c7258653e43db826d2ad225421c1c8e707c221741c183b091db0c9c99348e7869a27ec4fa888d064e2386a23932711b7093423948d789721ad2469c4bb08312316010888d210a25ea1c3ce1b02f60d6448a4383a4860e1448a835d083239e425d890680430e0c1478021066e00641c2841d097e12ec0bf888d13f6275c1c394b72b86254245cc35f27bd0f2e1b183ca90eb4284ae091ce89ef0d8413c926c84e3006421041ed817e08ca010c383066e1b84148915f072607e43ae8019070a59741f088490042107421084bb019a59e421481ed10e9008601084f707060cdc370829122be22e4944821706da00648fe91c7243e09c48d248bd8aee183a45cc383066e457c00c84f706c2082c93b918291631b148ad48ab865e539243cc6d71cc121661ae8e78909f0a5ca07482b86765642409c0df04c90e0e4098019070620ac84948498aea183a415c0190745209e112821d238907b626387c70f6e0d7492181ec9027006421080cd070a107425f84a729820e4c0fc817f098e1edc3dc92430e3e07b470d887510263ccc42c471989560cc42afc6f70d29144e0008003043e3d1a20dc31b083512461dd83c720350e4e00c809283db) (q (ReplayFast.packedGroup 6 0x1bd625986048dcf1c743fb8632818f0e6c063840e8c673c9c706809d0b1e3c8a302c35d2486201470d86ab019a172479745fd886a12a422945eb895a4a122f3c4bf07d2178c211424f80a2093c1d385e58a561a9200cc0191cb9175600c962a8b3f00648a8455f803249d22acc0192c5d155e00c943e82130064084453b8032497a29cc01926bd14de00c92ba8a330064ada4515803256da289c0192b31051600c81448a1f0064a9645058032179a270c0190bc9136600c94ee890300647d8445980323892228c01929b5038e00c80e2888300642f5441580324252205c01929050ffe00c910687c300649f843ad8032312a1d5c0191d7d07fe00c81fe82df00640b743a580321f7a188c01927b90bce00c8fd285d700642ea42c180323ed212cc01928c107be00c945483d300642cf41e5803218ca0e4c019276905b600c816c838f0064984412b803204aa0e2c0190a0900b600c802c815f12f432586b480db0a24132405b85aa0b0201ac0011e2a0adc7f84033806a02bc01980e9074900d6019806d006a155c02d800106360c4418b866d0ce60b840e281fd04c207240f28001062e0c2416281c717420bc45da41e586360c441308001062e0c24162868b1de63c7479b8e85056e13545d18bb317222eb41a888da83930c6c18882610002155c0fe831706120b1417086e1177e07247798f37056e2eba0e4c001062e0c2416281c780020b547ac8f151fe23a5415b82471721071624984890d121a2c0b385fd084502be03680330aae000405784e1040102be01a805b038a1a2c5ef868917ba00d402d800106120c5c25584c70f72491c33982c5015d071626a8bd8833b12ac2af406d833a00cc2ab80012d1a081403681c526ca1544b2941c5833a00cc2ab80012d1a0814036849309120c4418b89890081067602d80350d12124c244868b02ce17f420e406d80da0964b29416789aa102a036c16700da594a0b3c0330aae000418d8311040a30240e6873d05e5010e02583a080831c4c17181de807f03fc9df40358086010401f80330002124c184848909020c5c2478f030a1e3e4499187cd252a4b4475c93eb058a3f241d593e7174a067401a803b1c5e39a40f7816703ca3d2a021c04100663db40008f030086143c34686891f223e2499182b107561f3493d86350a4a3f1c8858fae815f2e949ec8bd480835a54019403f806600fc22080330aae000401f820106121a2418b8041058a13647e440418066155c000803f0402016c18883170cca0b845db80af0dc20102057c0330aae000401f820117b501061778bc4807f03d400080330aae07f41848317008200fc039873b0586023c0259691178a0bc45d2403f80820004019855703fa016c1848311062e0b7c01f8bb7075a2f1433282c505d62e9201fc03f00b6010436f8311062e0b7c00080330aae07f402d83090d165a4479481c70a7602bc31b8665058a11442ac87cb0ee607140e483ab17662eb41ab8e6c839300041698ed0838b000418b8309058a2e845bf8bb5038a09bc0f440afad22155c0008309062e19fc9f582c31f960b545d08f03056a3ae2020c03f0dc2016a01fc0330aae000407a81fd015e2f6c188831700820b7c000855703fa1224247803f08ba0c5c025831105be1a34345866309d24e1201fc5570cfe123c244845f038e155c000868f06121a2418b93eb2a6e0b0c01f83ff03920794929403f8d162dfc5c78b8916fa18fc01f40af80b600cc07a80410002155c0fe80af0cca5a441d6c68b17be0c4418b82df176e1224247845f2d322f5a057c311062e00cc07a804105be00042ab81fd06121a2416280af176e136479b82d31dd102beb488032808300042ab81fd06120c5c39d82c3015e01040d096911749010639d848f090202bc000831706120b0c18d84930d1a122434486350a4a08d41738045031210543d38b7d170e2e145c18a1d0716046c7554033808203d401942c185ae3b4a10ccd2b1852165c68640338066016c33b80011e0600cc020805b043207c41d682c10cd63f2c3358fc9062e0c44170800106120b1479482b705aa3372160c0330ce2016a10cc6050cee0eb45ed40418066016cb4686770d1a016c10c867100021a3c18d830900820b0428e82351e96000478181e516fa0eae15b8fc885831a3434780412cbe594a020c0192c26010210cc00106120c5c33882c483d3000477b82b71ead068600081a11e260ae475041a1856e4b8a0c4c00103423bdc72d82251ea505865ba877515e903e66e48aa11a0a56546dc406380ea07cc9d040418ad64e7201fc0011e2a0ad4765403380b60004184831700c600cc0b081fd008203e416180ef1d7a00047858f4f0636124c184848909021a24345848f1cde08cc3d3821d007e30ac6168a390e72052c08a87e51f8a3b8426a81e9184e3f6425584c70f72491c86985190eb103e60208033000205840fe80752b263d3c00c804700023c2c0c4831b092603a40778e91013639bc7d98057012200b401d821d1fa203e407f819b1dc21ccc39b80650e1a1b9c28a837b07da1d6c7b8404180663d3c1f08f710582000478580ef1cde01047d941618066000478583ab1ee208640b08ba5056a3af402395ab011d05861d58f71043200cc0008309062e0b141618047011e01d40b043ab80020c2418b83e12d160eaa1f0c0011e16) (ReplayFast.packedGroup 6 0x205caae803fa98e1c7201ac48304d60c241bc86e1006a564c45d403589fe13c434485bf0066064c00b81970ce219ac2bd82e11136062445088a3034200d401f805a890709ac1848317802e00a40cb8191244a0b0a135c195032e09ac19d831d090600bc2c7948084d709ac32d831711d60ce440b83351192565446e431784d60c5c32d46b193e2165c4d6465b832a007c0cb8e1f06390c5e1ba826b0cb603bc0c883170faa418418bc191044a08848b0426b862e584c135431786f206540cb8375062e0c7232dc02f24c609ac19c8335063e564c32d861d0aee24cc41f95930aee27c4aa986968ce7554c706465bab26196c27f84f10aee16fc499801700520644090811321fe0adc86c465b8aee20fa135c339102a0cd4450818510a622d47b084ad0e3a490c965826b114518d600f8029028118ce0c981972579155e4748775135913de25b84f684d7064c00f8029032e0d7c13585568b371db438f92470c651636a1988348aaf064c0cb86b089ef1b7c26b441b8af619fa068c18101a2180c2ab42679062044c49240d18302061406884f712490346068819308361b2432d82671232218449a8939069e12cc9ae82d5025a04cc48b938b1255099eaca8266883713c428180d10c6a00a400b81210836207442286232205106e2c6891910c2539c38e92432ce624ac20d82d5122d106e1a7841a8b1b03442c6862304cd1636278850301a218d488140d1892a11a423685570b36007c2788017270a140c014843d024e126c3448191030213340c281410c06163407780f501d20344045849707be196c0aa867312562464430843529ce12c4099871d1d361d8a339d55d0e420bc415b879d287a25aa32dc81d05e2208a301c115022e20722cdc91d030a0bc44ae458d8b1a166c87783c321c5166e1dc83bd21c916367fd8ff9076a3ff22abc925030a13de1788966892b1b543c444878aee564a20dc1930e664e2c49c812d2aa10dc63e1872a85a700a400f813f05a50b5617682ef12310b4e0148017070e048418b8193032a065c20d82d3063a0d2417682ef12320d841b188f310c224e409884b3293a42ec39782d506e2202c85e82490d590b4e75282d31d39106e1768387092a207218bc017003e00a40ac838702420c5c09f841b090e218440e81311d32125608a8924890f00a400f8317027e064c0c88487056a3b3c1698ef0890f3a8c1698e98883700a400f8317027e005c0ac838702420c3c0c8881f122e044c74f8e9905e20adc0a6893f1d8e3ad470786730c050c5e1878193003e00a40cb8316870f005c0148197032252f213bc277070d0e560ac8689068e498a18bc2df04d7571c1704267926a0bc44be423186ca09aa0aec59d02ba1aec23d848724fa0c142c6415d86020c3493e847f0b19048e32d87a681c30734951404d82b60574016839528bd006600c848b092a166c18c401982460d84105833524c6493c070804d003107fe0ff9007029e430a0ffc14b029a3ff2026c361066a013407082310592082c8b6852501ce013e13381ff04c1006691d81b3009e0062070c123000a0d84927820b066a496c11981b1062e155c0709524862f0cd4105823306c2048c977852922da498c28292bf00f213da026c20b02460cd41b0804d26260c6418e404d86c2048c02682a72685048e1b0833506f205fc469831700020b14347831b0d1259a433986710cca048c20d87030465048e18b800105860b14347831b0d1254dc46d81892a9e4d4407780e702464f7c102801d2a49236e01983b3047e3d2c9798fc491a70c5c00093f2918b12ec9924897854a4fd23cbc4ad0f2d223634287608e4704541c9838b0e461c843c8879d080611dc22243eb869a09bcac442138e56047e38f94e68213084c80940b9977e05fc69d8109193a0d3405c81811ad22314672833f165e12b426387c10dfa0fac6b784a302e6047ca8d8c3705164c4c3178f50823f231467280b9067e0fac6b784a302e6047408f817f1a7606046b48b2f021232741a687c7019a09b41378c3724b622340e343eb82fe34ec0c08d69017223146728b2f095a131c3e086fd0f72491c0848c9d2b764a842c7826f085e30da084cbbf02fe34ec0c08d69165e0d3c05c83eb129e225c00a801d118a3394084812d2c0d23160bf82f11a75225e14080b907d6037c4a78897005a021c07b48978502037c05c888d810603da05cc0b902fe34ec59781811ad202fc61b8323264d02e613681811ad22cbc256817f1a7602fc61b826f193a2efc05c80c11aa6131c0bf8d3b02d6253c3dc92470eea0bc46b78ce528fa006438748738b2e1f72438d493084204b42e4944e90d711ac996412b82561ae242ec023003a175232ac65b0caa071242ac4b70fbf117c23e84d68fbb0c9c916836e8ee750f43b98e788f9b192c31385e90f4d111e9e284468f970e2c6ad47af8216489a3d3c4bd0d691e4e251943b1e221ce4af1478989364e523bec4b909361ae409586ba8a87046c2a14779826611523b9c79d0e5917a62f485e30389142e1e1850a80df151c0378c0e8ebb0b5c16991948eb7447c16a91148eb31a8423d84830d72498c1d64741a58e4cb239dc3410c5e551a179c4f3054a13d427482f28e730d14ad1843b24fa16940e2412b8a9e49f42c1812a8e67193475d47138a924dca33cc46d0aea19e2386c6df1179))) (q (ReplayFast.packedGroup 6 0xb4e1b186cb04d10ace1a7961e84ef064cae942458d861df2120c34510310346061947a815b1d4c27f84f9032606540cb819104da09dc12083372c8a08cc2c7802f048a02b42d882b50be20d7c1b980d101ce09b413590b7048e46ba068c33704da06540c888f703da0b4a056c33704da06540c88233017e03440564245832a065c34583630639034619b8386815b03441368337048a02b2068c26d032a064419b8233013a59142c78e3d103a0cb405686950fee490c19b86e101a2457c41c881f0c66203a120c753032a064413682412c8a48ec1a283430c6a06244be82d51045090613b8753032a0644136838d04820c0411982b301de584c45d42b384da06540c88233013a163c2d88195032209b40f6858d1c7a0912120c26d0b1e00bc0ca8197056a090415942b58d125682159c26d032206540f680ad067a0bc431a42418b1e06540c8826d0b6207b42c68241121e38f4706809d100208cc37d833d090618d2120c5b104da06440ca81ed0482091624388be84830d342d8858d064a05542c7819303221a1470687f710021bec2808ee30c6a0acc15a875f048209148aa85f522a50e362c78753071a0274339897d1c7a02fc41146738b6225da1c6c58f0ea606540c8826d04660d141a1833d12fa208c339891884ef09dc3a98193032a06441368747066e20b41c64747832206540f6882310da20d43a3897c906b1ebc0c3474783260644acd88090e56180c4c1811112ed0b56aca896684ef1d4c1368191032a07b441a8191032a07b41b681972c260234019874705aa09dc1a28188906b0bc43a388a090630da418e482d81ce08ca0f6c34303d91d4e3a9889a8eff064c0ca826304c217243bf47299c360934a0f47038e52550a056c4ff09e206540c882330e06591201dc03b015a4b5a40bc323064a205a40cc5b12c8908ee0ca819104751f5619293e28f870d441a689128f5f5034068423183260654118423b8b7608ea3adc28b117518ee00f86e48c6b24640c4c58d03120bc409f92370e3e1ee426384ad10c1062600f858d13ce24b4aca89ba803f007c234858d01a20e1c19e81890faa0c9431d863506dd18ee1368025117d06262c680d1070e0cf418082b1003e06440c482690f5e23bc3ad826d004a18ea3d7c58d003e03441c38301067a1f0c0c4c36d01a21b7c36481890f5d1f0e20b80d1096a064413487c30eb609b40128e8311591f0e74187c28fab0d3c44747c39362105c47747af83221d6c4fb478984da0dba31dc8a11136140619e8788803f007c36484b9283618ec3d786b90c6e140444489d30ef227023d7c3010f5d18ee00f86c90c761ebe1c380d08ebb10d42a146358eda1c7ca7389c6803f03441c3833d003e1d744ec88eb095e0bbc45f89530c6a18dc1a880250d5209b491c475d803e03441c3833d0b1a06443ad826d004a0bbc429875d114506260c9819504da092c0c4475bac66540430e876d0f5e0b2200fc0d1070e0c040c9801f0052065c177875b12ad1e260cb81910eef0b1407882c28ebb12cc1a883250326065ca6c875d060218dca59475d8326065c0c882e505c204b4180817905861cac085955a8eb7050416f4635832618d4172475384da0092338c4b928491636422883f0fae1b7c3a9880f069e19c42c6884a8ce3203c1a78499064e13c400b84b309ee1814236876b270a0dbc94780c30ce11d4e0688195032220b4407875310961d6c40c88a90eea56ec40b858f052648ea3adc19305de207c1b294d88ea7064c2a282ef103d163641891650b1a18dc3bc4747867a0e1a358c6df1d0519c613680251029196e33895928c6712b496546039c3654e4a0f4501869e0d2c43344839ec22062133c5770c1504fe301826682230da40c981950221016e2518746804b564c2bb8035004a253c1778976804b564c012866b0aee19c4b0980ef006a064c00b8029032e064417083012cc20d9c06886e50eee061a012d5930af615dcb098035032606540c880e900b600940c48261089e598416a4025ab26584c2bb857b00b600d427f84f1004a16fc2e08f11093e219409f4025ab26584c2bb857b00b600d400b801f00520644012865b0a020b542ea964e85ab0b542414501ab2619bcb0980e90aee13fc27c8193032e0b8431983670a01196eac996130aee15ec02d80ef006a19f432d875311a9196eac9857b09e2005c9c295930aee10448e486b1092a0c5e788818680b703a4077803509fe13c40c98017032a065c33a866700b60c5c1c3862f060216fc9c2826105c210440c4865b0d62472232dc8cf05de233218bc035027f03440c3405b81d203bc01a8193032a007c014819703020c5c180833f04c20b840c4813f00b6120e48b82f1127d0c5e18b803512660bc44bb431789fe13c431785bf1f3623a44f889e1132e26b421495f51111062648688e904de25da02dc75d0eb500d602d803506020c5a02dc03500b621841af82ed10cd016e02d803506c624e41af82ed12ad016e01a805b06c2120a02dc65b0e3e00d41af878902fe1c7c3438157006a0d2402d81892bba24920c4c189115620723c4c917128a55740bf881e8cb712cc01a834903262024395817b019a0d24355837304d5120e479835f06c20bb447b426b8b9221d41268249213d062615081570d0e56b4395949c80b700d41af836311de232442b88cd11ba) (q (ReplayFast.packedGroup 6 0x95e00b85048483005c270423b802e1362118c0170901089600b845883df005c20a40e3802e038a0f4c0170815079600b83fe8393005c1f041c5802e0eb20cbc0170755065600b83108327005c1754191802e0b020c4c01704b105b600b81ee827f005c0f44111802e0792067c017039102b600b816c80cf005c0e2402d802e00b201ac58f27d900a62ba9384804b127cac5401f893a13da00bc0cf006a019c00f8025002e06540148191022202b492d823302420d1431a813f00ce0644ae590e0827f007c0ca8067004a02b492d80cf0222064411983450c6a005c0148121006a196c09f818921be25f43118966815b019c056801e8223007c0338193032210ac11240cf80ce007c0128195032207b2056c193032210aa01ac067003e009410b80ac803f019c00f80cf114a00d412088ba819f007c4298067032e0db406788c1022202b41378217113e22ec3bf83652bfa1b4c39d411190a6033c46084b3003e08c41a7806703260dbc3b59243100a386c30186ab019a227c13586d31175033e00f823110a60d3c033819302220dbc3b592430f5e1afc06788b5232e228c91a82db2072474432588b28223019c056826f113e044445d423180ce06540c88323064a226c0f68814819f0d9c067401f803e060445f8853047622941a780670462226c45d825704de227c08888c110b61dfa12bc853117e08ec45288ed1169007e11d88a5003e061a11dc8bf00ce06540c88035044a0cdc04e82350b1e05fc71e881484630c9c0338191042e02b43ee836f0b1e1db4b22959b06862052112c067032a06449c38034819f414432682768123029c9b58f3280cf13fc27880cf046203d407980ed04760a2c12b806701221702033c191082208944d684110322219c411806707fa0fe48344067a16a40ec84091f500ce142a12bc4f1002e0e9c11d80cf01da0a0427f84f90e8a4c92048c257251900ee048803a844b41dc00190af23ca4874048851b044a1b7401d423b819e22ea118c37701e6140c2ab849f07c6033c9e88231114a0a0411d85570a06127c9e880cf04b508c62818557093e4f44067823104b70c3c0768488846308c414085570a06127c9e883e3019e08ee07686890d36498c245839509fe13e421185f10d86061a118c5570a0608ec067826d0326065414e889b01be237419188c106a20dbc3b582312b0a214a118c0df11ba23041a885030aae08ec44d832304da0dbc3b5880509fe13e412d83650462158445194b7116508ee061823a8aaf033c3ad85570a06033c27f84f10b7e1d5c300828101be237431d88a48c03155c067829d0a0613c427f80cf0b7e03d407986008eaf0304a4a460189e2005c20893850af6589a2abc0cf052a22ea281c377019e1d6c06787570a0618043e1855712ed18060c086e48aaf1d5cb0080cf04da1ffc1b7876d248e155c4f84503819e1d6c3ab80cf102e180400f86e50f86140a300c26d114a1e241408600902f1d5c067826d09821b943e189ad12ee1ffc41f958911d11d5e35f87568f87037c46e4757819e20e43ab80f50f86212c1ca8817114a0a7442dc36505de228a40bc193032252b23e1c0cf1072216c136887b12ee205c3e1836e90f723a44d6876d0e3e3ccc41f485b84da0a04aff48398eae06540c88345272d1d5e27f84f10eb61702244c4ff09f21084992825b091212fc25b875724c5208e0c9887a8fff0d341a7885a8f13233c41180a712c1180647d88cf12fa258410483310b2e1ffc3ba450389fe13e4278850312e2238c4d4890907d620e2067c2990526226c07680cf0f121dac3b68601248e230436088db117e1dd4456478985320a6c452829311360c8c144889f069a1e22300c2990512227c149889b04120a6c452834d0d0e0c8c42981570ebe201492181932a52233445140cf8532214c14d88a50512227c1a68293113603b41368193032203d4079951b0ed6490c402888111b2230470d80cf04aa40548aa91a520b2089470491ad0c0246a246cc85327660d9c4519039286622ca440c88109e2064c00b8191235e464c90f9083216e40f4a0f80670a1623048fb88db074d22062e485dd283e230243dd1ad234a416411283fd11b1219e001905707fa4642118c3e31e5e08c47cf888110ce21ec31f966291bb064c0ca83692999236e2ee946a919b201492184b3119a05e246ac12d2a21234e92188052a8623369538ef891931b5c19d81449163127c35248a18c1e160c30841af8dbe06ba447c6d521ad22262bb828310eb080c02481fc90db06440168211038e4c840f1400f80ca024400748618556508a42ec647055a0b8a42bc27d24c1212e1a39656908b0124958431982b6072418c4835976628d46008bfb105b4d047b04827a2d2104240fc2f1174d2076066812d2925206619292c2901f209c82e46798dbe19e2063c4a1018d1e163658784884f0f04213448786ca121a068c29301a108ee1a2823a82bb1b040ae477d8be649ba3a9c01510b90f461af92a280c70f44031417d896605f218dc30d06351d2e05c8a7e8e671b2439947478d1251e2339c15b0e9519561a195c88b1b0cfc826450f86ca143a2afd60d2c851406240855e890f0a04af04451852e563a20ac36708a10c6e18d8414890712f432a86b8871b0cec1b1812a870f0ab430d412b8d8a04ac4584373897654fa16ac6c128d1) (ReplayFast.packedGroup 6 0x175c0574559803e20ec2f484ab0ab220422f4c84d029220dca1988408aaf12b42ab45598d0e108a2abc1570a1f0dfc1c086850f29108e1c0837f02ae1e521e6c37b07020dfc7c28f810f2905260a483cd026621da1e6c3cd029221dc1be83810952114c3d4873102ae05e417e8558825712fc095438d897e0e32127c3470946093c02d80550f6a0e9c293884a829305241e6c01f0a1e220a0a4c42306f60df42ab8f5f0846155c225801f06fa05242378f8c8293108c2ab84af06fa0f34263837b07020df43db87b90f461e6c229814908890f367c683cd1c45155e257868707020dfc3ca4515a9d6222a211c50f1022108c28a8895003e0e041be888309520fe473588630f6e1e8c229812d026a1c2c4344515803e0dec1c0837d13d227f425484c70f6e1ee43d1879b08a611140968135022e255438589368847108c44a84a906f60e041be86bf1e2250ec30e852508861e643d18453026a07bc4344423803e220a122c17f12e5007e0c2801e82e304b4ac0401f8a2a05c400f896d06f60e041228825022a11143cc87a124861c9c92682f51cf221ba122c171003e25b443784230aae2614122897e8a2b007c0c2896882e311a40b8440387020dfc82488aa82e3007c0c28171030220920b8c01f030a05c44c28969003e0dec1c08115088a1e843938ee70ab625fa0b8c01f030a0e041bf86870a2a258c0b88185003e14544b1868706f60e041bf8181104a21bc0aa84b30eca1d8c3c8871d0802100c7998f610b1e0274468891b085e229a0b8c979030220942f4886f09661d8c38e87f71e662344887897f066605c228ac01f030a0dec1c08181104a21bc259860512d21e6428a45e982aa055c408455987020df42f4441b8dea1b9a00fc181003e156420d882e8ab3060424c863b0ab206bc32d45598ab226dc30986dc826f12c409b46a58c1a189c0c94635a712202227bc49b09ed106e30989a0803f060432d801f0d861b3425c85dd2bf6135a1fcc37b07024f6431192e087931c74a72401f8d661ca400f88770d4a12cc0ab83f9131a1a1c1bd838106fa0dfc19287630ec21c743c587f70e56591c7998e1b013a237c066910f0526272407b807f29360f2200fc729003e0e041bd868706fe18d40ab84b30ec61e64221861d0ec21cac38e86df06a21b0c23c836d0c2604c420d88210ca619f200fc6c3003d1ca64e587290c262132394c49d13f21b0c27b46dd8ab220da361c18108d21b0c4db8613106d1b0e0c085590c691ace0c0865a8d4b0604419465b8cb6210234dc78d0889196e30989c28c030cfc9d24559896218021fcc55907f218ee0c0863590ee2044309c37b0702180e08a83af29cd047ea80811f0ed917a627c87a508a515660c2886f07f30fe436a83f90936144e2369394884712cc1ae85591cf1106e73c896d29ce20da1fcc3f90bd2106c23685130c06155c4ee89b7106e12e477384d70e3a11fc9219283120a1ccc1ac8947026205d406684230bba27522abc4b102ae0e041bf888d0aad180e342849d0306135c25384b913ba2614099834f08f117a61fc841b08da144c342815707020dfc25985e9026626dc3b1871d1dce20dc24e93948bd312cc1ae85130d0a11e21fcc41b08da144c34284b509ae11f4b35812d07f20d74259847887f311b420d83f9096a135c3f980cd08fa59ac096932d093a144c4e5884d1dce194c38e895924860d540ba43f9896a135c3f9847d265a11fca6085e30d6603a41fc83d50a420f6a23cc15707020dfc23c873102f1144e20d846d0a1e276c25a84d708fa11fc24e89c9108e04540c2897f069e48dc38e880529824cb429c85c90c6e27f425986ac8a1f12c428785130f49106e20d86c913fa12cc2f489db0dc625fc300c5592ce517a620d86c913fa11b4259835d0b0b21c4066817b1e7a1cbc31b880b29ae4dea2acc72d0df2143a20dc6e30d92156425984b113ba0604426846d130a272c08a82ef26de2564461861d0ca6106a2acc6c90ab2060436f88408ab31a140ab838106fe0ccc3b187610e3a1fdc3958ee31ec21a4c965861d0ab2052caa18179069e26122acc10b0296550c49d873512b1155e3d2850e8a73192c996453789721b2426b451987020df409bc13708a61ea439890388a2b045422242458962143c3d48731068e09141a48e788a2712c428787a90e62055c27c82fd1cf1143e1c0837d0266114a285c33525fd14161a0862f28fd140e0b595bd024d140625f948a84c70d940e682630626516a1e2c3c523e20ee490543c5878a0efc8ee41af88d206ba27fd243100a1ca213ec20b04fa064ca25937c83cf0a340d281e689f30dfc1c0876089e30d94a144471a7b21ff440084712c3913861a180bf10ad136624d86a4891741d440743cf80960f3c955427f86ca09fca144489895612b45b24483a62e05a2240c6131dcd04ae1b1833b093e04aa22cc6c911ad10ae25b933a882b10540898117152d1056533811519f9102e0f5884487ff14942c28066802f005c4644319802e0c62095c01702550e3600b838c87f3005c24143e1802e17a21d6c0170e710eae00b8792872b005c3e64245802e0912179c01705e501a600b80688707005c1c14311802e1402175c0170ab10b6e00b85388583005c3a3429d802e14da13bc0170a3109ae00b851484b7005c2894145802e051212cc0170a1d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xbc46744471822e11c21e2c3c509f91eae9ec8d928f5310dc30d47a5a99e14c432785d9278d14c60ca83110ada14c23d0cd8b1b064f6467645cf8a7a56eca4782ef0b22187c2e7479f864e59623ccc46b01011e565bc84a516ed1e4e2ef92988d33069492d82370d324b6a3c8c5d90c1d049e00e8011024d1e362a48264856b0564105850302020ad213ec6d3068a16c4380843b0c4e09f230cc3e30c3208ea0aec5dd27664594724815d0602190c0e2816d2b9d120e19284828f17074c18847898262353a324c325064229aa120c6bf08760eb4ad182410c9249723bfc6bf07591dde2db85a500cd1d963178fce82d30cac0b446b389da45f2094c67d02521a0a2e7c6b30b9d1bc637884e68eb71c7c91f47598dbe53ca3a3c2ef18651d1628886250e771f9438b47398d1a4a9239ac351069e2db2007c6410f5a1c5a003c007001d070e00381c289cf001c2734729800e1f1238bc0070f551ba600386e88de3001c3784715869e0d34583470985de358a28ac6110b1e065c28a46dd9e464d6494746d188da53f217ec33705f91b0e08981151a251ae631195a88d6b18a431882308d530d54098869f822a4d7232dc46d0a6d191636693b28c770bc45d5401984f20062309cd1f1ec22ada302cab70c034b7c38f8ee71bc515663708291100d139636384e48aaf55a43db4533917259c41e841e78aee079c34045198b2e024228ad56f0d2d089635f843b0d72190c112450f867a06941528776806b067401a847289f30a94b2444e5a2ca17743218e49032a0c442b6860689c71b4494144df86ba1a1c0ab9243100a54a43af44db866a0a9477a837e898718bc36b952688f30a94a2d443d8e3a1fdc2ae8e0c884718dc45c4403861a118a1ffc30108c50dfe39588091df2550c1bec637025a22e217ec29102731b848af40ab86be02aa00fc71d0f6e1fdc793949b0991001e0038139003d0b5e16b806682730bf409c851485fb04e41bf88948273001c09c84ad06fa100c30284c70d0a0bf43db87b92c0e490c38f812d07fe25fc0998f612596276c49b89550cbe22e2201c37d027212b41bf800702aa143c4fe401f82be007c0c3437d86fa04e4256837f000e057c00f8605098e0be43dc871f030e0b4ca7289ca87ff001c0af801f0fad0e061a28e31073e5834295869e86fb04e430282fd0fa60dfc1be89dd0d7e3ea21bfc139000e0e041bf868702aa12ac3ca43f98ca622e21d1c67b0ada0e1c033437b855a3d2217dc6a108fa14e20a9c68902a639841a0862f08fa11ec2d4859d0eb20714185861b0d6a175c0b642f78c9e19140334139803e26f409c89730c26001a0a4c09d2b0504e600f89bd000e007c09c89ed0d0e05540a4871d110612cc1ae84031dce11e447289e902620a3cae2894a8293007c09c89ed0aae220a09cc01f029227a435f8139003e196c4e788830962146216bc437256d0ae62e8815c8293007c4418149096218ea0a4c007003e05244b9837f07021a140aa87630e3a3b8c1a787f70ed60ccca47869506de187415c858f04da157449788e51c9a22da0a4c0070d0a055400f838106fe0b4c4e7888309621d84395801f05a6273c36593e5029109161f194c0818f12840ac83e309762314063849701b2037421c802c829340e44a54145868602fc0b94139a7ca252a040c6ab0d52172431b937a80bf0d1c35f80af028a06242c183aa801b12fc251868902b21afc788943b1c92189c31683ff07c20e5424b843d02060e8c02d400bab720f4c1cc8230800f05242ac805f048a001c0bf800b0d0e1814437838106f612ac26387b90f36110c30e868705ae042c1fc860505de218c3008868801725a41c0837f0d0e12ac3ca82f7098e1ee4923869305f639b427284df09b60bc417787e70c49001e2ac817f00be091400384ab0d0e108c448400780be091425585590292138c08584f9000e0b5c06095831385001e08584ab0d0e0dec1c0837f000e002c26187b70f721d8c3c784010b1e212c3da8f64800f042c255800700170b5c4d04007885212ac343842309ca0034005800709be131c2b287bb05de1c6c32087ef0e121c5c040813902a113e6271810b00be091425582d712d1138e2ac84e300be09142ac84ab0d0e0dec1c0837d06fe093c7af879489c70d1c3bd42d786f60e0429984c6848b017c2ac814905ae007c4f1801f291224bc178824485af007c4f4817f003e25cc441832706a2155c3b5836f0966055c34384e509be138c27c847910121cac9ed86ab1c360b5c38a86b38fb619022abc4b302ae1a1c1c0837f0ec50f36079860b0d32183a1c6c4a30719017e2ac814900be0f342ab89db286627ca2abc01f0aae18ee31d89ce8cb7007c31d45578aae21f4a19888a8c7750cc4f143cd8292156402f83cd13f918161c0837f02ae12b43ca43cd803e27b42ab889480bf017c1e686bf136622541a389cb003e27b4256837b0702131c3dc879b088a042c3bd43cd80be50ec1e689b30b5e27e21e6c34700be0f344d282d513a90f36788863b2875017e302805f0d7e27e202fc60507da0d1c251801f28763c4402f89f90c7621f44e784ad079918ee29283948c0b0fb400f837b07020dfc78f948703121b4c2c7824f0c3a18ec221879f0f22100430289cf0bd227b231dc9b70bd2272a302c4290c0a39244ee46058bd22674235944c8bd3) (ReplayFast.packedGroup 6 0x234496587b90e3e57dc06688c31a5a1eac25d862f1e224b1c43147ab946a29343b28a828f2b1e5425584c90f721f0438f86fd11a20bc43d587eb16322b94a7384a5140d1faea42948915de539c50147ab95ea2b7458f828b034a18bc5b092db29ce07b450b47958d222d9426587b90f821c7c37e94e711a2286c3ca8af888ef033409693c6849f11dc12782c123f613243db92432a8604b41ad87a78dfe033473286371f261d9e2e493c688ef093c1ad8f930b920b048fd84c90f6e20143dc879b0e3e2cdc59f8799166a0eac5a08821058247ec59b910515d2510414984c1299e211c03e8187074a21dc04743ab96720e2c1d58b1311ee045ca43861d08910eaea4294892c45093e16091fb09921ee492387b724862d0c6c683590dfe4b2c0bc80cd1a7e04b41278dab220a31246d483ab19f24f646cb43ab8ca6118442b424f8ca604b42308d811b1a36a436988bb1b2e208c1c5824f23c90b061608477095a0d3c1d5876709921edc3dc9243248e05e40968e8905e21e9c3f583272b761a4c136858f0c3a1eac64a870b19051eae17887a7220a1eac828870b0d8e322a3d5c8e3181639345c947a7993e1c2c646479798b62f9c7268d0c8ecf0eac1608477286612b426487c1069e0bc43db92431d1205e4096864b2bee055c3cb83670e1634ac34287eb064e090c3b387a1853e0b8a3cbc4c90f821bf43dc88e90e96236c672478f819a108223bc47728662d5a357c2ef165111de23b9433161511de16083ab286611da351c34d10e511de1a6847716ea21cc57a447788ee2dd426592c1254111de1368b7515ba0c9c26587b9248e56ec34982f10b1e18747268b1e87570eac091c4c10bba0ae436084bd0f4e048caea43ab89821afc47c8e490bc60eac0c3443f85de2cba160c4bd05822bfc25684c90f6e490c9658c910d4617746564401825a1c2a160c2c1087e52844568359095a13243db87b92486491c0bc812d0e161e842008da7220a3112200c12d0cbe118438584ad09921ee4923879b0f1e528445184010f5633d2200c70b06ce197c8288cf71b2a1e5c08b838b152211141a180bf08ee10cc200858f27160b8c3578313051608e2456d4a1167d10fe48088ad019a10fc2ee8420920f34f43ba8c2e920b4b2c6994901a8662cfa47ec0f7017e061a47dc4ad09921ee438f87b724860e4ca7280a505ea1bfc0bc812f000d0b0641884bd098223ec2ee86c105724ecc8b2812382460c04160818691f72cfc21fcd3b026210fa47cc6bf015d23de5058f61162523a646888e891e70bbc67242cb8596163c7de48f1a15e469412391c68a63533c295853091df0bbc64b48eb85de2a0a474c2ef186d239e2d8829311cb1b4c306487384de21ca471c2f105de31f246fc33d0a152376177874a91b70cf41a68325258a0bbc136850b1add2366136850a8f9f0bbc52844c58f9e0a4c38085b1290a4b2430e84c50f721c7c3cd88d9105f0c9441748d9956629cc55081172b2d20be7b0882e8f9f2b143e78df091a30d3446848d79e66539c60848d184de546a467c3eb29ce319a464d4e71ec23212461d4e71be1230608a8cee917f036416d48bb9cc2533c43285a904621cfa45bc0cf047122d645996608cff224433f48b3a99e18c403348ad8dfe57dcaf748a785b6016a452c1ad0461228e6bb8d7f08e233aa3adc2492349142e923875a821b0cdc152850b282e071c09e810d27bd21de0248047070a52aa357c1df09761a8c2a893650d5d1d6e8c7875a8ad315a445147498e9221da451c64f0aa908d68088efd046921de25d84210fe64b1c43b456f8ade019a44fc5830a9217cc2f846af897a1abc23245178d16145a28ec51d2ac5226e25e86a2912b2d6ca7c8d5490c3301c77a8a34870f10dc1c34659827621821f4c4bb0842107c9c083e911290e1e32c8386912b153c983403188fa11ec018489187a60f6c02594008a970cb4537427984f2082c19b91cd0a95222e98c965e9107056c94947bf8f7e08da440c1a525b6496a0f0c4bb08d615d430786112b7217640ca41dfa80e488c0ef81e12931216e26587b72486216c25692cb18fa325c2388c9e90b7216c582487d962a2d1c2388b4e8a8326442a0487ba6b24a3243bc5890be121be09683f890d308e4294823290cf075c09e938a8927124ca60486388ca19b422e485b961a11c457d48578a561e92429c7b90e3e2a3c6c98ee71b4d0b3616684c68e1f18bca95870e909b0f4c02583da908f183c30688458ac60652420c80f01c520fe118933a90770a34a794839a6664b3a2afc7771cc114ae1cf852b0abd20de1a8834b166520ce2dc914a85d7127c1754831897a1afca0d482fa9ca346a412cd77150a5574675400b88d6002a411ccf90f662a4a005c4bb0aea002c122482196262ce42388b40902f2d94591847116f1205692188051023386ca33941e901f056ca9047ff87c6107474983e08ffb14841d346618d16082c418416b8f920e9c164816b0cc11fbe11c823700a6071a3f3c5dd2bf51bfe25686fe8fcb4b1c23247db827a04ec01647d986a23ab43db47d788fa4d32330c1b325b64da2174c2a505d116e62dc85a700cd0436330865902191f363178f008f8b103c71a84128f8743dc0a5913a8f6b0d0c758855e8f5f199416342bd80020af23d6d02f084e1f648e945718ad215c403344fd85de)) (q (ReplayFast.packedGroup 6 0x17a665094f9161d093e58581eba9f232720b5c2d300ed048e6a394f9169901de888824f024601dc0f5879902d6112c75484731cda1ee43e0853d248e1bf417885e9004e523cadd82ef0a2218542bf86410fd24eb4394937704de240a2f4ccc11a1e23446ee8c5d074a2fa20b5c7991bc2330c6ef8b5b064e12b499384c7288e581c13782f10f7203340968c5f1a22491c0b545e38ed23aa20f5c12300ee07aca198b57062e0bc4b03812d0e163432010c14b00410b062bb8476849f093c16045cf85de0bc466f452b8da61d9a15fc5f9111501de1f68076857b0afc15e4225897e0892293c6df0da10f4e1a7883684fb521413e415d8d8205720a9c6bf02a50dee36385e8861f191c1bd40e186ca0382179c36505e5070e28881c2809b0c3c02642c180ee048c16087991bbe149c5ab431785de354a160c4c10d7e0b0418b41eb869a0d3c581407783d6048c03b83d30e9214ac21494330fca112c2f18b01197232cc262924708e6173c2b245e388523aa43e086fd11a2178c575925911c1178e75482f10f72491c23985cb0b9a159422585e30c3e23841938d03074a2f7230fc87d074a187a2f1cea90f7211cc2e4925111c2218c43e452ba8661f942148dc919761a8c62a943316a214e4a2396070a56178a3a4c12303d601dc1e994330fca10a436987670a720bc464084731d5217243e086fd05e223444738c1e8a730bc468244018bb2193c9bd43d388521ed45a68cb707a63714193840111c2371a200c42905de351c1789607080234021e9c3d31b8e149ea23960708e610bc2b243d390620bbc6a34077824611ac03b87e50e920f4ca23881d2c0d0f4e235922f0fca0f4c255853887a7023457040eb88d615d41e9884d074e149c448922f0da61a7430880eb0fe51d263f2846b0e8203343e3846b16ee12ac040961d10151d0621087490a9e1d023f2c34d06a20d3c58747b5869a0d3c58547a5864e0c945544799869a0d446614477864e214401341238246329459b83591b1250cc6c6872508e61f1cb03842f8c6e172423b412383d610bc09184291afe35f459a8ca306b2131492381bb0eea2a1461e88a30f6a1f1cb0385e3819a04b43d244c5895a4b7a217c42f00ee11ac91785e323f611ac26394f90f6e03a426287410ca634fa2f1d1fb15fe2d0c1ad8539898e4ad43cc442f80ee10ba21cc33f05b6039c0b94077897611acadc864b0a7211849c087410872530403b85e30ae2213406c802c898b0d7426247cf96821e9ea7c8d3c8f3f044c9ae479589761f92091c123049f444436981890ac6176412784208ecf533c73088650b5211fc11894c08de3033445d44c58976490c402817b02f203340968421258e1724a5484648247362409181eb085235f4217ccad167e0d6421740319cc22194018931f2bf510be6d482fb88d621fc4384123824607ac35f8269060236242148d7d058211ac17d43959e663122160c62d0729093e076860e83d70b040f5824f098a1bc42178767220218dcb2a85c9069e12b426487b7248621ca3b3c4ad09920bc43db924325961ee49238cc31942323c66c82a5220a523c60c861d1ea22e7a217cb03161e2c3425584c9220a1ee45719247017e56ec178858f15f610bc56546f18de212b41a784c90f6e1ee4921871f248e05e4178879514c2295c52787cf220a523c1528a370c3a3d4450f46f196062c3c5868a05095644143cf82f109922b8c1368afb10461ee2262c24f03d60b04262911105e21bc464796550b920d3c25684c905e21edc92192cb18fa194c43946f1869e12b426487b7248605e4afb812d019a52243b38cd6898b093c0f582c116062c3c25584c90f721c7c1788afb098a2814a448b0a898b0bc457d88d705de2bf43b28aca8143434c30a8f271c1a029405085910b2a1bc2127c1eb15fe0b04658835d23f613243db924302f204b43d341eb849e0d3426281eb0956595488084c90b92172c2e686370f6e1f0492186fd11a2205c439d5f708ee05e240bc4ab09920bc43dc92472caa172440b887316422b3457295bb0aee0a4cb124873895613243dc92472202112c439861f0aee0e9457b83270f3e214613680348c3f2b5456f8ad710a256eca4782ef0c3e16540074873895613243dc92472caa1724431960915ee2b24b2c95bb0aee09b4b124863a48e0a4c4118a01143215dcb1295ba90470cf438f94e70a162d8a40bcb75163e2bd456e95bb291e069414593a283d71314127834d0582208c40b84ad2bee132406687b70f721f04921871f248e1bf4965817911a20bc4096879510ae218c6978bb3185a33a4add828d017e4e2c2c780f703d608da431d4cf02d630ec63d8b8f0ca60a64add948f0aee4f7c2c7861d0c162294b30416b874a301cadd948f0f4a163c30e960502d5215e5638a35149a2a0c539948f034a0a9419e94d4902f2de45ad86a315f2444440b83a515c1208e1a68b77095a13243db87b90f82490c38f92470dfa05e44688795158a31e41788d2d017e381460295bb0fd7163c2174795829648da262c24f069a0b043ca84ad2bee132406687b7248605e409684c50ecf440431b87672ca9131612782c10f2a12b426487c10dfa0bc446887b90e3e1fac36988231a2230b425284c490472344a42948918be233c52647eb849e0d341608795095a13243db924302f204b43e086fd05e2) (q (ReplayFast.packedGroup 6 0x4360bf8a9e81fb0cc42cb819c81d700e4214807701fa03ac65b8b0b021a048e1698cd6821b0d7417d40eb81fa00e42148077053603aca758c1919761b840f040eb80ee0a6c07e8039085200c4370810d01d6305c0f08cb8821b2b8c0f08b0081d701dc1ae80ea81fb00e4214803100ee03f4169810d1b8e3814235874116ee0334256835902f61cac0dd817f1589043607e8081807210a4018807706b602046e282fb16e902061ad84ab085204345a6846b010220240dd8798821b0d6c21484c5037605fc17d8a9c81fb00e4214803100ee0a6c16986e101fa04346e481e118f5043614d817f05a6043457c8a4d095a0b34633410d8dc20b4c21482fd03c2187a07ec077006200e4214829b06b603f4091817f0219048e62982fb15ed043637082fd03c2352454f8b4f02621314a27871f0b923d8442394cf1a0503f61ad807701d705fc03b803909561b8414d8429098e11cc3db87b90b92490c0dd8849147e283417e949d14ed01965bc877515f100e6032803901d62c2a032c07702fe01dc169803901d60194018846b01fa13242558a1b16f2120424440fd8f6e20145bb84ab06b6020207cccd90eea306201cc07705a603e407581eb02fe0d7c25684c90f6e00e4152846319ad00e601c8c8f0f66298a07cc4ad09921edc921806506b21bfc0bc80cd025a11aca4940eb80ee019423586e1242d019603b803100ca03ac1698cd700ee00c403280eb02fe00e2075c0eb0f72132a075c0eb053605fc38f8a05161a3ccc0918ae3066a142a075c2d3095a13243db87b92486491c0758cd90eea4b2c60c82fd194103ae370829b095a13243db80a124861ee4438885b066a201c1858ef502fe527452840a186be457c181846280cb01dc07c806501420b4c5bb40a180ee028403280f909960b4c018817f0f721c7c075828f102d03ae19a8b750ece142c50b40a180ca03e4018872880cb03e4086807705a600c4032817f066a132c3dc871f014221347998851049e0a3c63c40a1866a028414786c08143132c3dc94f90d8235bc285874a80cb05fc032884d29f203aa032c3590dfe58a4032815709961ee4923871f0e4a11cc12885cd031e0b6407e8d6f01421d2a07cc10d09961ee403b82d300621b8414d80f903620cd4403830b069205fc2fc8b791dea286a0d8c17f05a60df414d86e10c8103e603b829b0dc2043426587b905a600c407c833502fe06c443140f980ee05fc1ac86ff019a01dc14d86e1021a0b4c01881b10f1e23c481f80f903be15dc1e241b186b217e2086c4cb0f721c7c03b82d300620d7c3298723021a152c3948807051e05fc40b410d80ee00c4329872309961ee438f80330a961ca41bb865306be4f7c09d813d054a0cd4169817f102e4ffc18c80cf0f7e06c4086472996ea2c7c2388b608a97194cb14812d06b21bfc066879484a3132c3db868708e609443af854b1a561ecc561454b8666152a391c35f09961ee492386e105360bf43f6817f06f20c0c171812d2c521ca43ba872290e70a6c19b94f490e353e464f4863849e2146a7c8d72849f213438f850b29f2093a426d4f9150520de17182e506260aac15681d303a2065445b43c5840a40441e248178ece1fa23e5c55126c91d6e5be877517611ca659087b314311c8e57287b31405159eb1f8ae28a5729447998c0a82d71b6c19d862f1cc25214403830b2a1501be317867c806301dc037803102d614ac21486db06760a6c8af85670c3f2d44a7c8d4a8acf0a6c36d833b216639b423986370b92183c306856302da189c3d4830b06f114ae03b806f02d605fc2b3852a8ba71fa4a428b228acf1c8c0bf833b0db60a6c8af8567243e187c2e985d908761c0431380668e470cec36d829b22be19061ad85f988e6159e2e48567238e51041249289234914ae14d86db0bf20cec36d829b22be132c3db92430a56049487b8641022a045c52745678b92183ca2091c70ace51b43ad4123940a1ecc57d406f80ee00c40b58123085201bc6da8cb702fe12ac263872506b62d3454e87b90c6e53e4b0381150e3e351c0968efb11723402091c077006205ac19d86d702fe048c394861f051e2ddc8af94f91ae1187e26587b90e3e1edc92187e9095a0d64a7c86ff02f20334096824f0ca61e52091c17f0c3e132c3db8123051e10643b341238dae0cec8af86c10702048c19d86d722be132c3db87cb16c2285c3d98723163e027456e862f11011f2e27f94f90f9646d2360c4cb0f721c7c3b394f91039187e0bf861f051e205c3b3461f8d82132c3db92430dae0cec8af86410c3e0e041c591e48d831b04580461f89961ee438f87b724861d9caa18e1b29f204bc30f8a50903b1d2c7998c368c3f3ccc30f88c7014a001a360ccb314aa23fc47d437d94361ecc591424f95063ccc61d40eb8f6633a2037c4291b8d00e626587b7100a490c52f8b0b049e1eccaa18ef906fa322a018c0eb00ee05ac23586d724060ecc225817f00621d0409280e701d243ec83e903507b600e4037857b0d811fa657c8f3314351066402924309761064aa187e91df1205e25584c90f6e490c25d84192bf2550c3f4c48d11a91e660bf8a168ecf12ac26487b90e3e1d2657a8f33142d1ca6587891114c623ec66246d1a396093412490b10d832e548d34641960a527464b461f946e0e4c60845f98bd2298c3f687b3191d) (ReplayFast.packedGroup 6 0x131a438c68105c60b842bb856326c9218e3db87b90e3e3d8479988631b3a310467888678526237a431c29b0dc20bf40508af090a30a6c36d833b22bd21364268a1a8de7359ca7c8b6c8c834b2c921801e89a737f420b8c6e887b298c0e18a1a857b142c3dc41c386b21f4a0ddc76b087a546a018c1bb10c621440188641075604ec32984d3103d06d630a81c30de504ee329836502b20cfc17982a5299e4d5443392f500ce04ec12c9513036a00b416282110579155e2ab84c686430c8c1908c2090a321440dd8b37006206ec4288863095a21c4a22890490e3362432987930e4636346c5835d1b0611c4b03887119d921fe43c84c6804312b41a784c70042581a43ed4f91a6521e63dc871f29ce0bbc6a64871825a4d52431c8512221216e36b886490a300c40dd82d310a22d6c0bf82d3155612b414284c7095a1edc3dc92430e3e4b2c7b08d551a22571419a82a51dea3782428c1bb0c822d5c2558031050a19040dd83b106c2490c94592cb0626118c6a9481795da22ac5a947b399be3d8453c4799941e3d8458b42838506512a168c2d10ddd1d8e2198762835706ac10247959862539c51d46ff811a03da2e6c2ef147507a61b292fe837706ec0f486ff0c820eaa2dec343017e09ec93082fb0b7910be0d28ade87570bbc05c42fb8686082c05f8868856b082c0f641bb885e06ec59f82b5037600c43c991fb098d0ad60f481bb085e00c459f8793168647ec3db8805164a0d5c35585c905f507a6217803103d21324a1885cd098d07a61d587b9248e10bc37f80310ca607a425182b50e460bc458f862f054a1e3e070954a8e470a2439141e98ca607a43ba82f116421ca60708ade83d3194c0ac878f15ea07a4394478f8ad21d9e1788ae50bb70384564456985120d940ac8343041602fc93088690e7206540c9942e875710bc37f81bb00621ee4923879b0e3e2cfc3a081890bb607642b483ab16691d060ac8b410eea2ba40f48820885f12b42638741085e12b437f87b724864b2c05c4741895a131c3a0842f00621edc921923505e204b4329942b26aa2eba3a0c031037610bc32984d317991c3e14081cd011a55ea15ac3470d120d940ac80bf04f6001415a805a885f1bfc0dd8031051210bc391870f095a131c3c984ad0f6e1ee4921924725961d9c6b987752b761d0461d47678f6e2014a0f85c9095a0d3c921878f02f51c3e2568653098e0d3c25687b70f72490c923923502f60bc409680cd28564d54387875a885f0a24217872383121b4c2ed85630c1d10be25684c70f2612b43db9243100a4b2c3918d3f2a86386ca0f842f1df11c8e3dc92470f6e1e4c14481590e4607a4ab48dab0eea3122391c7b9248e1e4c3918dab19f21dd41968c490d2a1d062c784e08e471edc14495688e1f0d9414481590686082c05f84e10e7221a402746ff837644421cac3951525187e06f9442837705fc0dd42fb81be108216ccf611e6630aa0ddc2d3037600c414283610c820b6430f8b790dae571440382fa8c3f0a1416c83610c3e12ac142836116ea1b5c40384c70f721c7c360cf61163d0b6616986c106c2381436b95c5100e0b62360c3610d8220ac56146c186c220ac25683610d82490c94592cb0626118c6b746c18e3a3d847998d2b003231da320c4c90061187e4158a188bf351447b045eb850a155a2afcf611e662b92264c0df0bc210820ddc1bb00620a142648a1705a612b42af85eb24864b2c3a59569158917ae3fb87751491157e169836104162b14256928b0761132614284c905a6157c2e6c4ab16ed157e14284c90a970b345b044c98666105c1698361095a132463c801f2516081c1898463186d007e199801e899312b416682d32ace37c2244c13106aa1e7a0ddc03101aa0a140dd84890992281c265c4711421132637082d3095a131c3db87b92486491c96587751476028452641bb81aa105c24481bb15ca11c457741bb882e1b8406a82d3050a12b426584c903761312295c28506c204e4182943489971edc3dc92430e3e4b2c7b08c2d0142306a244c361041650d2240c0cd02f9119625d94c10842123406695cd08c90f163db87b924861c7c965852a86fb219423d847d299e0cec147855f100e193c185870f08c90bee59182ed16650b6669682ed1ae10946118860c84533ccc0538228849f044c096935c83c329a41768a7880ef0d7c3298076836310a42f5406f80de049487d40818c5e533c43c816b02da15dc327867a80ef560409c4031806201dc0408cbe80ef01dc16981b1010200c46ef41b1810200c45ab8081006201dc1ad84ab02fe2a9c2638e6d29f258a43dc86371aa604b438f88b902e33d846864081806201dca75817119860204581417180ee53ac14d803103622d6c1ac86e116b62254b03835f22be194c0b841b180ee00c409186e106b60a6c23985c90c1e15dc56a412386b60436af9847301d70334a5c4081810253e464a40818dc20a6c05087ed02fe1c7401ccc831ec2295a018c0eb006201dc01c808119aa1dd43fb8b0b0832048a040c03101d600e403b8081021a0b4c702410d8eea20043b482d303be2dda040c081007301dc14d80eb042e00e42148031021a53ac37081b116a2372425686f70ee9077e25684c6821b01dc14d80eb042e00e421480310dc203f40d88b4f021a584426241b188d615d496488a12c05)))) (q (q (ReplayFast.packedGroup 6 0x142c6648565085e18dc25180e10c5e552a304c569021a1824a44842f9d521ee492385650c6e10bc270c4e11825182608688d115e20d444708327291231b2285c8d118d5043628585651d5218dc3dc871f021a03845168f331711142e255964d0a15178e91b810b0861142e4688a4500422bc2217c0e117f21dd45c4427d84ce01bc018827d085e142c2b2863f1d521ee4a42871f177e1d2c145862f0055142ea428708885f09f41338031085e157ca42876515b910bea42876517ed09f6133806f0062142c13e87090aca3aa431f87c10dfa10bc05c86d0885f09b41459501178109f613382a500de142c19e803104fa157c75487b90f821e6c37e8609017e178c9ff842f0f7e0b14161828b0c3a042ca1e8bf28c1318242af8b748c133aa43e086fd0f72491c1939501033a523c136858f0c3a59bc7268a3084fb15a413e80bf1bf2178e75487b9248e159431b950104da18222b4c5e30ee109f613e826d051654045fc450b84ce01bc018850b0ad2159431f855f05261b4475487b9248e1ba41d28bc08dd302fc149948f0c3a220456746d19d521ee42b2863f0c262a042f58d5c8c27491c193948f0d2a18742c78e4d2cde288a2b4c50b1d521ee492385650c6e157c1498569017e18241d28ade8c130cf4193948f0d2a18742c793a50ea608e43f7830d0fc601ec9ef4569854a15a49ff8adf272618247a8456985260a9475487b9248e0c9ca4786950c3a163c7a8966f1401142e285856905de0e945dd456989560bbc6b28a7b059a355a285c50b052615a413ec27d0f723aa22b4c569074a2e5a304c6290f15142e75487b9052609f41d2835117f20c9c4708ad884fb491c38f82a5067a09f40d282c505861874085948f246e2ae213ec33d17f2142c516426780de00c413382f10c2609f42af8b1e84fb3aa43dc871f06a211cc2af84c10da609f430481890ac619241918ae48c930d4423985c90aca18dc25584c1258609b43408641909211ba304cea90f721c7c2af86091e66281a304ca390bd6308a13ec6d30b9216c4149827d094a4b24304846f0aee1b444648a4e8c270bc468f8ea90f721f0438f86fd0c26129461288d10e46321a309c64914d65394689426780de0db401884c105e2099c3728d2b1d520bc43dc92470aca18dc26083270d26187433e867b175e15ec237426780de00c43098ea905e21ee4923855f04ce1d6c59085770b230d4423b426780de00c430982f10abe099c59080bf05260d4423985c9064e06742c782370f92182c306867703f1099e75482f10f72099c53885eb1a31099e1498ea905e21ee4923835108e617243b485650c7a18e42558687064e0674349858f0b22165432086e90fc218941668267144119060c6818f1126206a309c6130c770bc468f461386a218ec178857708ee348217cc44505f222722f5c79b0e3e10d408a839328ba0fd4222410d98263ccc52d406f80de04342f5817f1b5117ae2f5806f00622cfc2af8d9a8bd705fc08644e18eea332a269c77518d50436037810d09a636a2015c1a5110200ac16444d380622b14b3b84c70f721c7c7b08f3309c2134a2eac2852b891386696801918f1134e6fd8b770386335a086c06f006213040c384ab021a157c26387b7100a3b0c597855f142e12ac26387b90e3e157c7b0871f0e922c7c19b828f0a1657145ba410d81fa04342558b690bd6131a086cb69021a332217ad41f053e555a086c4ab098e58a439287b9025a18dc38f88b90c25007e6b192cb248637e400f8ab681fb358ca7c8b6880df00c4037810d02fe514c07e84c70f6e1ee4402924702fe0bd42698c490eea1c8c6d544d382fe157c7618b250e461d0217ac17f0ad209f427087cf0b1e1a5417a87d32cf903f60bf8d9f167605fc2698c4102fe1c8c07e8d9c89a715a4a7c8d36821b01bc018817f28a6134c086855f098e2bfc3dc835b0e4a1e6c92384730c7e172459285d515d21dd45a09487291218742f4cb132b622ce22eac2930bd20a94a58842101ba036407485d500fa18a442345e9894a2082086c10d1675174e06e843d810a03da086c35d021a32a2091c77515cd01be264803100de59dc2e98123087a214426387b7100a21342af8ec31411174e5498a8b0abe282a21ed6770246131c3db87b9100a491c21e8ec30abe2864504877505fa280a2afc35d0fa5048e5098abb0246296a037c03100dd03e61668d8e80df59dc07c806f09a621443798e6b0f7217a438f81c31ec2174a269cb431962070c6cf406f89a601bc73587b70f72490c402871f10b23b0c7b08f3316225214573406f89a613040c386d309820a6c2af8b0716ba0d6c08a84731cda172431b884908de01ba2afc4c70f6e1ee4921871f293a3d847998ce1290a30ca269c4c110a2061a07cd67710c603e42698e6b0f7217a438f924703863d845bc80651686222c59144d3acee359c6fe864116d903e62698e6b0f721c7c923855f1ec21f4c0e183491962323c2ac80f889a7367c17e84d290c7218c73587b70f72490c402871f10b23b0c7b08f330abe2cc45888ae7164a222e19e855910cf0c2c77a455f8e3e3ccc2af8b4115d2219c47b455f85361b8417e87ed0abd218e431888b1676367469b94c7003d222e14d84c70f721c7c7b08f331122222c5784891898e1edc92192cb02463262445c33716d6142c58d486390c6) (q (ReplayFast.packedGroup 6 0x347c0868bf6828f2daca7c8d64818b031400240e585e23482062c36d2221007e0108ab88027004c00880c5114d0016015800501ca548c00f9110800b007c072800500561a2c0189111067e051c25484c70f72491c1618367054a1c2c3268545047a01ec98d81412a66038415986730eea4ea46224147967631046ce84ad0eea44143fb84291b36490c6bc92cb26ae34da00fc0e5000a007c0bf802b028e12a426387b90e3e0d8c3658807050a1d249f281b2803f0394015801f006253ac28280fc803f00ac018817f29d64ba400f40e580560014072817f036212a426387b90f36086413982d980621afc788943b0c3a18b42e085832552050c2f487d302660d248a086690d6d09ce10c81b10952131c3dc9247000a03940bf802b04e6425c161c7cf120e1dd4a7c8ae8843300ac0ae81b10952131c3dc9247000a03940bf802b0bba43449d482f905da241a0d8c00501ca05fc0158031167631040d88d9d02ba366a0eec0df05020734a1b41b1895a1dd43fb8d9b24864b2ca518d3681cb13040c38005005600c4a7581dd0952131c07286c503624a0c9f2821904cf070c50b4225852a0f2a10cc3c51409079614a915e836312a426387b90f361c7c3db8f3303623d8461140e5806200aca7581dd0952131c3dc92470e3e03940e181e52ae2297a0f2c2d91ec2086470641dd897e55e407e406f8d8629ac08b8aac800b001403781e5044a00c405f8159005613946cd952303ba082c1b4827b05f616f492d844109e6460a0eec1dd29f22cfa112c06f22220796147802b06c60cf41bc86cb0055051ea75802a80df0014015803100de051c9dd82f905da077664881c31649051e69b94f9167501be0a3817f000a00c4015806f29d606cc072c4a9098e1ee438f80e48367070c0f5406f82fe01bc1b1822480df53ac00fcb69095a007a002c02b0d16130403781b3003200140ac8186836701bc133810d00560d9c345833d054a056418e820d03661c2c2a282c326ca077416d41b3821a02fc1b3868b067a0a940ac831d041a505c0d981e527be4a8c9b281dd0aa20b6c98e86bc84cf10bc037802b0062099c0158505294612a442984c68a03070c59f42b3995e070c5a0406f80de051e9dd802a80df00ac018806f02fe140432680bf028e1afc251877f00b64aa409385512bb5051e05f864d06860d9c13982930d8e051c0b98821024e1f4c159931b106d14060bf826680df01bc21784a9098e1ee438f88f705f2070c7b08a52885f00d4015406f805600c403742f99626070c63f4273967e070c65642678c9a0d9c2808d9a8363055421a94e50726045417c40e58d82285a037c03509ca366a01ac337051e1b2c8af402b806a01bc018802b07a61bcc3e9806585de2cca015c02b006a01bc018826701ca09cc0d884a9098e1edc3dc9243248e59cc152815906ca0cfc97a80650946096439193b72a8a552a0d8c2a50e6a2db45fd8ed70e1e04b40d88dbe84e7099c13984a9098e1edc3e092430dfa59cc13e427398de33343518dfd291237ea072c03100de00d413980e484fb2be44688b0e84cf099c25484c70f6e490cb39842f04f915a615281a50586545c7a8442f821a2b8213ec26704e712a426387b7248659cc1788b2284cf0bc46918bfb021b02fc14581a524b60e1410682db010607449d8402b806201bc01a802b04ce12a426387b70f72490c38f96730fd100ae08684fd04e612a447584c70f721c7c19294e504fa00ac1a58d5e80570c9426387b90e3e4b0c177826d0c5e00ac5e1427d864a131c3dc833d04fa0d2ca8e8d7304f649a213ec4c70f724b0c177826d0c2635ca139c2ef1acd0436086826709520a94167821704e61eac26387b90e3e178a139c4c70f72491c158821710ae131c3dc871f067a48dc08582c3034a2182133cabb00422db2086c0e50952131c3dc871f05e220bc53940e585e2348a01ac06f021a3aa43dc92470aca18fc2af827d04ce00c4072803504e61dd405c9489166109ce2b2863f0abe2b9a01ac267006201bc13e810d01ca0cfc0ac8ea90f821bf43dc92470aca18dc2af82a5006a23443ba827309465224585836501c24bd412c954a84e71ca4586403584ce00c4037827d021a03942b286370abe09cc01a8c1501c22e3201ac5650c6e1d9c75487c10dfa00d2139cea90f821bf411f8af5006b522457b8351064e540413695ed0aee00d2072cea90f72491c38f85650c7e18dc139842f1e661dd440e8a23150215dc31780e4885f3aa43dc871f0f2909ce75487c10dfa1ee438f85650c6e09cc21788d11e66297c0708a30885f3aa43dc8a490bd6318a139cea90f821bf43dc92470e3e0d4423985c90aca18dc260827311a2546c799877504da10bc31786d30c8219f2217ca6101c228ca139c2a50aca18dc260842f0ad23aa43e086fd06a2159431b855f056258241b782730eaa4c2c3b396091d521ee492385650c72305c51b948f0d2a17ac2ca8624885f0a942b28637098210bc2b4c3410c5e1b4caa482c50cfa19ec981846e885f3aa43dc85650c7a18e41589609085e292c2f58c64885f0d4423985cb095611dc2178577059a2872217cea90f72491c1a8948f0d2a11dc2ca85770c4a226439d42a385461c5a086c27d00de00c408687090ad21d1c46882ef09923262086c26700de00c408686090ad2099c0378031054a) (ReplayFast.packedGroup 6 0x17e1a7805f1c020d1c2518c7100d618bc9db82a507ee163c1628ccf03320fd4113c20911a21dbc113406b85e2349202fc3ed0d7e548ca1d8f111a4a37a4035805f0c3a045c3b98df28a0b0bbc61a43f7854a18bc23c954a87eb09bc63843f187ee0fc41fa91e289ff1c04313825089e71e74224404f86260aa402741478da6051a201c31308050fae63883eb1579134e1b3959c898708349fd418f96e635b463a95e91e6506360c6818f0ebd0fae66783eb1b4111662e4845a87471b1ca0d438d8966055c34387631e0d0e162b685ad0c2107261b38ebb0d76072432b865d0ba215bc30843398462211a078c1a524b62204078838486430d4438e871f09fe512216cc27b24c1090636484690c96215210cc159068619820f0c64b08b100e614a882a806b506c242864d006a4aa41b1829b0bae177c2e8878502723c141d1823d06064d94a1c8871109e0234237400583c2062401c80051cd61edc9218241050e48d435741e1831200e40028031064106260b880390142001401883630d96201c14a8be31cd61edc9218ad50c662ee20b8c1890072001416c80390062050c05080050d7e08641438125219605c40f04189831200e400282d982fe173c1204287826a04cc594424190fa2cda10ccd4f05da34220c4c039000a00c40c48e6b0f721c7c3cc94f90f6506266ea8d4f15462d5410c8d08807306241528039067e0284018864d0e16151403d814126361d4ca89862904b50626002838d067200c400280a10072130c1c684d3031239ac3dc879b0f6e490c2519673050e090416c44d38fa202821c6c4c300720e3405044c38062001401c84c302fe39ac3db924309a613cc58b803d16a513ce73587b7248602840029097050d130e0bf8189898636120b8c113022a341a01cc03902e21414050417180720284002803102e22a8c5078a6905e22a1c36281c32506295a0b8c005006213cc0b88e6b0f6e1ee4921871f1ec206220b8c1711b0913ce97480a089c353ac05040398072444210ac6c70429134e5ac96731b150a1eb3981c31949062667696730f3105c60108b54807300c400280a1031200e415283351cd61ee40b88ef5154e283c36795590386295a0b8cddd16b21b3caac81c3198100e601880050142062473587b90e3e1edc921879903863dac01c80cd03be05c426941df850e077a269caa70d9e504a0c4cdd515462d5425684d2814300140c480a11bbd10c61ab863f1cd90c861908d848673138459b432185de353a0c4c0050142062400280a10062374a0c4c55f16ad028601880050312375c73587b7248602842858d8c814305fc050418981420ce4a448431000a1b4c0c484a50ac60c84018864886730014018833909e6375c73587b72486142eb398b5a89e70ce41a88005006213cc2af8b5905822b52279c351095637545aa832705de353c263932711c21edc13684e7aad232f2270c2f1162d130e1788d08867300142618d8d0dc2028419c8031000a375c5ad81c32ab2330a261c4310141110621a8e6b0f721e6c22287bb0e361edc3d187250c6e18f49ef84e7025a1e1c2fe8f6f02a110c600280310862157c0bf8b36886305fc6c240a181420014018844108622a8c55585650c7e29e417886d314d252140a34431806200140508441098639ac3dc871f246e042c7b094e71a0e10c443c44c39bae12ac1788d090da652140a3887e8883130c2208aa2898700842708b5b0f4a39ac3dc871f1ec2539c92384a906a2159496184730c7218f413684f300422d6441184c315d913ce4908d0f033a1a4c2bf874489c3375c6ea84ab09a70b346e544c386a212ac9618ea9033a1ee438f855c885f10bc38e40a1814200142708e6b08821edc3dc92430e3e3d84261948509a6205a270ce6b08821edc3dc9243100a1c7c7b084c309a62cdc5ad8b59066a11347618b2889a739ac3db924310b2070c6c680d51985130e3cc88591a211106555855f141d02860189677000a375c5518d85006200145aa80a11baa2144a7c8d4e81431b8414d80a11a12031419a88071a9e0c2c9b3863281430d747b081130e3a4d74050878882ab05541c983fb07e21a6a217c7a324a9055638e81550e4110a61768d3687df4a0c65743c5a55215143e5870a85f70a1440342f986c60a3c40342298b2e0cc411442c385b605ca139c13502662c9210cc4ad0911085615283670c9a4d5c628846f10e1077e3de8742836304d431f925482d718fc3bc41558f3a05520b0c5770532183c30888a10b52064433d862702de55ca0aac15507dd051e1a0862f1cc20a942d4859d2a1606442cc4123832219ea07ec29b0c5e130c0b587c90aee085434140c585361fb2015c6232b610016018802b000a06c409180c50eda1dc492387691cd6134c3b887691cd6051c35f93e501f9051e73581df16d50316018802b000a03140d88123043239ac3db87b92486491cb3981612a46051a10cc15f0a16332484b88dc828f0bc458f41238d8e4ecc0ae90d127ca0d24091876b0eda1dc492192470ed239ac27082190d46051a10ccaf11d1230ca091c2731cd61f4c3dc924704320bbc091427383660c9c177836f186609bc64c421995ee23442b341b398da234466541b1818a0014015803109ca06cc27282f105de06c20d9c4a9098e1edc921967302be0bc446e8b1f021a2b720d8c15f0e96))) (q (ReplayFast.packedGroup 6 0xd1c1fb40ab818e462a044c08902a606240c781c703d608340bf80ab095a131ca7c87b706f6490c64c8859194102ae66c80ab19961edc735420d838e054c0c4818f02fe085425684c706f612b426394f90f6e490c402837f194107ae04494eb02a5071e0c48153031e2c340f58b0f0956071a0f5c33506c611445654153831214140a9820d02fe085425684c703d60dee3dc87b7066a0d7c152844d08c6298a10ac4ad19b20ec4055d2430c6602ac64f420d82a62c3c25581890a0a2c340e3c17f140a0b345824153866a0d8c365837916160a541e281ea828f52140a34089898200140e38089042a054c01082ef14a207442018a6282a712b4002818f09fe32ba044c005042a0dec2529447019a054c05f918b041a0a4c08e80d1011203da0a9c215095a00140c784c70f72491c19f837b094a511c06684a126fe0fb42c982a502a60c9cadd948f264e163c30e826d0ea60b140609631082603dc297938507ce02220a9c7b7069e4dfc19f8cd90ef62e7408e81528b2712b426387b9248e53e41a787d3194223bc64f88f51816159423995bb291e14f40dac59303691296658835d0abe16921bdc4c1000a08549bf86c703a212941bd85c0894b16cc14992c901a10dee1a786c70fa653e464c864b04d20dec05785d1116612922e0d4f9192108560028aff042a2c3c3f28aff031e2c341608aca842b130480c81d18d8e414410a41c7a22200140e38b0b067e1dec08e937f03a116f62c787568b4b14b465441d1895a131c3db94f9193a335c5cd835d02a5071e00281c7095a131c3db924303d61c2c09692351959071e19f877b023a1c449bf815915fe0bbc57e870b21b61514326807b038e0742296c52d27de1f1a14bc29729e9153e1a094688a0b127c42d44ff94a60b3465344f383fa21d40df442f885e5392252c67b29f65982220c35b08e6172c39286390c3a18849d2810b088111ee21a94a488ef0b346f8443b88ee15dc5c840d1818616ccb1d80d088070d440c78a6108ee15dc50f43eb834a0342106c20d27310e06419806686fb0a640d6950686ef1ee446c92c285bf0f7c20940c98b66032212dc0c30b66209c06841d1894203043ab86b304b5017e0e8805f1b420bc402f8d2484cb12841fb42578942031a02fc29900bd07569c883a280f301e421041d185360dda044c089010a00b202fc5c11795004e02f8081002505ae05d914480d7010416f401380be004c0bf828f03a201ac12b81d5290a0df417c8807069235a456d8c0117de05ac5fa41d5851e0d140d283792a4e400c186862b24b607543bb42578dae004a0eac0ef29a24ec2009c1d100265242088c54f00cd004e02f806b04ae061c14581a5017e016c009943b1e2204740f685a50222071c04181d484af095c0c341d583aa4ec212bc05f00d60a2c05f869883a3017c0358765290a2ff2035c05f00d60a3c36b843b0b7a16c427f4121802204820aec0df04ae0992035c05f00d616c414986d3094a4b24092838102ba33cc6c38d911af655941c590ec82bb01ac02f86d30e0218742d88293259212941788a6d1a16345467f94e7022a0e2c279872080d701ac6d04081818639c202fc05f02ba02040c7c49f0b5e4eda0a9d2430806233470d81d1019a0e0c9cc802c81fb4b340c3408182ba017c07e86db010103f607e815d00be310c0a3850481fb057402f86d302a6020614d808101f9054e02f815d028e054c1f58d8682a7054c0c7847b0bd60bbc6c845eb814e0cbc0c7811502c61c743d181b100be1b4c0ae8e610b52167431785eb299e0bdc0b685630cf517ae1778d98836312bc0d8447b831e017c0ae948905de2a320c7c05f0da60574432847f08f639842c79489028e34e453e80912822326a0a9c05f02ba054ca448ddb1bda2b04053832f022a058c38e924302a6522456081471ada1b4c5b995af0262063c6fb86f102e917a614485e11025178e1a09476805316bc369849f0d3a189ca469583221208c405e80290c0d0ae614c94f2838b127c36985af0d3a189ca348301291a0ae40e294ed00cd173e06b945887eb12ec1e5c80f0705089625d881482bb08940ae8c2705da30d20aec05f07ea4b3414d815d0bc60f2c2f48a6d163a34a401f85ce8bd30bb40aec05f07ea4b341128d51165a178c53e8f330e3a490c0ae8d6d10b210646b045e382fe0fd611285e305e208941fa45e3905233ca112c05f10a208922ebc6d30512127c2d7948d0d4a1a72112c5d7044a2f2a2ebc2250b830bc45d6437f89762042112c05f02c31b4c0b0405f844a3804638805f1b420dfc6b4817f157a2dbca4e85c10e550dfe2eb82251c02017c6d08c7102fe2af45b785c106fd175e02f85bd1b4108965fe805f044a36821bbc377222d173e4558f331b9916f636b91168a1704cca2743f7818e1dea1fac2ed1a71017e2858b6f0b7a38041fa805f1bb2127c1fb806a8b831c7c4558de887eb2dbc6388ccf07ea017c6ec85bd1c02333c1a6951b0ed6490c70d8859019a23146f945bd80be0a746ec45958c5e0a940c8878e8adf12ccac3430f80ce42441874567897e157606f85ee818f03041f180c70f890fae1778d5084b73a4c12d42eb8b6a0baa02fc05f18e22af4799871d24860db45b7834f1cf237cc2ae8e0107d65274aa18d69025a194ca158bfc8abb20c4285405f96de017c285c2ef1ad1) (q (ReplayFast.packedGroup 6 0x75c9fa92a3025a18dc00f40f98562002c09d843e81af05fc064c4c10192061a068c5672ced0326158800b01ae0cd406880f92cee032415e82eb158a37ec73594f90f7211346b842eb8abe181215ecdf90abe3812064cb75142e2da473584f9019103e6158800b01ae034407c84ad057a381423b8ac4857b0344158800b01ae03e41ae82bd05d653e4b03886f0e950bae158800b01ae03e426d84ad059a53e46ad42bd895a2b0c63b82bd0e561c7c4558dee81f303e45ba40d786c21b2c17d40d1800a127c17582b100160d0431788b10b46165428287110d12035c06883e707561066a7c8d370abe34fa1f3c3ab095a53e469f8215898e10643db40d1842a0eac06840d78a0a4442068c0d1167502d6a2881648137084406b83e7016a026a027c0db009d0bae27484eb05d50bce25d83e3108107a615281e900020b1209fc2f30c6218a412c831b027e064c9f0440faab61ee2201c3c7077a47fa1fbd2f504b10fae33a82c883fb080c0fe80ef011a58ea0d5c08703550be6b1b92b285bf03bc9c6827d817a09f2168c27b04160cf4520427d8096103a132c4ed09d2198a069c0d32011007e25487b70f4649545b0400b801602240e1801f0112002c132827d0dc2031213ed2e9054a0d7c0028505066a112c7358b750f723bd413e8a17054a4ffc1af833502b2462ca0b81910a6509f65b08b771cd61ee4923888715ea1104b444265800a007c044800b0a0a099413e80c90dc20b4419a8559061a3d6a168ce6b0f72491c225814309820b445738b332d121c9430e863703310b4673587b70f461ee434284a906a610c409a8b6515f24954776820906620b4213ecb3108622de2132d4eb000a141473587b90e3e05fc17c822716c255dc50b422794322d8c4558af6838f1a2c25f93aa81932cbc2188b76803f007c00580c9011106ce19f877a833319ec33e857508dd03260e1819903660d3400284a91cd61ee43e0871f0f361bf411380c904ca2d8c0e38a1084cb0cf4a738a0105de15a450440c98b6603248c58ad7021611ec9764227833206cc46884c105de2b9c0e8827c8367070c0028b411cd61ee43cd81b3167216cc25482cd086a282c8c5810b294a4bb20d9cae91cd61ee492383310d2a163cb44861d0f36001425484c116720b3421a8a0b067e12840d980d1274a042ca5291088367128421a844b03a21b1c0a182731dda223406082de8333063c002401f801602240cc81b3003d07ae2bd8204803f14040f581c31cd61f0437e8265142e2dd4136801e83d7070c19e8e6b0f721e6c5b08add05de15a405c41b387ee066600580890332070c0f58e6b0f821bf4af88b3e833313040c380890332070c0054199894620f431793b70b1e0d04005808903d606cc15282c503322cfc1138af483670eac068cb2508622d0a005c00b07d606cc14886e1100e034400243f9902a1eda0d9c089001606cc1f583f908060d64256817105360cd4a75843b0dc2201c18584231dea4b7a211d607025a37f4a7c8e6d0846359221dc089001606cc1f5817107f2100ca75835902ae0a6c19a8a4515722aec1048685066204e453d863302621cac168932e8807284c0b88b6b05361424b3b82cd16b90fe60bf800a87ef020400243eb801606cc5b4800507d6141425686011bf10fae0bf8ab685f31b2c17c4377a48e13120d9c37703650ec6118823a86ff033446243778062022215ec179259604b41fc8d6e806300c414bc4bb2be60334992420d895a131c3dc871f29f2357461c88ab150106ce005808903661b84169829b041a00c4a67823b0b92160211dc60d0c1e158c09f420d8062533c570857705721e4409f41b385a600c42828b7502fe03e65bb84ab0a96285a063c335052d01f62ee860e8017002c002401f867a0af2005c0c70112002c03e80f9037a007c0c784ad041a1d5c2c786f72b75007e0c784ad003e525cb2681b2837b0f8c0de40f984762a2c0c78d9d095a03e211dc18f1b3a1304a7c8d3703a2367ca4b87571882163c38c420d864e0d64256820d11c209bc55d81c718dd02562508757018221ea03ec37f018d01c61f184bb0d120d042a785af093e560cb16950300fa203c028862b047601c404a802c81a30c341808f5a8017031c044800b1676063c5b5834d07621f742c7875706ed002e063808907d650cc005837b01a2063c13e876d0ee21c7c3b48ea91436539c5b2427d869a2344af8827d15ee0b04b0543eb831e2d0459c9433001647ec0198215059a282a1d8c26f15b20fac57842d586820b521bfd11106f708543ab868d092616ac11840c78112031c6cd8b69000a0dec6fc8327069a53e4b0388e11ac604b43858dfa86f7055c1a683410c5e127c3e6871111621a846358dfb04de082419188d10d0e1dac3b6875f0e9a0a7c2f1437794261f5408a8b5c818f00c4063911084cb0d341b792a1064a2b0a063c0c70d120852063d4cf067e1dec3ab8215018e16e424780330c9e21aa10ac33f04c90836256881911da2ae2063c4a1018e1d5c345958d092507ae59f826f15e9071e193833d06ee131a0c4c58f057105c696684e0811306240448afb02e2321c2af94f9191e4ba463e4171811205c40c48afb05a6323c1ae852c8313022463f8189011205c457d8021149e11d4646834f0fa6321c1778c7d294210ec64741898112322a0a9c4a10d12) (ReplayFast.packedGroup 6 0x1b1c08e82590112234461541778266007c01081c302ee33dc04480cd03bd00f601a801f095200f426387b724860a9c0bf82831626216467c42838952131c3db9243003e59cc59182830b210a9e01a84a9007a007c1538a7305670b3468d42a7806a12a400f855f0547281c14ac2cd16310a0e2bb8acc807b00f401a801f000a11d4141403d806a007c01e817105072c842af8d2e807b00d400f803d1626157c67c403d806a007c002803d004200a4590403d940e157c5394035800a12a422582b105060cb401e8035018205fc26387b9248e1a54349858f2c624e44363825907463c340a182f104e60adc8894035807a0a0c19682b10952112c260882d098e1edc3dc9243248e1a542c782a30d9e00d415c8a232596280201ec283065a001425484c70f72491c34a858f0eae0a0c19684a9098e1ee492386950b1e20b401e82b10896130414a86e1057220d42af8a10852b20b414a882d0abe0bc450542a3850620b401e82f115110a0e14180050ace0a0c0e282a302fe0bc415942a38506071441682f129d62a420e2c1c500090a0e00282a302fe11d41418005054611d40bf82f10abe2d02151c82d000a0bc41518171158e157c50c42a3952216bc36982b914490a561788a9285070bc46d5425b85e2365a12cc5b31076096a11dc5bd0fb9089e2b6861081d7490c4028e1b01d6507a10cc0452a81074639981d082530d3c094421181760b42106c0dd118907f6256856e83d709ec15a41db81123222005c2b1001502ce05984c283ab140c09241cf897e1ffa08dc32b0236063a0e5c1cb22ba088482941cba30e14fc8e441b5852a07aa0c7c4ad081e131a0c6c4a9095a2cea09fc5971b4d04beadd858f03a904a61ae83591961047636382890bbe3144321823a81f70a84a86903881471edc92195430f721c7c19796672d06028c07d924302ae001e343835d031a001a07ccd972afe367a06dc0df1189035e1ff844c81a3491446840b7864612b42639327016e03260e587b6816f12b426387d90e95027e253807187c65042036d53d0a89013e1e9836e800f550c0038e1a804f0e546c6401f803e009c34582b100160da4153800500da086419e820b04f6030c04d82d1047221a4027802c804f001400f833d0562002c1058f5b003e0014158800b04f60cf410580c30472169c434925b0136130400c87cd0dca01b4250918b0caa009c16d812908de036ca6782f7070219ec0ed878c80db0ac4005801f098200640c3401f803e0012032c4731cda1f1c9329606804f026c0d980c105b6036c21e401f803e0ac4005802702ae12b40388021069e0194342832711da131ca7c94470fa6581c13687b9019a04b492383972b76523c2c7800f00da06cc05b82db112e027c2ef92990d8e0a0c5dd409f978615dc0e781fc80db01b415294151dae28d2036ca830f2629ea007c5110aca11cc29e86150afe003a032c02700e2008400f82b10016019403681b3004201b41a794f9288e1f4cb0380cd025a02dc16d818f112e35cc3c98d6480db0bbc0c78a81282a2b1a032c2b10016007c0138071013e06cc1a794f90aca511cb0384730c6e033409685c9016e0b6c032818f00da073c5e0409f869e1594b038637025a4d540c7820c80e3009c25680c9003e0ac400594f9098e1edc3d1807101f206cc868833f02b234fc6cb813b027e0d940f48d9f042204cc16d8f7303ae18dc9514071804e12b403884c70f72491c3db924329f2055c06483ed0562002c1ae855f08e639b4aa18e1b0c6e14f4096812f019a027c0d980b705b60194617893d1a6a0cc4b4481b50339027e31b82b126aa027a038c0270192007c260807101a20b540e887a681a3063c6d54071804e53e4038409fa48e1c7c6178a7501a23c9c10d8e0c80e3009c064801f01f206cc08e937f06ba1a9c158800b2c0e1f1c736812d019a18dc05b802d00ca10640388d3c80cb0d940eb82e8804f007c158800b21a20ac4005801f0192009c11380f9036604749bf84a101ae2d940328e6b16da17842b0849305e5019657c833f02b20ac400587b70f721e8c923968900ca18741b282a5027607a45b68211013e00b2113cb430d8e0da42ef8226804f035c064801f0562002c07c802715d2159417786370bb62b9a013c1b3023a4dfc19f81590956131c3dc92470562002cb44861d04b20d44013856505de11cc13686370b920a8c1b282a503d2038495182c52a6a21b2151c35105822b3a12cc1b3067e056425584c70f6e1e8c158800b167209645928365054a04ec0f48b3b04220b6c04fc1d727ea4a8c096809e84b306cc08584ab098e1eec38d82b100160d5c736951f00fe026c060828904b203da07cc0c92221035e07c80c901ae007c158800b29122d042b2863705de1ca4598425981b60b6a113d29b051208ea06bc0d701f3007c07c818f16f103e600f82b121a2002a06bc01f0956131c3dc871f031e089a068c53d248e434c30a92470d0a0ccc70690d3072e1d7c288857f0545032600f82b101aa002a00fc01f000902e61f28570803f03240d9811d003e4dfc19f815902be0ac400594f90e960d9415292f504b207a41628211005a075c9fa8545254604b431b8191265e06b4602401f81920cfc0ac82b10016035c0d9810b167e2d8407c80d116d2131c17787b901721e6c1b282a5287a18740f4821105b6))))) (q (q (q (ReplayFast.packedGroup 6 0x7c01480b700ca4ca4072800b00de12ac1a8856508e64b0c31b85c905de09b45d784f119c901be014801f00dd019600f80b7001a028406084a10016022403283650b1e03e40728029003e3aa43dc92472b762c84a7c8ce681f3039400f800d09f902de00680a108ea00a400f806f01f20394014801f02be002c05b8b1e81f30034050800b007a00a400f8ae50abe054c61240e582fe00a400f80f919ee003467c80a1001603f499480e481fb05fc00680a1094202245898365025503e600f817f005200340508b1319f2157c0a98cf08193002c26380c9264d02d62f6856081570034141402985e205fc014405b856e000a014c029065a016c0ce858f001a1d5c050406586860b62014c065001600340508029006a077c6ce40658052003423a80a080530194014800d014210a40a981c480cb00a400680a1016a016c00680a106ba01942968d9c80cb003405080c100b60d74250800b00ca11cc3e381d90b92033408480aa816b2d040a98b3a8053016c17680290abe2c92014cd930896016c00f800d0142002c014855f0c3a2d0442583470b6a168c3bd8191024e2b4498d942a80b705fc02d8471001a365a02dc00d014212840bf80c11b56016c08591fb02a64a341c484c7278a03e2055ce93061d02260f58001028900c63dc871f1ec20bc40ea4029822e02aa005c031095600a40058089016a0a8c25584710bf2284205ac00502fe02d4589832701cb16f40ce40b582fe11c41788b38811300c425580290016001404480e501fa2c8458c8115016a052458f40fd895617e2072ca0705e2282c1538a16811300a4005800501122c8423a8b1e811300140bf808902a60bc45a0408981120bc459d4089806a0bc459f40318052002c0068b23050600a400682b502e22dda014c029006200140448471065a131438f92471ec21a542de8a58806300a4044811b005200c41ae87d3000a03942968a5a81cb0224002817f01ca054c1788cae81cb02241788ca8806300a4044800d048600a40068089000a020460c8329006206345314031801a02240bf82f1196100a600580290062039400284ad059a157c07e82671a2503f6199818c81cb00c4014800b01fa157c256800501ca070c1338a6a8387157c256847104ce2ab2072c0050d2205fc3ab94970b1e0394994819c81cb0cb407240fd8052002c0e18a6f02fe03f41938cf4838711c41968ab101fb00143ab858f01cb0ddc34a40318052002c01884ad059a0ccc006818d1a3500c6072802906b2002c00680fd000a00340bf94970eae163c0188cf9185a09bc3ee40e58052039425682cd001a37c2072c0290016003407280fd94e611c455940e582fe00c4037c00d1a5900c6006847104b500a60728029006201bc0058035000a12b407e811b04ce348208dc32b031901be0e1800500160a5c0378d1f0656063a018c0290016070c018800d1a46046c6f3402981ca096401482bc81fb001426080fc8053001401a84ad0052099c55c40298052001215ec25901ca157c0188ab684b303940068359000a070c3e3837f1575039615e82c100160b44072800504b2525c25d88150ed623441788c2a81cb00d400280c10016560c07242d1806a0014060817f05a20856256821485a3560c6ce42c1801600142af82c10c760bc40a98d2a858305fc2af80051b36054c6d342bd8016070c00280c1001a0b041788d23057a34ba160c005018205fc0068dab1b3e0af6344825700b50ad6005800d16460bc45a142a782e22862141cb7908e22d92133c4c709760fe2121ccd908e233120c6c113031d04aea7c8cda801b00340de8004801b099c006800b163e002c006808902560d340ab84ad031a00846958685064e070c1778d1f0e96192c1b384c711da511cb038769048604b43d082fe831b0a74002412b801a0224095868b000a002c58984ad053a33dc0e18cf1097e192c67782cd14ca095c8c5818c83ab2a442388a88801b003414141458686051413d820b11060752006c2f1001902ae7358435088d003600281bd001a192c25e800505620ad4055818d894203040ac8757054e4a343bd93152c3102ae006800509421a2c055400d825600340c680050562131c3db87b92486491c25080c102b212fc0de8757054e4a342c7918b0ef64c5418f84d30d2a58545a042b5800a127c0ac834701821dec00282b1054f4a34adf81c685074444095c12b04cf159c002412b84ce04ac0024267801605fc13380890506281c0e182d314d50a0e1698283054e2c6c25682cd1a250a9e0e1957716310a0e59081c31a41099e0bf826705060b4c36593e505da29ea141c2d30d960a0c7b0871d2486565413393e516ba18cc6ab428384ce05fc14182d315710a0e7b0871d24861b2c16993e516d618cc6b24267a9d605fc416826714bd05a638f816880e701cc0a040fb82ae03ea12cc49f0d12560c1f1820d07e9077e06f8372838b0bb469e4197860659fa0c4c197115d05de0089288825f230408ec113022e2a2201ec0c30b760d1416c4035800a00d400f803d031205fc0978b1303860474044412f800a06240608035095205dc26387b9248e1edc921803d003e0bbcb39812f1621062601a84a902ee131c3dc9247007a007c00286c7023a02240e18a071c1a06245664177807a071401a801f000a2c840bb8a7102fe33dcb3992430ed6) (ReplayFast.packedGroup 6 0xe060028b5e86ff00146ac4377800a36421b9c0051bd50da60028c68868300146dd430f800a2d9a17fc00515690bee0028dd085e700146cc42eb800a37ca174c0051be90b660028df685ab00145a542d1800a2852166c00516590b060028b1c857b001459e42b7800a2dba15ac0051b450ace0028d7a856300146d042a7800a309a151c0051a150a5e0028d14852b001468e4283800a33ca13ec0051a4909d60028d2684cf0014694425b800a30d212cc00518e509160028af284870014621423f800a31c211bc00518c108560028bf483d700145d641df800a2e620ecc005171507560028bbc839700145e541c5800a2ffa0e1c005148d06a60028a8c833b0014560419b800a2a6a0c7c005154906360028a6c82eb00145574171800a30020b4c00517dd05560028a2e82a700145f24149800a2ff20a2c00517b104ae0028a5c824f0014663411b800a333a08cc0051955043e0028dd88213001455e4103800a37a207ec0051ad103e60028b7081d700146e040e5800a369206dc00516e503260028e00817b001470140b7800a334a05ac00518e902ae0028dc2814f00146d640a5800a33fa051c005196902860028c4e813f00146928cf50daa1b246958d2d1a2e29bc19282ef1dce339438e832111a6322c0e68bae811300140c08d2480f312cc2c2406fa1ea0edc87740658b5a06a2019c0051b4600cc03284691b3901965a08005026612c401980891afe368c0c084d515220194395872d0f361c6c37c806f1b2a10d408a844507720542037c453086a3652032c8592bca01ba019c03300ca3652019c0331b3a04cc5a04065800a01e45488da3096e00cc6ce8b41022a0194051934f013e3adc1f180a11b15028e00280331b46022403c8a91022a01945a084b71b3a028c76d8edd218a3b7c0508d8b09320f8c3e2849702060e0a051c005022a2d046d184b71b3a4c6c0a08eb91d6a3adc08380a1275e362a04fc0dd083d019689a809f21e500ce0028da3096a02246bf8181152200cc6ca811500ca028c6c5838b20ce439c05380a5024a02ac967950508b902ae1588c47011235fc6ca8d8b0716014c8b3819b179e1cdc14592f104ea46ca051c00500ca368c019928e80cb00146d181811522365408a80891afe00cc5a0809d01de0e4c38e87210f3a019424c80bd014610cca82844521e60f0c7ff40a3800a368c25a8f07014501966ca8a91013a0e4c390879d022a362c1c590e7088a4d44219966a806736540028da303022a4425a80891afe04549fc8065006602d405b8eb521e6411c86a80c921ba02ac10e960d26b210142048c4704fa10dc2dc82451ffe152420140c9800a368c0c08a91022a02246bf84b500ca00cc05a80b721e603d40768fff078e2f3c87c829905020a2c8a685371e4656342b040b78dda015436e40b581de500c0288407270a203c29092fd21f243cc1e38ffe8157072c11b8c46814714dc6d540a1822a10d4258815702a9027e9a7931a8113369c0028da3096e022423f9411195e365423e8079152213445a08359022a027c6ce87f32cd6530499680cd0fce04b42e4863702ea36ac39784b32a11027e0028da31b2a1de43b986370c3a19e2044c0051b46144c00286df1b4501e600281811b4501be1f78daa80cb00146d184990f920e2424e8a911b160ecc1d09403229a5834025806f188e029c83c8ff7078e0192037c23705162f3a032d1df280641ca01ec49b0daa135a01ac68d0d1e019a018d55f291d00a61778bb88017126c00540218602458a00fc52303ee15f200bc0eb0ed5003e0028ada801b01e4944400b8daa0eb2003c65328c9001600f800b000a005c0ef8007001e00342558021059a005c01a8d128043002c002801700ca4b3401a800703be348200bc00f000e00342558029002e0a5459040178052008401880050016037c05a80168063003c003800b000a00f4572832f163639ac3dc871f29ca2c62014c00d0956003c0038029059a345a014c00d042a003c006855f09560014003800b047e348401e8c250146131a006c00f000e003459184ad0566003c006800700160014697803d185a0cbc0c781151a350086003800f00522c7c0078005000e00841ae855f0a5a33c2014c00d19f20084591400f800e003c005803100520012018c00f000e29ba014c03503be29aa003c029095617e40188029000e002c0078a090862001406d8a12800f00c40378007001e53e42af821514f5001e2568157001608fc195818f098e046408787b70f72001c0b4406f8062046c007800d05da2a0a018c029095617e40184007a486001a018c06f0062003c2658a18806300a4018800b050a12ac2ab403180de00a42558031098d01be00585d500cb003c888402980ca00a41958113031e02aa032c029000a002c1958f6102261c7c0c787b9098e019404f80df016a0bc400b8b3e80cb0034b3b40298052003c006800b000a175c5624031801e00c2014c00f001a2acc2388ac6801f039400680a1018205fc01484a1003e002c05b8065265201bc144803501120d4475484730f6e1ee42e482ef248e03240ce8591291e163c00784132722183442f892907be19dc1c640c981ca007c01480b702fe0194994800b00de0a2404482ef09562c840648ce68113007c01480e500160034591834f288e581c07c80cd025a55d45d9406f82fe)) (q (ReplayFast.packedGroup 6 0xaec0ae404d850a05fc00c804d06260aac01680e30136113c0f480cf04f107a60c2801301fe06860f48013034107a612c81c32b2a08da0d0c1c502aa105c0a940ff84ea0a9c0c6841705450136142804d030a004c2e4836502fe006417082e3039a097409685c7063a1a2c07f81a10c3a055408983d881ff0b04a2782668033006419a817f030a004c138810b01fe0f44070827d04ba07a430e83d884fb03fc1e881d704e214cc45c8285054a0cd41b285cf0fb6553c029808b087903fe14287ed01fe0b7423b41e9839a075c15282c51c2a07a207fc271030a0a143f682a5066a0d94a6480ff07ee194c3328f1b1e9a0b14130858b0cda19ac0c8852f04f90fde14282a504e254d4329931a84e30cd414287ed054a1ebc19a82a5058e433c142836507a2075c13883f687b307149b7815484fb0f6413e447788ee1b840c282b7030a05fc36580c909b6042223bc8b9030a004c07c84770d9602f223bc63706ba3be440586530e5e39e4174437391560dca097c12f023a299208bc0890226045a218c39f2c1a1792214c4291086408c1da902a80df10c403790e50296448a037c3b7078201bc0a5912c872f0a0c1768396823311dc08c835b01c911de1a8834d016d11ce1a195a481af035c052445d8b5620fa14bc115052d1136178827487e30bc417783aa87d30bb41d6438d85de03f219cc28303520ddcaca82b485970e1419c42939dce0dda147c2ef07290a2e22e8b3919de577c6c7427b896e11a401e422fa81a207a01bc47303020a4c1458a31006e0d14149847304f60a3c1178b3f195a1b5424d86a10c3a364c1ac81150ee6366c25a846909ad08be149803708e60bc4115d40d011100de149828b15ba0a2c1498473030228c4147828b05262f34149826d04f60a2c5cd835905e20224192803701e60dbc3b6871f29ce48dc0858def067a492c3ee861d059500de149828b04f62e6c23b8293045608bc2398181051609ec147826d07d21ed401b84d5099e11342ad8add1462043c192848306de1dac3b692430e3e1f24af294e707e2378c1c68df0889b11cc147827b05160a4c0c0822f04560fa401b826d15ba0bc41778089180628c45df86c9089900de01b8c0304da0bc4177808915ba28c45df8733089b301403692a087d303b459f8a8f07d200dc019909d09221cacaf284691b350fa659f84d507d21cac22684918e3e3b9c6c943e9abca0fa46cd448f9aee328c5428b35022a0d646bc8a85096204cc9ae447f867a0aa431482c488f70eec819405d80ba1fd473a447788e611d607687fa88e70a4c1458148812b4dfc04a4427847a0b9a18bc3170f5a109c2484471a26e44c41da912688cf0a1c0988b54805300a45e34463869e350a22ecca706b22ce218bc7ad062e0f0c1da9028862f40841de91d6821f043c10981851b11084e18b810f16ae117408784691ba6373c1099672862f0c5c6ef810f096e06045538dcf022a539c38f87270eda200c01e8ddd05e24dbca8082ef1c1a022430e826d1aa6163c3cb8be716ae234423c8cbe862f043c399831688bb060455344598216088a1c7d6730e5a1be438d872b0f3604cc258843524aa111422981510c7a0e2c1c792ea822f022408b8ab087cb004c1f241e188d2533c0f0864b0d0219f428f83e0889b113415886d707c9113637186d51b4d035e17882b280db0a943b580d70ed900e6635844d038600e462296730e561c7ca738c62807308fc371844d0072022419a845906920d741aa835906f231e461b806d1829116611f844d00720224a068c7718d6070c20f8c62888f31ac6318af5088e070c226c181047d111e11f815f00720224a068c77083e0d3c1ae8359188a31e42718c148073070c223846918d6318c3ae86232bbe0bc45c68c77069200e462244478386318caae871d2486111c63595eb10b230dc3998c78888f111caca8c76888f12d4aae871d088e04b40988c370ca6117c21986d50cfa18742a14447a486550c63c873305da30da220c35d2bbd070e0e18a02887f119c03c41c3949210fc0e186df088110fe5218447087e28f40e186df035e11f424d8a4b089a2934a5085cc889b070c25a8f0705de1fdc51d948f0ca6557a223c43f147a0d3c0e18a452ce61de43958637248e1b7c223940d05e228e2223ca4b2c12557c34944419486070c268843f147a0d3c2208a450ef218dc8b28a4d05e228e450e886505320ae452596090e1a163c22c444188d2070a21fc185038510f61b08335054a0fdc162443b89324422218d137029643d2214c07f10860ef41e191dc884729247f38aa68833003c79e817085af04cc00741ad835a0b5a13ed6410406051204fc303297d022658f80890832027c13e441f896204cc34f427d811229bc20c8cf5069e09f468f8e790e561c7ca738d1684fb09f4234827d083233d40448a6f1a2e539c38e92432ce6347c25a841f1a5a550ca4e812d19ca194c3ef441f883233d40448a6f1a2e539c38e92432ce6347c82888f28833061413e4005800a559202fc00500bd004e002801288270014a9d440f800a4ae2203c005222d101600295e687ff0014ad743f9800a52421fac00529e10fbe0028b0887cf001466843e5800a37fa1e9c005157d0ece0028c9a875b001453e43ab800a338a1d1c0051a890e5e0028d38872b00146b54393800a35b21c4c0051b65) (q (ReplayFast.packedGroup 6 0x2ac2c78dc70dbe0ae45ef406f83063602018c327064201bc0c0803080df12cc1a783271dce143c926814b02f2490c0dd8c4c80c31ccc36f87590c1a50245ef405988fa5582014c69100b2022c24d86d3272a1a4402c808b08da09eca06849b00de1b4c04880930d4210c433a80290d220164045940d0f0100a6348808b0c1e0a6414d8143030200a41e6806081231a4402c808b08da09ec0a1940d00de1b4c1a3833b024a0244303860f0b5e583414c80f300f700a4030c06100f603fc567813515b103fe0998131177502463488059011619bc18186750ac6223c0b6861b090a1234037841c80f7221486140598da6066c2d4859d0322004c24d81ad0122158c33a816d0d420ab418082e105c601ec02c40918336004c2d781470b62058413d88510b1e1f4403786d30c1e0a2407f812d030202441178bc6812306bc5648ad11596024450041af80c206bc5128a35145a0e3c51541af8342550c395871f2cce48dc5c040ff8026051c3c0819b0b62051c00981610da601bc30781ad0b5e11b4b0681b904f621440d7818102d6105407f832f064a30f20d7c0f5062d06b627b801283432ecc1788bd08337068403786d30512004c026888f24fa066c30341a191ca01be0378012833719d43338303060221c2091c1cb05e207aa002c005052e0632037c6d309364e5403785f30cea223a037c46d04f6443ca06849b0da6066ca71888f0d4204942d4859d063e06b40dc806f02d6105407f8123028503fe236924d0e421c6c86690c1218e42e4129815080df06b423686d303360094447960d04f60c5c213846d0da6066c012888f2c1a5034a71812501fe01bc0a581a0835b17840d741a1834243c41da90e883430eec0d040ff81fe06b20d7c6d30336223c2d4859d024600942fb940d29c6443c0d784f30e7a1544944905f01ed06be369819b111e16a42ce81230bee5034887903f09e506b689b9123076e44b20d0c3c121c5066e313862d0461064e177811a82d7066c0b58031153e066ca0682f114cd05ee9fc968a8063066c018816b830a2a12018c16b154200c454c84af06a2066c54e86df144e0a6438682b90b92163c31a86aa80632a740cd846905de046c3298a0d096a05ac55086df035e11f478387f7006105ae0cd814985de1ccc08dcd47074605ac0a48d3102361b7c2b991651a9505ae1d1818114ee05246988b27069e05ac6a4841f1a8105ae1d181491a6250341788cdc829306141d1411b964e0e8c1a882f119ba2edca068d49064e046c5a49543289e490c2e4816a82370e8c1788cdd281a35241938bb706a2046c77c941f0c6e17240a4812d2a86490c0b5c76b06de09b43868d4682370e8c1788cdd281a3524404880b0e3e1cbcaa1814b1dc6046a0a4c3a3096a11a43eb84d70dbe351a09dc15f082a3b8c681411b830229da084c2fd0115040e0d2847e81fb557493586b881c3089c1d840d1864e0cc4121408b8116004c07c408b802a022c0648013072a0344176827481a3004c0e2833500260e5414d80c706f205fc05e830d07a65274395871f002615dc06882591f4603bc92d40d180260dca064c013051e00ca045c013072a0064177803280331b8400ac019002a0bb407e40198112022c19a83e5002a03f415b835502fe042419980190e56527473c80c905a60baa00cc3e5248e1a5438f8f27002a03f41aa81570d0a3bd414f86ef0436006411f408b856200541c64019806e237a00ac08b0112064c15b80d1019212cc00a811b06b2022c0bf810907ca0224127801881a3022c0bf8109002a046c15b808905a61e0c175409b85e20222045c2b70136061c04d82b1069e040c04582eb2ce61de492186370ed6052408680e1047e234408d408b87ca026c158832701160324329813b023622a40688695047e163c05f803702d602cc01087db27bd034609d811b01360ac4068809b01160324aa1812d05620f94329813b02361a8c23080950425022e19f8159054a0d9c86d865f11361f8c17185510116162c03d81e3116606b4162409b82f61b2c0bd8335013607941e2417b81920f940bf810909b60ada00cc3e50d0a022402f832d056e055c0d0835f02fe026c084811b1ec20d643c2871d0192006492188050966194c0bd82f505c50686044819385e20ac20aed60f080611ec8134141a1da43dc1e090fc81ff11c41e083bb2241033e23382871a9d026e0c2801480ff0a9c3ba82a28033042406482b7011211041754015803201fc00780150c6e1934329809b052a1d3c133409b82fe05540b88441042901fe1b0807f01360c14243409b88a20ada03fc1dd039a0d84142817f002a0064a13819d04ce044c7b0871d0e42191c328865324861c6c16c8f6b026603340a8826100fe55f418d404d8936004a00ac52b030a005413f8148802b005400c85e1009901663d482af028101360c28406802b0a14045804d06ea0052026c365241900560c28013011605fc00c804d002a026c02c80ff019e07340d040cf86ca0a14125808b84ba1f8a02cc285009a00541c1808b06ca1ce402c8285089e061406782190bea0522067c28501ed016602680150706026c0c28013050a05fc00c80e904be033c0fd805908220e740c9814880b307ec2c785f5262a01640e2845902a9033e0db8f0d04061df4208409b86ca0a141058319019e1ce4930823310d2) (ReplayFast.packedGroup 6 0xba404f80bd002f005c46840ab802a0a2414c80ab0352064c0ef86a302a506a601b8015053207620c9c01505360a640e540ab806e004c055825904da064c019832301f203b41a7961b0ed6490c73c88c505d1066e0098281038902ae0cd8015053606b40558727035e3b9c0d441af81561cc400a829b035a0a6414481df057a03b4af283e30eae0bcc2fb8f9e815700dc00a829b01a2200c34a858f0eae066c01b80150536034440186950b1e06b4406829904860a240ef80f3272206a408a82bd2cce0d6420f871d05e6490c055881101c906b60d6826d006e066c00a829b05320a240ef834d01a20dbc3b6871f29ce005414c8154835b09b400a82990512077c1a6823a834f2024a5c86aa834b4cf4164419b82d20a6400a4193853600520c1c3330662070a06dc2d901b6579405b41798bee4c520b6d30f0a6d044630b811080130f0c004416b878200220b0c3bf001105761de8008829b0eec0044149877200220a3c3b7001105161da800882830ea4004413b878e002207dc35501f50186146806080bb0ef402e400786ca001a090c4bb08b9046e14c86fe80cb0a340324117806e07b2069c0350b3d02ee04681b4803b0074090409f815612f43648469013e127426b409f815611a439986c9013e0b4c12080bb107204bc87d40bba866027c04d40af85e20b02055d433002902969ec837681470bc40ed409f813e028c36380148147533c32580af04d20c2c18083e12c6e48f204fc6c903c1021e1d682ed03190206305801480f702ac069404d8a9a0162020d64107ba0022005c013006e028c02081a7010e002c2b58204808301ec0408013009a0d1402084310daa144a03dc013096e48ac33a803c80935034009404180b20d1405180a5010200dc00980bb002212dc0c281810092011c02588770466027c186922b04f600f4334823d00820b9403d40a5817600dc1089261041655ac26e40a3802612dc01e801308da004c25b804d068a028c05284d70cea1a82051c013096e00f400984d50012028c0c0910f281a049408b814081ff2d0c6cf8cf90252577a075c4290011035e59f81331b3502ae0a5814d1ffd029e2a48420814b1b5400940a38102028c2db83a681470d14009808128021362050c1550d5205a2049cb631422105c5774071896e01c2048c5350122413c10f906e81230874110917280df1b64a34406d87b60574004405f8992005202cc3d7062e002201cc38b001100c619f82c28013002401882b300b2360401c8d790d9202bc2ee8d7c8073002401880591b020acc01c83670c8a35f201cc06d089600c4004805f1afe01646c0803902d6046c59a90390e561c7c7998c3d2776123a036c031001235d40048031007205ac02f8d7f066635dca72871d248600c40048b35056601646c084b92bca1574651405f801200c40484059801200c402c811b06ae017c6bc863f166a1de46bb405f801200c459a8031001235dc2598059023600e40b5805f0d5235fa02fc031001209ec15940598062002459a82b3007201646bf86d5281a209438e92432a8604b442c8d790ca611a442a40598062002459a835d09660acc01c816b1afa1b7c02c8d790ca611a442a812d0d3e35da02cc03902d60024018841f1aed00c60c28019002a01b43958059018a046c16a949d0061016600c8015007205ac052806f1ec21c9c4018059082e029c049811b00be00e40b5806f014a0cac0a285770a29024e17680a480b3028417e805880df004c075406d807205ac38f806d1ec20292036c019002a00e40b58335018a0a6c0458867100d00e60c0800902fe0aca018d4eb0155002601c8031012600246e3844b08d21b7c1778bdf0ae615dc34040618d9a12e40e4405985da046a01cc149012500c6018802900de01841938093007212d4018835105de046c036816b05e211a436f865300b2117c783812d0e3a1dac0dd954329ca04eca80872b189a09b446f406d8302024a030c039012600c40c0925102d6024c25a84690dbe016478383c91b6d00e603780930062060436f9251007236f4099944f17ba172414c88bc807305ac259809300620d44177811b007249341118d430e3a163c136880500c100e60b580a30c3a0bbc08d80310126042c20a811502960b240368bd5289e069414c85c90071028e9b7948f02961c0a037c093006206040b58b4f168e024c36f81150446163c15c8ad2806300c46e2806f012500c60498b4d05de046c5ed82f1011211e40188cb68127024c055819305e202940e880148127004c075835105aa0bbc08d8093068205141788e79014a490c23c876b0146234400a80a1074a143c0b54093802603ac19382d505de046c1b680d7054a533c0a2945b014622a41908015053215dc1c494e5291e56ec0b5861d0b1e0cfc16288a50c1502460148d7c80df0bc4014822a8073098c386803911a232da004c0911b0214e46df800902d636e40378dc9012236041939419086a02ac24e833f03260a945a88157096259cc6e3872b0f36491c3b083df0126042c86782c727f2187434b84430b1e0fcc2068db0812702ac36f834f0266115431b87730c3a16645ef4091801205ac0c180aa80df02aca068d0505e201ba004cdbf015602446e4940d1a0a36e43ae861d00120bc46c04091815602440c28d80812336fc0488e0d0fee490cb398b508123)))) (q (q (ReplayFast.packedGroup 6 0x10435980b880ab0fb4225928f27f2015411e92cf034901569fc8111255601540ff83eb225e4024846814100b904460248111226a059c89d41118092044489e81672285044609d900902ce403a04dc02b009200dc05581b9089602ac39981430d9204ac0998037005601242e1809b01f6451a02dc0f5201a44e402d813b02ba4534898409b806e00ac02485c30212112c0558733028604ac0998111227e11b404d4111ace61cac38f842329ce0bbcae88d5c813758e402dd12901ea44e4004900c8057016c01580ab006e11d42e1402b815603cc7918109005609b409580ab006e030c02d809b024e04cc22580fb02221ccc0a18125025e4322088c44b025239e4395871f022100ae05581810055049eb398327024d00ae14080c30256016c04d8151144a030c0978133096202ac9ae8ee306ba0d5439081550f3a00ac6cb87331a690546b39872b05e21c7c5108ee7175104462238a8f01ff3ccc087405b81fe054c225810901561b5409580c3025e05d4236805b0502055c21a813309622164395872d0f361c6c37c815108a60524222405b818602ac24d80371fc22f2421a80c3025e04cc25888590e5a1c6c37c815108a605745d1805b022105d624a80aa82af030c1458a8881ff04ac258844b0212054c0aa80c302ae0684549828101fd055e17680c301561ccc0cd8a7505021e0c6484155818600dc0558a65183a33e4197873319b633bc1b892ca82a70424095803704da04feb3980e1024d026e04d8032825704ac0848a168257054c024813f05de04ac1408adc825702ac136812b0e3e1db45ba9501165e1cccb3d4153813604fe0618b3e8257539c0124127a486054a01fc03f015504860c98c76809f4e6c02740fb818600dc622813f021d03861928323038501a68f79217001240d201dc3fb0a36087401d404d854a07d40f8966105c10006090817f0ca6004c04f833f054a0b149d295490ea6000403482570f92049c070840b009a14c407d41278dca19f433d846b2219048600a82a50d6a510421080d905b6196401694b101f7038432994cf06f602ac25d801301f61ad431894c1246217141289685270103ee19f82a502f60b14aa4875300d2102ca7d805880d3194c9c587e3027a1f6c03493fa81c30dec329846b0aea19fa043c08706d2043410a4087864e02ac10b8087024e22a435182fb231a1d5a043c2a506ca037c30f85e90bc251640eb873f0b1a00c200cc187003204ac1688155075a03840c6813106c2004c1e980870306070c05588070d96067410394b7289e1fdc17f85c90eea037c2b0818e81c305541f440198032063400983d3010e060c0e1868502aa0eb416882a104120d4c0ab80fb2b5a0bfc395809f293a067200cc0ab01c2006440340e186c6067416880870386082400983d3030602ac0aa83ad296e137c17f87f7299e1dd400a818f0dc204840704087810e008400a4087810e055600a835f05361b84403818d02aa06ec17f802907a60ae42c78174837715dc14d813906120c1c18186e105fa00a41af865309760ae417195d90d02228422b85c5264a1024074805882eb068c0ba41b9893203cc0768f231d26179c2df41b788da1ac201fc4b701e603b401f41b5896e3c8c0739324835f0fc41cb409789f6025c8b641ad826200920d4c2a90c520be20cdcbb505da2e8a0bbd4c32139057e9fc92ab02ee07ea088cbc90eba2892084c1810155030e0c280aa812719ec13292b280df01bc049824d048e4462049d0890492423a037d115223a0954845406191be1caa01fd3790bee3c8a010c6e101aa0bf40c2806f03ce003c06a86e105fa01bc0f38291100e05fc18593ff0042168401f857501e100fe06a82910dc2201c0bf8337061a3d6c03782fd03ce00840c2810906920c2c439823501260e4c1d684b30186018401f810b04664d74a02840f04d619f2061c2910dc2201c2d0806f06164ffc061409381aa0a44370880702fe0cdc186806f05fa079c01085a1030a042418593ff069221cc04980c381d2030c078c6830d02044430740c38be61082049cf5b026208d40f38061021600fc11994050cfa09ac0fe935d02a900fe714847f108a0102010c185021221cc17e8291004202740ea815502e200fc793406f8dc20cdc1488807030a04240bf830b27fe0d2443982fd01aa01bc964846f00e3533c128406f80de183c03785c90d6a0b1c33d810b0c6e09ac20780711dc61c74921880501b61ab4aa184af061d01c60ba82d108aa0bfa037c6750cde158c1639549032a541495b4061858e01ec314814304d6534c0ca402596c20e040308b65004a2bbc0c08a1101e201c2012c06116ca0e040c28b3900de00945a94071830a2ce2030c381030a2ce456b807115de0e0403082ef165501c61c08671160a0604508802916c614640de8b5280df0e04014818116c6105c5084025870212dc24c8071160a030c577826f012601bc36c80252b060c1c073861881270e040498181142103c6005819b012609b45b180f11006434c706861d0b1e393456b40f18e4e3c9c04e80f115ad024e5b1815f15de024c5a983510702166ca8d40c38932030c2d993d082bf2b5c5b1835105e2120c3ee8b19013a1faa049c15f0125066e1788b1883272dd4561834f2b11054e3b5961a815702ac0cd8193002602ac1f381a901f223443b592432ce6) (q (ReplayFast.packedGroup 6 0x3ec019408380261b8419c407f80fe001c19a818680ff001c00c802700ca163c0098139006603fc1114007802605fc0198007057a074407284b306ba0e9406880650b1e0004179869502661fdc92381a724861202003c17f002600cc032858f0506001c17981a306ed001e0bf828300ca163c00382bd013e039425981190ca6004c019832d06ee4f6422d87f70b92490c23240658aee009c15c80810dc21b1c2e480ab00ca0af4072941f1012491c03f80a5050501fe2bb82b90dc21b1c055800d0106019401380810b92039415e941f10121c7c00082930031001e3298027000e0734aeb82ab1112038a032c06501060ae437086c7001a2d1400080ae80cb0ae437081870aee009c04082b90dc21b1c2e4800d0106013ca0f8809248e02aca47861d070e08c4000875705e201fc05f806481070ae436386e10aee009c04085c90106013c00680ab0bc2025418784af00520ae436386e1009e15dc01380810b921aac40686fd07de23440578245074a061a04ad41f10161cbc0c3967305e2021c14a4083857a039428582f2809f05c4006804f016e020c06d92430ed6030c4688187021a02d2041c00d018600040c3404f8c3e005201ac8a92b7500361fc804f00261b940c3800d074a06ba006c18702b2004c02786e50aee009c04a81af067e13241b5800d0c1617641be950704621f2404b80990236533c207814308de44d489e904b11964492006c0270356004c2fa842d2b4e00d400685c50406161c041842101b214ea04ac1870026013c37285770eae128406085f5251a017c786802727ae081202fc0c1004e02540d986ff0ba622fa027c0bd009e061ca4b8014809f061c05e801509920dac02780270eae03042d583970762025404c86fe809f02f417780ab01a20384166839304b612cc02f83b304de2344027876b044a103a05ec015017a004c01384c90aee0ae430787911d4e08c41be81ae8193009c16540bd835e061c1d280148157004c0558013019202f407c818700020ba4099944f0b921084afd80d901ba10e2084c6470c52533c0cc40ff822a0dda07dc22302260a0a07acb95084100be8d5956d0c2100a6202834f069a0d2c1f794150599002e1bb8025096e002c07380fb26f2365c2ee8d9280170ddc0c08a89004a03fc6c7802f1b2e106c6ca8029001500be1bb802501fe363c099802709324f442c7802f1d264a3c07a81ef038e3cac69a814308661fe409b913b201e196c0ae40ff804e0ddc24c93d10b1e00bc1f180ff0a2e10dc0e740ff86ee060454480251b2e106c13d8d9481f70ddc0c08a890836365434483e3093212dc07393790b92513c0998d8f041a0f2a014c6d506ed002e1bb8f2b07c6002c61f849b0052329c42c872b0e3e11b40248cef004e06040da8329023a2a2416f8163013a1372014cd93004e0ddc2348d8f06b600a46ca818115121e0c73c841b19de1cac6c192470eea237c61f40f58d920dda079c4b3091103c645080f081db083c0c887e281c30ffc20282bc81a711bc2a040c385e2099a05cd3ff01a502ae22682b48137139404d80270d8e45949d9807d0e0e0c2c18085770cce542a04dd4a3013605fc0d7409ba9d6061a03ec02700f901760ed826f054d016e3758b8480ab48448f48145240101368ef902d029247e201fcd8f0066188c6784037967604c469b402b804e02342bc40278156060401b828100aa00ac0138bf6806f00fc01580270e2a015401b826d009a378a02ac02700560a645168029015600fc0158027053200dc070826d17da539402a871f17f21ccc3b6950117f500fe013802b01862a2c6cd8027006e00ac0618c4104da0a240148ca90066082401f82291b0901561778bba809b03841b7876d0e3e539455b402b81ea00ac055804d00aa03b402d85fb1cf9016e015806c80ab013436f80aa809b027c061804d1b5200dc6228b3f00aa00cc0558109151e105c20d810e809b02ac0c0804c80ab00ac05584b500790136026803701c2027c055826d00aa043c13d805b004a2ddc08f8b7480b7586c3b6871f29ce37c420d8dee80ab0bc404480490242105c57a8c63022a118a026c03701c200ac055826d0386285cb0d876b0eda491c026810f0eea1254090404d813e1bd45624041a00205347fd402b88d202aa013c02700560a6401b80ab04da00fc084813f004a10d402094e70c061c843ce94e10c3a149c01c8ad4808304fc5004027805600fc026804100560a2406180370156060409984b100b60d64af2872b0e3e009c36691650c6e115402a405b94a630346588ca7065e10bc366946e80ab2a2461f8f331b050136084802b0532030c0148033144a010409995430e561c7c1ae802b018600dc20f8c3f1e6600fc6c140418056030c14c8ad0805702ac0158181017100ae07a80ab00aa11b401b802b009201042e1812b0266112c084805b028608f496783a100b219bc33a83eb009a4a0202ac0f5015601740158049008204ac099844b01e6026c11e80550ffa01b205cc04100560124095844b006e03ec2119673088e1cac38f80fe813700dc2e1904b226a44fc1fe810e80bb03cc020844b025604cc015806d00ba08f43d880370092170c0fc810e80bb44bc89a815d2011015623683d4808302ac0158181013601240958133006e03b407a80f300aa010479181791e5d0106236841124fe) (ReplayFast.packedGroup 6 0x5848184045829a007a020c07723ba05348f8403b828e47f2018c0411ff900860b0814d1ff9007e905813b2055002619383251571000e00480030096010c077806e8013000c013800901ee0194a014009800601b4290839f01ce000c036852100d200bc2f985490b06002403380210036014c01887508013009c26e889e8007000c026800901de03a482090a3215a0fec002810e8007023c0048045004e024c00191d50a8e48cc2864003804e024c004804d00aa007c0018145011600ec2a94055819a029a001c0cd00ae029c02b80272382477c0268009008a007c001805523f1015e022802700120704066809680ab02a418a40358efa00d2022c04d004e023c00480930146016c8cc910d0a9a07cc03a91670fe2011402a80570141016e0518009004e023c0268145233a44342a681f300ea15f43f880450a3a1044048805a81470024013808f009a477c8d1910d0a9a07cc03a808b0afa1fc4022848b0a3a104402d40a1a0e6419c0a2906a80eb01d4212404d8142013400440a1803a48848f7816b242d026e01c8b28813344ac0a2913a812f03bc839920f238242b438291a2810703a4032404d81d2020a004c04d0012407c0a29026801301340ae800923a9025629280f0812746e48e081452365023e04791df23aa05348f3408f811e47e40a3920e811f05140b591fe8117000c0a2916e800310ec0004087892a0002042c16d0001020e0bb8000810348a4000407f887e000203ec4ef000100f601e800080f7106c000407787220002038c527000101be36e800080d714dc000406988560002032c7fb0001017e399800080bb1b9c00040538ab60002027d4e3000100d6797800080633a0c000402f9e460002016c469000100ae25b8000805311b400040218972000200ec6df0001006e36480008033134400040178932000200ac4cd0001004e00083e3031500460c28000801f000425b81b7093217cc88493d31e4500360c08000800f13540004005a51e000600a800f061a0c4c01380010992001c00980e7000a061c1a184e5001a005c00c80dd01660044035801b22fe57ec02c8031229205ca00dc00f0002001c009800509ca003406687e30c6e1062007c02700021324003801301ce00140c3834309ca02ac11c858f0396003c0ef803502e1006627285750ada17fc15f80f501da08e200bc005030e001ca4b84e5001a0d0c0088001004e0e1406482ad0c8e042400b811729be00bc029847308fa186c02c85750cea01a200bc4c90002004c06e8007019213d40f1800509ca003432387e2802700440038005004e23f2008c0050002048c002807d000e009c43b80110026021400b8007054a4ffc059802d003208c435a8647055d00662ba8007054a4ffc19e8027010216840c882e50aaa4c6c9de8066802f004c04284c9000245fc9eb40138022001c0138877054a4ffc0038001084e023c03a82e50ca2191c1884011800e009c43b80010022023c173807527150046a678007054a4ffc23584010621001e00284c9013600040e5800f03be076400b8170800b53ac0028001004e003c003812d026201dc0ea4007800205c400784b306ba004c0e2800703aa05fc05040078002003c00981c50dc20062002c6e10002004c003800500220fd40e2800f03aa0b5c0fe8019818a05fc0f5879f00310046264800103bd0016264800103be1b8401380050c1e132400082cf1fc6050c209800700de0334007817102fa1cb437c81b102d1001e0008214800b001c00886e10002009c0028021066a201c185801b0ada17cc0d482508037000435a8092800b05fc00c8001002200140454011800e1b842648001004e0d7c062817f00320044283812d0002004c00d8113001e05c41ae81fd26ba071200dc00103d500461af8027027200a4328817f0dc2031417e917f1caa52ec16e801b0022007407b807b0312032a014c303032e1f2c170400789920004013800706be04e43298303032e0b8409e917e800f1b8401485f3005609dc00386b50cf500ae01485830dc2009c00980070042201c2e2842d0a5222d2014c0070dc2009c308856d00e1001e0bf801901160004002c00f03aa05c407981ea8003001c30f800506da026c055804f000e00a4032858f0aee009c009800103a6017421684f30056234c3fb8e0d00be0062015c07f00550176003800103a600141b6809b0156013c032858f27260172000c00506da026c055804f00ca163c0008195020601760518035015d0006002836d013602ac01480650b1e1f74041800506da026c055804f00ca163c0a5822300320bc4003805d00fe04cc0008086810700141b6809b0156013c01480650b1e00ac03f954327121caa03fc24504de0fba015c36d0fba02aa003c00506da00aa002c007000a01f604d800c800b0014003808b00ca15dc013817f018e0cd406a86e1100e0064ad3860f11420c2c2e486b50cf60b1c17b810b1dc61c7c404872b081e036caa182cd2a5e0c3a002c00700fa026c0bf8019011601942c780051dc61c74921807f05da03f41bf407f84ce0eaca4e82c080fb001c015c577001a1b1c03e400780ca163c0098007003201fc041809500ca15dc01382fd0dc213cc30782bb02de00aca87408380fe001c032858f0aee004c2768083012e0d7c17e81bb10ba034c11e81bf0175025e00c8013012b))) (q (ReplayFast.packedGroup 5 0x163c70688010df63b9c005401d86ba01fa00bc007002200340018a24800f00640078007001a285c1a780010b1e005c00c800500d62b1400e807f156d0076b3982f10e56022492380492b762b0a003c01f000600042c7801d17e2067c6014001800a000400b93d101ce2312000c001003a00440068007156d000600b93d1003a0004012802d022a008c04e81650e3a490c0738011167e36a442c88c51b35008e0118018805b0094008800a804b0094014c01d00062b72012c02505e2007404480030092300c03d8c04804b0064000802387320e6c0424021800a4502001c005000602342bd806c803f0014043401d800a003c0014019800a000a00ac273006d004e1a78078801f009c00e92c90aea001404a80708013001401e4007800a005c035802b00ca01a401e80cd0b9200242579055142e2cfc0038b7480132ddc7028ac51b520d3c84c924300b9001e058805c800b001c0078019000201a4002829d0026227a002c019000e003c000800500fa039c01a4007801e00a400380190cee011400c86770cde19d40078029005a0034004802701d6007c0928015269e4e840238c5903ee15dc2b5802302b6040415796610172170c065844723ea41a411091b4803f052c8764009805a0094013800d003e006433b866f0cea001c0078029005e017c172819701020084004803100722a8c6eb94e70e3a0c8427340319b962ab46f2822d01d6018c3e1402f819e00e40d68d56804b00a40998135005e026c012402f826600643378007001e0b94010c6770052009401c80eb03e62b5200fc00d003219dc3378675000e00440148021026609cc0128a0b032e0454040801f1681008600c86770cde19d40038011005200b401b8a8b1b0a363c1728197007204540408d9d1dce1c8406b879d0aee112401f93a526aa4d3ca364019801e00a400c8020803f04cc0128a0b166e10d47738039075d0066007802900810056024804f0249001e0078029000e03ac016802901d2109c039815b020e041400c8015001e00a4017801f008100be00c8015001e00a400f8021800e00ea00fc0ad0b121082007c029001e010c8a686ed00620082007c0070052003c041801e801f00a40328027255601441e7866f002a001c034802f279a037c2a4800f0e2617c497c815e808b02648994031805a08f401492ab008900860188020808b4fe40038045040208f40a182dd267a19ea018c14f004207fc0a5900b029a4012010c031004243c40ae90f4804300c4010813b21dd011602293cf000e007a022c059005a109a020c007008205140b5920a807701dc01d9218803f012c00f804502ba40da025d21923fa) (q (ReplayFast.packedGroup 2 0x35c6cd95432bbe1cac044871f00123ccc01988df1889002e008809f00be006c00a81430041001e014801d0031001600282ef0006301402f8bbe800b001c00280130051001e000810f00520d3c01380072ce6577c39580890e3e01240018f33088e0184601400780062fda000c0070022007c01980170002) (ReplayFast.packedGroup 1 0x19001e000400680031461000600280110002002c6d440018002043c015800500520044013835d000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37371 : (runProg 6 (evenMask 217) (s37371,get4 s37371 0) p37371).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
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
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [14, 19] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4433 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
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
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [12] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6171 := (m.poolC false [9, 10] [60] 0 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6207 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6267 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6289 := (m.poolC false [10, 63] [12] 0 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 51] [12] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [12] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h12 h20 h28 h44 h46 h56 h64 h72 h76 h79 h80 h99 h103 h104 h106 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u16 := (R u80 Z777 80)
  have u92 := (R u28 Z1413 28)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s37371 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3878,Z6758,(R u1 Z3 1)⟩,⟨(R Z1039 u92 92),(R (R Z5057 u20 20) u79 79),(R (R Z7777 u44 44) u99 99),(R Z1039 u92 92)⟩,⟨(R Z1945 u46 46),(R Z5411 u20 20),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2879,(R Z5865 u56 56),Z2879,Z2879⟩⟩,⟨⟨(R (R Z164 u8 8) u20 20),(R Z4234 u79 79),(R Z7030 u64 64),(R (R Z164 u8 8) u20 20)⟩,⟨(R u72 Z1233 72),Z5136,(R u72 Z1233 72),(R u72 Z1233 72)⟩,⟨(R u109 Z2316 109),Z5511,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u124 (R Z3103 u92 92) 124),(R Z6100 u64 64),(R u124 (R Z3103 u92 92) 124),(R u124 (R Z3103 u92 92) 124)⟩⟩,⟨⟨(R u65 Z440 65),Z4384,Z7285,(R u65 Z440 65)⟩,⟨(R u93 Z1484 93),(R Z5225 u79 79),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2518 113),(R Z5613 u56 56),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3351,(R Z6371 u104 104),Z3351,Z3351⟩⟩,⟨⟨(R u80 (R u72 Z818 72) 80),Z4548,(R Z7544 u104 104),(R u80 (R u72 Z818 72) 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5316 u20 20),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2687 49),Z5716,(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3642,(R Z6565 u64 64),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4143,Z6842,(R u65 Z27 65)⟩,⟨Z1111,(R Z5075 u20 20),(R (R Z7822 u44 44) u64 64),Z1111⟩,⟨(R (R u103 (R Z2026 u99 99) 103) u104 104),Z5434,(R (R u103 (R Z2026 u99 99) 103) u104 104),(R (R u103 (R Z2026 u99 99) 103) u104 104)⟩,⟨Z2963,Z5992,Z2963,Z2963⟩⟩,⟨⟨Z256,(R Z4262 u20 20),(R Z7117 u64 64),Z256⟩,⟨(R u29 Z1255 29),Z5156,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2364 109),Z5531,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3207,Z6180,Z3207,Z3207⟩⟩,⟨⟨(R Z506 u76 76),Z4433,(R Z7353 u99 99),(R Z506 u76 76)⟩,⟨(R u29 Z1501 29),(R Z5245 u79 79),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2551 113),Z5641,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3454,Z6412,Z3454,Z3454⟩⟩,⟨⟨(R Z907 u20 20),(R Z4595 u106 106),(R (R Z7604 u64 64) u99 99),(R Z907 u20 20)⟩,⟨(R Z1760 u106 106),(R Z5340 u20 20),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2764,(R Z5743 u56 56),Z2764,Z2764⟩,⟨Z3715,(R Z6592 u99 99),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4175 u56 56),(R Z6894 u44 44),(R u1 Z44 1)⟩,⟨Z1149,Z5093,Z1149,Z1149⟩,⟨Z2156,Z5458,Z2156,Z2156⟩,⟨(R Z3023 u60 60),Z6024,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u72 Z288 72),(R Z4310 u20 20),(R Z7179 u99 99),(R u72 Z288 72)⟩,⟨Z1353,Z5186,Z1353,Z1353⟩,⟨Z2435,Z5557,Z2435,Z2435⟩,⟨Z3292,Z6216,Z3292,Z3292⟩⟩,⟨⟨(R (R Z560 u76 76) u79 79),Z4472,(R (R Z7382 u44 44) u64 64),(R (R Z560 u76 76) u79 79)⟩,⟨(R u93 Z1533 93),(R Z5266 u79 79),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2588 49),(R Z5665 u106 106),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3500,(R Z6458 u99 99),Z3500,Z3500⟩⟩,⟨⟨Z936,(R (R Z4658 u56 56) u106 106),(R (R Z7660 u44 44) u104 104),Z936⟩,⟨Z1830,(R Z5361 u20 20),Z1830,Z1830⟩,⟨Z2783,Z5781,Z2783,Z2783⟩,⟨Z3764,(R (R Z6626 u64 64) u104 104),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4202 u79 79),(R Z6981 u64 64),(R u1 Z91 1)⟩,⟨Z1195,Z5113,Z1195,Z1195⟩,⟨(R Z2239 u99 99),(R Z5489 u106 106),(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨Z3045,(R Z6066 u99 99),Z3045,Z3045⟩⟩,⟨⟨(R u103 Z342 103),(R Z4344 u106 106),(R Z7237 u64 64),(R u103 Z342 103)⟩,⟨(R Z1408 u92 92),(R (R Z5207 u20 20) u79 79),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u49 Z2499 49),Z5592,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨(R u124 Z3308 124),Z6272,(R u124 Z3308 124),(R u124 Z3308 124)⟩⟩,⟨⟨Z688,Z4518,(R Z7511 u64 64),Z688⟩,⟨(R u93 Z1581 93),(R (R (R Z5294 u56 56) u79 79) u106 106),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R (R (R Z2654 u20 20) u56 56) u60 60),Z5693,(R (R (R Z2654 u20 20) u56 56) u60 60),(R (R (R Z2654 u20 20) u56 56) u60 60)⟩,⟨Z3591,(R Z6534 u99 99),Z3591,Z3591⟩⟩,⟨⟨Z984,(R Z4694 u56 56),(R Z7742 u104 104),Z984⟩,⟨(R Z1894 u39 39),(R (R Z5383 u20 20) u106 106),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u103 Z2823 103),Z5816,(R u103 Z2823 103),(R u103 Z2823 103)⟩,⟨Z3842,Z6681,Z3842,Z3842⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3882,(R Z6772 u44 44),(R u1 Z8 1)⟩,⟨(R u29 Z1044 29),(R Z5061 u79 79),(R Z7785 u99 99),(R u29 Z1044 29)⟩,⟨Z1967,Z5418,Z1967,Z1967⟩,⟨Z2888,Z5954,Z2888,Z2888⟩⟩,⟨⟨(R u72 Z180 72),(R (R Z4238 u56 56) u79 79),Z7055,(R u72 Z180 72)⟩,⟨(R u72 Z1237 72),(R Z5141 u106 106),(R u72 Z1237 72),(R u72 Z1237 72)⟩,⟨(R u109 Z2320 109),Z5516,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z6134 u99 99),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z455,Z4402,Z7310,Z455⟩,⟨(R u93 Z1488 93),(R Z5230 u79 79),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u49 Z2523 49),Z5619,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3359,Z6379,Z3359,Z3359⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4553,(R (R Z7551 u44 44) u64 64),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1712,(R Z5321 u20 20),Z1712,Z1712⟩,⟨(R u113 Z2719 113),(R Z5721 u56 56),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3651,(R (R Z6570 u99 99) u104 104),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4149,(R Z6850 u99 99),(R u65 Z31 65)⟩,⟨Z1119,(R Z5079 u20 20),Z7835,Z1119⟩,⟨Z2041,(R Z5439 u56 56),Z2041,Z2041⟩,⟨(R u124 Z2976 124),(R Z5998 u104 104),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R Z268 u8 8),(R Z4272 u20 20),(R Z7139 u99 99),(R Z268 u8 8)⟩,⟨(R u93 Z1287 93),Z5163,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u45 Z2383 45),Z5536,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R Z3234 u64 64),Z6194,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R Z510 u106 106),Z4445,Z7357,(R Z510 u106 106)⟩,⟨(R u29 Z1505 29),(R Z5249 u79 79),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2555 113),Z5646,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3460,(R Z6424 u44 44),Z3460,Z3460⟩⟩,⟨⟨Z922,Z4602,(R Z7622 u64 64),Z922⟩,⟨Z1773,(R (R Z5345 u20 20) u106 106),Z1773,Z1773⟩,⟨Z2771,(R Z5749 u56 56),Z2771,Z2771⟩,⟨Z3724,(R (R Z6599 u64 64) u99 99),Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4184,Z6918,(R u65 Z64 65)⟩,⟨Z1155,(R Z5098 u56 56),Z1155,Z1155⟩,⟨(R (R Z2162 u44 44) u46 46),Z5463,(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨(R u124 Z3030 124),Z6034,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z293,Z4318,Z7183,Z293⟩,⟨(R Z1357 u92 92),(R (R Z5193 u20 20) u79 79),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),(R Z5573 u56 56),(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩,⟨(R u124 Z3296 124),Z6224,(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨(R u12 Z567 12),Z4492,Z7491,(R u12 Z567 12)⟩,⟨Z1553,(R Z5271 u79 79),Z1553,Z1553⟩,⟨(R u113 Z2602 113),Z5670,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3506,(R Z6466 u44 44),Z3506,Z3506⟩⟩,⟨⟨(R Z960 u20 20),(R Z4667 u106 106),(R Z7668 u44 44),(R Z960 u20 20)⟩,⟨(R Z1840 u44 44),(R (R Z5366 u20 20) u106 106),(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨Z2787,Z5788,Z2787,Z2787⟩,⟨Z3773,(R Z6644 u44 44),Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4207 u79 79),(R Z7000 u64 64),(R u1 Z101 1)⟩,⟨Z1199,Z5118,Z1199,Z1199⟩,⟨(R u124 Z2274 124),Z5494,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u124 Z3081 124),(R Z6074 u44 44),(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),(R Z4354 u56 56),Z7251,(R u80 (R u72 Z384 72) 80)⟩,⟨Z1412,(R Z5211 u79 79),Z1412,Z1412⟩,⟨(R u113 Z2506 113),Z5597,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3318,Z6284,Z3318,Z3318⟩⟩,⟨⟨(R (R Z695 u16 16) u46 46),(R Z4527 u106 106),Z7525,(R (R Z695 u16 16) u46 46)⟩,⟨(R u93 Z1594 93),(R (R Z5299 u56 56) u79 79),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u124 Z2662 124),(R Z5698 u56 56),(R u124 Z2662 124),(R u124 Z2662 124)⟩,⟨Z3613,(R Z6540 u104 104),Z3613,Z3613⟩⟩,⟨⟨Z1016,Z4703,(R Z7749 u44 44),Z1016⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z5388 u20 20),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u103 Z2830 103),(R (R Z5843 u56 56) u106 106),(R u103 Z2830 103),(R u103 Z2830 103)⟩,⟨Z3852,(R Z6688 u64 64),Z3852,Z3852⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4123 u79 79),(R Z6798 u104 104),(R u65 Z19 65)⟩,⟨(R u93 Z1082 93),(R (R Z5066 u79 79) u106 106),(R (R Z7798 u44 44) u104 104),(R u93 Z1082 93)⟩,⟨(R Z1973 u104 104),(R Z5424 u106 106),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R Z2892 u104 104),Z5964,(R Z2892 u104 104),(R Z2892 u104 104)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4247 u79 79),Z7082,(R u1 Z195 1)⟩,⟨Z1242,Z5146,Z1242,Z1242⟩,⟨(R u109 Z2324 109),Z5521,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3158,Z6148,Z3158,Z3158⟩⟩,⟨⟨Z466,Z4417,Z7314,Z466⟩,⟨(R u93 Z1492 93),(R Z5235 u79 79),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2527 49),Z5624,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3382,Z6386,Z3382,Z3382⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4565,(R Z7560 u64 64),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1734,(R Z5327 u20 20),Z1734,Z1734⟩,⟨Z2742,(R Z5733 u106 106),Z2742,Z2742⟩,⟨Z3675,(R (R Z6576 u44 44) u99 99),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4162 u106 106),(R (R Z6862 u64 64) u104 104),(R u1 Z36 1)⟩,⟨Z1140,(R (R Z5084 u20 20) u56 56),Z1140,Z1140⟩,⟨(R (R Z2056 u8 8) u56 56),(R Z5447 u106 106),(R (R Z2056 u8 8) u56 56),(R (R Z2056 u8 8) u56 56)⟩,⟨(R u124 Z2987 124),Z6006,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R u72 Z275 72),(R (R Z4288 u20 20) u106 106),(R (R Z7157 u44 44) u64 64),(R u72 Z275 72)⟩,⟨Z1307,(R (R Z5174 u56 56) u106 106),Z1307,Z1307⟩,⟨(R u45 Z2395 45),Z5541,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3246,(R Z6202 u104 104),Z3246,Z3246⟩⟩,⟨⟨(R u12 Z518 12),Z4452,(R Z7364 u99 99),(R u12 Z518 12)⟩,⟨(R u29 Z1509 29),(R Z5256 u79 79),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2574,Z5653,Z2574,Z2574⟩,⟨Z3467,Z6432,Z3467,Z3467⟩⟩,⟨⟨Z926,Z4618,(R Z7644 u104 104),Z926⟩,⟨(R Z1791 u39 39),(R Z5350 u20 20),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2775,Z5760,Z2775,Z2775⟩,⟨Z3738,(R Z6606 u104 104),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4189 u20 20) u79 79),(R Z6951 u104 104),(R u65 Z68 65)⟩,⟨Z1164,Z5103,Z1164,Z1164⟩,⟨Z2209,(R Z5469 u56 56),Z2209,Z2209⟩,⟨(R u124 Z3034 124),Z6046,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),Z4327,(R Z7206 u99 99),(R (R Z322 u8 8) u39 39)⟩,⟨(R u28 Z1364 28),(R (R Z5197 u20 20) u79 79),(R u28 Z1364 28),(R u28 Z1364 28)⟩,⟨(R u80 Z2474 80),Z5579,(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3300,Z6240,Z3300,Z3300⟩⟩,⟨⟨(R (R (R u12 Z587 12) u16 16) u44 44),(R Z4500 u56 56),Z7495,(R (R (R u12 Z587 12) u16 16) u44 44)⟩,⟨(R u29 Z1557 29),(R Z5276 u79 79),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2614 113),Z5675,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3540,Z6474,Z3540,Z3540⟩⟩,⟨⟨Z970,Z4676,(R Z7687 u64 64),Z970⟩,⟨Z1864,(R Z5372 u20 20),Z1864,Z1864⟩,⟨Z2815,Z5802,Z2815,Z2815⟩,⟨Z3799,Z6656,Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4212 u79 79),(R (R Z7008 u64 64) u99 99),(R u65 Z115 65)⟩,⟨(R (R Z1223 u20 20) u56 56),Z5125,(R (R Z1223 u20 20) u56 56),(R (R Z1223 u20 20) u56 56)⟩,⟨(R u45 Z2302 45),(R Z5499 u56 56),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u124 Z3089 124),Z6082,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R u72 Z391 72),Z4368,(R Z7259 u99 99),(R u72 Z391 72)⟩,⟨(R u28 (R u12 Z1425 12) 28),(R Z5216 u79 79),(R u28 (R u12 Z1425 12) 28),(R u28 (R u12 Z1425 12) 28)⟩,⟨(R u113 Z2510 113),Z5602,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3325,Z6350,Z3325,Z3325⟩⟩,⟨⟨Z715,Z4534,(R Z7533 u99 99),Z715⟩,⟨(R u80 Z1640 80),(R Z5305 u79 79),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u124 Z2668 124),(R Z5704 u56 56),(R u124 Z2668 124),(R u124 Z2668 124)⟩,⟨Z3618,Z6548,Z3618,Z3618⟩⟩,⟨⟨Z1022,(R Z4714 u56 56),(R Z7758 u64 64),Z1022⟩,⟨Z1928,(R (R (R Z5399 u20 20) u56 56) u106 106),Z1928,Z1928⟩,⟨Z2835,(R (R Z5849 u56 56) u106 106),Z2835,Z2835⟩,⟨Z3861,Z6704,Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4134,(R Z6822 u44 44),(R u65 Z23 65)⟩,⟨Z1101,(R Z5071 u79 79),(R (R Z7807 u64 64) u104 104),Z1101⟩,⟨(R u103 Z2019 103),Z5430,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u113 Z2927 113),Z5980,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4253 u20 20),(R Z7088 u44 44),(R u65 Z232 65)⟩,⟨(R u72 Z1246 72),Z5151,(R u72 Z1246 72),(R u72 Z1246 72)⟩,⟨(R u109 Z2357 109),Z5526,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3195,Z6170,Z3195,Z3195⟩⟩,⟨⟨Z476,Z4426,Z7328,Z476⟩,⟨(R u93 Z1496 93),(R (R Z5240 u79 79) u106 106),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2531 49),(R Z5636 u106 106),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3432,(R Z6400 u64 64),Z3432,Z3432⟩⟩,⟨⟨Z883,(R Z4576 u56 56),(R Z7590 u44 44),Z883⟩,⟨Z1750,(R Z5335 u20 20),Z1750,Z1750⟩,⟨(R Z2755 u56 56),Z5738,(R Z2755 u56 56),(R Z2755 u56 56)⟩,⟨Z3707,(R Z6584 u99 99),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4170,Z6876,(R u1 Z40 1)⟩,⟨Z1145,Z5089,Z1145,Z1145⟩,⟨(R u109 Z2122 109),Z5452,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3011,Z6014,Z3011,Z3011⟩⟩,⟨⟨(R u72 Z284 72),(R Z4296 u20 20),Z7174,(R u72 Z284 72)⟩,⟨(R u28 Z1323 28),Z5181,(R u28 Z1323 28),(R u28 Z1323 28)⟩,⟨(R u109 Z2411 109),Z5549,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3260,(R Z6208 u44 44),Z3260,Z3260⟩⟩,⟨⟨Z538,Z4466,(R Z7372 u104 104),Z538⟩,⟨(R u93 Z1529 93),(R (R Z5261 u79 79) u106 106),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2578 49),Z5658,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3493,Z6444,Z3493,Z3493⟩⟩,⟨⟨Z931,(R Z4652 u106 106),(R (R Z7653 u44 44) u99 99),Z931⟩,⟨Z1822,(R Z5354 u20 20),Z1822,Z1822⟩,⟨Z2779,(R Z5773 u106 106),Z2779,Z2779⟩,⟨Z3759,(R Z6614 u104 104),Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z87,(R Z4196 u79 79),(R Z6970 u64 64),Z87⟩,⟨Z1181,(R Z5108 u106 106),Z1181,Z1181⟩,⟨Z2225,Z5476,Z2225,Z2225⟩,⟨Z3041,Z6054,Z3041,Z3041⟩⟩,⟨⟨(R u103 (R u72 Z330 72) 103),Z4334,Z7210,(R u103 (R u72 Z330 72) 103)⟩,⟨Z1376,(R (R Z5202 u20 20) u79 79),Z1376,Z1376⟩,⟨(R u49 Z2490 49),Z5586,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3304,(R Z6260 u99 99),Z3304,Z3304⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4511,(R Z7503 u99 99),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1567 29),(R Z5283 u79 79),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R (R (R Z2650 u20 20) u56 56) u60 60),(R Z5688 u106 106),(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R (R Z2650 u20 20) u56 56) u60 60)⟩,⟨Z3555,Z6488,Z3555,Z3555⟩⟩,⟨⟨Z980,Z4686,(R Z7736 u99 99),Z980⟩,⟨(R Z1868 u99 99),(R Z5377 u20 20),(R Z1868 u99 99),(R Z1868 u99 99)⟩,⟨(R u103 Z2819 103),(R Z5807 u56 56),(R u103 Z2819 103),(R u103 Z2819 103)⟩,⟨Z3816,Z6668,Z3816,Z3816⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4228 u79 79) u106 106),(R Z7016 u44 44),(R u65 Z126 65)⟩,⟨Z1229,Z5129,Z1229,Z1229⟩,⟨(R (R u45 Z2312 45) u46 46),(R Z5505 u56 56),(R (R u45 Z2312 45) u46 46),(R (R u45 Z2312 45) u46 46)⟩,⟨(R u124 Z3099 124),Z6090,(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨Z406,Z4376,(R Z7272 u44 44),Z406⟩,⟨(R u29 Z1472 29),(R Z5221 u79 79),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u113 Z2514 113),Z5607,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3333,Z6362,Z3333,Z3333⟩⟩,⟨⟨(R Z747 u16 16),(R Z4539 u56 56),(R (R Z7539 u44 44) u104 104),(R Z747 u16 16)⟩,⟨(R Z1654 u92 92),(R Z5312 u79 79),(R Z1654 u92 92),(R Z1654 u92 92)⟩,⟨Z2673,Z5711,Z2673,Z2673⟩,⟨Z3633,Z6556,Z3633,Z3633⟩⟩,⟨⟨Z1034,(R Z4719 u56 56),(R (R (R Z7769 u44 44) u99 99) u104 104),Z1034⟩,⟨Z1936,(R Z5406 u20 20),Z1936,Z1936⟩,⟨Z2871,(R Z5858 u56 56),Z2871,Z2871⟩,⟨Z3874,Z6754,Z3874,Z3874⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3879,Z6766,(R u1 Z5 1)⟩,⟨(R Z1040 u92 92),(R Z5058 u79 79),(R (R (R Z7781 u44 44) u64 64) u99 99),(R Z1040 u92 92)⟩,⟨(R Z1946 u46 46),(R (R Z5413 u20 20) u56 56),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z2881,Z5868,Z2881,Z2881⟩⟩,⟨⟨(R u72 Z173 72),(R Z4235 u79 79),(R Z7033 u64 64),(R u72 Z173 72)⟩,⟨Z1234,Z5137,Z1234,Z1234⟩,⟨(R u109 Z2317 109),Z5512,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u124 (R Z3104 u92 92) 124),Z6114,(R u124 (R Z3104 u92 92) 124),(R u124 (R Z3104 u92 92) 124)⟩⟩,⟨⟨(R u65 Z441 65),Z4385,(R Z7291 u64 64),(R u65 Z441 65)⟩,⟨(R u93 Z1485 93),(R Z5226 u79 79),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2519 113),Z5615,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3352,(R Z6376 u44 44),Z3352,Z3352⟩⟩,⟨⟨(R u80 Z819 80),Z4550,(R (R Z7545 u64 64) u104 104),(R u80 Z819 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5317 u20 20),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2708 113),(R Z5718 u106 106),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3644,(R Z6566 u64 64),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4146,(R Z6847 u64 64),(R u65 Z28 65)⟩,⟨Z1112,(R Z5076 u20 20),(R Z7825 u44 44),Z1112⟩,⟨(R (R u103 Z2027 103) u104 104),(R Z5436 u106 106),(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨Z2965,(R Z5993 u99 99),Z2965,Z2965⟩⟩,⟨⟨Z264,(R Z4266 u20 20),(R Z7130 u44 44),Z264⟩,⟨Z1278,Z5159,Z1278,Z1278⟩,⟨(R u109 Z2365 109),Z5532,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3208,Z6182,Z3208,Z3208⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4436,(R Z7354 u104 104),(R (R Z507 u76 76) u106 106)⟩,⟨(R u29 Z1502 29),(R Z5246 u79 79),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2552 113),Z5642,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3455,(R Z6414 u99 99),Z3455,Z3455⟩⟩,⟨⟨Z908,(R Z4596 u106 106),(R (R Z7605 u44 44) u104 104),Z908⟩,⟨Z1761,(R Z5341 u20 20),Z1761,Z1761⟩,⟨Z2768,Z5745,Z2768,Z2768⟩,⟨Z3716,(R Z6594 u99 99),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4176 u56 56),Z6901,(R u1 Z45 1)⟩,⟨Z1151,(R Z5095 u106 106),Z1151,Z1151⟩,⟨(R (R Z2157 u44 44) u46 46),Z5459,(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨(R u124 Z3026 124),(R Z6026 u64 64),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R u72 Z289 72),(R Z4311 u20 20),(R Z7180 u104 104),(R u72 Z289 72)⟩,⟨(R Z1354 u92 92),(R Z5188 u56 56),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R (R (R Z2456 u44 44) u46 46) u64 64),Z5558,(R (R (R Z2456 u44 44) u46 46) u64 64),(R (R (R Z2456 u44 44) u46 46) u64 64)⟩,⟨Z3293,Z6218,Z3293,Z3293⟩⟩,⟨⟨(R (R Z561 u76 76) u79 79),Z4476,(R Z7387 u64 64),(R (R Z561 u76 76) u79 79)⟩,⟨(R u93 Z1534 93),(R Z5267 u79 79),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2589 49),Z5666,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3501,(R Z6460 u99 99),Z3501,Z3501⟩⟩,⟨⟨(R Z957 u20 20),(R (R Z4659 u56 56) u106 106),(R Z7661 u104 104),(R Z957 u20 20)⟩,⟨Z1831,(R Z5362 u20 20),Z1831,Z1831⟩,⟨Z2784,Z5782,Z2784,Z2784⟩,⟨Z3765,(R (R Z6628 u64 64) u104 104),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4203 u79 79),(R Z6992 u99 99),(R u1 Z92 1)⟩,⟨Z1196,Z5114,Z1196,Z1196⟩,⟨(R Z2240 u99 99),(R (R Z5490 u56 56) u106 106),(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨Z3051,(R Z6068 u99 99),Z3051,Z3051⟩⟩,⟨⟨(R u103 Z345 103),Z4350,(R Z7248 u99 99),(R u103 Z345 103)⟩,⟨(R Z1409 u92 92),(R Z5208 u79 79),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u49 Z2500 49),Z5593,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨(R u124 Z3309 124),Z6274,(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩,⟨⟨(R Z692 u16 16),Z4519,(R Z7522 u99 99),(R Z692 u16 16)⟩,⟨(R u93 Z1583 93),(R (R Z5296 u79 79) u106 106),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u124 Z2659 124),(R Z5694 u56 56),(R u124 Z2659 124),(R u124 Z2659 124)⟩,⟨Z3594,(R Z6536 u99 99),Z3594,Z3594⟩⟩,⟨⟨Z985,(R Z4695 u56 56),(R Z7743 u104 104),Z985⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z5384 u20 20),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u103 Z2827 103),(R (R Z5839 u56 56) u106 106),(R u103 Z2827 103),(R u103 Z2827 103)⟩,⟨Z3843,Z6682,Z3843,Z3843⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3885,Z6773,(R u1 Z11 1)⟩,⟨(R u93 Z1070 93),(R Z5062 u79 79),(R (R Z7786 u64 64) u99 99),(R u93 Z1070 93)⟩,⟨Z1969,Z5419,Z1969,Z1969⟩,⟨(R Z2889 u104 104),Z5956,(R Z2889 u104 104),(R Z2889 u104 104)⟩⟩,⟨⟨Z183,(R (R Z4239 u56 56) u79 79),Z7056,Z183⟩,⟨(R u72 Z1239 72),Z5142,(R u72 Z1239 72),(R u72 Z1239 72)⟩,⟨(R u109 Z2321 109),(R Z5517 u56 56),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z6136 u99 99),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z459,Z4404,(R Z7311 u99 99),Z459⟩,⟨(R u93 Z1489 93),(R (R Z5231 u56 56) u79 79),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2524 49),Z5620,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3373,Z6380,Z3373,Z3373⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4556,Z7555,(R u49 (R u1 Z846 1) 49)⟩,⟨Z1723,(R Z5322 u20 20),Z1723,Z1723⟩,⟨(R u113 Z2720 113),Z5723,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3652,(R (R Z6572 u99 99) u104 104),Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4152,(R (R Z6855 u64 64) u99 99),(R u65 Z32 65)⟩,⟨Z1132,(R (R Z5081 u20 20) u106 106),Z7844,Z1132⟩,⟨(R (R (R Z2053 u8 8) u39 39) u56 56),Z5441,(R (R (R Z2053 u8 8) u39 39) u56 56),(R (R (R Z2053 u8 8) u39 39) u56 56)⟩,⟨Z2979,(R Z6000 u104 104),Z2979,Z2979⟩⟩,⟨⟨(R Z269 u8 8),(R Z4276 u20 20),(R (R Z7144 u64 64) u99 99),(R Z269 u8 8)⟩,⟨(R u93 Z1292 93),Z5164,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u45 Z2385 45),Z5537,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R Z3235 u64 64),Z6196,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z4446,(R Z7361 u64 64),(R (R Z511 u76 76) u106 106)⟩,⟨(R u29 Z1506 29),(R (R Z5251 u79 79) u106 106),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2556 113),(R Z5648 u56 56),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3462,Z6426,Z3462,Z3462⟩⟩,⟨⟨Z923,Z4604,Z7625,Z923⟩,⟨(R Z1787 u39 39),(R Z5346 u20 20),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2772,Z5752,Z2772,Z2772⟩,⟨Z3733,(R (R Z6600 u64 64) u99 99),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4186,(R Z6925 u44 44),(R u65 Z65 65)⟩,⟨Z1156,Z5100,Z1156,Z1156⟩,⟨Z2189,Z5464,Z2189,Z2189⟩,⟨(R u124 Z3031 124),Z6036,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z298,Z4319,(R Z7187 u64 64),Z298⟩,⟨Z1358,(R (R Z5194 u20 20) u79 79),Z1358,Z1358⟩,⟨(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),Z5575,(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64)⟩,⟨(R u124 Z3297 124),Z6228,(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩,⟨⟨(R u28 (R u12 Z568 12) 28),Z4495,(R Z7492 u99 99),(R u28 (R u12 Z568 12) 28)⟩,⟨(R u29 Z1554 29),(R Z5272 u79 79),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2603 113),Z5671,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3527,(R Z6468 u44 44),Z3527,Z3527⟩⟩,⟨⟨Z962,(R Z4671 u106 106),(R (R Z7672 u44 44) u64 64),Z962⟩,⟨Z1858,(R Z5368 u20 20),Z1858,Z1858⟩,⟨Z2802,(R Z5796 u106 106),Z2802,Z2802⟩,⟨Z3793,(R Z6648 u44 44),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4208 u79 79),(R (R Z7002 u44 44) u99 99),(R u1 Z102 1)⟩,⟨Z1200,Z5121,Z1200,Z1200⟩,⟨(R u124 Z2276 124),(R Z5495 u56 56),(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R u124 Z3083 124),(R Z6076 u44 44),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R u72 Z385 72),Z4362,Z7252,(R u72 Z385 72)⟩,⟨(R u28 Z1414 28),(R Z5212 u79 79),(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨(R u113 Z2507 113),Z5598,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3319,Z6288,Z3319,Z3319⟩⟩,⟨⟨(R u80 Z708 80),Z4530,(R Z7530 u64 64),(R u80 Z708 80)⟩,⟨(R Z1604 u79 79),(R Z5301 u79 79),(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨(R u124 Z2663 124),Z5700,(R u124 Z2663 124),(R u124 Z2663 124)⟩,⟨Z3614,(R Z6542 u44 44),Z3614,Z3614⟩⟩,⟨⟨Z1018,Z4704,(R Z7751 u44 44),Z1018⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z5389 u20 20),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2831,(R Z5845 u106 106),Z2831,Z2831⟩,⟨Z3854,Z6692,Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4124 u79 79),(R Z6809 u99 99),(R u65 Z20 65)⟩,⟨(R u93 Z1083 93),(R Z5067 u79 79),(R (R Z7800 u44 44) u104 104),(R u93 Z1083 93)⟩,⟨(R Z1974 u104 104),Z5425,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2893,Z5968,Z2893,Z2893⟩⟩,⟨⟨(R u1 Z201 1),(R Z4248 u79 79),Z7085,(R u1 Z201 1)⟩,⟨(R u72 Z1243 72),Z5147,(R u72 Z1243 72),(R u72 Z1243 72)⟩,⟨(R u109 Z2325 109),Z5522,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R (R Z3181 u46 46) u64 64),Z6150,(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R u12 Z471 12),Z4418,(R Z7319 u64 64),(R u12 Z471 12)⟩,⟨(R u93 Z1493 93),(R Z5236 u79 79),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2528 49),(R Z5632 u106 106),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3384,Z6392,Z3384,Z3384⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4568,(R Z7563 u64 64),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1735,(R Z5328 u20 20),Z1735,Z1735⟩,⟨Z2743,(R (R Z5734 u56 56) u106 106),Z2743,Z2743⟩,⟨Z3689,(R Z6578 u99 99),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4163 u106 106),(R Z6863 u44 44),(R u1 Z37 1)⟩,⟨Z1142,(R Z5086 u20 20),Z1142,Z1142⟩,⟨Z2083,Z5448,Z2083,Z2083⟩,⟨Z2990,Z6008,Z2990,Z2990⟩⟩,⟨⟨(R u72 Z276 72),(R Z4290 u20 20),Z7165,(R u72 Z276 72)⟩,⟨(R u28 Z1310 28),(R Z5177 u106 106),(R u28 Z1310 28),(R u28 Z1310 28)⟩,⟨(R u45 Z2398 45),(R Z5544 u106 106),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3255,(R Z6204 u104 104),Z3255,Z3255⟩⟩,⟨⟨(R u12 Z519 12),(R Z4454 u56 56),(R (R Z7369 u64 64) u99 99),(R u12 Z519 12)⟩,⟨(R u29 Z1510 29),(R Z5257 u79 79),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨Z2575,Z5654,Z2575,Z2575⟩,⟨Z3488,Z6434,Z3488,Z3488⟩⟩,⟨⟨Z927,Z4619,(R Z7645 u44 44),Z927⟩,⟨Z1818,(R Z5351 u20 20),Z1818,Z1818⟩,⟨Z2776,(R Z5769 u106 106),Z2776,Z2776⟩,⟨Z3741,(R Z6608 u104 104),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4190 u20 20) u79 79),(R Z6952 u44 44),(R u65 Z69 65)⟩,⟨Z1165,Z5104,Z1165,Z1165⟩,⟨(R Z2211 u44 44),Z5471,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u124 Z3035 124),Z6048,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z4328,(R Z7207 u104 104),(R (R Z323 u8 8) u39 39)⟩,⟨(R u28 Z1368 28),(R (R Z5198 u20 20) u79 79),(R u28 Z1368 28),(R u28 Z1368 28)⟩,⟨(R u80 Z2477 80),Z5580,(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨(R u124 Z3301 124),Z6244,(R u124 Z3301 124),(R u124 Z3301 124)⟩⟩,⟨⟨Z618,Z4506,Z7497,Z618⟩,⟨(R u29 Z1564 29),(R (R Z5278 u79 79) u106 106),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2616 113),(R Z5676 u56 56),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3545,Z6476,Z3545,Z3545⟩⟩,⟨⟨Z971,(R Z4678 u56 56),(R (R Z7733 u99 99) u104 104),Z971⟩,⟨(R (R Z1865 u99 99) u104 104),(R Z5373 u20 20),(R (R Z1865 u99 99) u104 104),(R (R Z1865 u99 99) u104 104)⟩,⟨(R u103 Z2816 103),(R Z5803 u56 56),(R u103 Z2816 103),(R u103 Z2816 103)⟩,⟨Z3800,Z6658,Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4216 u79 79),(R (R Z7009 u44 44) u104 104),(R u65 Z116 65)⟩,⟨(R (R (R Z1224 u8 8) u20 20) u56 56),Z5126,(R (R (R Z1224 u8 8) u20 20) u56 56),(R (R (R Z1224 u8 8) u20 20) u56 56)⟩,⟨(R u45 Z2304 45),Z5501,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R u124 Z3090 124),Z6084,(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨(R u80 (R u72 Z393 72) 80),Z4370,(R (R Z7265 u44 44) u104 104),(R u80 (R u72 Z393 72) 80)⟩,⟨(R (R u28 (R Z1435 u20 20) 28) u60 60),(R Z5217 u79 79),(R (R u28 (R Z1435 u20 20) 28) u60 60),(R (R u28 (R Z1435 u20 20) 28) u60 60)⟩,⟨(R u113 Z2511 113),Z5603,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3327,Z6352,Z3327,Z3327⟩⟩,⟨⟨Z722,Z4535,(R Z7534 u99 99),Z722⟩,⟨(R u80 Z1642 80),(R Z5306 u79 79),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u124 Z2669 124),Z5707,(R u124 Z2669 124),(R u124 Z2669 124)⟩,⟨Z3619,Z6550,Z3619,Z3619⟩⟩,⟨⟨Z1025,(R Z4715 u56 56),Z7761,Z1025⟩,⟨Z1930,(R (R Z5401 u20 20) u106 106),Z1930,Z1930⟩,⟨Z2867,(R Z5853 u56 56),Z2867,Z2867⟩,⟨Z3866,(R Z6708 u64 64),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4137,(R Z6839 u99 99),(R u65 Z24 65)⟩,⟨Z1105,(R Z5072 u79 79),(R Z7810 u104 104),Z1105⟩,⟨(R u103 Z2023 103),Z5431,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2942,Z5982,Z2942,Z2942⟩⟩,⟨⟨Z244,(R Z4254 u20 20),Z7089,Z244⟩,⟨(R u72 Z1247 72),Z5152,(R u72 Z1247 72),(R u72 Z1247 72)⟩,⟨(R u109 Z2358 109),Z5527,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3199,Z6171,Z3199,Z3199⟩⟩,⟨⟨Z478,Z4427,(R Z7331 u64 64),Z478⟩,⟨(R u93 Z1497 93),(R Z5241 u79 79),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2532 49),(R Z5637 u106 106),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3434,Z6402,Z3434,Z3434⟩⟩,⟨⟨(R Z904 u20 20),Z4584,(R Z7596 u64 64),(R Z904 u20 20)⟩,⟨Z1751,(R (R Z5336 u20 20) u56 56),Z1751,Z1751⟩,⟨(R Z2757 u56 56),(R Z5739 u56 56),(R Z2757 u56 56),(R Z2757 u56 56)⟩,⟨Z3708,(R Z6586 u99 99),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4171,(R Z6877 u64 64),(R u1 Z41 1)⟩,⟨Z1146,Z5090,Z1146,Z1146⟩,⟨(R u109 Z2128 109),Z5453,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z3015,Z6016,Z3015,Z3015⟩⟩,⟨⟨(R u72 Z285 72),(R (R Z4298 u20 20) u56 56),Z7175,(R u72 Z285 72)⟩,⟨Z1327,Z5182,Z1327,Z1327⟩,⟨(R u109 (R u103 Z2419 103) 109),Z5550,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3261,Z6210,Z3261,Z3261⟩⟩,⟨⟨Z554,Z4467,(R (R Z7376 u64 64) u104 104),Z554⟩,⟨(R u93 Z1530 93),(R Z5262 u79 79),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2579 49),(R Z5659 u56 56),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3495,(R Z6448 u64 64),Z3495,Z3495⟩⟩,⟨⟨Z932,(R Z4654 u106 106),(R Z7654 u99 99),Z932⟩,⟨Z1824,(R Z5357 u20 20),Z1824,Z1824⟩,⟨Z2780,Z5774,Z2780,Z2780⟩,⟨Z3760,(R Z6616 u104 104),Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z88,(R Z4198 u79 79),(R Z6973 u99 99),Z88⟩,⟨Z1183,Z5109,Z1183,Z1183⟩,⟨(R Z2236 u99 99),(R Z5477 u56 56),(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨Z3042,Z6056,Z3042,Z3042⟩⟩,⟨⟨(R u72 Z332 72),Z4336,(R Z7214 u64 64),(R u72 Z332 72)⟩,⟨Z1380,(R (R Z5203 u20 20) u79 79),Z1380,Z1380⟩,⟨(R u49 Z2493 49),Z5587,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3305,(R Z6266 u44 44),Z3305,Z3305⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4512,(R Z7504 u104 104),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1568 29),(R Z5284 u79 79),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R (R Z2651 u20 20) u56 56),(R (R Z5689 u56 56) u106 106),(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩,⟨Z3559,(R Z6490 u64 64),Z3559,Z3559⟩⟩,⟨⟨Z981,Z4687,(R Z7737 u99 99),Z981⟩,⟨(R (R Z1869 u99 99) u104 104),(R (R Z5378 u20 20) u56 56),(R (R Z1869 u99 99) u104 104),(R (R Z1869 u99 99) u104 104)⟩,⟨Z2820,Z5810,Z2820,Z2820⟩,⟨Z3822,(R Z6672 u64 64),Z3822,Z3822⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4230 u79 79),(R Z7017 u44 44),(R u65 Z128 65)⟩,⟨(R u72 Z1230 72),Z5132,(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨(R u109 Z2313 109),Z5508,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u124 (R Z3100 u92 92) 124),Z6092,(R u124 (R Z3100 u92 92) 124),(R u124 (R Z3100 u92 92) 124)⟩⟩,⟨⟨(R u1 Z408 1),Z4378,(R (R Z7277 u44 44) u64 64),(R u1 Z408 1)⟩,⟨(R u29 Z1475 29),(R Z5222 u79 79),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u113 Z2515 113),Z5608,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3337,(R Z6366 u99 99),Z3337,Z3337⟩⟩,⟨⟨(R Z748 u16 16),(R Z4540 u56 56),(R Z7540 u104 104),(R Z748 u16 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5313 u20 20),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u124 Z2674 124),Z5712,(R u124 Z2674 124),(R u124 Z2674 124)⟩,⟨Z3635,Z6558,Z3635,Z3635⟩⟩,⟨⟨(R Z1036 u92 92),(R Z4720 u56 56),(R (R Z7770 u99 99) u104 104),(R Z1036 u92 92)⟩,⟨Z1937,(R Z5407 u20 20),Z1937,Z1937⟩,⟨Z2873,(R Z5859 u56 56),Z2873,Z2873⟩,⟨Z3875,(R Z6755 u99 99),Z3875,Z3875⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3880,(R Z6770 u99 99),(R u1 Z6 1)⟩,⟨(R Z1041 u92 92),(R Z5059 u79 79),(R Z7782 u99 99),(R Z1041 u92 92)⟩,⟨Z1956,(R (R Z5414 u20 20) u56 56),Z1956,Z1956⟩,⟨Z2884,(R Z5871 u56 56),Z2884,Z2884⟩⟩,⟨⟨(R u72 Z174 72),(R Z4236 u79 79),Z7039,(R u72 Z174 72)⟩,⟨(R u72 Z1235 72),Z5138,(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨(R u109 Z2318 109),(R Z5514 u106 106),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6120,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u65 Z446 65),Z4399,Z7307,(R u65 Z446 65)⟩,⟨(R u93 Z1486 93),(R (R Z5228 u79 79) u106 106),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2521 113),Z5616,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3353,Z6377,Z3353,Z3353⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z4551,(R Z7546 u44 44),(R u80 (R u72 Z823 72) 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5318 u20 20),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2713 113),Z5719,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3645,(R Z6567 u64 64),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4147,(R (R Z6848 u99 99) u104 104),(R u65 Z29 65)⟩,⟨Z1114,(R Z5077 u20 20),(R (R Z7826 u44 44) u64 64),Z1114⟩,⟨(R (R u103 (R Z2028 u99 99) 103) u104 104),Z5437,(R (R u103 (R Z2028 u99 99) 103) u104 104),(R (R u103 (R Z2028 u99 99) 103) u104 104)⟩,⟨(R Z2970 u60 60),(R Z5994 u99 99),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z265,(R Z4270 u20 20),(R Z7136 u64 64),Z265⟩,⟨(R u93 Z1281 93),Z5160,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z2381 u106 106),Z5533,(R Z2381 u106 106),(R Z2381 u106 106)⟩,⟨Z3209,Z6184,Z3209,Z3209⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R Z4442 u106 106),(R Z7355 u44 44),(R (R Z508 u76 76) u106 106)⟩,⟨(R u29 Z1503 29),(R Z5247 u79 79),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2553 113),(R Z5643 u56 56),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3456,(R Z6416 u99 99),Z3456,Z3456⟩⟩,⟨⟨Z920,Z4599,(R (R Z7611 u64 64) u104 104),Z920⟩,⟨(R Z1762 u106 106),(R Z5342 u20 20),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2769,Z5746,Z2769,Z2769⟩,⟨Z3718,(R Z6596 u99 99),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4182,Z6907,(R u65 Z62 65)⟩,⟨Z1152,Z5096,Z1152,Z1152⟩,⟨(R (R Z2158 u44 44) u46 46),(R Z5460 u56 56),(R (R Z2158 u44 44) u46 46),(R (R Z2158 u44 44) u46 46)⟩,⟨(R u124 Z3028 124),(R Z6028 u64 64),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z290,(R Z4312 u20 20),(R Z7181 u44 44),Z290⟩,⟨(R Z1355 u92 92),(R Z5189 u56 56),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R (R (R Z2457 u16 16) u44 44) u46 46),(R Z5571 u106 106),(R (R (R Z2457 u16 16) u44 44) u46 46),(R (R (R Z2457 u16 16) u44 44) u46 46)⟩,⟨Z3294,Z6220,Z3294,Z3294⟩⟩,⟨⟨(R Z562 u76 76),(R Z4486 u106 106),Z7390,(R Z562 u76 76)⟩,⟨(R u93 Z1535 93),(R Z5268 u79 79),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2590 49),Z5667,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3503,(R Z6462 u104 104),Z3503,Z3503⟩⟩,⟨⟨(R Z958 u20 20),(R (R Z4660 u56 56) u106 106),(R Z7662 u104 104),(R Z958 u20 20)⟩,⟨Z1834,(R Z5363 u20 20),Z1834,Z1834⟩,⟨Z2785,(R Z5784 u56 56),Z2785,Z2785⟩,⟨Z3767,(R Z6632 u44 44),Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4204 u79 79),(R Z6993 u104 104),(R u1 Z99 1)⟩,⟨Z1197,Z5116,Z1197,Z1197⟩,⟨(R Z2241 u99 99),(R Z5492 u106 106),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨(R u124 Z3079 124),(R Z6070 u104 104),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨(R u72 Z380 72),Z4351,(R Z7249 u104 104),(R u72 Z380 72)⟩,⟨(R Z1410 u92 92),(R Z5209 u79 79),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u49 Z2502 49),(R Z5594 u56 56),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3314,Z6276,Z3314,Z3314⟩⟩,⟨⟨(R (R Z693 u16 16) u46 46),Z4520,(R Z7523 u104 104),(R (R Z693 u16 16) u46 46)⟩,⟨(R u93 Z1590 93),(R (R Z5297 u79 79) u106 106),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2660,Z5696,Z2660,Z2660⟩,⟨Z3595,(R Z6537 u104 104),Z3595,Z3595⟩⟩,⟨⟨Z986,(R Z4696 u56 56),(R (R Z7747 u64 64) u104 104),Z986⟩,⟨(R u109 Z1905 109),(R Z5385 u20 20),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2828,(R Z5841 u106 106),Z2828,Z2828⟩,⟨Z3847,Z6683,Z3847,Z3847⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3886,Z6774,(R u1 Z16 1)⟩,⟨(R u93 Z1076 93),(R Z5063 u79 79),(R Z7789 u99 99),(R u93 Z1076 93)⟩,⟨(R Z1971 u104 104),Z5420,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R Z2890 u104 104),Z5958,(R Z2890 u104 104),(R Z2890 u104 104)⟩⟩,⟨⟨(R u72 Z186 72),(R (R Z4240 u56 56) u79 79),(R Z7061 u44 44),(R u72 Z186 72)⟩,⟨Z1240,Z5143,Z1240,Z1240⟩,⟨(R u109 Z2322 109),Z5519,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6140 u104 104),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u12 Z460 12),(R Z4406 u56 56),(R Z7312 u104 104),(R u12 Z460 12)⟩,⟨(R u93 Z1490 93),(R Z5233 u79 79),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2525 49),(R Z5621 u56 56),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3375,Z6382,Z3375,Z3375⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4563 u106 106),(R Z7556 u64 64),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1727,(R (R Z5323 u20 20) u56 56),Z1727,Z1727⟩,⟨Z2731,Z5724,Z2731,Z2731⟩,⟨Z3663,(R (R Z6573 u44 44) u99 99),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4154,(R (R Z6856 u44 44) u104 104),(R u65 Z34 65)⟩,⟨Z1133,(R Z5082 u20 20),Z7846,Z1133⟩,⟨(R (R (R Z2054 u8 8) u39 39) u56 56),Z5442,(R (R (R Z2054 u8 8) u39 39) u56 56),(R (R (R Z2054 u8 8) u39 39) u56 56)⟩,⟨(R u124 Z2983 124),(R Z6002 u44 44),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R Z270 u8 8),(R Z4278 u20 20),(R (R Z7145 u44 44) u104 104),(R Z270 u8 8)⟩,⟨(R u93 Z1293 93),(R Z5172 u106 106),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u45 Z2386 45),(R Z5538 u56 56),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3237,(R Z6198 u99 99),Z3237,Z3237⟩⟩,⟨⟨Z512,Z4450,(R (R Z7362 u99 99) u104 104),Z512⟩,⟨(R u29 Z1507 29),(R Z5253 u79 79),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2557 113),(R Z5649 u56 56),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3463,Z6428,Z3463,Z3463⟩⟩,⟨⟨Z924,(R Z4606 u56 56),(R Z7626 u64 64),Z924⟩,⟨(R Z1788 u39 39),(R Z5347 u20 20),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2773,Z5756,Z2773,Z2773⟩,⟨Z3735,(R (R Z6602 u44 44) u104 104),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4187,Z6947,(R u65 Z66 65)⟩,⟨Z1158,Z5101,Z1158,Z1158⟩,⟨Z2203,(R Z5466 u106 106),Z2203,Z2203⟩,⟨(R u124 Z3032 124),Z6038,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z300,Z4322,Z7202,Z300⟩,⟨(R Z1359 u92 92),(R (R Z5195 u20 20) u79 79),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u80 Z2468 80),Z5576,(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3298,(R Z6232 u64 64),Z3298,Z3298⟩⟩,⟨⟨(R u28 (R u12 Z573 12) 28),Z4496,(R Z7493 u104 104),(R u28 (R u12 Z573 12) 28)⟩,⟨(R u29 Z1555 29),(R (R Z5273 u56 56) u79 79),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2605 113),(R Z5673 u106 106),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3528,Z6470,Z3528,Z3528⟩⟩,⟨⟨Z967,(R Z4672 u106 106),Z7680,Z967⟩,⟨Z1859,(R (R Z5369 u20 20) u56 56),Z1859,Z1859⟩,⟨Z2805,(R Z5797 u106 106),Z2805,Z2805⟩,⟨Z3794,(R (R Z6652 u44 44) u64 64),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4210 u79 79),(R Z7003 u99 99),(R u1 Z103 1)⟩,⟨Z1201,Z5122,Z1201,Z1201⟩,⟨(R u124 Z2285 124),Z5497,(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨(R u124 Z3084 124),Z6078,(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨(R u80 (R u72 Z387 72) 80),Z4364,(R Z7256 u64 64),(R u80 (R u72 Z387 72) 80)⟩,⟨(R u28 (R u12 Z1416 12) 28),(R Z5213 u79 79),(R u28 (R u12 Z1416 12) 28),(R u28 (R u12 Z1416 12) 28)⟩,⟨(R u113 Z2508 113),Z5599,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3320,(R Z6289 u64 64),Z3320,Z3320⟩⟩,⟨⟨(R u80 Z710 80),Z4531,(R (R Z7531 u99 99) u104 104),(R u80 Z710 80)⟩,⟨Z1606,(R Z5302 u79 79),Z1606,Z1606⟩,⟨(R u124 Z2665 124),Z5701,(R u124 Z2665 124),(R u124 Z2665 124)⟩,⟨Z3615,(R Z6544 u44 44),Z3615,Z3615⟩⟩,⟨⟨Z1019,Z4707,(R Z7752 u44 44),Z1019⟩,⟨Z1924,(R (R Z5397 u20 20) u106 106),Z1924,Z1924⟩,⟨(R u103 Z2832 103),(R Z5846 u106 106),(R u103 Z2832 103),(R u103 Z2832 103)⟩,⟨Z3855,Z6696,Z3855,Z3855⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4126 u20 20),(R Z6817 u64 64),(R u65 Z21 65)⟩,⟨Z1091,(R Z5068 u79 79),(R (R Z7801 u44 44) u104 104),Z1091⟩,⟨Z1975,(R Z5427 u56 56),Z1975,Z1975⟩,⟨(R u49 Z2895 49),Z5974,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4251 u79 79),(R Z7086 u99 99),(R u65 Z221 65)⟩,⟨(R u72 Z1244 72),Z5148,(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨(R u109 Z2326 109),Z5523,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R (R Z3182 u46 46) u64 64),Z6164,(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R u12 Z472 12),Z4420,Z7320,(R u12 Z472 12)⟩,⟨(R u93 Z1494 93),(R Z5237 u79 79),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2529 49),(R Z5633 u106 106),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3385,Z6396,Z3385,Z3385⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4572,Z7576,(R u113 (R u65 Z875 65) 113)⟩,⟨Z1736,(R Z5329 u20 20),Z1736,Z1736⟩,⟨Z2751,(R Z5736 u106 106),Z2751,Z2751⟩,⟨Z3690,(R Z6580 u99 99),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4166,(R (R Z6868 u44 44) u64 64),(R u1 Z38 1)⟩,⟨Z1143,(R Z5087 u20 20),Z1143,Z1143⟩,⟨(R u45 Z2084 45),Z5449,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z2997 u106 106),Z6010,(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨(R u72 Z277 72),(R Z4294 u20 20),(R Z7166 u64 64),(R u72 Z277 72)⟩,⟨(R u28 Z1321 28),Z5178,(R u28 Z1321 28),(R u28 Z1321 28)⟩,⟨(R u109 Z2409 109),Z5546,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3258,(R Z6206 u44 44),Z3258,Z3258⟩⟩,⟨⟨(R u12 Z522 12),Z4462,(R (R Z7370 u44 44) u104 104),(R u12 Z522 12)⟩,⟨(R u93 Z1527 93),(R Z5258 u79 79),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2576 49),(R Z5656 u106 106),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3489,Z6436,Z3489,Z3489⟩⟩,⟨⟨Z929,Z4620,(R Z7651 u64 64),Z929⟩,⟨Z1819,(R Z5352 u20 20),Z1819,Z1819⟩,⟨Z2777,(R (R Z5770 u56 56) u106 106),Z2777,Z2777⟩,⟨Z3756,(R Z6610 u104 104),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4192 u20 20) u79 79),Z6953,(R u65 Z70 65)⟩,⟨Z1167,Z5105,Z1167,Z1167⟩,⟨(R Z2212 u44 44),Z5472,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3037,Z6050,Z3037,Z3037⟩⟩,⟨⟨(R (R Z325 u8 8) u39 39),Z4330,(R Z7208 u44 44),(R (R Z325 u8 8) u39 39)⟩,⟨(R u28 Z1369 28),(R (R Z5199 u20 20) u79 79),(R u28 Z1369 28),(R u28 Z1369 28)⟩,⟨(R u80 Z2480 80),(R Z5582 u56 56),(R u80 Z2480 80),(R u80 Z2480 80)⟩,⟨(R u124 Z3302 124),Z6256,(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4507,(R Z7500 u64 64),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1565 29),(R Z5279 u79 79),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R Z2626 u99 99),Z5679,(R Z2626 u99 99),(R Z2626 u99 99)⟩,⟨Z3546,Z6480,Z3546,Z3546⟩⟩,⟨⟨Z972,(R Z4679 u56 56),(R (R Z7734 u44 44) u99 99),Z972⟩,⟨(R (R Z1866 u99 99) u104 104),(R (R Z5375 u20 20) u106 106),(R (R Z1866 u99 99) u104 104),(R (R Z1866 u99 99) u104 104)⟩,⟨Z2817,Z5805,Z2817,Z2817⟩,⟨Z3811,Z6660,Z3811,Z3811⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4220 u79 79),(R Z7011 u104 104),(R u65 Z117 65)⟩,⟨(R (R (R Z1227 u8 8) u20 20) u56 56),Z5127,(R (R (R Z1227 u8 8) u20 20) u56 56),(R (R (R Z1227 u8 8) u20 20) u56 56)⟩,⟨(R u45 Z2305 45),Z5502,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R u124 Z3092 124),Z6086,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R u80 (R u72 Z396 72) 80),Z4373,(R Z7266 u104 104),(R u80 (R u72 Z396 72) 80)⟩,⟨(R u29 Z1468 29),(R (R Z5218 u56 56) u79 79),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u113 Z2512 113),(R Z5604 u56 56),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3328,Z6354,Z3328,Z3328⟩⟩,⟨⟨(R Z745 u16 16),Z4536,(R Z7536 u99 99),(R Z745 u16 16)⟩,⟨(R u80 Z1648 80),(R (R Z5308 u56 56) u79 79),(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u124 Z2671 124),Z5708,(R u124 Z2671 124),(R u124 Z2671 124)⟩,⟨Z3620,Z6552,Z3620,Z3620⟩⟩,⟨⟨Z1028,(R Z4716 u56 56),(R Z7762 u64 64),Z1028⟩,⟨Z1931,(R Z5403 u20 20),Z1931,Z1931⟩,⟨Z2868,Z5855,Z2868,Z2868⟩,⟨Z3868,(R Z6712 u64 64),Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4138,(R Z6840 u104 104),(R u65 Z25 65)⟩,⟨Z1107,(R Z5073 u20 20),(R (R Z7811 u64 64) u104 104),Z1107⟩,⟨(R (R u103 (R Z2024 u99 99) 103) u104 104),Z5432,(R (R u103 (R Z2024 u99 99) 103) u104 104),(R (R u103 (R Z2024 u99 99) 103) u104 104)⟩,⟨Z2946,Z5984,Z2946,Z2946⟩⟩,⟨⟨Z247,(R Z4256 u20 20),Z7090,Z247⟩,⟨Z1249,(R Z5153 u56 56),Z1249,Z1249⟩,⟨(R u109 Z2359 109),(R Z5528 u56 56),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3205,Z6172,Z3205,Z3205⟩⟩,⟨⟨Z491,Z4430,Z7339,Z491⟩,⟨(R u93 Z1499 93),(R Z5242 u79 79),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2549 113),Z5638,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3451,Z6404,Z3451,Z3451⟩⟩,⟨⟨(R Z905 u20 20),Z4587,(R (R Z7598 u44 44) u99 99),(R Z905 u20 20)⟩,⟨Z1757,(R Z5338 u20 20),Z1757,Z1757⟩,⟨Z2762,Z5741,Z2762,Z2762⟩,⟨Z3710,(R Z6588 u99 99),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4172,(R Z6880 u64 64),(R u1 Z42 1)⟩,⟨Z1147,Z5091,Z1147,Z1147⟩,⟨(R Z2133 u106 106),Z5454,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3016,Z6018,Z3016,Z3016⟩⟩,⟨⟨(R u72 Z286 72),(R (R Z4300 u20 20) u56 56),Z7176,(R u72 Z286 72)⟩,⟨Z1341,(R Z5183 u56 56),Z1341,Z1341⟩,⟨(R u109 Z2420 109),Z5553,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3263,Z6212,Z3263,Z3263⟩⟩,⟨⟨Z558,Z4469,(R Z7377 u44 44),Z558⟩,⟨(R u93 Z1531 93),(R Z5263 u79 79),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2586 49),Z5661,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3496,Z6454,Z3496,Z3496⟩⟩,⟨⟨Z933,(R Z4655 u106 106),(R Z7655 u99 99),Z933⟩,⟨Z1825,(R Z5358 u20 20),Z1825,Z1825⟩,⟨Z2781,Z5777,Z2781,Z2781⟩,⟨Z3762,(R Z6618 u104 104),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4200 u79 79),(R Z6974 u104 104),(R u1 Z89 1)⟩,⟨Z1187,Z5110,Z1187,Z1187⟩,⟨(R Z2237 u99 99),Z5479,(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨Z3043,Z6062,Z3043,Z3043⟩⟩,⟨⟨(R u103 (R u72 Z333 72) 103),(R Z4342 u106 106),(R Z7231 u44 44),(R u103 (R u72 Z333 72) 103)⟩,⟨Z1406,(R (R (R Z5204 u20 20) u56 56) u79 79),Z1406,Z1406⟩,⟨(R u49 Z2494 49),Z5588,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3306,(R Z6267 u44 44),Z3306,Z3306⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4514,(R Z7505 u44 44),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1569 29),(R (R Z5292 u79 79) u106 106),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R (R Z2652 u20 20) u60 60),(R Z5691 u106 106),(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩,⟨Z3585,(R Z6492 u64 64),Z3585,Z3585⟩⟩,⟨⟨Z982,Z4691,(R (R Z7740 u64 64) u99 99),Z982⟩,⟨(R Z1870 u104 104),(R Z5380 u20 20),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u103 Z2821 103),(R Z5812 u56 56),(R u103 Z2821 103),(R u103 Z2821 103)⟩,⟨Z3823,Z6676,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R Z139 u99 99),(R Z4231 u79 79),(R (R Z7021 u44 44) u64 64),(R Z139 u99 99)⟩,⟨Z1231,Z5133,Z1231,Z1231⟩,⟨(R u109 Z2314 109),Z5509,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u124 (R Z3101 u92 92) 124),Z6094,(R u124 (R Z3101 u92 92) 124),(R u124 (R Z3101 u92 92) 124)⟩⟩,⟨⟨(R u1 Z420 1),Z4380,(R Z7282 u64 64),(R u1 Z420 1)⟩,⟨(R u29 Z1476 29),(R Z5223 u79 79),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u113 Z2516 113),(R Z5610 u106 106),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3339,(R Z6368 u99 99),Z3339,Z3339⟩⟩,⟨⟨Z750,Z4546,(R Z7541 u104 104),Z750⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5314 u20 20),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2677,(R Z5713 u56 56),Z2677,Z2677⟩,⟨Z3639,Z6560,Z3639,Z3639⟩⟩,⟨⟨(R Z1037 u92 92),Z4731,(R (R (R Z7775 u64 64) u99 99) u104 104),(R Z1037 u92 92)⟩,⟨Z1940,(R (R Z5408 u20 20) u56 56),Z1940,Z1940⟩,⟨Z2875,Z5862,Z2875,Z2875⟩,⟨Z3876,(R Z6756 u104 104),Z3876,Z3876⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3881,(R Z6771 u104 104),(R u1 Z7 1)⟩,⟨Z1042,(R Z5060 u79 79),(R Z7783 u99 99),Z1042⟩,⟨Z1957,(R Z5417 u20 20),Z1957,Z1957⟩,⟨(R Z2887 u104 104),Z5907,(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨(R u72 Z179 72),(R (R Z4237 u56 56) u79 79),Z7054,(R u72 Z179 72)⟩,⟨Z1236,Z5139,Z1236,Z1236⟩,⟨(R u109 Z2319 109),Z5515,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6132,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u65 Z447 65),Z4400,Z7308,(R u65 Z447 65)⟩,⟨(R u93 Z1487 93),(R Z5229 u79 79),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2522,(R Z5618 u106 106),Z2522,Z2522⟩,⟨Z3357,Z6378,Z3357,Z3357⟩⟩,⟨⟨(R u80 (R (R Z826 u76 76) u79 79) 80),Z4552,(R Z7547 u44 44),(R u80 (R (R Z826 u76 76) u79 79) 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5320 u20 20) u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2714 113),Z5720,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3649,(R Z6568 u64 64),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4148,(R (R Z6849 u44 44) u99 99),(R u65 Z30 65)⟩,⟨Z1117,(R Z5078 u20 20),(R (R Z7831 u44 44) u64 64),Z1117⟩,⟨(R u103 (R Z2029 u99 99) 103),Z5438,(R u103 (R Z2029 u99 99) 103),(R u103 (R Z2029 u99 99) 103)⟩,⟨(R u124 Z2973 124),(R Z5996 u99 99),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨Z267,(R Z4271 u20 20),(R (R Z7138 u44 44) u99 99),Z267⟩,⟨(R u93 Z1286 93),(R Z5161 u56 56),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2382,(R Z5535 u106 106),Z2382,Z2382⟩,⟨Z3211,Z6186,Z3211,Z3211⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R Z4444 u106 106),Z7356,(R (R Z509 u76 76) u106 106)⟩,⟨(R u29 Z1504 29),(R Z5248 u79 79),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2554 113),Z5645,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3458,(R Z6418 u104 104),Z3458,Z3458⟩⟩,⟨⟨Z921,Z4600,(R (R Z7617 u44 44) u64 64),Z921⟩,⟨(R Z1763 u106 106),(R Z5343 u20 20),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2770,(R Z5748 u56 56),Z2770,Z2770⟩,⟨Z3719,(R (R Z6598 u64 64) u99 99),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4183,(R Z6910 u44 44),(R u65 Z63 65)⟩,⟨Z1154,Z5097,Z1154,Z1154⟩,⟨(R (R Z2159 u44 44) u46 46),Z5462,(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨(R u124 Z3029 124),Z6032,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z291,Z4313,Z7182,Z291⟩,⟨(R Z1356 u92 92),Z5192,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64),Z5572,(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64)⟩,⟨(R u124 Z3295 124),Z6222,(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩,⟨⟨(R (R Z563 u76 76) u79 79),Z4491,(R Z7391 u64 64),(R (R Z563 u76 76) u79 79)⟩,⟨(R u93 Z1536 93),(R (R Z5270 u79 79) u106 106),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 Z2591 49),(R Z5668 u56 56),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3505,(R Z6464 u104 104),Z3505,Z3505⟩⟩,⟨⟨(R Z959 u20 20),(R Z4666 u106 106),(R (R Z7666 u64 64) u104 104),(R Z959 u20 20)⟩,⟨Z1837,(R Z5364 u20 20),Z1837,Z1837⟩,⟨Z2786,(R Z5785 u56 56),Z2786,Z2786⟩,⟨Z3771,(R Z6636 u44 44),Z3771,Z3771⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4206 u79 79),(R Z6994 u44 44),(R u1 Z100 1)⟩,⟨Z1198,Z5117,Z1198,Z1198⟩,⟨Z2273,(R Z5493 u106 106),Z2273,Z2273⟩,⟨(R u124 Z3080 124),(R Z6072 u104 104),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z4352,(R Z7250 u44 44),(R u80 (R u72 Z381 72) 80)⟩,⟨(R Z1411 u92 92),(R Z5210 u79 79),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u49 Z2505 49),Z5596,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3317,Z6278,Z3317,Z3317⟩⟩,⟨⟨(R (R Z694 u16 16) u46 46),(R Z4526 u106 106),(R Z7524 u44 44),(R (R Z694 u16 16) u46 46)⟩,⟨(R u93 Z1592 93),(R Z5298 u79 79),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2661,Z5697,Z2661,Z2661⟩,⟨Z3596,(R Z6538 u104 104),Z3596,Z3596⟩⟩,⟨⟨Z988,Z4702,(R Z7748 u44 44),Z988⟩,⟨(R u109 Z1906 109),(R (R Z5386 u20 20) u56 56),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u103 Z2829 103),(R Z5842 u106 106),(R u103 Z2829 103),(R u103 Z2829 103)⟩,⟨Z3850,Z6684,Z3850,Z3850⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4122 u79 79),(R Z6778 u64 64),(R u1 Z18 1)⟩,⟨(R u93 Z1077 93),(R Z5064 u79 79),(R (R Z7797 u44 44) u104 104),(R u93 Z1077 93)⟩,⟨(R Z1972 u104 104),Z5422,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R Z2891 u104 104),Z5962,(R Z2891 u104 104),(R Z2891 u104 104)⟩⟩,⟨⟨(R Z191 u76 76),(R Z4246 u79 79),Z7064,(R Z191 u76 76)⟩,⟨(R u72 Z1241 72),(R Z5144 u56 56),(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨(R u109 Z2323 109),Z5520,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6144 u44 44),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z465,Z4414,(R Z7313 u44 44),Z465⟩,⟨(R u93 Z1491 93),(R Z5234 u79 79),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2526 49),Z5623,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3378,Z6384,Z3378,Z3378⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4564 u106 106),Z7559,(R u49 (R u1 Z850 1) 49)⟩,⟨Z1730,(R Z5326 u20 20),Z1730,Z1730⟩,⟨Z2734,(R Z5732 u106 106),Z2734,Z2734⟩,⟨Z3672,(R (R Z6574 u44 44) u99 99),Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z35,Z4155,(R Z6857 u104 104),Z35⟩,⟨Z1134,(R Z5083 u20 20),(R Z7848 u64 64),Z1134⟩,⟨(R (R (R Z2055 u8 8) u39 39) u56 56),Z5443,(R (R (R Z2055 u8 8) u39 39) u56 56),(R (R (R Z2055 u8 8) u39 39) u56 56)⟩,⟨(R u124 Z2985 124),(R Z6004 u44 44),(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨(R Z271 u8 8),(R Z4280 u20 20),(R (R Z7151 u64 64) u104 104),(R Z271 u8 8)⟩,⟨(R u93 Z1299 93),(R Z5173 u106 106),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u45 Z2394 45),Z5540,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3242,(R Z6200 u99 99),Z3242,Z3242⟩⟩,⟨⟨(R u12 Z513 12),Z4451,(R (R Z7363 u44 44) u99 99),(R u12 Z513 12)⟩,⟨(R u29 Z1508 29),(R (R Z5254 u56 56) u79 79),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2558 113),Z5652,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3465,Z6430,Z3465,Z3465⟩⟩,⟨⟨Z925,(R Z4608 u56 56),(R Z7629 u64 64),Z925⟩,⟨Z1789,(R (R Z5348 u20 20) u56 56),Z1789,Z1789⟩,⟨Z2774,(R Z5757 u56 56),Z2774,Z2774⟩,⟨Z3737,(R (R Z6604 u44 44) u104 104),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4188,(R Z6950 u99 99),(R u65 Z67 65)⟩,⟨Z1160,Z5102,Z1160,Z1160⟩,⟨Z2206,Z5468,Z2206,Z2206⟩,⟨(R u124 Z3033 124),Z6040,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z317,Z4326,Z7203,Z317⟩,⟨Z1360,(R (R Z5196 u20 20) u79 79),Z1360,Z1360⟩,⟨(R u80 Z2471 80),(R Z5577 u56 56),(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3299,Z6238,Z3299,Z3299⟩⟩,⟨⟨(R u28 (R u12 Z579 12) 28),(R Z4498 u56 56),(R Z7494 u44 44),(R u28 (R u12 Z579 12) 28)⟩,⟨(R u29 Z1556 29),(R Z5275 u79 79),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2612 113),Z5674,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3531,Z6472,Z3531,Z3531⟩⟩,⟨⟨Z968,Z4675,(R Z7684 u64 64),Z968⟩,⟨Z1860,(R Z5371 u20 20),Z1860,Z1860⟩,⟨(R (R Z2810 u39 39) u56 56),(R (R Z5798 u56 56) u106 106),(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩,⟨Z3795,Z6654,Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4211 u79 79),(R Z7004 u99 99),(R u1 Z104 1)⟩,⟨Z1203,(R Z5123 u56 56),Z1203,Z1203⟩,⟨(R (R Z2290 u76 76) u106 106),Z5498,(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨(R u124 Z3086 124),Z6080,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z4366,(R (R Z7257 u99 99) u104 104),(R u80 (R u72 Z390 72) 80)⟩,⟨(R u28 (R u12 Z1419 12) 28),(R (R Z5215 u79 79) u106 106),(R u28 (R u12 Z1419 12) 28),(R u28 (R u12 Z1419 12) 28)⟩,⟨(R u113 Z2509 113),(R Z5601 u106 106),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3321,(R Z6292 u64 64),Z3321,Z3321⟩⟩,⟨⟨Z714,Z4532,(R (R Z7532 u44 44) u99 99),Z714⟩,⟨(R (R Z1630 u16 16) u64 64),(R (R Z5303 u56 56) u79 79),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨Z2667,(R Z5703 u56 56),Z2667,Z2667⟩,⟨Z3617,Z6546,Z3617,Z3617⟩⟩,⟨⟨Z1021,Z4708,(R (R Z7753 u44 44) u64 64),Z1021⟩,⟨Z1925,(R (R Z5398 u20 20) u106 106),Z1925,Z1925⟩,⟨(R u103 Z2833 103),(R (R Z5848 u56 56) u106 106),(R u103 Z2833 103),(R u103 Z2833 103)⟩,⟨Z3857,(R Z6700 u64 64),Z3857,Z3857⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4130,(R Z6821 u104 104),(R u65 Z22 65)⟩,⟨Z1095,(R (R Z5069 u56 56) u79 79),(R (R (R Z7802 u44 44) u64 64) u104 104),Z1095⟩,⟨(R Z1976 u104 104),Z5429,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u113 Z2921 113),Z5978,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4252 u79 79),(R Z7087 u104 104),(R u65 Z226 65)⟩,⟨Z1245,(R Z5150 u106 106),Z1245,Z1245⟩,⟨(R u109 Z2328 109),(R Z5525 u106 106),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3183 u46 46),(R Z6168 u64 64),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R u12 Z475 12),Z4422,(R Z7323 u99 99),(R u12 Z475 12)⟩,⟨(R u93 Z1495 93),(R Z5238 u79 79),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2530 49),(R (R Z5634 u56 56) u106 106),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3430,(R Z6398 u64 64),Z3430,Z3430⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4574 u56 56),(R Z7577 u64 64),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1737,(R Z5334 u20 20),Z1737,Z1737⟩,⟨Z2754,(R Z5737 u106 106),Z2754,Z2754⟩,⟨Z3691,(R Z6582 u99 99),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4167,(R Z6873 u64 64),(R u1 Z39 1)⟩,⟨Z1144,Z5088,Z1144,Z1144⟩,⟨(R u109 Z2121 109),(R Z5450 u56 56),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2999,Z6012,Z2999,Z2999⟩⟩,⟨⟨Z282,(R Z4295 u20 20),(R Z7169 u64 64),Z282⟩,⟨(R u28 Z1322 28),(R Z5179 u56 56),(R u28 Z1322 28),(R u28 Z1322 28)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z5547 u56 56),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3259,(R Z6207 u44 44),Z3259,Z3259⟩⟩,⟨⟨Z531,Z4463,(R Z7371 u104 104),Z531⟩,⟨(R u93 Z1528 93),(R Z5259 u79 79),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2577 49),Z5657,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3491,Z6440,Z3491,Z3491⟩⟩,⟨⟨Z930,(R Z4651 u106 106),(R (R Z7652 u99 99) u104 104),Z930⟩,⟨Z1821,(R Z5353 u20 20),Z1821,Z1821⟩,⟨Z2778,(R Z5772 u106 106),Z2778,Z2778⟩,⟨Z3758,(R Z6612 u104 104),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4194 u79 79),(R Z6958 u64 64),(R u65 Z71 65)⟩,⟨Z1172,Z5106,Z1172,Z1172⟩,⟨Z2219,(R Z5474 u106 106),Z2219,Z2219⟩,⟨Z3038,Z6052,Z3038,Z3038⟩⟩,⟨⟨(R u72 Z329 72),Z4332,Z7209,(R u72 Z329 72)⟩,⟨(R u28 Z1370 28),(R (R (R Z5201 u20 20) u79 79) u106 106),(R u28 Z1370 28),(R u28 Z1370 28)⟩,⟨(R Z2482 u104 104),(R Z5583 u56 56),(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨(R u124 Z3303 124),(R Z6258 u99 99),(R u124 Z3303 124),(R u124 Z3303 124)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4510,Z7502,(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1566 29),(R (R Z5281 u56 56) u79 79),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2628,(R Z5687 u106 106),Z2628,Z2628⟩,⟨Z3547,Z6484,Z3547,Z3547⟩⟩,⟨⟨Z979,(R Z4680 u56 56),(R Z7735 u99 99),Z979⟩,⟨(R (R Z1867 u99 99) u104 104),(R Z5376 u20 20),(R (R Z1867 u99 99) u104 104),(R (R Z1867 u99 99) u104 104)⟩,⟨Z2818,Z5806,Z2818,Z2818⟩,⟨Z3813,Z6664,Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4227 u79 79) u106 106),(R (R Z7015 u64 64) u104 104),(R u65 Z125 65)⟩,⟨Z1228,Z5128,Z1228,Z1228⟩,⟨(R u45 Z2306 45),(R Z5504 u56 56),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u124 Z3095 124),Z6088,(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨(R (R u72 Z402 72) u104 104),Z4374,(R (R Z7271 u64 64) u104 104),(R (R u72 Z402 72) u104 104)⟩,⟨(R u29 Z1471 29),(R Z5220 u79 79),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u113 Z2513 113),Z5606,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3331,Z6356,Z3331,Z3331⟩⟩,⟨⟨(R Z746 u16 16),(R Z4538 u56 56),(R (R Z7538 u64 64) u99 99),(R Z746 u16 16)⟩,⟨(R u80 Z1652 80),(R (R Z5309 u56 56) u79 79),(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R u124 Z2672 124),(R Z5710 u106 106),(R u124 Z2672 124),(R u124 Z2672 124)⟩,⟨Z3632,Z6554,Z3632,Z3632⟩⟩,⟨⟨Z1031,(R Z4718 u56 56),(R Z7765 u64 64),Z1031⟩,⟨Z1934,(R (R Z5404 u20 20) u56 56),Z1934,Z1934⟩,⟨Z2870,Z5856,Z2870,Z2870⟩,⟨Z3873,(R Z6724 u44 44),Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4142,(R Z6841 u44 44),(R u65 Z26 65)⟩,⟨Z1108,(R Z5074 u20 20),(R (R Z7814 u64 64) u104 104),Z1108⟩,⟨(R (R u103 (R Z2025 u99 99) 103) u104 104),Z5433,(R (R u103 (R Z2025 u99 99) 103) u104 104),(R (R u103 (R Z2025 u99 99) 103) u104 104)⟩,⟨Z2952,Z5990,Z2952,Z2952⟩⟩,⟨⟨Z255,(R Z4258 u20 20),(R Z7106 u64 64),Z255⟩,⟨Z1254,Z5155,Z1254,Z1254⟩,⟨(R u109 Z2363 109),Z5530,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3206,Z6178,Z3206,Z3206⟩⟩,⟨⟨Z502,Z4432,Z7341,Z502⟩,⟨Z1500,(R (R Z5243 u56 56) u79 79),Z1500,Z1500⟩,⟨(R u113 Z2550 113),(R Z5639 u56 56),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3452,Z6410,Z3452,Z3452⟩⟩,⟨⟨(R Z906 u20 20),Z4588,(R Z7599 u99 99),(R Z906 u20 20)⟩,⟨(R Z1759 u106 106),(R Z5339 u20 20),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2763,Z5742,Z2763,Z2763⟩,⟨Z3712,(R Z6590 u99 99),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4174 u56 56),Z6887,(R u1 Z43 1)⟩,⟨Z1148,Z5092,Z1148,Z1148⟩,⟨Z2146,(R Z5457 u106 106),Z2146,Z2146⟩,⟨Z3018,Z6020,Z3018,Z3018⟩⟩,⟨⟨(R u72 Z287 72),(R Z4306 u20 20),Z7178,(R u72 Z287 72)⟩,⟨Z1350,Z5185,Z1350,Z1350⟩,⟨(R u109 (R u103 Z2422 103) 109),(R Z5555 u56 56),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨(R u124 Z3291 124),Z6214,(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨(R (R Z559 u76 76) u79 79),Z4470,(R Z7378 u44 44),(R (R Z559 u76 76) u79 79)⟩,⟨(R u93 Z1532 93),(R (R Z5264 u56 56) u79 79),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2587 49),Z5662,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3498,Z6456,Z3498,Z3498⟩⟩,⟨⟨Z934,(R Z4656 u106 106),(R (R Z7659 u64 64) u99 99),Z934⟩,⟨Z1828,(R (R Z5359 u20 20) u56 56),Z1828,Z1828⟩,⟨Z2782,Z5778,Z2782,Z2782⟩,⟨Z3763,(R Z6620 u104 104),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4201 u79 79),(R Z6975 u44 44),(R u1 Z90 1)⟩,⟨Z1193,(R Z5111 u56 56),Z1193,Z1193⟩,⟨Z2238,Z5480,Z2238,Z2238⟩,⟨Z3044,Z6064,Z3044,Z3044⟩⟩,⟨⟨(R u103 (R u72 Z336 72) 103),(R Z4343 u106 106),Z7235,(R u103 (R u72 Z336 72) 103)⟩,⟨(R Z1407 u92 92),(R (R Z5206 u20 20) u79 79),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u49 Z2497 49),Z5589,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨(R u124 Z3307 124),(R Z6268 u44 44),(R u124 Z3307 124),(R u124 Z3307 124)⟩⟩,⟨⟨Z671,Z4516,Z7506,Z671⟩,⟨(R u93 Z1580 93),(R (R Z5293 u79 79) u106 106),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R (R Z2653 u20 20) u56 56) u60 60),(R Z5692 u106 106),(R (R (R Z2653 u20 20) u56 56) u60 60),(R (R (R Z2653 u20 20) u56 56) u60 60)⟩,⟨Z3589,(R Z6533 u99 99),Z3589,Z3589⟩⟩,⟨⟨Z983,Z4692,(R (R Z7741 u44 44) u104 104),Z983⟩,⟨Z1871,(R Z5381 u20 20),Z1871,Z1871⟩,⟨Z2822,(R Z5813 u56 56),Z2822,Z2822⟩,⟨Z3830,Z6680,Z3830,Z3830⟩⟩⟩,⟨⟨⟨Z141,(R Z4232 u79 79),Z7029,Z141⟩,⟨Z1232,(R Z5134 u56 56),Z1232,Z1232⟩,⟨(R u109 Z2315 109),Z5510,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u124 (R Z3102 u92 92) 124),Z6096,(R u124 (R Z3102 u92 92) 124),(R u124 (R Z3102 u92 92) 124)⟩⟩,⟨⟨(R u65 Z434 65),Z4381,Z7284,(R u65 Z434 65)⟩,⟨(R u29 Z1483 29),(R Z5224 u79 79),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u113 Z2517 113),Z5612,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3341,(R Z6369 u104 104),Z3341,Z3341⟩⟩,⟨⟨(R u80 (R u72 Z817 72) 80),Z4547,(R Z7543 u104 104),(R u80 (R u72 Z817 72) 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5315 u20 20),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2682 49),Z5715,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3641,Z6564,Z3641,Z3641⟩⟩,⟨⟨Z1038,Z4732,(R (R Z7776 u44 44) u99 99),Z1038⟩,⟨Z1943,(R Z5410 u20 20),Z1943,Z1943⟩,⟨Z2877,(R Z5864 u56 56),Z2877,Z2877⟩,⟨Z3877,(R Z6757 u44 44),Z3877,Z3877⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37371 ok37371)
