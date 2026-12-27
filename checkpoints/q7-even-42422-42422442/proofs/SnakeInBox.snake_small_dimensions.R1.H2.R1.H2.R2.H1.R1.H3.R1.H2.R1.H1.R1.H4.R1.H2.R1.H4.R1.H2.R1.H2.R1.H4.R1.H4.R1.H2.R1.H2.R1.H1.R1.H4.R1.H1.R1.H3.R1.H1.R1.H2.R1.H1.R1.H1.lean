import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s11987 : Store4 := (node (node (node (node (node (lf 155659) (lf 12416639157) (lf 69826975031351) (lf 135256305746036)) (node (lf 7527046286980976582794) (lf 1153027620231119024) (lf 3490077) (lf 7527046286980976582794)) (node (lf 1302683) (lf 12544308438262509879316) (lf 3187075) (lf 1302683)) (node (lf 90673421238057828838834188) (lf 1585337444088922204) (lf 1572928) (lf 90673421238057828838834188))) (node (node (lf 4630814725) (lf 1466539) (lf 2089211) (lf 4630814725)) (node (lf 26939175854093) (lf 4765294601) (lf 3391789) (lf 26939175854093)) (node (lf 855771350710796430) (lf 135804116066455) (lf 85771570872336) (lf 855771350710796430)) (node (lf 11142328850567259275278) (lf 7047258149) (lf 139650862661696) (lf 11142328850567259275278))) (node (node (lf 10134560903) (lf 12685058205) (lf 2105473) (lf 10134560903)) (node (lf 14161191059) (lf 114912724082829) (lf 3408193) (lf 14161191059)) (node (lf 11879637157) (lf 6510321749) (lf 94567664025616) (lf 11879637157)) (node (lf 64325255864371) (lf 15638257863) (lf 135249460641806) (lf 64325255864371))) (node (node (lf 24740957921293) (lf 17114341567) (lf 3547567) (lf 24740957921293)) (node (lf 1237015) (lf 6510223437) (lf 3375457) (lf 1237015)) (node (lf 15637815433) (lf 8523620447) (lf 139648446742556) (lf 15637815433)) (node (lf 93694038668630720082395158) (lf 1067481769849749676) (lf 135253084520516) (lf 93694038668630720082395158)))) (node (node (node (lf 1204357) (lf 1515701) (lf 17114783959) (lf 1204357)) (node (lf 2080514063) (lf 125358554316997) (lf 3440927) (lf 2080514063)) (node (lf 10478164998020038606868) (lf 14832803989) (lf 3416479) (lf 10478164998020038606868)) (node (lf 8707709976289488486564) (lf 15101321425) (lf 139652204838996) (lf 8707709976289488486564))) (node (node (lf 10000375941) (lf 4362575901) (lf 1711438234930348092) (lf 10000375941)) (node (lf 10035389090457605750796) (lf 7047094341) (lf 3506479) (lf 10035389090457605750796)) (node (lf 8191210140077751713934) (lf 1843415) (lf 100065222246416) (lf 8191210140077751713934)) (node (lf 4362477585) (lf 15638241477) (lf 114358336749576) (lf 4362477585))) (node (node (lf 13355835527) (lf 4362592311) (lf 8657838145) (lf 13355835527)) (node (lf 1220629) (lf 130305886822541) (lf 3195205) (lf 1220629)) (node (lf 11879637129) (lf 761941) (lf 100065222246416) (lf 11879637129)) (node (lf 31339638464533) (lf 16577781959) (lf 129752439291926) (lf 31339638464533))) (node (node (lf 81000834017446539126980612) (lf 1581121) (lf 3293449) (lf 81000834017446539126980612)) (node (lf 100615985488019) (lf 123709085556881) (lf 3514795) (lf 100615985488019)) (node (lf 1400875) (lf 6376054815) (lf 100067101294636) (lf 1400875)) (node (lf 135801968418967) (lf 1040495) (lf 127557308317776) (lf 135801968418967)))) (node (node (node (lf 80273610948740) (lf 516123) (lf 17249001717) (lf 80273610948740)) (node (lf 253967) (lf 712775) (lf 3195173) (lf 253967)) (node (lf 990878240020267148) (lf 1761367) (lf 3539325) (lf 990878240020267148)) (node (lf 8707709976289488437388) (lf 1925349) (lf 94568469331996) (lf 8707709976289488437388))) (node (node (lf 13221798021) (lf 499765) (lf 14093889002893308837950) (lf 13221798021)) (node (lf 114908697059465) (lf 15772262603) (lf 3211577) (lf 114908697059465)) (node (lf 1315106069726666756) (lf 761883) (lf 139647641436176) (lf 1315106069726666756)) (node (lf 106114751766673) (lf 15369543845) (lf 129751768203276) (lf 106114751766673))) (node (node (lf 9731907719) (lf 516151) (lf 17248821441) (lf 9731907719)) (node (lf 117108525670547) (lf 7449698375) (lf 3424597) (lf 117108525670547)) (node (lf 12416589989) (lf 761885) (lf 112159850332176) (lf 12416589989)) (node (lf 93091568025198314593337364) (lf 7449976939) (lf 114360350015526) (lf 93091568025198314593337364))) (node (node (lf 86321394720901) (lf 11806492703664705601592) (lf 3457297) (lf 86321394720901)) (node (lf 118209782210711) (lf 15034097808) (lf 3244397) (lf 118209782210711)) (node (lf 128654404575370) (lf 17114603743) (lf 139649520484396) (lf 128654404575370)) (node (lf 9076626847213796245654) (lf 7986913395) (lf 135253889826896) (lf 9076626847213796245654)))) (node (node (node (lf 1409392645) (lf 1548467) (lf 2007273) (lf 1409392645)) (node (lf 86871083442314) (lf 126458200121478) (lf 3162407) (lf 86871083442314)) (node (lf 1302559) (lf 14430134471) (lf 3441023) (lf 1302559)) (node (lf 7449485351) (lf 133056612319460) (lf 139648580960286) (lf 7449485351))) (node (node (lf 4764803079) (lf 12953559221) (lf 9445881521099734106302) (lf 4764803079)) (node (lf 114910844559497) (lf 44535388872717) (lf 3506491) (lf 114910844559497)) (node (lf 1368103) (lf 1810643) (lf 85771570872336) (lf 1368103)) (node (lf 12148170899) (lf 7047274567) (lf 8707800028486463782924) (lf 12148170899))) (node (node (lf 13624254603) (lf 1040447) (lf 3416479) (lf 13624254603)) (node (lf 954848892909928580) (lf 5436448785) (lf 3359067) (lf 954848892909928580)) (node (lf 15637880997) (lf 14832803997) (lf 94568469331996) (lf 15637880997)) (node (lf 9002857884217955877012) (lf 1941613) (lf 114361557975096) (lf 9002857884217955877012))) (node (node (lf 95118293049477) (lf 869299194305118384) (lf 3277079) (lf 95118293049477)) (node (lf 963870386419851398) (lf 1089988771796639890) (lf 3211639) (lf 963870386419851398)) (node (lf 59926672416781) (lf 17114587295) (lf 1490998) (lf 59926672416781)) (node (lf 171527639580724) (lf 7852433461) (lf 135255768875116) (lf 171527639580724))))) (node (node (node (node (lf 1161938600137375748) (lf 12953526455) (lf 13798732086116386390102) (lf 140753998184566)) (node (lf 7527046286980775231620) (lf 1153027620096901296) (lf 3522845) (lf 7527046286980775231620)) (node (lf 1269907) (lf 14295916741) (lf 3219847) (lf 1269907)) (node (lf 97318390292621) (lf 12987084341976450695248) (lf 117661435084876) (lf 97318390292621))) (node (node (lf 9463472261) (lf 9224227824150015983770) (lf 2056427) (lf 9463472261)) (node (lf 26939175854089) (lf 7047094343) (lf 3457325) (lf 26939175854089)) (node (lf 999886538786652302) (lf 9076798001593970114710) (lf 86871082516496) (lf 999886538786652302)) (node (lf 1450033) (lf 7315693605) (lf 139651667968076) (lf 1450033))) (node (node (lf 13355786375) (lf 12684992669) (lf 8658083937) (lf 13355786375)) (node (lf 12013723795) (lf 121510062301381) (lf 3506497) (lf 12013723795)) (node (lf 11208532105) (lf 6510321741) (lf 6715425569931664982032) (lf 11208532105)) (node (lf 29140480991253) (lf 16577847527) (lf 114359142055956) (lf 29140480991253))) (node (node (lf 42333143965709) (lf 12819292319) (lf 3178761) (lf 42333143965709)) (node (lf 47832447049751) (lf 5436448785) (lf 3408225) (lf 47832447049751)) (node (lf 15637880969) (lf 6510338079) (lf 98966650126366) (lf 15637880969)) (node (lf 93696104730989123407855638) (lf 130307833036972) (lf 114362497499206) (lf 93696104730989123407855638)))) (node (node (node (lf 1138823) (lf 1581241) (lf 17114783927) (lf 1138823)) (node (lf 2080514063) (lf 116561924366468) (lf 3473695) (lf 2080514063)) (node (lf 10478164998020038606860) (lf 16443416773) (lf 3441021) (lf 10478164998020038606860)) (node (lf 8707655931444491223180) (lf 1153045214564942032) (lf 1753174) (lf 8707655931444491223180))) (node (node (lf 13221601413) (lf 532541) (lf 1711438234393477180) (lf 13221601413)) (node (lf 79724190736521) (lf 7046995977) (lf 3424565) (lf 79724190736521)) (node (lf 1351717) (lf 1843413) (lf 105562780467216) (lf 1351717)) (node (lf 35737416605713) (lf 16443613413) (lf 135249057988616) (lf 35737416605713))) (node (node (lf 13355901063) (lf 532543) (lf 17249067233) (lf 13355901063)) (node (lf 46732801187861) (lf 8707800064226900869260) (lf 3359055) (lf 46732801187861)) (node (lf 15637815463) (lf 6241820701) (lf 7527136352371890192400) (lf 15637815463)) (node (lf 64325255864357) (lf 16577781927) (lf 135249997512726) (lf 64325255864357))) (node (node (lf 86321394720907) (lf 70922862534705) (lf 3244301) (lf 86321394720907)) (node (lf 118208171532435) (lf 15034097868) (lf 3539297) (lf 118208171532435)) (node (lf 368683) (lf 1040479) (lf 116559775957036) (lf 368683)) (node (lf 7010591510958326464662) (lf 16040935654) (lf 129756331606096) (lf 7010591510958326464662)))) (node (node (node (lf 1409359877) (lf 417835) (lf 17249001657) (lf 1409359877)) (node (lf 87420906365067) (lf 15436792007) (lf 3227941) (lf 87420906365067)) (node (lf 990895282651873428) (lf 12618104422856248672326) (lf 3359103) (lf 990895282651873428)) (node (lf 3288686631) (lf 1925351) (lf 98966515908636) (lf 3288686631))) (node (node (lf 1105927) (lf 4094009373) (lf 14093889002892771967038) (lf 1105927)) (node (lf 114910844559503) (lf 128656552321162) (lf 3277113) (lf 114910844559503)) (node (lf 1315106070263537668) (lf 680011) (lf 5829873768000938803216) (lf 1315106070263537668)) (node (lf 12953460881) (lf 1892455) (lf 135249326424076) (lf 12953460881))) (node (node (lf 79174032212100) (lf 4228309023) (lf 141304291655872) (lf 79174032212100)) (node (lf 99516339626117) (lf 12322848423588385046542) (lf 3539285) (lf 99516339626117)) (node (lf 11879620745) (lf 15101305037) (lf 9371864802941729341456) (lf 11879620745)) (node (lf 6936804533563976614036) (lf 16040960235) (lf 135251071254566) (lf 6936804533563976614036))) (node (node (lf 95118293082253) (lf 11806492703664705601584) (lf 3490065) (lf 95118293082253)) (node (lf 963857191810515078) (lf 5839167571) (lf 3285391) (lf 963857191810515078)) (node (lf 1417261) (lf 15101321375) (lf 1474612) (lf 1417261)) (node (lf 9076653869361651826838) (lf 16577880275) (lf 140751448047696) (lf 9076653869361651826838)))) (node (node (node (lf 2483134469) (lf 1548459) (lf 2105577) (lf 2483134469)) (node (lf 86871083442310) (lf 126458200121478) (lf 3211559) (lf 86871083442310)) (node (lf 10551816850382935736334) (lf 16577650899) (lf 3473791) (lf 10551816850382935736334)) (node (lf 7449485327) (lf 7315726437) (lf 139649520484396) (lf 7449485327))) (node (node (lf 2617434119) (lf 12953559213) (lf 9445881521099733975230) (lf 2617434119)) (node (lf 792713258540826760) (lf 59928820162573) (lf 3522875) (lf 792713258540826760)) (node (lf 1324114369164140550) (lf 1810635) (lf 6641539514444890226704) (lf 1324114369164140550)) (node (lf 12282388627) (lf 7047274535) (lf 7305586271203111387150) (lf 12282388627))) (node (node (lf 11476787339) (lf 8523341855) (lf 3449251) (lf 11476787339)) (node (lf 954862087519248530) (lf 794705) (lf 3391835) (lf 954862087519248530)) (node (lf 15637717129) (lf 14832738461) (lf 98966515908636) (lf 15637717129)) (node (lf 1499191) (lf 7315497005) (lf 135252279214136) (lf 1499191))) (node (node (lf 112710479093893) (lf 9445602264933595545776) (lf 3375389) (lf 112710479093893)) (node (lf 237595) (lf 1744981) (lf 3252619) (lf 237595)) (node (lf 59926403915789) (lf 1843297) (lf 139650191573046) (lf 59926403915789)) (node (lf 171528109367348) (lf 13724904574675183108148) (lf 140753327095916) (lf 171528109367348))))) (node (node (node (node (lf 1106053) (lf 12953526453) (lf 17114783987) (lf 8781478938181588418608)) (node (lf 7527046286980976582788) (lf 5704884293) (lf 3359007) (lf 7527046286980976582788)) (node (lf 1269899) (lf 14295916693) (lf 3375485) (lf 1269899)) (node (lf 103915728511117) (lf 1585337444088922192) (lf 1671244) (lf 103915728511117))) (node (node (lf 10000343173) (lf 4362575925) (lf 8658002029) (lf 10000343173)) (node (lf 44531361898505) (lf 5436399625) (lf 3506477) (lf 44531361898505)) (node (lf 999903581552459926) (lf 15101255893) (lf 94567664025616) (lf 999903581552459926)) (node (lf 4362477613) (lf 7852564549) (lf 16510050422) (lf 4362477613))) (node (node (lf 10134610055) (lf 864795044384964764) (lf 8658083905) (lf 10134610055)) (node (lf 14161207443) (lf 130306155323589) (lf 3522881) (lf 14161207443)) (node (lf 15637733541) (lf 794717) (lf 7084360451406527102992) (lf 15637733541)) (node (lf 64324987412517) (lf 16040911047) (lf 135249863294996) (lf 64324987412517))) (node (node (lf 42334217707533) (lf 17114325175) (lf 3211529) (lf 42334217707533)) (node (lf 10256632915856606773254) (lf 53331750395921) (lf 3473761) (lf 10256632915856606773254)) (node (lf 828759099600830600) (lf 778327) (lf 1294366) (lf 828759099600830600)) (node (lf 101717107859607) (lf 130307430383788) (lf 130855172161606) (lf 101717107859607)))) (node (node (node (lf 1204359) (lf 516157) (lf 16577650871) (lf 1204359)) (node (lf 139279) (lf 125358017388676) (lf 3490079) (lf 139279)) (node (lf 85837127663780156267462668) (lf 14295802005) (lf 3473789) (lf 85837127663780156267462668)) (node (lf 8707709976289488486540) (lf 876647) (lf 1835104) (lf 8707709976289488486540))) (node (node (lf 11074183301) (lf 4094074925) (lf 2089087) (lf 11074183301)) (node (lf 97316511015053) (lf 7047094281) (lf 3424567) (lf 97316511015053)) (node (lf 1315079681447600132) (lf 778333) (lf 116557896908816) (lf 1315079681447600132)) (node (lf 12953460909) (lf 15906676933) (lf 107761535320076) (lf 12953460909))) (node (node (lf 13356032135) (lf 4362592287) (lf 17249067201) (lf 13356032135)) (node (lf 10182981059645083369476) (lf 8707854109071898083468) (lf 3440975) (lf 10182981059645083369476)) (node (lf 15637880999) (lf 761933) (lf 7822284257551779889168) (lf 15637880999)) (node (lf 64325255864341) (lf 15503777959) (lf 114360215797796) (lf 64325255864341))) (node (node (lf 95118293049483) (lf 11806208975238779568176) (lf 3293453) (lf 95118293049483)) (node (lf 100615985488007) (lf 123159329734800) (lf 3211625) (lf 100615985488007)) (node (lf 11611234443) (lf 778271) (lf 117659287601196) (lf 11611234443)) (node (lf 9076653869361651925158) (lf 17047609578) (lf 130855843250256) (lf 9076653869361651925158)))) (node (node (node (lf 2483101701) (lf 11584834534455200006170) (lf 2023657) (lf 2483101701)) (node (lf 87420906365063) (lf 14362927238) (lf 3260709) (lf 87420906365063)) (node (lf 990895282651873420) (lf 12617996332616565440534) (lf 3383707) (lf 990895282651873420)) (node (lf 4228259879) (lf 1990887) (lf 139648446742556) (lf 4228259879))) (node (node (lf 1006706695) (lf 499757) (lf 14093884494345342271550) (lf 1006706695)) (node (lf 97316510998665) (lf 1679437) (lf 3359035) (lf 97316510998665)) (node (lf 10773348927599370608644) (lf 12765570287955020955674) (lf 6641530507245635469328) (lf 10773348927599370608644)) (node (lf 3691421747) (lf 7449944167) (lf 9445480640251838119948) (lf 3691421747))) (node (node (lf 1006739467) (lf 8523341879) (lf 3195139) (lf 1006739467)) (node (lf 117108525670533) (lf 12322920488879407054862) (lf 3359063) (lf 117108525670533)) (node (lf 15637815461) (lf 15101304989) (lf 117657408552976) (lf 15637815461)) (node (lf 9002857885867424759972) (lf 16040943819) (lf 114361021104176) (lf 9002857885867424759972))) (node (node (lf 112710479126669) (lf 11806492703664705568816) (lf 3277077) (lf 112710479126669)) (node (lf 963870386419851410) (lf 14295916691) (lf 3482023) (lf 963870386419851410)) (node (lf 26941055082509) (lf 17114587351) (lf 139650057355316) (lf 26941055082509)) (node (lf 1515577) (lf 16577880243) (lf 130857453863016) (lf 1515577)))) (node (node (node (lf 2483200005) (lf 1564851) (lf 2105529) (lf 2483200005)) (node (lf 1187857) (lf 5436399685) (lf 3260711) (lf 1187857)) (node (lf 10551960982613777399830) (lf 14967038151) (lf 3506559) (lf 10551960982613777399830)) (node (lf 7449403407) (lf 7852597349) (lf 112163071557696) (lf 7449403407))) (node (node (lf 4765048839) (lf 12953559197) (lf 9445881521099197104318) (lf 4765048839)) (node (lf 1543675923) (lf 59928551661581) (lf 3350935) (lf 1543675923)) (node (lf 12282290311) (lf 1827019) (lf 7822131135164449013776) (lf 12282290311)) (node (lf 1089971177462849682) (lf 7449927719) (lf 114358739402766) (lf 1089971177462849682))) (node (node (lf 7453250302387237781643) (lf 12953575607) (lf 3482023) (lf 7453250302387237781643)) (node (lf 954862087049461892) (lf 663569) (lf 3539291) (lf 954862087049461892)) (node (lf 12416589961) (lf 6510338135) (lf 112160655638556) (lf 12416589961)) (node (lf 31339772698647) (lf 13429720636300764741676) (lf 114362363281476) (lf 31339772698647))) (node (node (lf 112711552966797) (lf 1153027620231151800) (lf 3391773) (lf 112711552966797)) (node (lf 253979) (lf 64327135158293) (lf 3342711) (lf 253979)) (node (lf 90673421238059478307651620) (lf 12987084341976450695248) (lf 116561118134336) (lf 90673421238059478307651620)) (node (lf 106115288719541) (lf 16443416757) (lf 135255903092846) (lf 106115288719541))))) (node (node (node (node (lf 1138821) (lf 12953526453) (lf 17114783975) (lf 9445669822222513602628)) (node (lf 1171471) (lf 11953940565911115702276) (lf 3408159) (lf 1171471)) (node (lf 1286173) (lf 14832804037) (lf 3391869) (lf 1286173)) (node (lf 6936768500368374268044) (lf 1585337444088905808) (lf 1736788) (lf 6936768500368374268044))) (node (node (lf 13221568645) (lf 4362575917) (lf 1711438234930479164) (lf 13221568645)) (node (lf 26939175837705) (lf 7047012361) (lf 3457327) (lf 26939175837705)) (node (lf 999903581552459918) (lf 1761493) (lf 98965710602256) (lf 999903581552459918)) (node (lf 3288702993) (lf 7852564517) (lf 16846340214) (lf 3288702993))) (node (node (lf 11208351879) (lf 1564735) (lf 70927023611969) (lf 11208351879)) (node (lf 7748434236364146507923) (lf 114912724033677) (lf 3547567) (lf 7748434236364146507923)) (node (lf 12416589991) (lf 6510321693) (lf 7822239221555506102288) (lf 12416589991)) (node (lf 64324987412501) (lf 16040911015) (lf 114359276273686) (lf 64324987412501))) (node (node (lf 42334217805837) (lf 17114325151) (lf 3260681) (lf 42334217805837)) (node (lf 10256777044238822162438) (lf 6510223377) (lf 3490145) (lf 10256777044238822162438)) (node (lf 1044936280432214152) (lf 8523604055) (lf 98967589650476) (lf 1044936280432214152)) (node (lf 135802102669463) (lf 1957999) (lf 135253218738246) (lf 135802102669463)))) (node (node (node (lf 1204363) (lf 516139) (lf 140204310192311) (lf 1204363)) (node (lf 2080497675) (lf 125358554259588) (lf 3178789) (lf 2080497675)) (node (lf 846763051944411276) (lf 134704470204565) (lf 3506557) (lf 846763051944411276)) (node (lf 8707709974640019669132) (lf 1892581) (lf 2080894) (lf 8707709974640019669132))) (node (node (lf 13221666949) (lf 4094074909) (lf 14093889002893308969054) (lf 13221666949)) (node (lf 97316511015049) (lf 630859) (lf 3178809) (lf 97316511015049)) (node (lf 1315106070263595045) (lf 761931) (lf 1179664) (lf 1315106070263595045)) (node (lf 11879686289) (lf 16443547845) (lf 114358605185036) (lf 11879686289))) (node (node (lf 1188959098322862084) (lf 8523358271) (lf 141304358772929) (lf 1188959098322862084)) (node (lf 99516339626131) (lf 5436399631) (lf 3457359) (lf 99516339626131)) (node (lf 15637733513) (lf 6241755165) (lf 105562780467216) (lf 15637733513)) (node (lf 64324987297813) (lf 197919140266084) (lf 135250937036836) (lf 64324987297813))) (node (node (lf 112710479093899) (lf 96718788228421268288241712) (lf 3408145) (lf 112710479093899)) (node (lf 118208171532423) (lf 123159329734800) (lf 3342697) (lf 118208171532423)) (node (lf 15772000427) (lf 8523603999) (lf 1409068) (lf 15772000427)) (node (lf 9076653869361651925142) (lf 17047609574) (lf 134154378182736) (lf 9076653869361651925142)))) (node (node (node (lf 4630585349) (lf 1564861) (lf 2105589) (lf 4630585349)) (node (lf 79174434898054) (lf 15436669062) (lf 3309861) (lf 79174434898054)) (node (lf 8117414155484147122316) (lf 103367511432038389123694614) (lf 3408255) (lf 8117414155484147122316)) (node (lf 3288653839) (lf 1990891) (lf 105563719991326) (lf 3288653839))) (node (node (lf 1543577607) (lf 499741) (lf 9445881521099734106334) (lf 1543577607)) (node (lf 114910844559501) (lf 59928820162629) (lf 3391803) (lf 114910844559501)) (node (lf 12148121765) (lf 1827037) (lf 6715317483540607893520) (lf 12148121765)) (node (lf 12282405043) (lf 7986815079) (lf 9445525676248111906828) (lf 12282405043))) (node (node (lf 9597722763) (lf 516127) (lf 3219847) (lf 9597722763)) (node (lf 117110136348821) (lf 6510223437) (lf 3424599) (lf 117110136348821)) (node (lf 12416491657) (lf 14832804045) (lf 139647641436176) (lf 12416491657)) (node (lf 9002857885867424759956) (lf 16040943787) (lf 135251742343216) (lf 9002857885867424759956))) (node (node (lf 112711552868493) (lf 11806492703664571351088) (lf 3162391) (lf 112711552868493)) (node (lf 963870385950048390) (lf 14430134419) (lf 3195253) (lf 963870385950048390)) (node (lf 59926672416805) (lf 14967038111) (lf 117659958689846) (lf 59926672416805)) (node (lf 35737953558581) (lf 2007157) (lf 135255500439656) (lf 35737953558581)))) (node (node (node (lf 4630683653) (lf 1564843) (lf 1908921) (lf 4630683653)) (node (lf 9346855575561) (lf 7047012421) (lf 3326247) (lf 9346855575561)) (node (lf 10551960982613777399822) (lf 14430036119) (lf 3539327) (lf 10551960982613777399822)) (node (lf 11142328850567661961230) (lf 7047258181) (lf 116561118134336) (lf 11142328850567661961230))) (node (node (lf 9597689991) (lf 12685058221) (lf 9408965512754617893054) (lf 9597689991)) (node (lf 10134659219) (lf 114912724082885) (lf 3375425) (lf 10134659219)) (node (lf 126456052375686) (lf 9224371956932425629850) (lf 86871082516496) (lf 126456052375686)) (node (lf 1482805) (lf 6912794663) (lf 129751902421006) (lf 1482805))) (node (node (lf 1155085) (lf 12953575583) (lf 3514795) (lf 1155085)) (node (lf 954862087519248516) (lf 6510223377) (lf 3318163) (lf 954862087519248516)) (node (lf 15637881009) (lf 794719) (lf 1277980) (lf 15637881009)) (node (lf 65424633159703) (lf 130307833233612) (lf 129755526299716) (lf 65424633159703))) (node (node (lf 7527046280383705464964) (lf 1153027620231151792) (lf 3440925) (lf 7527046280383705464964)) (node (lf 1286299) (lf 64327135043605) (lf 3449251) (lf 1286299)) (node (lf 90673421238059478307651596) (lf 1585320401457348688) (lf 117660629778496) (lf 90673421238059478307651596)) (node (lf 12416639157) (lf 2023543) (lf 140753461313646) (lf 12416639157))))))
set_option maxRecDepth 524288 in
private def p11987 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xa4a34ec36b055e1a6234dc3e908651a6621984cf05a9062611081888d2f0984227827e8d2b114425d469381ae044a25dc207050110d625d84348d230d54314468f880210c2346c1b509691a2e0d982808a0706cc22885028d1301cc08a4187830e05bc1ef468784060a02329c0e107fe07ba304c3550c11186e1aa81148a47019404481a7023e194c238848a88c7024429141f98962072c0fc40a3806a028c0274397808a186a1cac049052d03961ca83968007118c23b846503ba02f400180e48d0b0724096468187621a02135c377024d07ee13581fa8d070b5c2c6449580560a2a1ebc3a1092905c61eb81708d0300c41474319863a0c6419f40cd819a04ca317c31f0c5d19fe1d4866e861f00bc187466f805619ba33ec04d053112c60e584b087830f0407c44b1874e04ca166c1b703dd07e625881f8819b0b34066467b8166025a24ac01b02ea04c209dc03b027511d624884ed079d0b3623a849485970b2c19d82cc861302fc0c880f2860b0c2418240e5817a039231dc0bf0c7519e61c983de8cef097c13f467584360452334c03b0cd119ce133867186f2049a32fc02707520a32314c23d02250fbe0dc80c6861f0c3c1f7462180860a52307c37902511456307827a8a1b01ac008450986e6049a27ac04100a513a61cd83ce811f0f0414d4003811e000a273c3470701137e07f8620870f08cc1c344dd846a1432084c0fb0211046e07e811a823f03f408f44c786b618a2085c0fb0215043607d810c823b03f408e4483898e120a26dc4e909cd11b626f846c88e313d423844b98a1212e225bc509096d136628a84d8866b137419a44d989b20cd225cc4db0669085625c8214896f12dc10a465981fe197a328c3a30cb1135e1b686508903012c26b410381fe1202063c103018d10de21084368877108421d410f81fe043a088c0ff0221045e07f8116824704040914129820204a2090c1010241187e11b861e810b108404244fb809a13ea337c2c70519064604980108317062c10d8190897b010c14bc3c5052d0f861d683e0893f12f424f464786c2191a336c007012d01be1ad806e8c5f012c317466b809a18ba334c3bb027504160258104860b0c1419f4479807611e2333c3c107f7010c14b43a5874a0bfc1fd46658752141a331c3710715141e1868506896b145425a8214872f0e5c1f54661804a014a32fc359022114061c883ea88ef140423b413b83ba04ea1e8c3d107b904161e0810487c300ac164828c87a70f4c1f0465d87a60faa31fc473090d141e017828e89e7099c24ec3790249087610e849e887b07740e6843d0939061600283af06160a3a0c1c1850306088a277c04d0c6111a61d7830b0a0d077e0ef849c843b12f427783ce83e7137c23441f183e208740f94023804602ac32b449d877600ec09d4479817a077409d80e7093a13cc23c40f980920a5a07ac0f9001a03d21f2c40b0c7d01be007806f0c410f8e1f2839107c514361a680650c9a0f6c0bf84a38a1a13d4251465b85b21612079c0bf01e5187630e819e8cb3006c0bd81308caf015c03f40c58202031419f4519835a140e10582808977147c10a84c7097513fe0f18519095b13fc256411581fe045227bc50309ed19560b6801089a313fc2684507804e0a3a22cc50708b2138c1c044278456109a257c46b092512660e483a1003a04ca21ec1f90932140425740d9817e0362042c37904ce10f2040c081000e0212329c2e50151115e22b83808ca303f412b8091023d193e1308421080a113421d4639849618e2326c23507b610aa325c38308af09cc22ac4e709d2130a092c10102490a0e1b88421089e098421e40df88b6122206dc0db0012037a140c283042e0a021eac02f0515000e001845708a90ace1ea82b28c930164160807e8643012c19046478706191621986438a261382190c32107920a6a320c3a1026118fe13284388c7b06dc0f6463b805e037231cc22b04e512c624884b08c6f02fc07b443f884210fa259c4f3096518d61d8803105191246281849089af0c7c14a429987820a5a082c31f05310176082805c890b135c24240d581aa121228dc45d0915133e28d84ce8c67132c28243cb884204fc1e383cb087d18c61e6829689030d5424040d58a2a1382068c0d501a20042317c3cd053518b607f862c89f70f3409f446b89f611aa304c0ff0c11132e28a84ca88eb13cc23a44f189f613c2264c5030991135628a84d488bb117426744a18a12128226bc5150a09116e22d84d6899b12b427f84cc8c5b0d6c304c23d022912ae1ad860888ff12ac27f847e8873108421c462b88de143a314c07b022911f626084738a1211f222fc45f08e5189e09b823f030d031606281248c4b03ec1a881088c4718642604621822a044412080dc8c3f0d4421443ef875e0a3a1f6c5010931026e1f6839307dd026604c800b0135131628f826f08c31184262461d8c3a10ca28dc4f50a35187628d84a789ea129a30dc0bf0021049e08081268c3314242834617897e185628a84848c271474246c4e90919144e28a85128c23017c0c6460f843207b2102c205047209e2306c2730c17144c28a84be8c1303fc03e848184860452237c45f09010e1e07d8061021609de054847d0a1211ba13ac35f0705044e07f8112841b09dc1068274870b03ec1a3822902110cb61c3832d0709) (ReplayFast.packedGroup 6 0x35a099c01d026510d611d86e084ab095421a4309808a0c22315c3610c8a0e02308c089098916e6315864c89830be436f82210c210a2e0448704805700ac145426f898209ba28ec6a30a3916be1ed85b8857b0af42d746f3849e191a36ec22902151aa61158716805700c4015464386c2190a190c6f104ce0c840924399847e0e62144c3ad051104761b186a9023900ae11f802b005e148a0f5c045008e07aa35fc24101fe1bdc11146238456188c34d467780ea1b7231bc6190c99047e1b1824d0706035408f44c584ae1b2a1dec3bd08f111f61b1824d0d7d002e00586f287eb0d6434441e78d8e11f426341298202079c09441d1846e11cc30c86df0e0e017c38e4183830607420f3c1e7044507a6133840d0cc603da0f3c1e907e9060e355823d04fa099c1bc812503ce1c34339808501fe10841fa822300b6060c08786630c6d05c6003817087eb030c1fa81bc88ff094c23f41c586d602340e244a1898a1a3a08bc243022d003e0da800e83c308ac21541938326078216ac16b045a12da0e8c23d0ced07161f482d482fb128425b81c502f9003e11781d10dad0036007800d012d10fe205843e8e3f08ec0d6827a8e3b0f640c5468d84a21a3213dc261089a09ea38dc2f10be5194e11486528e231b5c31586b68a2308dc28b851f05b313fc28842d5855e0b6416a41d181960742207c265081d1bb6131871084f7082c13d462584ca102c30fc44d0875145612e844d0816145227fc2370c3d0db612a840109fe1a3a12dc25b06d9187e23986190c4a073430f46d7845e0d2c06581088d5f0924138465784a61bb223fc0e306d2078c357811c83a311fc0e8407f8016001403f436f86de096c08e44a384b61b5a0c0c4a3030103b607680e9002105c6002809680b7016c0b8460f8c1e014a263c22704e500ee349824101fe0d6c263806f0cae00ea0f7c26303dd108e1b7825b0c2a144c211448d809603da10ac48d04291c6604085b08e2f093c22282728e2b113420646238c4609ca389c25f024d1c461bb80f1025102a616c808d01511a661b5869884fb097c13e451b846e146a387c2370c4907ae0db81ea8c1f0104307470d824a011409341ed836e102c0f6440d88161aaa0f7c40d01e207ba385c22b049e111413984bf0a261292384c34d057610aa0dcc1b901ed0f2e1bc8267079506e60dc80bf03a51a6e1158428881f103c21f46538ce2146a252c36b0d35117e126836c88471ba4329811c8667108c0b78222822f01f408b43178152117c25242dd85a60a44199831685a70b7414882d28e0f0d44215470584ae047a381c351046e1c0c08444dd8112095c26e47038c56187a380c12700ae1bd237fc0cf01a60042338c47d04e5185e30b827287970f2c02386708dfb18e437dc4bf0df3185426b4501871e14020eac22104360752062c125018a03da37bc1b90021067e26b8257033d045e1ad81168caf033c008420f822a044c0148656835706ac107411b81c6046a291c52303b10e66111816f07311bd60928127008a025a379c00f01ed183e01f860e86db022c1b6811e8db31aac36c80848de30de4133843e8ddf06a431c46d386b21b4a0bfc3db02fd1446230827089bb0da408f420f8456193426e8511041e1184139469384821a4a376c0e306d20472291c221031d05fe032817e8077090408940038076000a1d7c2570a4501be003806e81af0ff406b407b875e01ea370c25f0dc104ce1d381328dab06a436a46c386d61b0a367c0130d9d1b1e11986c68dd30dbc374468f84aa1a3a36fc2370dbd1ade1a486b68d13090c344469386b21a4a375c25f0a11131e07f84c68d8f0d3c36346d38226045402b80d081af06dc06b86d28dd3096c21842f9846e0d44239861902120be430f468f86ce1a3a373c37104ca10ea03dc28906b601ea28dc34f0a351b96223836107011b8e1ae84e68dc306c413f46438702190c21846ab86f2099c21d4189847e082409b81890d551b7e1a8810a8dbb0d6c08a451b80c6042a123c36d087610dc12383e70a36047a307c2670c1d1b6e02086368267073c09944778a4e032c29040e7891e11dc073404d809a0a5a36cc3c307d503361d381cf01991b5e1b7811e8d9b0d4411b842a8d0b1b3434246d5834a1502257c4af00d11b4e10081d687a70eb416283d28da30eb4162828c8d9f00dc02746cd892e07cc02746cb86c61afa364c24d04e10e361c683ce8d8f019c08540ef81d603bc00846c382d6023436146c584c60ddc078812480c30d1c03046c3834e187612c83e90c391b0613180ed024101ee1d7830f051e01ec08b46bf823e1aa606a838080c308cc030810a85970bc4165431b86360cfa331c40906ea10ea305c60b0861142e03a811089a305ac0d384dc8867134428543f384b60dbc21942f981921aa2060c0c107e60be2254c44f0cc5067e254819e8d7b081c13e468b84161a2a254c48d09511aee11e869e8387070c086462d80ea18b2326c34d0c99134626883008d730b5c1be46b784620fe421446b5835e04dc0b246b3875a0a3a358c62308551abe256848885eb090c35740c785ea031a269c48309a51abe1aa86888d5b08dc1a883d908551aae09b81d48d530fdc0eb46a780e6043a352c2af05a91a8e26d837c8a37146c16a46a184ba080c13c4435880206d421a469f84ba080c13e43c98792)) (q (ReplayFast.packedGroup 6 0xc7c0ab85cb08f2176a011c0190b9e004c2e080030bee16942d385ab0046179c15686810c6a17c418382bf06320a52011c5ab00060a9c2fb40198026170400185c5003a00642d580010ba617dc15380230bcd006600085d30bee006424884ed004600d42f34023808e18c200cc3d70c820e8c2d981730bf20b2401140138026173c00085d30b8a007401985f90746124427680030bee006401ac3a107720f3a019c0130b9e00042e980030bee17140cd85fd078e0e840d183ad07c216cc050805507ae05d40988497056a07cc1468005004e04fc2d581670d9e07942e5401989de179a009c0130b56050c00c4013800617dc0cb85d309de0a9c2f340038066170400185d70026179c33e8019832e174a009c0030bae00cc2e085c5002617c433f85b30032065c2e980350c6a00e42e74035832e174c33f85b300aa028415a82c50bf2015c2368497028a19442e7401380661362001c0330b82171401e85f1000616ac333803e8007171401985c1007a17c40528013006a057c0a585db0ba6013c00185cb020a00fe16785e6807b19fc20f85b30bb600640b085ab02aa052c2e781c90b8200d433f85b3013e1194248812d0ca205cc2fc83d3033900ce2e2803d007e012402385ab0bce174c02285cf006605542eb4033806606143008097004100f62e280690b9e05142e982990bce00f4340830b0c0205542eb815b02b216ac2ed80978026073404b82a50be1025e33f85b3014e013c23384b3083607ec301408f884a180a034c5c500d2174c0a585d7011e17c433f83c10b66179c01cc175003a053c2d580a70072053434285da811f01a42e9814f0b5619f415285e680d300042eb83a90b4a169c03485f101660bc404b8389000e0b0a022c0010bae05842d580150752001402285cb0cca061414785c50c020bec1da40698002175c03485f702c216ac0af85db054a179c04783950cca0c7c18885fd0b8a0ef42e5406980d20ab42d540698002175c01f80af004e00042eb815d0bb611a427a86610c02172c21e85c4800300042f38199032e17f41ca85c08043107c2ed400182560ebc000841f034604e40b24001875e0efc00085e100420a742f8839b02c6176c034849b013b1244258833480d3065c09d85c10b9600fc33684f480030ebc013865f07520a3c15a82fb07a2027423486650c02171400e8133092611ac0cb85c1015616cc0ba8069000203321e8c3af0752009c14782fb09ea11a433285cb0c02171400e83b5817a03321d7c5f7054e0a8c14f85ab0be217841cd802700a600fc1c5439b81620e2e0cb85c0866b106430042c1869a0abc19a405980b20b0415943038246048419b838a85870a3414782c3057e0c0c19f40098012001407b40cb8196094a1c3c2df070d0a1e11c8704803f007c143436787360f421a9c3b509d1073e1b183ae826b073c09a42dd88960d4a0bec22d02f9031638680c485130d9416e425586ce0952015c28900550b4e1b282d282ff08d40bf432186f20c8228ac2030a291276130844d0cc50e5e24e83970ce5115622a838089471be427043f38946066c1f944af87d217fa098c01b095e04c20efc1990bfa077c2fa4387834e02341c3464384520d3c084430187f20c0231ec373024918ee1a2821a8c370d1430d4623868a188a30dc4c309b6086a30bc24b08ad0a2e1b1828a86030bcc18046138896134a28ec2df0a5d14361bd86830b0913561b980f283cf092c0d281e6849b09340d486170515116628e84a4872f024c1cb43a7847a0d5430d83a702250ba61ae82e8874f0e9c01486ea889f08ac3588272888f0d841a0844308b21ada1a5c447069510ee1b8844f04c210ea246c3e90c8d10c60d4870a8697093c32143018696032c180405782f201a2014c05700520e5a217c1270717085c08a435388161b9a14ac04905290ba61a0838081e70d4c174838a809702fc18f848d009603cc131862f085e080431e442f861a18ea1a4c34506c21bca129c2f30692094a1bec1f70d5d09d601284f484370b7c13a41d38442086c0e9431380e21432168c4a50c26135a108c36705e60d041be84e10a261354218842f062608441684709849e0d841a287088e2f0cb42708513094910de1b88436859b0974166419d8ba617f40ce85c0859b07f4166443984c210e2379c45908551a5e12c83e9011a1a6215cc4470de50ade15c82b70b6117ae11d8696857b177415e85ea846708cc0bc810a8e1308ac22b441588361054355445588aa09c2269c2670cc50e1e1a3838681ab03541bf43018dae134c180419f82d602440cf45bf811616fa383c2390e0d142e1ad850a8e0f06dc0fe81d68e0b097c35e470384b218aa37ac4e30c321ada0f6c26503d909ae12f826a8dc3113421a45b98b721b1a2efc1af026e062a15dc2bb0bbd182e11b84730c321c2436f42ff87ee0324381428785fe0a1a04fc09f009d136616785c087470e8c37042d185a21362283c4450c150ec61d885068dc305dc09846a380161bd2273c4c309b6139a30fc2610c3d0e9e1b9825f024904d600e83a70269191611f833307d5182e12783670c161aa22a8c2e705c2154229cc5850ade019c2af4523847e04dc29145378d8a14da219c3470a71094e35b83f908650836230820c83db08040f6406f81fe01ba08dc253023509f611e827c894b096425240d78482) (ReplayFast.packedGroup 6 0x90c0878079063e0b6c24a84f500f503761ea807b8bc616a415085dc808f02342de403781ca03741f540118bc617a414f85dc8007000c298813f000601ec0088327068a1b9427084e309d6186423086a9006e0502008c32700f604fc00183450456093c1b0824306961c241a4845507fe068c1ec81f50286051437680f103de07c40238221037600440c641458a8e111c2a1414383ee149a03dc361027e000c25583450a960b841c184e30c320c9c03d413f8006155c0a183450dca138c30c869b0e1204fc0f0414386f6000c25583270056152c2a6828505c20bb42298606828314f435b853a827f068c1ec83f7031101ee2a686b70a8900ae121807b005504ee208841303ad044e2bd81f70ae903760de833280bb0cec02e406d844a0df2008c06d00210086121833905ee0084089807901b9000e255837b05de000a099c21f0e1a1952098c4430b3104be16b8552825b110c2ab412b893a155a055c259015504a6221858e820b06b425d4035845200d2008c0790021040e11584ff0d91000e229800281f311cc26040e7890a135a06fc63f00c1036612d848b08ba0712050c6150141001e00382bc819f09dc36f40cd8c320784213833102f9030627184eb09fe083205ec1c5099e129205cc333025200340de403385be00ca05bc449016b186c377400584560012058c261089a1af2057c1b705f1012e226804a80931a44304835501fe10841b88283087612a402c804901820cfa055c3e905ae1a72053c487091212dc2568192814b093c11384a5034a1832051c2d707d20ae2050c35108f6141411986cc813f0d0c35c409d890e145c374836f07fe0384166409788a21a7a04ac3fd0e0d00e612580388053097c1bb802904d5023e12186a6805300a4092407f85ee03ac06783ee80df0c0c034c0950321004e02b826306b2048409380e9067a0c4c009804c80af0254360405589b618ea029c0430ce5013e1a2844907010136068865880870254021404b850e060a024c38906aa18a430480ff08420a0c02c8304808b19cc1ca83208087024c068850a80830da4071865701be0c5201fc4f3018a002c159403d824a0d5412181030052044a01cc1a90ca500de30a851307e500ce019832f0d2d004e189867500b9001e0038012806b19c4085400588920012019c25905be1232018c24b0352192a011c06502d6069c18b817e8043090c08a401d889610da00dc4090de100661208676802f08ac2738272802b112c2fd4013856e16b2003c2bd056e0aea002c3630499000e16f85f2800300142fb80030bc20a7c2f38007073e087400285f70006178415585ab053e179c00085cf02a6175c25e8013063e172c0ef81430ba5004e00285f70006178415585ab053e18842f340018026176c00185e1000a17dc15485f1053e179c00382ab0b56010c00085d709de02e42e986610b8a126424783ed02760072000c0050bee000c2f082ab0b560a7c2f384bd000217f2009c0050bee000c2f082ab0b560a7c2f384bd0bfa05742eb81570b9e000600085d3079a066c07c85c0800f00142fb83bb0031001600385ab000a004c2e940078042001c2e780030bc200142e982a10bce0f040aa838b0bad001e00285d30006178400b82a10bce04142e5841903ba07e43004005800617840a78145029605342d585cf0bae176c00b82a10bce0f042e080a3013a1192001c003000a001a009c16102b6175c00085ce800f19942fb4005800600bc1878601000a001c00985ab0036173c00a84b1092213b401186b30bf20d4c2fe82a7009a179a011c30d0005006e1d880028027001c001830f0c0200141ce802f061a05241ea86810d66175c15a85cf0bf205dc0e5812f0926124427884ed071a0f72003c003061a1a042e785d3000a0c3c30080070b560a9c00a85e70962012c24785cb07da19a2003c5d300060c3400280070b9619a424d84910025001e01780bf0082001c00840138006174c18686810b9e00042eb802f0d6617e41ea8005061e180432880130b66014c16380308027054c05a85cf0b66006c2584007805e0f5403780d8800b176c001830f0c0200bc18686b30bf210740474003800e179c01185cb000a176c00985d7000617dc2e280330c020a9c21e85ab0292174a019c0070bce000c2fb8469054e16aa011c0030bee001c2f380130bae0a9c2d582a3004e13d405c85f0800f00142ed80130bae000c2fb85c5000e173c0a086810ba60c2c300843d003b12042e54007800e00142ed80030bee17141d084750931001e00285db0026175c00185f70b8a0ee41dd85e70ba60504317866b0292173c2e583110b5613ec24c8037017a076c07340058026175c01180330b9e004c2eb800502ba16aa002c0030bee04e400985d7054e0ab42f385f1003a001c00282970cf6067200ec0130bae16942d386d10bf200740b9817b0b6619bc16380b7071e125403f8649060e0c6414d401d8da217e400185f70b8a007409c85a50b4e190424984f1006a17f40ce836701f20ad41c7828c806b0f141f5829307220c741614033802605442eb4031808617c415185e68047051c2e9401989de174a009c0330bce008c00c85cf0062004c2e080030bee17142348601006a0a8c2f840358162055c0a184f50bb6174c21e85ca8067008c00c85cf002617042e283fb079a174c1d982950622))) (q (q (ReplayFast.packedGroup 6 0x562c68585000e0b7400385810072005417a803f0aca0dc4133870d024a0404309844b01ee0214355832b01860f0c32280dc807f00542bc80e7069a02a434d83d907ee1bec03685730c72068c0c440158ade0f8c1ed8014807300e42c2403d889602143098355007d00e629781ab0ade0dc4076856504ce00e401e855e81db06a437e403d807a1422003c58f0246001c2c285810b1a03b405e852e81db093c1a682f50ade0f6c0d2844e800f163c09180ed0b0a16342c0824f0abe048c093856504c6142404382af094a0fa40038698824f0b44091c58f022711142c040ed8b0a163c2c0858d0abe15e412785b90ade03b42c584010d1e141c28b8511034615cc09b81d081db157c2c080fb069a0dac15784a50a2e11cc30c83250972190c34d82fd0b0d03a62b282d10b1d034e1a2837e818f08f4063403f86f2099c210803e80d30de413384f30e1a06e2005c2410842099c1bc810f09e61c34339800b00121bdc35f86ff00b6021409d86f080af13cc02b867301d20c4c069806881a3102c37881ed078e06dc08082650c89031e220869e815f0804057407184721a7a026c4430b29004e02b801301261b4c02680d1043201c418980ed018d043e121807309e619cc0048309021d027e1b184a3013d044604884c480a301cc0d781ff026e189c0e9816d0dfe014409e86b4816308f405840bb82461b6c05d402584c6049c09083370049040e2008210804b015c00980e90626137c05d80250221028e051856e815307842c040a38d8e157a013c4430b35008e04380aa8003000424e81130b4604bc0818113004e0004054812d014616641bb80230b35028e0e7859a8047028c011412f8002009c095c4410d15044e221802681df08ec058c1b10d41009e0588027000212742d140b1868a01ae1f48702804f0b5c013800100d602c4268849d0206166a058c06b0255009e0778001093a0dec38b859904be0ddc135812501d602c4175841b063e009c03440ef89460cb206dc1b3040902c617585f281530b9409740a3810e1c4a035c34300d501fe224862280df0b5c099405d8206162a01bc2390161000616d8000805f0fa41a3862a805b0d1c1148454800f182c28b4001800e112400380030002001c22083750812165c022859c800f00b4003834501b500b60008564800f00042ce835f06860e0c270861509ae165a000c001000602a4000c5850b0203bc0008007049600b403f400780021604077834306be1ae427084eb0996118403781350ad201b4377856700ba1492000c58101de0004003824b005b1b1402e834306be028c35c811309d611841158270800f00041218073021e1b1402e810104ce13cc3398397003603ac016802f0a0200dc03c839301660f7c00340ef8286051c1a180a301dd051e0a1814681f308fc07c414784960d0c1af80a30d72158427184eb045611cc30c8461070a1b740f0869b04e2032402f83d907ee073429185748287050c125822b06860d7c3258145834a15ba0a1c34306be1ae427084e309d6132c230806f068615e4036855f0ae608fc125822904e2192c0fa8141834603e203fc34306be028c35c84e508e201fa09ac24b026901fe298807f0ae104d60d284c681df15c40f3856081531104269407f80ca069c054406f86ee103c37683e7026901ae1b0845880bb0ddc03f805d00e201ac03480ef024501761bb807f01a601bc077806900b904d6043813281a70904069810e80bb049c10f805d085d03e630c86ad01f1040e0818001035a08ec105827904be0262081c103000206b411d827904c20dec16d82f1013617b42de819b0ba904ce1af86a4823f0eac0ec402b8cba00ac1f5410384160002007c5790b0e003c2b940dd8b0e15cc388855e81ab1b3421582310b2502d61c7867880f3061c0c54047826e0754313400d86c603541454001800200340084045855e024412340118892153a006c001001a000e2248002801b0dec16f82f10002110426980108007110c2d040018002153c006837b0005007e04886ca80230264023400d801a00042a7400d85ce0dec229800d01320bc4023400d86f60b7c1788102800300041bd82db0e35000605a837b0002026416d82f108c616f2000c37b0002114c1ba841b064e08fc022867304ce0b6c1788011001a05c4380813300f1000e16f871a8003000429582db0006000400f843301b7024408f401f8006000400f843306be0e0c2718473070a0c9c06e401f886614d4299835f070613ac230806d0a6d000619382df06f6000c0b9831105e217cc229842d081200040a082b50836105c06d85e90bde170c1ce83b707e2100c27c84c90922007c09a85dd0d0217320a0c37b00060bc42f984530812000421681730622106c20b841d01b617a42f785d90b860edc1f881cd080613e424884f7026a0e942e686350bb904fe27f84e28207102433986f1072a178c20a85e9004e0a9c30785a881e3138c27584610205009e2f185e9053e0a9c2ee80270b51037623b852c80f31a04359818e805705bc0c64003864e000a010c09108f9000e03c800309560dec1778375085a0c44204800105b6171c2f98417083610742f785e90bb20fc41db840309fa127c33485d109de0c8c2f18021053e00ac2ee407b831a062c016865480f30dec25582ef00f20c7c16d827501b901e61bd84ab05de) (ReplayFast.packedGroup 6 0x16042af80cb0b0e0d5c38a80c50562113436c400f86ba157c125802c8013003c000850b0192094c33b8217095618b41ae831100120484070858700260162007c00f0abe026c07d8231068a06fc00085810b1e0fa412c84a50a2e11cc30c80d508520f6400c856f01020b542bc81c70382080c08681790111006611d81b101de01dc0c6857902d20952007c55f06ba163c127802c8013021c021856b0afa01142c440018002027c2c240018aca0004004804b011a0d7c034838309c2144c252858e801302c4000802b0012019a000c5650b0202c400c8001044a003c1bc84f304ce1c34034835f011a092c32581a3004a00f2007c0b10046003c034822506ba092c061402380320fd40d78022803302c42c0801906be02342af8383049602ba015c1b100ce028c0538585011a0f8c2b785390b5d00a61298586804b023c08780bf004a0c4c0478243005602d403d402586f20122011c0b10002162c2c2805b0052163c011802480b7000404780730d12032419b805b010e009405d405b84a602ac2c440598b1616042c7805b0af1002627980e10ce6024c04383790002161438a844d0c3e0f2c0048435050202141ff808303ea0f9c02c40678b1e00641af808d08b100a603c85810b1e00f4014857880b3027407d805902d6019c05685b5032a16da02cc56900de06d41288058813b156403786330c9901e6000857f0ada0274125857702d60f6c0d28078816300140058562815f08bc27182d909d502760008582812b1544003408d8a1a001a034c345000d01960da857880ab015428740638dea0ba202fc1b5042a195a016c347005a04fc1c0405b836a07dc1b64029844a00a202bc22b0c2d014602d80e5037a0914111402983ee019200fc0df09b900160df800480330d1c1a1855c801f00042c54005801e04a401b8004801f002c00f8005006e003c00c8051047215942c780290abd014600c862d016215942c7856f0b0a18dc04e4019868a00642b2400f806e081c2b2800f04ba06dc028847b09c20ba42c3809501ae0324387855e801f15941ae800f0c2a0d14270851d0705014630a842309ba14c201dc08d08c5006612b80390239003e32b828b0a51001600f835d0016003c01985810496001400c855e800b160412580330aca0d14002852f023a038c0288578801f002c01e80330b02092c1158273097e1854007403981c615e200fc58b003e0d8c26b861509c20b6c0694035825a0b7c006c3450019007e00f800b093a0d14098806b0b31006601681f50031007e00f803388921602010c4490b2d007e2c5800b003e15941a28020803f165c12b83270b3e0d0400f4029815e027200cc22b047e0d1405b804e8017002c2b9401784760de4312864f089a187c1bc82670842040436c816f0171002e0058037002d002e0058580802f002c00c8017001600a422082870016005c0018029805200d4019854e806b1684014c2390b1e157c014852f06c2162c01a8345017a116201ac693007612ac01a851d0d8615ac0818568805300a4000403584be07f40f586c080530d6c31480290229005e0058019002d00be09c81a08033160412f80da802f005c0968017070e11040018105004d005e00b855704b200ba00bc3470436138c30c847300660e1c2cd82370dbe1c3c214842b00be03241fb83d90a45002e2b980b300c6002c00b800101a208fc1048068802f002c00b84ab0abd005e2248077041200e2005c0170002002c22480350abd002e02b800a802f112400c8017019a18e426184db06be013a066c1a50b21005e1af8016818700f422b4017849609a401e8016806b041c12582690a7200f401a858480c709a40018062807306bc01c40638b1e09a41bd845300c502f61728584816f138c0a0845680d304dc03440b3816e14ba056c351045a019c056864d0a0a143c25a846f038502b61ed806703021932053c0b30ce5028e0568672810308b40b58080811306cc302408187d2095203cc22b03ee03341374065849e128201ac34f0069018e04d84ae80b313340f1404984ca10fa023c231046e156a022c16b034a187201fc37309e6099c16e86130d4500f60a28580807304dc313804705fe074a007c4d70ac9001e2c68585000e003c1f1856f07b6140c29780650072159401e8355047a083c2df403d810216c401e806500c6156201ec52100ce1492007c585001e14bc01e83a7002a159406c858e807b003c01e84410a5e08ec2af8063007e159412f86eb010e09fc0d182e3019d00fe007852f0abe146c37c847a807b14bc01e80bd0b1d00f60d685ea801f11440d882f504760a0413f81f504ba157c34a832b0ae6003c1fc858680730e9c38c401588760dc4141842101fe0d5430480490952016418d4007800e00542c68581088200e42b282dd007a16142af80fb0d56101420384d30b160214133810106e210841f581250e1a0cac1c881e90b0e030c1b282f30582120c05186d7073215ca01cc58500720f8c2b783db05ba0ca408c8579007e162a01cc371007214bc04485850cb60abc22f80450916102422e82d30b1500e616e85790b0a0d3411582f50abe135c07e8249090e185423984bf0216042402f80c900f209b401c8573036a1b5c053858701c602a6193858a80f307dc01c8572807f03d407185c8807308fc0d781370c4e177c03c8221023d)) (q (ReplayFast.packedGroup 5 0x10b400380030c7a120404d829107d21792003c009085a001408980e8800b000c22880070aca00342c58003000a157c148832b0b0e0bcc18080410ae601c42bc4007801a162c00180050abe0cac0038587060215ca004c58f001e000c1b8844b000203cc006858b05ba002401c85648013002401d8099001a162c16e80f50015003e2c780030002112c26a803e80170a442dd4009801a002a002c011001e0024002856501160ca42c5840101c6046c245848908ba116c14440118c12000403a852e801f00542c74009801215e2006c3290005002e14983c9078a0072004c23d012d001e2288286800b0e9c00140018002001a001c58d00030d14001806b0b1e00142b9801100060004004800f0e2202a42c34001801a00441338101000206fc0058421000613cc339800f0a5e06a406080130b16017400d86c501d60142009c0030dc500462b28003001a0d8c00780f1009d003e2af80018006003c000800d0016004402984ab049600f42c383f900fd00461a2800302221592007c0110152003c00686d500060d741a28056802314bc001858700aa1ada007c00f00ba0d74006822500060dec1a2852f0022045c03e851d0706138c30c842b07b20c34165401180ba0d141ae822500060254018400f80ba000c0318586801b1604005c00d001e1b84006800f001606fc00b400f868a003c00186110ac9003e006823b0a5e06c413d400d801a012c006800b00060014023856f0abe003c2978009093a162a007c0fb02d6018423d868d089a10342bc400d889a127400285650ade05ac00782350b161aec0068572801f00142b980030abe15942b7800f07ce135c050819e801f127421c83e507fe000c2af822f0aca162c26b800d090e084c0b584ff08fe15a2006c257004a15e2001c00d0026000c0058020801b003416f801e801b003c009800d0021004e00984410032008c1438130804700640078034803300dc009c5730007004c0018013001e04b416f801300321104105827d0262003c006812c8033004c007812d009a110428c8387004d004e019871f0882004c206804b003e15e42af80190add007e007852e80271c7c00980230aca00a42b74013818e1c7c24e858b0046004c2b2801f0052164200fc01f0add00a6145848704ae03f403282d480471c7c007853f093a15542a0816b04ae08b4220802500461522012c0fd00bd008e2a0853f07ca0f9c0cf81a30d0d006611780fb00c205ac346847a802711041f283e70e2a15942b7816b033e095c26b80910346122c28a84a7005d003e09580328013002c0008009001e014c28580c90051003e007800904ce0de421083110002) (q (ReplayFast.packedGroup 1 0x1421885808003002c2bc8007000a1604000800309aa110425280a50a2e147c2b78461095606bc036855f0ae6107407c400b800e1b1400382630b16) (ReplayFast.packedGroup 0 0x480010a5e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok11987 : (runProg 5 (evenMask 217) (s11987,get4 s11987 0) p11987).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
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
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  intro h12 h16 h20 h39 h56 h62 h76 h80 h87 h100 h103 h108 h120 h124 h126
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u17 := (R (R (R (R Z4105 u12 12) u56 56) u76 76) u120 120)
  have u81 := (R (R (R (R Z4106 u12 12) u56 56) u76 76) u120 120)
  have u33 := (R (R (R (R Z4107 u12 12) u56 56) u76 76) u120 120)
  have u97 := (R (R (R (R Z4108 u12 12) u56 56) u76 76) u120 120)
  have u84 := (R (R (R (R (R Z4948 u12 12) u20 20) u56 56) u76 76) u120 120)
  have u23 := (R (R (R (R (R Z4975 u12 12) u56 56) u76 76) u87 87) u120 120)
  have u36 := (R (R (R (R (R Z5017 u12 12) u56 56) u76 76) u100 100) u120 120)
  have good : Claims4 f s11987 := ⟨⟨⟨⟨⟨(R u1 Z12 1),(R u124 Z1443 124),Z3018,(R (R Z7486 u16 16) u80 80)⟩,⟨Z297,(R Z1657 u80 80),Z3456,Z297⟩,⟨(R u109 (R u93 Z660 93) 109),(R Z2159 u44 44),Z3866,(R u109 (R u93 Z660 93) 109)⟩,⟨Z1120,(R (R Z2458 u16 16) u44 44),(R (R (R (R Z5008 u12 12) u56 56) u76 76) u120 120),Z1120⟩⟩,⟨⟨(R u1 Z45 1),(R u93 Z1493 93),(R u109 (R u93 Z3147 93) 109),(R u1 Z45 1)⟩,⟨Z356,(R u36 Z1822 36),Z3528,Z356⟩,⟨(R Z771 u80 80),Z2235,(R (R Z4733 u12 12) u76 76),(R Z771 u80 80)⟩,⟨(R u23 Z1174 23),(R u49 Z2526 49),(R (R Z5749 u56 56) u120 120),(R u23 Z1174 23)⟩⟩,⟨⟨(R u65 Z116 65),(R u93 Z1532 93),Z3264,(R u65 Z116 65)⟩,⟨(R u65 Z441 65),Z1954,Z3615,(R u65 Z441 65)⟩,⟨(R u84 Z1016 84),(R u45 Z2330 45),(R (R Z4809 u56 56) u120 120),(R u84 Z1016 84)⟩,⟨Z1311,(R u113 Z2604 113),(R (R Z7080 u16 16) u80 80),Z1311⟩⟩,⟨⟨Z261,(R u93 Z1583 93),Z3339,Z261⟩,⟨Z512,(R u36 Z2041 36),Z3758,Z512⟩,⟨(R u84 Z1034 84),(R u45 Z2385 45),(R (R Z4920 u12 12) u76 76),(R u84 Z1034 84)⟩,⟨Z1381,(R Z2783 u120 120),(R (R Z7451 u16 16) u80 80),Z1381⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u124 (R u84 Z1454 84) 124),(R u124 Z3031 124),(R u65 Z21 65)⟩,⟨(R u23 Z308 23),(R (R Z1759 u97 97) u100 100),Z3463,(R u23 Z308 23)⟩,⟨(R Z694 u16 16),(R u108 Z2175 108),Z3875,(R Z694 u16 16)⟩,⟨Z1143,(R u108 Z2466 108),(R (R Z5041 u12 12) u76 76),Z1143⟩⟩,⟨⟨(R u65 Z66 65),(R u29 Z1503 29),(R u62 (R Z3181 u61 61) 62),(R u65 Z66 65)⟩,⟨(R Z377 u16 16),(R u36 Z1830 36),Z3542,(R Z377 u16 16)⟩,⟨Z776,(R u124 (R u108 Z2274 108) 124),(R (R Z4739 u12 12) u76 76),Z776⟩,⟨(R u23 Z1209 23),(R u113 Z2551 113),(R (R Z6785 u16 16) u80 80),(R u23 Z1209 23)⟩⟩,⟨⟨(R u65 Z127 65),(R u29 Z1554 29),(R u62 Z3280 62),(R u65 Z127 65)⟩,⟨Z459,Z1969,Z3633,Z459⟩,⟨(R u84 Z1021 84),(R u62 (R u45 Z2335 45) 62),(R (R Z4845 u56 56) u120 120),(R u84 Z1021 84)⟩,⟨Z1321,(R u113 Z2615 113),(R (R Z7302 u16 16) u80 80),Z1321⟩⟩,⟨⟨Z270,Z1606,Z3357,Z270⟩,⟨Z550,Z2071,Z3763,Z550⟩,⟨Z1042,(R u45 Z2395 45),(R (R Z4954 u12 12) u76 76),Z1042⟩,⟨Z1402,(R u39 (R u23 Z2807 23) 39),(R (R Z7462 u16 16) u80 80),Z1402⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R u29 Z1475 29),(R u124 Z3079 124),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R u39 (R u23 Z320 23) 39),(R u39 (R u36 Z1770 36) 39),Z3489,(R u39 (R u23 Z320 23) 39)⟩,⟨(R Z719 u80 80),Z2189,Z3879,(R Z719 u80 80)⟩,⟨Z1147,(R u113 Z2507 113),(R (R Z5098 u56 56) u120 120),Z1147⟩⟩,⟨⟨(R u65 Z71 65),(R u62 (R u29 Z1507 29) 62),(R Z3234 u61 61),(R u65 Z71 65)⟩,⟨Z386,(R u109 Z1905 109),Z3582,Z386⟩,⟨(R (R Z906 u17 17) u20 20),(R u45 Z2301 45),(R (R Z4750 u12 12) u76 76),(R (R Z906 u17 17) u20 20)⟩,⟨Z1241,(R u113 Z2558 113),(R (R Z6941 u16 16) u80 80),Z1241⟩⟩,⟨⟨(R u84 Z173 84),(R u29 (R u23 Z1564 23) 29),(R u124 Z3309 124),(R u84 Z173 84)⟩,⟨Z492,(R u39 Z1989 39),Z3710,Z492⟩,⟨(R u84 Z1026 84),(R u62 (R u45 Z2339 45) 62),(R (R Z4872 u56 56) u120 120),(R u84 Z1026 84)⟩,⟨Z1330,(R u49 Z2682 49),(R (R Z7415 u16 16) u80 80),Z1330⟩⟩,⟨⟨Z284,(R Z1629 u16 16),Z3395,Z284⟩,⟨Z557,(R (R (R Z2081 u100 100) u103 103) u120 120),Z3813,Z557⟩,⟨(R (R Z1091 u81 81) u87 87),(R u109 Z2411 109),(R (R Z4965 u12 12) u76 76),(R (R Z1091 u81 81) u87 87)⟩,⟨Z1410,(R u49 Z2895 49),(R (R Z7466 u16 16) u80 80),Z1410⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u93 Z1485 93),(R u124 (R u108 Z3092 108) 124),(R u1 Z40 1)⟩,⟨(R (R Z350 u87 87) u103 103),(R (R Z1815 u97 97) u100 100),Z3498,(R (R Z350 u87 87) u103 103)⟩,⟨Z724,(R u108 Z2217 108),Z3883,Z724⟩,⟨(R u23 Z1155 23),(R u113 (R (R Z2521 u81 81) u97 97) 113),(R (R Z5309 u56 56) u120 120),(R u23 Z1155 23)⟩⟩,⟨⟨(R u1 Z92 1),(R u93 Z1527 93),Z3259,(R u1 Z92 1)⟩,⟨Z398,Z1937,Z3595,Z398⟩,⟨Z936,(R u109 Z2314 109),(R (R Z4764 u56 56) u120 120),Z936⟩,⟨(R u93 Z1286 93),(R u49 Z2578 49),Z7011,(R u93 Z1286 93)⟩⟩,⟨⟨(R u65 Z227 65),(R u29 (R u23 Z1568 23) 29),Z3331,(R u65 Z227 65)⟩,⟨(R Z507 u76 76),(R u39 Z2034 39),Z3733,(R Z507 u76 76)⟩,⟨(R u84 Z1030 84),(R u109 Z2362 109),(R (R Z4906 u12 12) u76 76),(R u84 Z1030 84)⟩,⟨Z1358,Z2734,(R (R Z7436 u16 16) u80 80),Z1358⟩⟩,⟨⟨Z290,(R Z1653 u80 80),Z3427,Z290⟩,⟨(R Z563 u76 76),(R Z2133 u97 97),Z3852,(R Z563 u76 76)⟩,⟨Z1111,(R u109 Z2424 109),(R (R (R (R Z4998 u12 12) u56 56) u76 76) u120 120),Z1111⟩,⟨(R (R (R Z1437 u12 12) u20 20) u60 60),(R u62 Z2965 62),(R (R Z7481 u16 16) u80 80),(R (R (R Z1437 u12 12) u20 20) u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R u124 Z1446 124),(R Z3020 u60 60),(R (R Z7488 u16 16) u80 80)⟩,⟨Z298,(R Z1658 u80 80),Z3458,Z298⟩,⟨(R u109 (R u93 Z663 93) 109),(R u108 Z2164 108),Z3868,(R u109 (R u93 Z663 93) 109)⟩,⟨Z1124,(R Z2459 u16 16),(R (R Z5023 u12 12) u76 76),Z1124⟩⟩,⟨⟨(R u65 Z62 65),(R u93 Z1499 93),(R u109 (R u93 Z3151 93) 109),(R u65 Z62 65)⟩,⟨Z359,(R u36 Z1824 36),Z3531,Z359⟩,⟨(R Z772 u80 80),Z2241,(R (R Z4734 u12 12) u76 76),(R Z772 u80 80)⟩,⟨Z1201,(R u49 Z2529 49),(R (R Z5813 u56 56) u120 120),Z1201⟩⟩,⟨⟨(R u65 Z118 65),(R u93 Z1534 93),(R u62 Z3267 62),(R u65 Z118 65)⟩,⟨(R u65 Z446 65),Z1961,Z3618,(R u65 Z446 65)⟩,⟨(R u84 Z1018 84),(R u45 Z2331 45),Z4826,(R u84 Z1018 84)⟩,⟨Z1315,(R u113 Z2612 113),(R (R Z7194 u16 16) u80 80),Z1315⟩⟩,⟨⟨Z262,(R u93 Z1591 93),Z3351,Z262⟩,⟨Z531,(R u36 Z2043 36),Z3759,Z531⟩,⟨(R u84 Z1035 84),(R u45 Z2386 45),(R (R Z4924 u12 12) u76 76),(R u84 Z1035 84)⟩,⟨Z1383,(R (R Z2784 u120 120) u126 126),(R (R Z7453 u16 16) u80 80),Z1383⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R u124 (R u84 Z1457 84) 124),(R u124 Z3032 124),(R u65 Z24 65)⟩,⟨(R u39 Z309 39),(R (R Z1760 u97 97) u100 100),Z3464,(R u39 Z309 39)⟩,⟨(R Z695 u16 16),(R u108 Z2176 108),Z3876,(R Z695 u16 16)⟩,⟨Z1144,(R Z2485 u80 80),(R (R (R (R Z5043 u12 12) u56 56) u76 76) u120 120),Z1144⟩⟩,⟨⟨(R u65 Z68 65),(R u62 (R u29 Z1504 29) 62),(R u62 (R Z3182 u61 61) 62),(R u65 Z68 65)⟩,⟨Z380,(R u36 Z1834 36),Z3566,Z380⟩,⟨Z883,(R u124 (R u108 Z2280 108) 124),(R (R Z4740 u12 12) u76 76),Z883⟩,⟨Z1215,(R u113 Z2553 113),(R (R Z6791 u16 16) u80 80),Z1215⟩⟩,⟨⟨(R u65 Z129 65),(R u29 (R u23 Z1555 23) 29),(R u124 Z3296 124),(R u65 Z129 65)⟩,⟨Z478,Z1973,Z3680,Z478⟩,⟨(R u84 Z1022 84),(R u45 Z2336 45),Z4850,(R u84 Z1022 84)⟩,⟨Z1322,(R u113 Z2616 113),(R (R Z7305 u16 16) u80 80),Z1322⟩⟩,⟨⟨Z275,Z1624,Z3375,Z275⟩,⟨Z551,(R (R (R Z2077 u100 100) u103 103) u120 120),Z3764,Z551⟩,⟨(R u29 (R u23 Z1044 23) 29),(R u45 (R u39 Z2396 39) 45),(R (R Z4959 u12 12) u76 76),(R u29 (R u23 Z1044 23) 29)⟩,⟨Z1407,(R (R (R Z2836 u87 87) u103 103) u120 120),(R (R Z7463 u16 16) u80 80),Z1407⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u29 Z1477 29),(R u124 Z3085 124),(R u1 Z37 1)⟩,⟨Z328,(R (R (R Z1812 u97 97) u100 100) u103 103),Z3491,Z328⟩,⟨(R Z720 u80 80),(R Z2210 u44 44),Z3880,(R Z720 u80 80)⟩,⟨(R u23 Z1149 23),(R u113 Z2511 113),(R (R Z5123 u56 56) u120 120),(R u23 Z1149 23)⟩⟩,⟨⟨Z88,(R u29 Z1508 29),(R Z3235 u61 61),Z88⟩,⟨Z389,(R (R Z1920 u97 97) u103 103),Z3585,Z389⟩,⟨(R (R Z907 u17 17) u20 20),(R u45 Z2306 45),Z4751,(R (R Z907 u17 17) u20 20)⟩,⟨(R u84 Z1244 84),Z2575,(R (R Z6944 u16 16) u80 80),(R u84 Z1244 84)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),(R u29 Z1565 29),(R (R Z3314 u120 120) u126 126),(R (R Z189 u76 76) u100 100)⟩,⟨Z502,(R u39 Z1999 39),Z3715,Z502⟩,⟨(R u84 Z1027 84),(R u109 Z2357 109),Z4875,(R u84 Z1027 84)⟩,⟨Z1354,(R u113 Z2708 113),(R (R Z7421 u16 16) u80 80),Z1354⟩⟩,⟨⟨Z287,(R Z1630 u16 16),Z3397,Z287⟩,⟨(R Z560 u76 76),(R u45 Z2084 45),Z3823,(R Z560 u76 76)⟩,⟨Z1095,(R u109 Z2412 109),(R (R (R (R Z4987 u12 12) u56 56) u76 76) u120 120),Z1095⟩,⟨Z1411,(R u113 Z2933 113),(R (R Z7467 u16 16) u80 80),Z1411⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u93 Z1486 93),(R u124 (R u108 Z3095 108) 124),(R u1 Z41 1)⟩,⟨(R (R Z351 u87 87) u103 103),(R (R Z1817 u97 97) u103 103),Z3500,(R (R Z351 u87 87) u103 103)⟩,⟨(R Z745 u16 16),(R u108 Z2218 108),Z3884,(R Z745 u16 16)⟩,⟨(R u23 Z1158 23),(R u49 Z2523 49),(R (R Z5505 u56 56) u120 120),(R u23 Z1158 23)⟩⟩,⟨⟨(R u1 Z102 1),(R u93 Z1528 93),Z3260,(R u1 Z102 1)⟩,⟨(R Z400 u80 80),Z1940,Z3596,(R Z400 u80 80)⟩,⟨(R (R Z960 u17 17) u20 20),(R u109 Z2315 109),Z4771,(R (R Z960 u17 17) u20 20)⟩,⟨(R u93 Z1292 93),(R u49 Z2579 49),Z7059,(R u93 Z1292 93)⟩⟩,⟨⟨(R u65 Z232 65),(R u29 Z1569 29),Z3333,(R u65 Z232 65)⟩,⟨(R Z508 u76 76),(R u39 (R u36 Z2035 36) 39),Z3735,(R Z508 u76 76)⟩,⟨(R u84 Z1031 84),(R u109 Z2364 109),(R (R Z4908 u12 12) u76 76),(R u84 Z1031 84)⟩,⟨Z1360,(R u62 Z2754 62),(R (R Z7442 u16 16) u80 80),Z1360⟩⟩,⟨⟨Z291,Z1654,Z3451,Z291⟩,⟨(R u45 (R u29 Z628 29) 45),Z2136,Z3854,(R u45 (R u29 Z628 29) 45)⟩,⟨Z1114,Z2435,(R (R Z5001 u12 12) u76 76),Z1114⟩,⟨(R (R (R Z1439 u12 12) u20 20) u60 60),(R Z2970 u60 60),(R (R Z7482 u16 16) u80 80),(R (R (R Z1439 u12 12) u20 20) u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u84 Z1450 84),(R u124 Z3026 124),Z7639⟩,⟨Z299,(R u36 Z1723 36),Z3460,Z299⟩,⟨(R u109 (R u93 Z664 93) 109),(R u108 Z2166 108),Z3873,(R u109 (R u93 Z664 93) 109)⟩,⟨Z1135,(R (R Z2460 u16 16) u44 44),(R (R (R (R Z5025 u12 12) u56 56) u76 76) u120 120),Z1135⟩⟩,⟨⟨(R u65 Z63 65),(R u29 Z1501 29),(R u62 Z3169 62),(R u65 Z63 65)⟩,⟨Z360,(R u36 Z1825 36),Z3533,Z360⟩,⟨(R Z773 u80 80),(R u108 Z2269 108),(R (R Z4736 u12 12) u76 76),(R Z773 u80 80)⟩,⟨(R u23 Z1203 23),(R u49 Z2530 49),(R (R Z6342 u16 16) u80 80),(R u23 Z1203 23)⟩⟩,⟨⟨(R u65 Z125 65),(R Z1552 u126 126),(R u62 Z3268 62),(R u65 Z125 65)⟩,⟨(R u65 Z447 65),Z1962,Z3619,(R u65 Z447 65)⟩,⟨(R u84 Z1019 84),(R u62 (R u45 Z2332 45) 62),Z4827,(R u84 Z1019 84)⟩,⟨Z1316,(R u113 Z2613 113),(R (R Z7200 u16 16) u80 80),Z1316⟩⟩,⟨⟨Z263,(R u93 Z1592 93),Z3352,Z263⟩,⟨(R Z533 u12 12),Z2045,Z3761,(R Z533 u12 12)⟩,⟨(R u84 Z1036 84),(R u45 (R u39 Z2393 39) 45),(R (R (R (R Z4933 u12 12) u56 56) u76 76) u120 120),(R u84 Z1036 84)⟩,⟨Z1394,(R (R Z2786 u120 120) u126 126),(R (R Z7457 u16 16) u80 80),Z1394⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u29 Z1468 29),(R u124 Z3035 124),(R u65 Z25 65)⟩,⟨(R u39 (R u23 Z310 23) 39),(R (R Z1761 u97 97) u100 100),Z3465,(R u39 (R u23 Z310 23) 39)⟩,⟨Z696,(R u108 Z2177 108),Z3877,Z696⟩,⟨Z1145,(R u49 Z2495 49),(R (R (R (R Z5047 u12 12) u56 56) u76 76) u120 120),Z1145⟩⟩,⟨⟨(R u65 Z69 65),(R u29 Z1505 29),Z3211,(R u65 Z69 65)⟩,⟨Z382,(R u36 Z1837 36),Z3575,Z382⟩,⟨(R (R Z904 u17 17) u20 20),(R u45 Z2297 45),(R (R Z4744 u12 12) u76 76),(R (R Z904 u17 17) u20 20)⟩,⟨(R u84 Z1238 84),(R u113 Z2554 113),(R (R Z6936 u16 16) u80 80),(R u84 Z1238 84)⟩⟩,⟨⟨(R u65 Z130 65),(R u29 Z1556 29),(R u124 Z3297 124),(R u65 Z130 65)⟩,⟨(R Z483 u12 12),Z1976,Z3683,(R Z483 u12 12)⟩,⟨(R u84 Z1024 84),(R u62 (R u45 Z2337 45) 62),Z4852,(R u84 Z1024 84)⟩,⟨Z1323,(R u113 Z2617 113),(R (R Z7403 u16 16) u80 80),Z1323⟩⟩,⟨⟨Z281,(R Z1627 u16 16),Z3378,Z281⟩,⟨Z555,(R (R Z2078 u100 100) u103 103),Z3794,Z555⟩,⟨(R u93 Z1076 93),(R u45 (R u39 Z2397 39) 45),(R (R Z4960 u12 12) u76 76),(R u93 Z1076 93)⟩,⟨Z1408,(R (R (R Z2837 u87 87) u103 103) u120 120),(R (R Z7464 u16 16) u80 80),Z1408⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R u29 Z1483 29) u61 61),(R u124 (R u108 Z3086 108) 124),(R u1 Z38 1)⟩,⟨Z331,(R (R (R Z1813 u97 97) u100 100) u103 103),Z3493,Z331⟩,⟨(R Z721 u80 80),(R Z2211 u44 44),Z3881,(R Z721 u80 80)⟩,⟨(R u23 Z1153 23),(R u113 Z2512 113),(R (R Z5189 u56 56) u120 120),(R u23 Z1153 23)⟩⟩,⟨⟨(R u1 Z89 1),(R u62 (R u29 Z1509 29) 62),(R Z3237 u61 61),(R u1 Z89 1)⟩,⟨Z391,Z1924,Z3589,Z391⟩,⟨(R Z908 u17 17),(R (R u45 Z2312 45) u61 61),Z4755,(R Z908 u17 17)⟩,⟨(R u29 Z1255 29),(R u49 Z2576 49),Z6970,(R u29 Z1255 29)⟩⟩,⟨⟨(R u1 Z195 1),(R u29 Z1566 29),Z3319,(R u1 Z195 1)⟩,⟨Z503,(R u39 Z2001 39),Z3716,Z503⟩,⟨(R u84 Z1028 84),(R u109 Z2359 109),(R (R Z4890 u56 56) u120 120),(R u84 Z1028 84)⟩,⟨Z1355,(R u113 Z2719 113),(R (R Z7426 u16 16) u80 80),Z1355⟩⟩,⟨⟨Z288,(R Z1631 u16 16),Z3417,Z288⟩,⟨(R Z561 u76 76),(R u109 Z2116 109),Z3830,(R Z561 u76 76)⟩,⟨Z1107,(R u109 Z2420 109),(R (R Z4990 u12 12) u76 76),Z1107⟩,⟨Z1413,(R u113 Z2934 113),(R (R Z7475 u16 16) u80 80),Z1413⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u93 Z1489 93),(R u124 (R u108 Z3097 108) 124),(R u1 Z43 1)⟩,⟨Z353,(R u36 Z1819 36),Z3503,Z353⟩,⟨(R Z747 u16 16),(R u108 Z2220 108),Z3885,(R Z747 u16 16)⟩,⟨(R u23 Z1167 23),(R u49 Z2524 49),(R (R Z5721 u56 56) u120 120),(R u23 Z1167 23)⟩⟩,⟨⟨(R u1 Z104 1),(R u93 Z1529 93),Z3261,(R u1 Z104 1)⟩,⟨(R u1 Z408 1),Z1943,Z3613,(R u1 Z408 1)⟩,⟨(R u84 Z970 84),(R u109 Z2319 109),Z4777,(R u84 Z970 84)⟩,⟨(R Z1304 u81 81),(R u49 Z2588 49),(R (R Z7074 u16 16) u80 80),(R Z1304 u81 81)⟩⟩,⟨⟨Z244,(R u93 Z1580 93),Z3335,Z244⟩,⟨(R Z509 u76 76),(R u39 (R u36 Z2037 36) 39),Z3741,(R Z509 u76 76)⟩,⟨(R u84 Z1032 84),(R u45 Z2383 45),(R (R Z4912 u12 12) u76 76),(R u84 Z1032 84)⟩,⟨Z1368,(R Z2757 u56 56),(R (R Z7445 u16 16) u80 80),Z1368⟩⟩,⟨⟨Z293,(R Z1655 u80 80),Z3452,Z293⟩,⟨(R u45 (R u29 Z634 29) 45),Z2146,Z3857,(R u45 (R u29 Z634 29) 45)⟩,⟨Z1117,(R Z2456 u44 44),(R (R Z5005 u12 12) u76 76),Z1117⟩,⟨Z1440,(R u124 Z2988 124),(R (R Z7484 u16 16) u80 80),Z1440⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u124 Z1452 124),(R u124 Z3030 124),Z7747⟩,⟨Z300,(R Z1737 u33 33),Z3462,Z300⟩,⟨Z671,(R u108 Z2173 108),Z3874,Z671⟩,⟨Z1142,(R (R Z2461 u16 16) u44 44),(R (R (R (R Z5038 u12 12) u56 56) u76 76) u120 120),Z1142⟩⟩,⟨⟨(R u65 Z65 65),(R u29 Z1502 29),(R u62 (R Z3180 u61 61) 62),(R u65 Z65 65)⟩,⟨Z365,(R u36 Z1828 36),Z3540,Z365⟩,⟨(R Z774 u80 80),(R u124 (R u108 Z2271 108) 124),(R (R Z4738 u12 12) u76 76),(R Z774 u80 80)⟩,⟨(R u23 Z1204 23),(R u49 Z2531 49),(R (R Z6344 u16 16) u80 80),(R u23 Z1204 23)⟩⟩,⟨⟨(R u65 Z126 65),Z1553,Z3274,(R u65 Z126 65)⟩,⟨Z455,Z1963,Z3620,Z455⟩,⟨(R u84 Z1020 84),(R u45 Z2333 45),Z4842,(R u84 Z1020 84)⟩,⟨Z1317,(R u113 Z2614 113),(R (R Z7299 u16 16) u80 80),Z1317⟩⟩,⟨⟨Z267,(R u93 Z1595 93),Z3355,Z267⟩,⟨(R Z536 u12 12),(R u36 Z2048 36),Z3762,(R Z536 u12 12)⟩,⟨(R u84 Z1041 84),(R u45 Z2394 45),(R (R Z4953 u12 12) u76 76),(R u84 Z1041 84)⟩,⟨Z1396,Z2787,(R (R Z7459 u16 16) u80 80),Z1396⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u29 Z1474 29),Z3044,(R u65 Z28 65)⟩,⟨(R u23 Z314 23),(R (R Z1762 u97 97) u100 100),Z3488,(R u23 Z314 23)⟩,⟨(R Z718 u80 80),Z2182,Z3878,(R Z718 u80 80)⟩,⟨Z1146,(R u113 Z2506 113),(R (R (R (R Z5053 u12 12) u56 56) u76 76) u120 120),Z1146⟩⟩,⟨⟨(R u65 Z70 65),(R u29 Z1506 29),(R Z3232 u61 61),(R u65 Z70 65)⟩,⟨Z385,(R u45 (R u39 Z1873 39) 45),Z3581,Z385⟩,⟨(R (R Z905 u17 17) u20 20),(R u45 Z2299 45),(R (R (R (R Z4747 u12 12) u56 56) u76 76) u120 120),(R (R Z905 u17 17) u20 20)⟩,⟨(R u84 Z1239 84),(R u113 Z2556 113),(R (R Z6938 u16 16) u80 80),(R u84 Z1239 84)⟩⟩,⟨⟨(R (R Z162 u12 12) u20 20),(R u29 Z1557 29),Z3300,(R (R Z162 u12 12) u20 20)⟩,⟨Z491,(R u39 Z1984 39),Z3684,Z491⟩,⟨(R u84 Z1025 84),(R u45 Z2338 45),(R (R Z4855 u56 56) u120 120),(R u84 Z1025 84)⟩,⟨Z1327,(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R Z7409 u16 16) u80 80),Z1327⟩⟩,⟨⟨Z282,Z1628,Z3393,Z282⟩,⟨Z556,(R (R Z2080 u103 103) u120 120),Z3800,Z556⟩,⟨(R u93 Z1077 93),(R u45 Z2398 45),(R (R (R (R Z4962 u12 12) u56 56) u76 76) u120 120),(R u93 Z1077 93)⟩,⟨Z1409,(R (R (R Z2838 u87 87) u103 103) u120 120),(R (R Z7465 u16 16) u80 80),Z1409⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u93 Z1484 93),(R u124 (R u108 Z3090 108) 124),(R u1 Z39 1)⟩,⟨(R (R Z349 u87 87) u103 103),(R (R (R Z1814 u97 97) u100 100) u103 103),Z3495,(R (R Z349 u87 87) u103 103)⟩,⟨Z722,Z2215,Z3882,Z722⟩,⟨(R u23 Z1154 23),(R u113 Z2515 113),(R (R Z5264 u56 56) u120 120),(R u23 Z1154 23)⟩⟩,⟨⟨(R u1 Z90 1),(R u62 (R u29 Z1510 29) 62),Z3258,(R u1 Z90 1)⟩,⟨Z395,Z1936,Z3591,Z395⟩,⟨(R u84 Z920 84),(R u109 Z2313 109),Z4756,(R u84 Z920 84)⟩,⟨(R u93 Z1281 93),(R u49 Z2577 49),Z6981,(R u93 Z1281 93)⟩⟩,⟨⟨(R u65 Z221 65),(R u29 (R u23 Z1567 23) 29),Z3320,(R u65 Z221 65)⟩,⟨Z504,(R u39 Z2032 39),Z3719,Z504⟩,⟨(R u84 Z1029 84),(R u109 Z2360 109),(R (R Z4900 u56 56) u120 120),(R u84 Z1029 84)⟩,⟨Z1356,(R u113 Z2720 113),(R (R Z7432 u16 16) u80 80),Z1356⟩⟩,⟨⟨Z289,(R Z1632 u16 16),Z3422,Z289⟩,⟨(R Z562 u76 76),(R u109 Z2122 109),Z3843,(R Z562 u76 76)⟩,⟨Z1108,(R u109 Z2421 109),(R (R Z4996 u12 12) u76 76),Z1108⟩,⟨Z1414,Z2946,(R (R Z7477 u16 16) u80 80),Z1414⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u93 Z1490 93),(R u124 (R u108 Z3098 108) 124),(R u1 Z44 1)⟩,⟨Z354,(R u36 Z1821 36),Z3506,Z354⟩,⟨(R Z748 u16 16),(R u108 Z2224 108),Z3886,(R Z748 u16 16)⟩,⟨(R u23 Z1172 23),(R u49 Z2525 49),(R (R Z5734 u56 56) u120 120),(R u23 Z1172 23)⟩⟩,⟨⟨(R u65 Z115 65),(R u93 Z1531 93),Z3263,(R u65 Z115 65)⟩,⟨(R u65 Z434 65),Z1951,Z3614,(R u65 Z434 65)⟩,⟨(R (R Z988 u81 81) u87 87),(R u109 Z2328 109),(R (R Z4780 u56 56) u120 120),(R (R Z988 u81 81) u87 87)⟩,⟨Z1307,(R u49 Z2591 49),(R (R Z7077 u16 16) u80 80),Z1307⟩⟩,⟨⟨Z247,(R u93 Z1582 93),Z3337,Z247⟩,⟨(R Z511 u76 76),(R u39 Z2039 39),Z3756,(R Z511 u76 76)⟩,⟨(R u84 Z1033 84),(R u45 (R u39 Z2384 39) 45),(R (R (R (R Z4917 u12 12) u56 56) u76 76) u120 120),(R u84 Z1033 84)⟩,⟨Z1380,(R (R Z2781 u120 120) u126 126),(R (R Z7448 u16 16) u80 80),Z1380⟩⟩,⟨⟨Z296,(R Z1656 u80 80),Z3454,Z296⟩,⟨(R u109 (R u93 Z654 93) 109),Z2156,Z3861,(R u109 (R u93 Z654 93) 109)⟩,⟨Z1119,(R (R Z2457 u16 16) u44 44),(R (R Z5006 u12 12) u76 76),Z1119⟩,⟨(R u84 Z1441 84),Z2999,(R (R Z7485 u16 16) u80 80),(R u84 Z1441 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p11987 ok11987)
