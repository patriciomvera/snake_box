import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def s35278 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178833) (lf 828752501322055700) (lf 57349)) (node (lf 88859811120682653817520134) (lf 963875884313002048) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 97926681079912863791333380) (lf 9150485872852442087464) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1941613) (lf 85222083821588) (lf 1941613) (lf 1941613))) (node (node (lf 4899020807) (lf 734173611149213724) (lf 140747555340310) (lf 4899020807)) (node (lf 90673421238059478307651596) (lf 1144037459110920259) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 61028331806735) (lf 8264952088618760306734) (lf 61028331806735) (lf 61028331806735)) (node (lf 16443547829) (lf 14497022107) (lf 16443547829) (lf 16443547829))) (node (node (lf 9530605704) (lf 963877533244899358) (lf 1044926379994775590) (lf 9530605704)) (node (lf 99517816152213) (lf 864776895597117468) (lf 99517816152213) (lf 99517816152213)) (node (lf 1007709) (lf 7527136373262611120182) (lf 1007709) (lf 1007709)) (node (lf 14093884496544902529118) (lf 891787497708060680) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 10478164998020038606860) (lf 878307492130979886) (lf 118760544862278) (lf 10478164998020038606860)) (node (lf 1564843) (lf 7379517371482252951582) (lf 1564843) (lf 1564843)) (node (lf 1597603) (lf 9372062994310682837068) (lf 1597603) (lf 1597603)) (node (lf 3359007) (lf 891789697402585100) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1204363) (lf 3318163) (lf 1044936278552674324) (lf 1204363)) (node (lf 22542605918217) (lf 109962102161480) (lf 22542605918217) (lf 22542605918217)) (node (lf 1035937878814244998) (lf 7527055302971760164908) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15906480301) (lf 85222218137622) (lf 15906480301) (lf 15906480301))) (node (node (lf 13624254603) (lf 864780749122306076) (lf 891802890870849572) (lf 13624254603)) (node (lf 25841409253391) (lf 6420223628153316507676) (lf 25841409253391) (lf 25841409253391)) (node (lf 1728595) (lf 7527172397661583638574) (lf 1728595) (lf 1728595)) (node (lf 136905775440087) (lf 134150821412932) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 12147925139) (lf 864783498371137576) (lf 1044926379995037734) (lf 12147925139)) (node (lf 30239992635415) (lf 963856087936253980) (lf 30239992635415) (lf 30239992635415)) (node (lf 6510338135) (lf 1008906378532208694) (lf 6510338135) (lf 6510338135)) (node (lf 141304358969569) (lf 972886380290555912) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 105014031999119) (lf 1144021519413788718) (lf 127550328799300) (lf 105014031999119)) (node (lf 12685058205) (lf 7896107270340352737310) (lf 12685058205) (lf 12685058205)) (node (lf 15906676901) (lf 85221278351368) (lf 15906676901) (lf 15906676901)) (node (lf 3457321) (lf 675618014800035854) (lf 3457321) (lf 3457321)))) (node (node (node (lf 4630814725) (lf 3342697) (lf 738672806824542230) (lf 4630814725)) (node (lf 128104447402121) (lf 963882481382768716) (lf 128104447402121) (lf 128104447402121)) (node (lf 119310502125705) (lf 7896026213243641315372) (lf 119310502125705) (lf 119310502125705)) (node (lf 17248936173) (lf 1062939682415673380) (lf 17248936173) (lf 17248936173))) (node (node (lf 10537246853) (lf 1116982328255512604) (lf 1044925280483311652) (lf 10537246853)) (node (lf 1071961176664227982) (lf 8264916049926136627228) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 65426781003847) (lf 9372062977818008420398) (lf 65426781003847) (lf 65426781003847)) (node (lf 66528440393833) (lf 130852286480464) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 47830836371475) (lf 810742501865848876) (lf 134152767569968) (lf 47830836371475)) (node (lf 9076653869361651925142) (lf 8264898036627138740254) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1843297) (lf 8265060184905422045248) (lf 1843297) (lf 1843297)) (node (lf 3260675) (lf 6051198665889813790732) (lf 3260675) (lf 3260675))) (node (node (lf 352291) (lf 1008913530995081268) (lf 140750776565830) (lf 352291)) (node (lf 12953575607) (lf 9371954882630858309662) (lf 12953575607) (lf 12953575607)) (node (lf 15638257831) (lf 85221546786828) (lf 15638257831) (lf 15638257831)) (node (lf 3506485) (lf 972868788506902542) (lf 3506485) (lf 3506485)))) (node (node (node (lf 2617434119) (lf 3375481) (lf 101165136642070) (lf 2617434119)) (node (lf 15772000427) (lf 123158389325902) (lf 15772000427) (lf 15772000427)) (node (lf 44535388872717) (lf 7896125292435443646508) (lf 44535388872717) (lf 44535388872717)) (node (lf 66528306159669) (lf 140748629696550) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 9961593097067773902854) (lf 819744752982736926) (lf 1071946878650286116) (lf 9961593097067773902854)) (node (lf 16308936883) (lf 7527082315773431414812) (lf 16308936883) (lf 16308936883)) (node (lf 9076770979996205891734) (lf 918833285265195060) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 141303956185305) (lf 1108016360619688046) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 153933104447496) (lf 963877534184423468) (lf 17180524592) (lf 153933104447496)) (node (lf 1116998273120780456) (lf 7379481342685233922078) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 843811) (lf 963880277192065096) (lf 843811) (lf 843811)) (node (lf 3244301) (lf 8781388846397831544844) (lf 3244301) (lf 3244301))) (node (node (lf 125905692598437) (lf 963870381587324982) (lf 140753326932048) (lf 125905692598437)) (node (lf 175926223011888) (lf 8264952085320225423400) (lf 175926223011888) (lf 175926223011888)) (node (lf 15638257865) (lf 891797947900542990) (lf 15638257865) (lf 15638257865)) (node (lf 3547567) (lf 891790796914212878) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 548871) (lf 3277139) (lf 828753600833699860) (lf 548871)) (node (lf 127005338443943) (lf 1008911880586788928) (lf 127005338443943) (lf 127005338443943)) (node (lf 47834058006599) (lf 8265060171711282511912) (lf 47834058006599) (lf 47834058006599)) (node (lf 15906726093) (lf 1062934734143586324) (lf 15906726093) (lf 15906726093))) (node (node (lf 11342520455) (lf 878294296783290396) (lf 747687701318516772) (lf 11342520455)) (node (lf 103915460010125) (lf 6346391615862070296604) (lf 103915460010125) (lf 103915460010125)) (node (lf 100948774286038799349235726) (lf 7527091332868290822190) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 69827109511223) (lf 134152767889524) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 5570207763) (lf 1116982328389730334) (lf 101166210482214) (lf 5570207763)) (node (lf 101716973625493) (lf 9371810766343270563868) (lf 101716973625493) (lf 101716973625493)) (node (lf 104576584825608356753915930) (lf 9150449851752004452406) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 115457101795695841518534718) (lf 140746615554056) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1302559) (lf 95668451000366) (lf 129754720993360) (lf 1302559)) (node (lf 1400987) (lf 8264961087021922041886) (lf 1400987) (lf 1400987)) (node (lf 7852597349) (lf 1117015860944044110) (lf 7852597349) (lf 7852597349)) (node (lf 3490079) (lf 118756651696140) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1597587) (lf 3473761) (lf 1044916484390289428) (lf 1597587)) (node (lf 57727112241161) (lf 963880277192015939) (lf 57727112241161) (lf 57727112241161)) (node (lf 44535120453701) (lf 9371729710346070769708) (lf 44535120453701) (lf 44535120453701)) (node (lf 69826438291535) (lf 1071941933532561430) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 24740957888523) (lf 900827138327379996) (lf 1098968476816900132) (lf 24740957888523)) (node (lf 61026049777679) (lf 756690504540028956) (lf 61026049777679) (lf 61026049777679)) (node (lf 1761491) (lf 9371846805035894243374) (lf 1761491) (lf 1761491)) (node (lf 140204310421687) (lf 108862053679174) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 12147925125) (lf 92369916117032) (lf 1044953871946678310) (lf 12147925125)) (node (lf 11437512784544503578662) (lf 8265105201110486532124) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6376054863) (lf 9150548930943806783542) (lf 6376054863) (lf 6376054863)) (node (lf 2105593) (lf 1044909887320621064) (lf 2105593) (lf 2105593))) (node (node (lf 15100797085) (lf 864790088998453300) (lf 17180524612) (lf 15100797085)) (node (lf 1548445) (lf 7896125284738862252062) (lf 1548445) (lf 1548445)) (node (lf 7986815079) (lf 85221278613512) (lf 7986815079) (lf 7986815079)) (node (lf 3457325) (lf 828752500919402510) (lf 3457325) (lf 3457325)))) (node (node (node (lf 10000375941) (lf 3309933) (lf 9076536757075279380502) (lf 10000375941)) (node (lf 128105521160329) (lf 1008918473160097859) (lf 128105521160329) (lf 128105521160329)) (node (lf 118760746303624) (lf 7527136367765052981292) (lf 118760746303624) (lf 118760746303624)) (node (lf 140753462198504) (lf 91262686642203) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 13758603405) (lf 1144000075715338268) (lf 1107975676206022692) (lf 13758603405)) (node (lf 35737416622121) (lf 6715398554930970476572) (lf 35737416622121) (lf 35737416622121)) (node (lf 12617996332616565440534) (lf 8264961099116549947444) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 206716307144808) (lf 127557845606504) (lf 206716307144808) (lf 206716307144808))) (node (node (lf 118208171532435) (lf 878307491996762156) (lf 5369266224) (lf 118208171532435)) (node (lf 106115288719541) (lf 6715389548831227346974) (lf 106115288719541) (lf 106115288719541)) (node (lf 1585320401457348688) (lf 1008911876090347584) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3449251) (lf 675616913140924428) (lf 3449251) (lf 3449251))) (node (node (lf 1400995) (lf 1144013269854871604) (lf 1098997069622706246) (lf 1400995)) (node (lf 12819292335) (lf 7527046293573482151976) (lf 12819292335) (lf 12819292335)) (node (lf 16577781959) (lf 85221547048972) (lf 16577781959) (lf 16577781959)) (node (lf 3506487) (lf 118756785651726) (lf 3506487) (lf 3506487)))) (node (node (node (lf 10134560903) (lf 3539321) (lf 1107986673470193686) (lf 10134560903)) (node (lf 1417261) (lf 139648916504654) (lf 1417261) (lf 1417261)) (node (lf 100344827939109294114947140) (lf 963864884029276204) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16712114419) (lf 10402431024) (lf 16712114419) (lf 16712114419))) (node (node (lf 10671480971) (lf 864777994370547742) (lf 1044953871812460580) (lf 10671480971)) (node (lf 8929043885775664726162) (lf 9150395794262824747036) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 14564384969) (lf 9371864822732938641460) (lf 14564384969) (lf 14564384969)) (node (lf 9445854497302812360920) (lf 738665108900970504) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 18790645768) (lf 1116987276527599660) (lf 140753058463792) (lf 18790645768)) (node (lf 499739) (lf 8264925058224903012382) (lf 499739) (lf 499739)) (node (lf 1925349) (lf 9371909869724328706120) (lf 1925349) (lf 1925349)) (node (lf 3244303) (lf 101164465389580) (lf 3244303) (lf 3244303))) (node (node (lf 125906229502117) (lf 1008906378532118582) (lf 1108015265201700972) (lf 125906229502117)) (node (lf 12953559225) (lf 819747496393097256) (lf 12953559225) (lf 12953559225)) (node (lf 16712016073) (lf 1062934733740933134) (lf 16712016073) (lf 16712016073)) (node (lf 3293509) (lf 118756785913870) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1138821) (lf 3424599) (lf 891794094777827348) (lf 1138821)) (node (lf 127005875364007) (lf 1116998268757762112) (lf 127005875364007) (lf 127005875364007)) (node (lf 98530627489893313900199942) (lf 1144006672785195048) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1941733) (lf 747682760361295894) (lf 1941733) (lf 1941733))) (node (node (lf 110512261111941) (lf 783712100156727324) (lf 747687703466000420) (lf 110512261111941)) (node (lf 1062944631225090188) (lf 7084261378811794538524) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 53331750412365) (lf 9371765740242601426990) (lf 53331750412365) (lf 53331750412365)) (node (lf 69826975031351) (lf 17181376635) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 7748434236364146507923) (lf 1144001175226966046) (lf 91264834371622) (lf 7748434236364146507923)) (node (lf 134702322458773) (lf 8265042150715703230492) (lf 134702322458773) (lf 134702322458773)) (node (lf 1728715) (lf 8265042165009354391606) (lf 1728715) (lf 1728715)) (node (lf 1153061708849987774) (lf 118759604944904) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 10551960982613777399822) (lf 963865983540813870) (lf 1108015263054217324) (lf 10551960982613777399822)) (node (lf 4362575901) (lf 7527136360068471586846) (lf 4362575901) (lf 4362575901)) (node (lf 7315693605) (lf 9372062999808240975958) (lf 7315693605) (lf 7315693605)) (node (lf 3227941) (lf 1062968268711362572) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1409359877) (lf 3162467) (lf 1044916484390387732) (lf 1409359877)) (node (lf 57727649128457) (lf 1117002671837872200) (lf 57727649128457) (lf 57727649128457)) (node (lf 44535120453641) (lf 7527082324569524437036) (lf 44535120453641) (lf 44535120453641)) (node (lf 13503516619794991923246) (lf 101166076878884) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 42334217805837) (lf 89620667285532) (lf 101166076264484) (lf 42334217805837)) (node (lf 131403384971431) (lf 6420241642551826022428) (lf 131403384971431) (lf 131403384971431)) (node (lf 16443449555) (lf 9371864819434403758126) (lf 16443449555) (lf 16443449555)) (node (lf 140204310192311) (lf 1071965573368102982) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 3691175955) (lf 1008898686447255592) (lf 1153055656166457382) (lf 3691175955)) (node (lf 105015777091751) (lf 9371954881531346681884) (lf 105015777091751) (lf 105015777091751)) (node (lf 6375989279) (lf 7527172407557188288576) (lf 6375989279) (lf 6375989279)) (node (lf 2105537) (lf 1062968268442927112) (lf 2105537) (lf 2105537))) (node (node (lf 1581213) (lf 918833285130903604) (lf 134154915053636) (lf 1581213)) (node (lf 4362592287) (lf 963857187447881758) (lf 4362592287) (lf 4362592287)) (node (lf 7449927751) (lf 1071941932593037320) (lf 7449927751) (lf 7449927751)) (node (lf 3178801) (lf 972867688995258382) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1105927) (lf 3285391) (lf 747680006079299606) (lf 1105927)) (node (lf 1044936279962468488) (lf 1144026466477916236) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 127557845983368) (lf 9150449846254446313516) (lf 127557845983368) (lf 127557845983368)) (node (lf 17181802728) (lf 891803996086911014) (lf 17181802728) (lf 17181802728))) (node (node (lf 1171471) (lf 774706001822973982) (lf 8560181053094384680996) (lf 1171471)) (node (lf 1369129474381430824) (lf 783712102304301084) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 122610110881943) (lf 864790089736650804) (lf 122610110881943) (lf 122610110881943)) (node (lf 141303956300009) (lf 1062977065811017832) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 118209782210711) (lf 918828892922937388) (lf 108857020432432) (lf 118209782210711)) (node (lf 136902151184567) (lf 774706002561171486) (lf 136902151184567) (lf 136902151184567)) (node (lf 17248821471) (lf 9150548936441364922432) (lf 17248821471) (lf 17248821471)) (node (lf 3383707) (lf 6125057699778824273932) (lf 3383707) (lf 3383707))) (node (node (lf 29140078338053) (lf 864791188510081078) (lf 127557845188688) (lf 29140078338053)) (node (lf 17114325167) (lf 7084333443002902364200) (lf 17114325167) (lf 17114325167)) (node (lf 66527500509225) (lf 1071941932861472780) (lf 66527500509225) (lf 66527500509225)) (node (lf 3506491) (lf 118759604994062) (lf 3506491) (lf 3506491)))) (node (node (node (lf 11208351879) (lf 3359103) (lf 118757322686486) (lf 11208351879)) (node (lf 33538393350181) (lf 1008923977362178134) (lf 33538393350181) (lf 33538393350181)) (node (lf 13758972044) (lf 9150548925446248644652) (lf 13758972044) (lf 13758972044)) (node (lf 16443662517) (lf 127553751547952) (lf 16443662517) (lf 16443662517))) (node (node (lf 11745353871) (lf 900827138461597726) (lf 8781695104366632828964) (lf 11745353871)) (node (lf 64324987412501) (lf 7527091322972686172188) (lf 64324987412501) (lf 64324987412501)) (node (lf 136903762043081) (lf 1144013269854961716) (lf 136903762043081) (lf 136903762043081)) (node (lf 17248985277) (lf 1153011673687425032) (lf 17248985277) (lf 17248985277))) (node (node (lf 1302683) (lf 1144021519279570988) (lf 140753998102576) (lf 1302683)) (node (lf 1007679) (lf 7084360459103108497438) (lf 1007679) (lf 1007679)) (node (lf 1990887) (lf 1008918473160114252) (lf 1990887) (lf 1990887)) (node (lf 3424537) (lf 891813890684928012) (lf 3424537) (lf 3424537))) (node (node (lf 8412490009117514285188) (lf 1144014369366499382) (lf 1153056760375722092) (lf 8412490009117514285188)) (node (lf 581699) (lf 864783492666884136) (lf 581699) (lf 581699)) (node (lf 7449976939) (lf 698140415546802196) (lf 7449976939) (lf 7449976939)) (node (lf 3227975) (lf 140747018469390) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1138823) (lf 3391835) (lf 140747420860436) (lf 1138823)) (node (lf 8486322021408760414342) (lf 918844280247222307) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 127008023060679) (lf 9371954888128416448552) (lf 127008023060679) (lf 127008023060679)) (node (lf 1941677) (lf 101165472858134) (lf 1941677) (lf 1941677))) (node (node (lf 1006739467) (lf 810737553593761820) (lf 9076545771971115532324) (lf 1006739467)) (node (lf 26941189349415) (lf 7895918118056491204636) (lf 26941189349415) (lf 26941189349415)) (node (lf 1513254010252525640) (lf 7896071250339426730030) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 136905775538359) (lf 14496784452) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 3557007381) (lf 783718705078321192) (lf 1107976775717650470) (lf 3557007381)) (node (lf 9002839869819446395028) (lf 7896125283639350624284) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 6510321741) (lf 8265060179407863906358) (lf 6510321741) (lf 6510321741)) (node (lf 2105599) (lf 118756383162376) (lf 2105599) (lf 2105599))) (node (node (lf 14966579351) (lf 1008913530592428078) (lf 118760543928388) (lf 14966579351)) (node (lf 12953559221) (lf 9150449838557864919070) (lf 12953559221) (lf 12953559221)) (node (lf 15906709733) (lf 698139315229851656) (lf 15906709733) (lf 15906709733)) (node (lf 3211559) (lf 828743704826249230) (lf 3211559) (lf 3211559)))) (node (node (node (lf 2483134469) (lf 3178857) (lf 9076861015148939018260) (lf 2483134469)) (node (lf 92919941079177) (lf 112155421147171) (lf 92919941079177) (lf 92919941079177)) (node (lf 57729259970569) (lf 7084369473998944649260) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040911023) (lf 891802894427799588) (lf 16040911023) (lf 16040911023))) (node (node (lf 9887797121271134789636) (lf 963856087936163868) (lf 140749837729828) (lf 9887797121271134789636)) (node (lf 855780147877691534) (lf 7379472334386467536924) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 134154915823764) (lf 8265105211006091182126) (lf 134154915823764) (lf 134154915823764)) (node (lf 9372063017957968232630) (lf 140750776918086) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 5838725143) (lf 1144006675268616232) (lf 14497022000) (lf 5838725143)) (node (lf 135802102669463) (lf 7084306415907579953182) (lf 135802102669463) (lf 135802102669463)) (node (lf 17114587351) (lf 9150485886046581620800) (lf 17114587351) (lf 17114587351)) (node (lf 3187075) (lf 9076861008551869251592) (lf 3187075) (lf 3187075))) (node (node (lf 123158188507292) (lf 963869287243235380) (lf 118760544010310) (lf 123158188507292)) (node (lf 8523341879) (lf 8265105202209998159902) (lf 8523341879) (lf 8523341879)) (node (lf 6912794663) (lf 698139315498287116) (lf 6912794663) (lf 6912794663)) (node (lf 3375413) (lf 9002749776382260445198) (lf 3375413) (lf 3375413)))) (node (node (node (lf 4764803079) (lf 3277173) (lf 82468741185558) (lf 4764803079)) (node (lf 3020251147) (lf 117653516173379) (lf 3020251147) (lf 3020251147)) (node (lf 13758980235) (lf 7896107278036934131756) (lf 13758980235) (lf 13758980235)) (node (lf 16577896691) (lf 1062940781927301158) (lf 16577896691) (lf 16577896691))) (node (node (lf 25840603750407) (lf 878297595452440606) (lf 1153030367264423972) (lf 25840603750407)) (node (lf 3557187603) (lf 9371729701549977747484) (lf 3557187603) (lf 3557187603)) (node (lf 135804116066455) (lf 9371810779537410097204) (lf 135804116066455) (lf 135804116066455)) (node (lf 141303956283625) (lf 1071986464089030764) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 963870385950048390) (lf 107213927071788) (lf 14496170032) (lf 963870385950048390)) (node (lf 136901614280873) (lf 9371720695450234617886) (lf 136901614280873) (lf 136901614280873)) (node (lf 876645) (lf 9372062987713613070400) (lf 876645) (lf 876645)) (node (lf 3293449) (lf 7305649320498383061004) (lf 3293449) (lf 3293449))) (node (node (lf 88255274378863047984037892) (lf 918841538581725238) (lf 17181638736) (lf 88255274378863047984037892)) (node (lf 1441187619047702576) (lf 7895990182247599030312) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 108807751456828358694338600) (lf 747682759824424974) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3440961) (lf 78070694838286) (lf 3440961) (lf 3440961)))) (node (node (node (lf 13356032135) (lf 3473791) (lf 8560181045397803286550) (lf 13356032135)) (node (lf 59926672416781) (lf 1117015863829921888) (lf 59926672416781) (lf 59926672416781)) (node (lf 44535523139599) (lf 7084360467899201519662) (lf 44535523139599) (lf 44535523139599)) (node (lf 16712114357) (lf 17181138992) (lf 16712114357) (lf 16712114357))) (node (node (lf 9597722761) (lf 86866653634590) (lf 1153055656032239652) (lf 9597722761)) (node (lf 11363716799950764785684) (lf 9150404801462079504412) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 1117015867454570696) (lf 9150593965840568942644) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 17181868220) (lf 972868788104249352) (lf 17181868220) (lf 17181868220))) (node (node (lf 33537050976269) (lf 819750800632234030) (lf 127555697705028) (lf 33537050976269)) (node (lf 1548467) (lf 8264952079822667284510) (lf 1548467) (lf 1548467)) (node (lf 1925315) (lf 9150548943038434689100) (lf 1925315) (lf 1925315)) (node (lf 3391773) (lf 76971183210508) (lf 3391773) (lf 3391773))) (node (node (lf 30239724216359) (lf 918841539252813888) (lf 30239724216359) (lf 30239724216359)) (node (lf 1663171) (lf 9371810772940340330536) (lf 1663171) (lf 1663171)) (node (lf 15906726059) (lf 85222083657748) (lf 15906726059) (lf 15906726059)) (node (lf 3391821) (lf 6124994653782087483412) (lf 3391821) (lf 3391821)))))) (node (node (node (node (node (lf 90117) (lf 3211601) (lf 738671707312914452) (lf 90117)) (node (lf 88859811120685952352403462) (lf 963875879145463872) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 11953940559313576148996) (lf 9371846801737359360040) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 59930564993069) (lf 891797948303196180) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 4899020805) (lf 711654507528044572) (lf 1071975468637208598) (lf 4899020805)) (node (lf 90673421238057828838834188) (lf 1144037463741677664) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 52232104501263) (lf 9371756733043346669614) (lf 52232104501263) (lf 52232104501263)) (node (lf 2023543) (lf 127555698122856) (lf 2023543) (lf 2023543))) (node (node (lf 1204243) (lf 1008895937332641822) (lf 1098969576328527910) (lf 1204243)) (node (lf 103916265447589) (lf 7896071240443822080028) (lf 103916265447589) (lf 103916265447589)) (node (lf 761883) (lf 864791189248278582) (lf 761883) (lf 761883)) (node (lf 14093884496544902529086) (lf 74772159791112) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 85837127663780156267462668) (lf 900815593925050414) (lf 1044943977549987910) (lf 85837127663780156267462668)) (node (lf 1564827) (lf 7527091324072197799966) (lf 1564827) (lf 1564827)) (node (lf 8929278100447367282850) (lf 1008923970718318670) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3408159) (lf 972886380558991372) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1335435) (lf 3375457) (lf 891794094777991188) (lf 1335435)) (node (lf 57727112241189) (lf 109956397858883) (lf 57727112241189) (lf 57727112241189)) (node (lf 8486466154191170060422) (lf 783720898397323308) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1957999) (lf 118757658902550) (lf 1957999) (lf 1957999))) (node (node (lf 11476787339) (lf 864776894858919964) (lf 90165322580004) (lf 11476787339)) (node (lf 61026049810471) (lf 7084306414808068325404) (lf 61026049810471) (lf 61026049810471)) (node (lf 7718232147) (lf 900815588220796974) (lf 7718232147) (lf 7718232147)) (node (lf 136905775440055) (lf 135250333057092) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 99516339626117) (lf 878307491728326696) (lf 1062940778772955174) (lf 99516339626117)) (node (lf 65424633258023) (lf 1008892084881047580) (lf 65424633258023) (lf 65424633258023)) (node (lf 6510338127) (lf 1116992771199713334) (lf 6510338127) (lf 6510338127)) (node (lf 17249067233) (lf 8560181037701221892104) (lf 17249067233) (lf 17249067233))) (node (node (lf 8191210140077751713934) (lf 819754099167117364) (lf 129749620490308) (lf 8191210140077751713934)) (node (lf 1548469) (lf 9150485867354883948574) (lf 1548469) (lf 1548469)) (node (lf 16443547813) (lf 101165472743432) (lf 16443547813) (lf 16443547813)) (node (lf 3506473) (lf 972859992413749262) (lf 3506473) (lf 3506473)))) (node (node (node (lf 9463472261) (lf 3178861) (lf 7305649325995941199894) (lf 9463472261)) (node (lf 101716168319113) (lf 963882476215304259) (lf 101716168319113) (lf 101716168319113)) (node (lf 128106595147913) (lf 8264961094718503436332) (lf 128106595147913) (lf 128106595147913)) (node (lf 17248936169) (lf 1071946881670430756) (lf 17248936169) (lf 17248936169))) (node (node (lf 11610988677) (lf 1116978477548462108) (lf 1062939679261229092) (lf 11610988677)) (node (lf 8781505959233624260750) (lf 9150359765465805717532) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 47834326425623) (lf 7084369478396991160372) (lf 47834326425623) (lf 47834326425623)) (node (lf 206716307161204) (lf 134150821412944) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 47832446984211) (lf 878300894926897196) (lf 135252279214128) (lf 47832446984211)) (node (lf 9076626847213796245654) (lf 9371702681051725103134) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1585320401457348688) (lf 9150503900445091135552) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3293443) (lf 666609715228344332) (lf 3293443) (lf 3293443))) (node (node (lf 417827) (lf 1116991674574110772) (lf 1044953874094161990) (lf 417827)) (node (lf 12953575599) (lf 9372062969021915398174) (lf 12953575599) (lf 12953575599)) (node (lf 16577847527) (lf 101165472776204) (lf 16577847527) (lf 16577847527)) (node (lf 3359031) (lf 1153012773601722382) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4764917767) (lf 3408249) (lf 891813891356016662) (lf 4764917767)) (node (lf 11745452171) (lf 136350381572174) (lf 11745452171) (lf 11745452171)) (node (lf 59928820162573) (lf 8265060173910305767468) (lf 59928820162573) (lf 59928820162573)) (node (lf 66528306044981) (lf 12348424219) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 9961593105863866925062) (lf 819741998096760862) (lf 1098968476817162276) (lf 9961593105863866925062)) (node (lf 12282388627) (lf 810733700068573212) (lf 12282388627) (lf 12282388627)) (node (lf 9076798002144061472918) (lf 7896125296833490157620) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 141303956185273) (lf 140753864188020) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 18790662164) (lf 1008900885470511148) (lf 129756868476976) (lf 18790662164)) (node (lf 1116998273120764072) (lf 7527055295275178770462) (lf 1116998273120764072) (lf 1116998273120764072)) (node (lf 876579) (lf 1144024264971239496) (lf 876579) (lf 876579)) (node (lf 3326221) (lf 9076536751577721241612) (lf 3326221) (lf 3326221))) (node (node (lf 99517145063557) (lf 963877534855512118) (lf 140753461166160) (lf 99517145063557)) (node (lf 12953575609) (lf 9371756729744811786280) (lf 12953575609) (lf 12953575609)) (node (lf 15638257833) (lf 85221681266702) (lf 15638257833) (lf 15638257833)) (node (lf 3178821) (lf 972886380693209102) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 155659) (lf 3342675) (lf 747678906567671828) (lf 155659)) (node (lf 100616656707719) (lf 1008911876090257472) (lf 100616656707719) (lf 100616656707719)) (node (lf 43435608825863) (lf 9371864816135868874792) (lf 43435608825863) (lf 43435608825863)) (node (lf 15906726061) (lf 1071941933398343700) (lf 15906726061) (lf 15906726061))) (node (node (lf 13490004103) (lf 774708756574732316) (lf 828753601907441700) (lf 13490004103)) (node (lf 130303739076749) (lf 6420178592157042720796) (lf 130303739076749) (lf 130303739076749)) (node (lf 100949364644900102929465358) (lf 819750794927980590) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 66528440279127) (lf 135252279517302) (lf 66528440279127) (lf 66528440279127))) (node (node (lf 10134659219) (lf 1116979577060089886) (lf 118759605190694) (lf 10134659219)) (node (lf 134702591025317) (lf 7527172387765978988572) (lf 134702591025317) (lf 134702591025317)) (node (lf 1827027) (lf 9371810780636921724982) (lf 1827027) (lf 1827027)) (node (lf 141304358953199) (lf 101164197117960) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 10551816850382935736334) (lf 95662746656814) (lf 135252279214160) (lf 10551816850382935736334)) (node (lf 855787295240175770) (lf 9150404802561591132190) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 7047258181) (lf 1144037459110920270) (lf 7047258181) (lf 7047258181)) (node (lf 3522847) (lf 1044912086343876620) (lf 3522847) (lf 3522847)))) (node (node (node (lf 7158066364012550996100) (lf 3490145) (lf 972886381095862292) (lf 7158066364012550996100)) (node (lf 26940786647049) (lf 963880284506996808) (lf 26940786647049) (lf 26940786647049)) (node (lf 57729259987013) (lf 6715425585324827770924) (lf 57729259987013) (lf 57729259987013)) (node (lf 69826438291503) (lf 1107970730551590934) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 42333143932939) (lf 918823944650850332) (lf 140748494602276) (lf 42333143932939)) (node (lf 91276186993368266130636814) (lf 7895963154052764991516) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1990867) (lf 918829986730311726) (lf 1990867) (lf 1990867)) (node (lf 135805995245751) (lf 118760544624710) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 810733704834072708) (lf 107213658636328) (lf 1071975469710950438) (lf 810733704834072708)) (node (lf 11437512784544503578646) (lf 9150548916650155622428) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 8523604055) (lf 9371909859828724056118) (lf 8523604055) (lf 8523604055)) (node (lf 17249018081) (lf 1062924286098538504) (lf 17249018081) (lf 17249018081))) (node (node (lf 1581215) (lf 878307492533633076) (lf 127557845188676) (lf 1581215)) (node (lf 1564735) (lf 8265060166213724373022) (lf 1564735) (lf 1564735)) (node (lf 7047274567) (lf 118757658787848) (lf 7047274567) (lf 7047274567)) (node (lf 3359023) (lf 738668408778031118) (lf 3359023) (lf 3359023)))) (node (node (node (lf 11074117765) (lf 3342701) (lf 1153011674626949142) (lf 11074117765)) (node (lf 828755251310133384) (lf 1008918479804039244) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 127556839325832) (lf 864785691690139692) (lf 127556839325832) (lf 127556839325832)) (node (lf 15973843176) (lf 91269867372582) (lf 15973843176) (lf 15973843176))) (node (node (lf 13758734477) (lf 1144021518205829148) (lf 140748494766116) (lf 13758734477)) (node (lf 35737416605737) (lf 7084333436405832597532) (lf 35737416605737) (lf 35737416605737)) (node (lf 12618104422856248672278) (lf 9371765743541136310324) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 141303956300021) (lf 129756868862060) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 118209782145171) (lf 900814494413422636) (lf 14496071728) (lf 118209782145171)) (node (lf 101717107974313) (lf 7084324430306089467934) (lf 101717107974313) (lf 101717107974313)) (node (lf 193520556818512) (lf 1116998268757852224) (lf 193520556818512) (lf 193520556818512)) (node (lf 3482023) (lf 828744804203675660) (lf 3482023) (lf 3482023))) (node (node (lf 1466531) (lf 1144021519816441908) (lf 140751985492038) (lf 1466531)) (node (lf 12819292319) (lf 774711500119310376) (lf 12819292319) (lf 12819292319)) (node (lf 16577781927) (lf 118757658820620) (lf 16577781927) (lf 16577781927)) (node (lf 3359035) (lf 1062927584633159694) (lf 3359035) (lf 3359035)))) (node (node (node (lf 11208302727) (lf 3187075) (lf 140749837615126) (lf 11208302727)) (node (lf 26941055131685) (lf 139646433083459) (lf 26941055131685) (lf 26941055131685)) (node (lf 100344237589254090412032012) (lf 1008900880974069804) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16712114419) (lf 108862053597232) (lf 16712114419) (lf 16712114419))) (node (node (lf 11745222795) (lf 878307491057238046) (lf 1062968270321975332) (lf 11745222795)) (node (lf 1482805) (lf 9371756723147742019612) (lf 1482805) (lf 1482805)) (node (lf 16711885015) (lf 963869282075787316) (lf 16711885015) (lf 16711885015)) (node (lf 9445854497302812360888) (lf 828752500516749320) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 237595) (lf 1116999921515298860) (lf 1108015258624950320) (lf 237595)) (node (lf 1007677) (lf 9150368773764572102686) (lf 1007677) (lf 1007677)) (node (lf 1990885) (lf 9150593976835685220424) (lf 1990885) (lf 1990885)) (node (lf 3326223) (lf 76971183046668) (lf 3326223) (lf 3326223))) (node (node (lf 125906229436549) (lf 1008913531129298998) (lf 9076861061328427384936) (lf 125906229436549)) (node (lf 17248559289) (lf 8264961092519480180776) (lf 17248559289) (lf 17248559289)) (node (lf 16712016041) (lf 1071941932995690510) (lf 16712016041) (lf 16712016041)) (node (lf 3342661) (lf 1044913185855504398) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1204357) (lf 3490135) (lf 81369229557780) (lf 1204357)) (node (lf 6715398561535624495238) (lf 1144019869408149568) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 98531217785703672605851654) (lf 8265105207707556298792) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15906676941) (lf 82466593529878) (lf 15906676941) (lf 15906676941))) (node (node (lf 13490266249) (lf 783715955829489692) (lf 972868789983297572) (lf 13490266249)) (node (lf 1062952877763674252) (lf 7379409283991684235292) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 53331750412361) (lf 7379562416274619760686) (lf 53331750412361) (lf 53331750412361)) (node (lf 113038991888536552793096246) (lf 108862053597252) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 1220629) (lf 1144021518340046878) (lf 118758396428326) (lf 1220629)) (node (lf 6936804533563976614036) (lf 9150485866255372320796) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1728667) (lf 9371846809433940754486) (lf 1728667) (lf 1728667)) (node (lf 1153061708313116862) (lf 1044936277747367944) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 86441664369572064459407374) (lf 1008901980485435427) (lf 140753461772398) (lf 86441664369572064459407374)) (node (lf 4094074925) (lf 864777995108745246) (lf 4094074925) (lf 4094074925)) (node (lf 7852564549) (lf 9372063005305799114848) (lf 7852564549) (lf 7852564549)) (node (lf 3309861) (lf 140751985016844) (lf 3309861) (lf 3309861)))) (node (node (node (lf 2483101701) (lf 3195235) (lf 1062930883168305172) (lf 2483101701)) (node (lf 10920940892388331929636) (lf 1144024267454660680) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 57729259986953) (lf 7896017206044386557996) (lf 57729259986953) (lf 57729259986953)) (node (lf 17114718443) (lf 90170355908644) (lf 17114718443) (lf 17114718443))) (node (node (lf 9887652997285959254020) (lf 85767142006812) (lf 118759605174308) (lf 9887652997285959254020)) (node (lf 131404458746023) (lf 6641602571436743295004) (lf 131404458746023) (lf 131404458746023)) (node (lf 16443449493) (lf 963865983540903982) (lf 16443449493) (lf 16443449493)) (node (lf 135805189939383) (lf 1098987171132375110) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 5838659603) (lf 1008913530189774888) (lf 12348588080) (lf 5838659603)) (node (lf 135802505339063) (lf 9372062967922403770396) (lf 135802505339063) (lf 135802505339063)) (node (lf 8523603999) (lf 900825483825446976) (lf 8523603999) (lf 8523603999)) (node (lf 17249018081) (lf 1071975467697684488) (lf 17249018081) (lf 17249018081))) (node (node (lf 1843357) (lf 918841538447507508) (lf 17181638724) (lf 1843357)) (node (lf 8523358271) (lf 1008893184392675358) (lf 8523358271) (lf 8523358271)) (node (lf 7449927719) (lf 1107970729612066824) (lf 7449927719) (lf 7449927719)) (node (lf 3211569) (lf 8560027918612425900046) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1006706695) (lf 3309935) (lf 9076545764274534137878) (lf 1006706695)) (node (lf 1044936279962452104) (lf 1144026463994478659) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 1663051) (lf 9371810775139363586092) (lf 1663051) (lf 1663051)) (node (lf 1990771) (lf 91269867634726) (lf 1990771) (lf 1990771))) (node (node (lf 25840603750411) (lf 878296495940796446) (lf 8707755005684329529380) (lf 25840603750411)) (node (lf 1369129474381414440) (lf 7895990175650529263644) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 135804250415303) (lf 7896071253637961613364) (lf 135804250415303) (lf 135804250415303)) (node (lf 136905775456473) (lf 1071984265065775208) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 819742003734659206) (lf 918841537910636588) (lf 118760543928368) (lf 819742003734659206)) (node (lf 136901614297257) (lf 7895981169550786134046) (lf 136901614297257) (lf 136901614297257)) (node (lf 17248821465) (lf 9371909865326282195008) (lf 17248821465) (lf 17248821465)) (node (lf 3178761) (lf 738667307924226060) (lf 3178761) (lf 3178761))) (node (node (lf 55528894341157) (lf 878307492667850806) (lf 129756868477008) (lf 55528894341157)) (node (lf 17114325151) (lf 7379481348182792060968) (lf 17114325151) (lf 17114325151)) (node (lf 13282196222757368004680) (lf 1107970729880502284) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3350935) (lf 1071957875914293262) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13355835527) (lf 3383707) (lf 1044917583901917206) (lf 13355835527)) (node (lf 26941055082509) (lf 1117010366271782998) (lf 26941055082509) (lf 26941055082509)) (node (lf 129756131049612) (lf 9371909854331165917228) (lf 129756131049612) (lf 129756131049612)) (node (lf 16712114405) (lf 129752774836272) (lf 16712114405) (lf 16712114405))) (node (node (lf 96217938911371) (lf 918823944785068062) (lf 9076843009546522525732) (lf 96217938911371)) (node (lf 64324987297813) (lf 819740899323330588) (lf 64324987297813) (lf 64324987297813)) (node (lf 15101272265) (lf 8265105214304626065460) (lf 15101272265) (lf 15101272265)) (node (lf 16443613373) (lf 747672308155727880) (lf 16443613373) (lf 16443613373))) (node (node (lf 1269907) (lf 810743593928343587) (lf 108863999754308) (lf 1269907)) (node (lf 417835) (lf 7527082316872943042590) (lf 417835) (lf 417835)) (node (lf 1892547) (lf 1117004865827618892) (lf 1892547) (lf 1892547)) (node (lf 3490073) (lf 101164465651724) (lf 3490073) (lf 3490073))) (node (node (lf 8412526037914533249156) (lf 900825489529700416) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 614467) (lf 7896071247040891846696) (lf 614467) (lf 614467)) (node (lf 7449960491) (lf 738675560972320788) (lf 7449960491) (lf 7449960491)) (node (lf 3293511) (lf 1071975468100337678) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1204359) (lf 3440987) (lf 891813891221798932) (lf 1204359)) (node (lf 8486322024707295297670) (lf 918844280247222339) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 118210990497927) (lf 6641611587432091074604) (lf 118210990497927) (lf 118210990497927)) (node (lf 15906480301) (lf 101165137092630) (lf 15906480301) (lf 15906480301))) (node (node (lf 2885787659) (lf 810733699330375708) (lf 1153012775078117412) (lf 2885787659)) (node (lf 26941189316623) (lf 8264852999531353325596) (lf 26941189316623) (lf 26941189316623)) (node (lf 1513262256791076940) (lf 8265006131814288850990) (lf 1513262256791076940) (lf 1513262256791076940)) (node (lf 140204444672231) (lf 127553751547972) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 3556941829) (lf 810740302842593320) (lf 891803991053746214) (lf 3556941829)) (node (lf 9002857884217955877012) (lf 8265060165114212745244) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6510321693) (lf 9150503894947532996662) (lf 6510321693) (lf 6510321693)) (node (lf 17249067233) (lf 1044909887320522760) (lf 17249067233) (lf 17249067233))) (node (node (lf 12819095695) (lf 1116988376039227438) (lf 1044943972181000260) (lf 12819095695)) (node (lf 12953559213) (lf 9371810767442782191646) (lf 12953559213) (lf 12953559213)) (node (lf 16443580645) (lf 698140414741495816) (lf 16443580645) (lf 16443580645)) (node (lf 3227943) (lf 6051207674188580175886) (lf 3227943) (lf 3227943)))) (node (node (node (lf 4630618117) (lf 3211625) (lf 6125057705276382412822) (lf 4630618117)) (node (lf 128104447402149) (lf 112161125417036) (lf 128104447402149) (lf 128104447402149)) (node (lf 57729796874249) (lf 7379517379178834346028) (lf 57729796874249) (lf 57729796874249)) (node (lf 17114718383) (lf 90170356006948) (lf 17114718383) (lf 17114718383))) (node (node (lf 10537246859) (lf 1008895937198424092) (lf 891802890871013412) (lf 10537246859)) (node (lf 1071961176664260774) (lf 7527046286976412385308) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 16376283284) (lf 9371909855430677545006) (lf 16376283284) (lf 16376283284)) (node (lf 9150697582724241866934) (lf 14496784464) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 5838659591) (lf 1144021519011135528) (lf 127555697705008) (lf 5838659591)) (node (lf 135801968320663) (lf 7379454321087469649950) (lf 135801968320663) (lf 135801968320663)) (node (lf 14967038111) (lf 9371846814931498893376) (lf 14967038111) (lf 14967038111)) (node (lf 3195139) (lf 1153051256106614792) (lf 3195139) (lf 3195139))) (node (node (lf 1335331) (lf 963869282075697204) (lf 1044943972181082182) (lf 1335331)) (node (lf 4228243487) (lf 9150548917749667250206) (lf 4228243487) (lf 4228243487)) (node (lf 16040927463) (lf 698140415009931276) (lf 16040927463) (lf 16040927463)) (node (lf 3391797) (lf 9076536752677232869390) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1543626759) (lf 3309941) (lf 118757322522646) (lf 1543626759)) (node (lf 90068884478223274941366282) (lf 117660831105102) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1053954476615417994) (lf 9150485875051465343020) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16577880243) (lf 1071947981182058534) (lf 16577880243) (lf 16577880243))) (node (node (lf 43432789794823) (lf 810737553727979550) (lf 118758262308900) (lf 43432789794823)) (node (lf 7717953587) (lf 6715425576528734748700) (lf 7717953587) (lf 7717953587)) (node (lf 9076798002144061571270) (lf 7527172400960118521908) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 136905641238745) (lf 1099008061853302892) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 963870386419851398) (lf 963864884028997667) (lf 127550328799280) (lf 963870386419851398)) (node (lf 136902151184553) (lf 6641611579735509680158) (lf 136902151184553) (lf 136902151184553)) (node (lf 827427) (lf 918844280381472840) (lf 827427) (lf 827427)) (node (lf 3326217) (lf 738667310071709708) (lf 3326217) (lf 3326217))) (node (node (lf 88255274414891845003001860) (lf 100060793167926) (lf 1108013059601662032) (lf 88255274414891845003001860)) (node (lf 175926223028284) (lf 8264925063722461151272) (lf 175926223028284) (lf 175926223028284)) (node (lf 13282196222757367775272) (lf 85221681004558) (lf 13282196222757367775272) (lf 13282196222757367775272)) (node (lf 3473729) (lf 118756785815566) (lf 3473729) (lf 3473729)))) (node (node (node (lf 7305658333200028598407) (lf 3506559) (lf 118757322784790) (lf 7305658333200028598407)) (node (lf 59926403915789) (lf 1117015860944044099) (lf 59926403915789) (lf 59926403915789)) (node (lf 61028331806791) (lf 7379508373079091216430) (lf 61028331806791) (lf 61028331806791)) (node (lf 2007269) (lf 12349300804) (lf 2007269) (lf 2007269))) (node (node (lf 1171597) (lf 107212987547678) (lf 101166210220070) (lf 1171597)) (node (lf 11363716799950764670996) (lf 9371765730346996776988) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 778333) (lf 9371954894725486215220) (lf 778333) (lf 778333)) (node (lf 17181802684) (lf 1153012773199069192) (lf 17181802684) (lf 17181802684))) (node (node (lf 51129237020685) (lf 864786790262095907) (lf 129754720993348) (lf 51129237020685)) (node (lf 1548459) (lf 9150395795362336374814) (lf 1548459) (lf 1548459)) (node (lf 1925283) (lf 9371909871923351961676) (lf 1925283) (lf 1925283)) (node (lf 3440925) (lf 118756651597836) (lf 3440925) (lf 3440925))) (node (node (lf 56628540203047) (lf 105564055650368) (lf 56628540203047) (lf 56628540203047)) (node (lf 1728707) (lf 7527172394363048755240) (lf 1728707) (lf 1728707)) (node (lf 16040943819) (lf 81372115238932) (lf 16040943819) (lf 16040943819)) (node (lf 3457357) (lf 675621311187435540) (lf 3457357) (lf 3457357)))))) (node (node (node (node (node (lf 155653) (lf 3244369) (lf 7305649324896429572116) (lf 155653)) (node (lf 100617059377319) (lf 963877535526600768) (lf 100617059377319) (lf 100617059377319)) (node (lf 11953940561512599404548) (lf 918826688195428392) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 13429720636300764741676) (lf 85222083919892) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 4899282953) (lf 878288799225069596) (lf 140751985098774) (lf 4899282953)) (node (lf 95119232770189) (lf 1144050655733727352) (lf 95119232770189) (lf 95119232770189)) (node (lf 61028197523471) (lf 7084369475098456277038) (lf 61028197523471) (lf 61028197523471)) (node (lf 69827109511283) (lf 129754721378412) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 1543675923) (lf 1008893184392585246) (lf 1107976775717486630) (lf 1543675923)) (node (lf 103916265447573) (lf 8265006121918684200988) (lf 103916265447573) (lf 103916265447573)) (node (lf 1007711) (lf 7896071254737473241142) (lf 1007711) (lf 1007711)) (node (lf 14093884496544902398014) (lf 118756382998536) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 10537312397) (lf 918829992434565166) (lf 14497022032) (lf 10537312397)) (node (lf 1466539) (lf 819741998834958366) (lf 1466539) (lf 1466539)) (node (lf 1876069) (lf 1117010363385823310) (lf 1876069) (lf 1876069)) (node (lf 3440927) (lf 8560181039900245147660) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1597579) (lf 3408225) (lf 81369229721620) (lf 1597579)) (node (lf 26940786663433) (lf 109964249645128) (lf 26940786663433) (lf 26940786663433)) (node (lf 1035945575395639430) (lf 7895990184446622285868) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 69826438324303) (lf 1044920335768289302) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 7453250302387237781643) (lf 878307490923020316) (lf 118758262046756) (lf 7453250302387237781643)) (node (lf 61026049810447) (lf 7379454319987958022172) (lf 61026049810447) (lf 61026049810447)) (node (lf 5839151123) (lf 7896107279136445759534) (lf 5839151123) (lf 5839151123)) (node (lf 136905775308983) (lf 17181139012) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 10537312389) (lf 900812289282998307) (lf 1071947978161913894) (lf 10537312389)) (node (lf 65424633159703) (lf 1116978477548552220) (lf 65424633159703) (lf 65424633159703)) (node (lf 8523620447) (lf 1144014369366589494) (lf 8523620447) (lf 8523620447)) (node (lf 17249067201) (lf 1153030365385375752) (lf 17249067201) (lf 17249067201))) (node (node (lf 1302685) (lf 878301994975412276) (lf 130849266335812) (lf 1302685)) (node (lf 12684992669) (lf 9371846796239801221150) (lf 12684992669) (lf 12684992669)) (node (lf 1892455) (lf 85221278515208) (lf 1892455) (lf 1892455)) (node (lf 3260715) (lf 6125057700878335901710) (lf 3260715) (lf 3260715)))) (node (node (node (lf 10000343173) (lf 3195245) (lf 738672807629848598) (lf 10000343173)) (node (lf 128105521160357) (lf 963882483530252364) (lf 128105521160357) (lf 128105521160357)) (node (lf 128107668906121) (lf 9371765739143089799212) (lf 128107668906121) (lf 128107668906121)) (node (lf 17248919785) (lf 1107975678689460260) (lf 17248919785) (lf 17248919785))) (node (node (lf 13758472325) (lf 1116999920441557020) (lf 1071946878650187812) (lf 13758472325)) (node (lf 26941189365801) (lf 9371720694350722990108) (lf 26941189365801) (lf 26941189365801)) (node (lf 65426780905495) (lf 7527091336166825705524) (lf 65426780905495) (lf 65426780905495)) (node (lf 1693419988264583272) (lf 135250333057104) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 47832447049751) (lf 819749701120606252) (lf 17181376560) (lf 47832447049751)) (node (lf 9076653869361651826838) (lf 6420241643651337650206) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1585320401457348688) (lf 9371864829330008408128) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3326211) (lf 666609716033650700) (lf 3326211) (lf 3326211))) (node (node (lf 1351843) (lf 1116999922052169780) (lf 1062968272603676742) (lf 1351843)) (node (lf 12953575583) (lf 6420241649148895789096) (lf 12953575583) (lf 12953575583)) (node (lf 16040911047) (lf 85221546950668) (lf 16040911047) (lf 16040911047)) (node (lf 3408183) (lf 101164599607310) (lf 3408183) (lf 3408183)))) (node (node (node (lf 4765048839) (lf 3424633) (lf 101165136740374) (lf 4765048839)) (node (lf 15772016811) (lf 136347495546947) (lf 15772016811) (lf 15772016811)) (node (lf 51132458639373) (lf 9150503889449974857772) (lf 51132458639373) (lf 51132458639373)) (node (lf 1675405039932162148) (lf 12349300784) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 9961593105864873598986) (lf 878301993499017246) (lf 1107975676206120996) (lf 9961593105864873598986)) (node (lf 16308953267) (lf 7896017197248293535772) (lf 16308953267) (lf 16308953267)) (node (lf 9076798001593970114710) (lf 8265060178308352278580) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141303956054201) (lf 972855593964519432) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 153933104447496) (lf 1008900880973979692) (lf 130856380121136) (lf 153933104447496)) (node (lf 516157) (lf 783713201815928862) (lf 516157) (lf 516157)) (node (lf 106994141370981130044981282) (lf 8265105225299742343240) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3162383) (lf 828753600296828940) (lf 3162383) (lf 3162383))) (node (node (lf 125905424130181) (lf 1008906378532012067) (lf 140753863868496) (lf 125905424130181)) (node (lf 141300197744825) (lf 7379517376979811090472) (lf 141300197744825) (lf 141300197744825)) (node (lf 128108608430249) (lf 118757658837006) (lf 128108608430249) (lf 128108608430249)) (node (lf 3195205) (lf 8560181040999756775438) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359063) (lf 101165002260500) (lf 77978150488493595035746308)) (node (lf 127005875314855) (lf 1008913531800387648) (lf 127005875314855) (lf 127005875314855)) (node (lf 56630687948871) (lf 963862685006020648) (lf 56630687948871) (lf 56630687948871)) (node (lf 15906726093) (lf 1107970730417373204) (lf 15906726093) (lf 15906726093))) (node (node (lf 11342520453) (lf 774704902311346204) (lf 747687702660694052) (lf 11342520453)) (node (lf 846771849111306380) (lf 6641539521041959993372) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 100949364644899552838074382) (lf 7896026214343152943150) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 66528440148023) (lf 135252279255158) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 12013723795) (lf 1116999920575774750) (lf 1044936279760633894) (lf 12013723795)) (node (lf 134702591025301) (lf 900805692616146972) (lf 134702591025301) (lf 134702591025301)) (node (lf 1827019) (lf 900819986267308086) (lf 1827019) (lf 1827019)) (node (lf 1153061708850118878) (lf 891813890416492552) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 10551960965571011592206) (lf 107214061289518) (lf 17181638840) (lf 10551960965571011592206)) (node (lf 4362575925) (lf 9371765731446508404766) (lf 4362575925) (lf 4362575925)) (node (lf 7047258149) (lf 9150593984532266614870) (lf 7047258149) (lf 7047258149)) (node (lf 3178789) (lf 1062926485121794060) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1089541) (lf 3514795) (lf 8560181044298291658772) (lf 1089541)) (node (lf 57727649128485) (lf 1008916280780783688) (lf 57727649128485) (lf 57727649128485)) (node (lf 40136939708425) (lf 7084360466799689891884) (lf 40136939708425) (lf 40136939708425)) (node (lf 69826438094895) (lf 747687708499165220) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 42334217674763) (lf 918820090991370268) (lf 101166076166180) (lf 42334217674763)) (node (lf 91277957943850287122169870) (lf 8264898035527627112476) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 16309215443) (lf 8265060175009817395246) (lf 16309215443) (lf 16309215443)) (node (lf 140204310323415) (lf 1044943975603830854) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 1237015) (lf 963862690173468712) (lf 1153049059096592422) (lf 1237015)) (node (lf 101717107957927) (lf 9371909845535072895004) (lf 101717107957927) (lf 101717107957927)) (node (lf 6376054815) (lf 9150593966940080570422) (lf 6376054815) (lf 6376054815)) (node (lf 17249018049) (lf 140746615816200) (lf 17249018049) (lf 17249018049))) (node (node (lf 1843359) (lf 900827139937992756) (lf 129756868476996) (lf 1843359)) (node (lf 4362592311) (lf 9150503881753393463326) (lf 4362592311) (lf 4362592311)) (node (lf 7047274535) (lf 1044920334828765192) (lf 7047274535) (lf 7047274535)) (node (lf 3457327) (lf 7305649321597894688782) (lf 3457327) (lf 3457327)))) (node (node (node (lf 11074183301) (lf 3162479) (lf 747680004737122326) (lf 11074183301)) (node (lf 1044936279962468516) (lf 1117004865827602499) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1044953874296258696) (lf 7896071249239915102252) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 17181819116) (lf 101166211096614) (lf 17181819116) (lf 17181819116))) (node (node (lf 95118293049477) (lf 756694358199435294) (lf 891802891542118436) (lf 95118293049477)) (node (lf 1369121227842879528) (lf 7379481341585722294300) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 12618104422856248573974) (lf 7379562419573154644020) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 136905775554793) (lf 130856380489838) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 100615985488007) (lf 900827139401121836) (lf 127550328700976) (lf 100615985488007)) (node (lf 136901614297269) (lf 7379472335485979164702) (lf 136901614297269) (lf 136901614297269)) (node (lf 193520556802128) (lf 1144019866924728384) (lf 193520556802128) (lf 193520556802128)) (node (lf 3514795) (lf 675616915288408076) (lf 3514795) (lf 3514795))) (node (node (lf 1351717) (lf 864791188308672547) (lf 1153049061244076102) (lf 1351717)) (node (lf 17114325175) (lf 8264916056523206393896) (lf 17114325175) (lf 17114325175)) (node (lf 15503777959) (lf 1044920335097200652) (lf 15503777959) (lf 15503777959)) (node (lf 3391803) (lf 140747018207246) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13355786375) (lf 3219847) (lf 891795194289618966) (lf 13355786375)) (node (lf 26941055131661) (lf 139651063988302) (lf 26941055131661) (lf 26941055131661)) (node (lf 100344827939109294114947084) (lf 1144008871808450604) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 2007283) (lf 10402529328) (lf 2007283) (lf 2007283))) (node (node (lf 10671480967) (lf 900809546275553310) (lf 1071975469576732708) (lf 10671480967)) (node (lf 29140480991253) (lf 7084369465202851627036) (lf 29140480991253) (lf 29140480991253)) (node (lf 123709622509769) (lf 1008905279020580916) (lf 123709622509769) (lf 123709622509769)) (node (lf 1040507) (lf 738665111048454152) (lf 1040507) (lf 1040507))) (node (node (lf 253979) (lf 1144008874291871788) (lf 140753461166128) (lf 253979)) (node (lf 516147) (lf 9371729702649489375262) (lf 516147) (lf 516147)) (node (lf 1876163) (lf 9371954905720602493000) (lf 1876163) (lf 1876163)) (node (lf 3375385) (lf 118756651433996) (lf 3375385) (lf 3375385))) (node (node (lf 6641602578041397330052) (lf 1116992774085738550) (lf 9076870070726705397868) (lf 6641602578041397330052)) (node (lf 1153027620231151800) (lf 7379562412976084877352) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15638012073) (lf 1107970730014720014) (lf 15638012073) (lf 15638012073)) (node (lf 3162439) (lf 1062927584633421838) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1335429) (lf 3539287) (lf 118757188304916) (lf 1335429)) (node (lf 8486322024707362447522) (lf 1144019866924638272) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 98531217821732469624815622) (lf 9371909852132142661672) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15906676909) (lf 85222217875478) (lf 15906676909) (lf 15906676909))) (node (node (lf 900812293645844612) (lf 783712101566103580) (lf 8560036937906308562980) (lf 900812293645844612)) (node (lf 1062952877763625100) (lf 7526983236581629083676) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 53331750395977) (lf 7527136368864564609070) (lf 53331750395977) (lf 53331750395977)) (node (lf 140204444672243) (lf 10402529348) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 1946329107) (lf 774711505823563816) (lf 1044926379994939430) (lf 1946329107)) (node (lf 9002857885867424759972) (lf 9371846795140289593372) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1663131) (lf 918834384776822838) (lf 1663131) (lf 1663131)) (node (lf 1148553160883421374) (lf 891787497708224520) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 10671546511) (lf 1008901984982138926) (lf 140753998643318) (lf 10671546511)) (node (lf 4094074909) (lf 7896071241543333707806) (lf 4094074909) (lf 4094074909)) (node (lf 7852564517) (lf 698134917183275016) (lf 7852564517) (lf 7852564517)) (node (lf 3326245) (lf 9076861010750892507148) (lf 3326245) (lf 3326245)))) (node (node (node (lf 4630585349) (lf 3260771) (lf 140747421122580) (lf 4630585349)) (node (lf 10920940888539839889416) (lf 1144024264971190339) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 57729796874309) (lf 8264952087519248678956) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040943791) (lf 891802890870751259) (lf 16040943791) (lf 16040943791))) (node (node (lf 9887797112474035109892) (lf 107212853329948) (lf 1044936279626416164) (lf 9887797112474035109892)) (node (lf 131403384938639) (lf 6715389547731715719196) (lf 131403384938639) (lf 131403384938639)) (node (lf 16376332498) (lf 1008901980485697582) (lf 16376332498) (lf 16376332498)) (node (lf 9372063017957968363734) (lf 1107994370387132486) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 2080563207) (lf 1116985077504344104) (lf 108863999754288) (lf 2080563207)) (node (lf 101717107859607) (lf 6420223629252828135454) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101321431) (lf 7896107289032050409536) (lf 15101321431) (lf 15101321431)) (node (lf 17249018049) (lf 140751984984072) (lf 17249018049) (lf 17249018049))) (node (node (lf 15101075613) (lf 98961281540148) (lf 140753058463812) (lf 15101075613)) (node (lf 4228309039) (lf 1116979577060179998) (lf 4228309039) (lf 4228309039)) (node (lf 7986798663) (lf 140747891343368) (lf 7986798663) (lf 7986798663)) (node (lf 3244337) (lf 8707601871202370748430) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1543577607) (lf 3342703) (lf 101165136478230) (lf 1543577607)) (node (lf 1400875) (lf 1144026468625399884) (lf 1400875) (lf 1400875)) (node (lf 5302231115) (lf 7527172396562072010796) (lf 5302231115) (lf 5302231115)) (node (lf 7986913395) (lf 118758397141030) (lf 7986913395) (lf 7986913395))) (node (node (lf 43432789794827) (lf 783715955963707422) (lf 8781541981979301953572) (lf 43432789794827)) (node (lf 1466419) (lf 8264925057125391384604) (lf 1466419) (lf 1466419)) (node (lf 119311441649815) (lf 8265006135112823734324) (lf 119311441649815) (lf 119311441649815)) (node (lf 136905775456441) (lf 1099005862830047336) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 963857191810515078) (lf 94568939372588) (lf 1044943972181000240) (lf 963857191810515078)) (node (lf 106115288703145) (lf 8264916051025648255006) (lf 106115288703145) (lf 106115288703145)) (node (lf 140752589668568) (lf 9150593972437638709312) (lf 140752589668568) (lf 140752589668568)) (node (lf 3211529) (lf 828752500785184780) (lf 3211529) (lf 3211529))) (node (node (lf 55528894275589) (lf 900819991971561526) (lf 130856380121168) (lf 55528894275589)) (node (lf 1581121) (lf 7527055300772736909352) (lf 1581121) (lf 1581121)) (node (lf 13282196222757368004648) (lf 698140415144149006) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3375425) (lf 1107986672933322766) (lf 3375425) (lf 3375425)))) (node (node (node (lf 11208417415) (lf 3408255) (lf 891795194960723990) (lf 11208417415)) (node (lf 59926672416805) (lf 1117010363385823299) (lf 59926672416805) (lf 59926672416805)) (node (lf 129756131049612) (lf 9150593961442522431532) (lf 129756131049612) (lf 129756131049612)) (node (lf 2040053) (lf 130852286480432) (lf 2040053) (lf 2040053))) (node (node (lf 96217938911367) (lf 918821190502998046) (lf 1153049058962374692) (lf 96217938911367)) (node (lf 11363464594523139899412) (lf 7896026204447548293148) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 16711950553) (lf 9150548929844295155764) (lf 16711950553) (lf 16711950553)) (node (lf 17181868268) (lf 828753600028393480) (lf 17181868268) (lf 17181868268))) (node (node (lf 1269899) (lf 810743601377476654) (lf 12348686404) (lf 1269899)) (node (lf 94905178124558540946620442) (lf 810734799580200990) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1892515) (lf 1144026463994495052) (lf 1892515) (lf 1892515)) (node (lf 3522841) (lf 1062950676525318156) (lf 3522841) (lf 3522841))) (node (node (lf 8412526040113556504708) (lf 900827140743299136) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 680003) (lf 8265006128515753967656) (lf 680003) (lf 680003)) (node (lf 16040960235) (lf 738671711003901972) (lf 16040960235) (lf 16040960235)) (node (lf 3342663) (lf 9076861011850404134926) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1335431) (lf 3490139) (lf 101165002522644) (lf 1335431)) (node (lf 1384489) (lf 918844288233209928) (lf 1384489) (lf 1384489)) (node (lf 1035945575462789314) (lf 6715398563727063498796) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 15906676941) (lf 85222218039318) (lf 15906676941) (lf 15906676941))) (node (node (lf 9597722763) (lf 878300893853155356) (lf 101166076002340) (lf 9597722763)) (node (lf 61026184060967) (lf 9150296715071022415900) (lf 61026184060967) (lf 61026184060967)) (node (lf 1513262256791076936) (lf 9150449847353957941294) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 140204444672215) (lf 129752774836292) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 99516339626131) (lf 819747502097350696) (lf 972886382303821862) (lf 99516339626131)) (node (lf 9002857885867424645268) (lf 9150503880653881835548) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 6241755165) (lf 9371864823832450269238) (lf 6241755165) (lf 6241755165)) (node (lf 17249067201) (lf 140746615717896) (lf 17249067201) (lf 17249067201))) (node (node (lf 14966579343) (lf 1144009973803499566) (lf 140750776483908) (lf 14966579343)) (node (lf 1581245) (lf 7527172388865490616350) (lf 1581245) (lf 1581245)) (node (lf 15638241445) (lf 738675560167014408) (lf 15638241445) (lf 15638241445)) (node (lf 3309863) (lf 828744804337893390) (lf 3309863) (lf 3309863)))) (node (node (node (lf 2483200005) (lf 3228009) (lf 738672805482364950) (lf 2483200005)) (node (lf 101716168335497) (lf 112155421147203) (lf 101716168335497) (lf 101716168335497)) (node (lf 12101532530700077023300) (lf 7527091331768779194412) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 1144045712696983726) (lf 118758262923300) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 11610988683) (lf 1008892084880957468) (lf 90165322743844) (lf 11610988683)) (node (lf 1071952929991475342) (lf 774704903049543708) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 16376332436) (lf 9150593962542034059310) (lf 16376332436) (lf 16376332436)) (node (lf 9372063017957162926262) (lf 127553751547984) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 5838921751) (lf 783720904101576748) (lf 129754720993328) (lf 5838921751)) (node (lf 7010591510958326464662) (lf 7527028273677414498334) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 17114587295) (lf 918839882334961728) (lf 17114587295) (lf 17114587295)) (node (lf 3219847) (lf 6051171644292049518604) (lf 3219847) (lf 3219847))) (node (node (lf 303139) (lf 1008905283517022260) (lf 1062958370958999622) (lf 303139)) (node (lf 8523341871) (lf 9371909846634584522782) (lf 8523341871) (lf 8523341871)) (node (lf 16577798375) (lf 738675560435449868) (lf 16577798375) (lf 16577798375)) (node (lf 3424565) (lf 1153011674090078222) (lf 3424565) (lf 3424565)))) (node (node (node (lf 2617368583) (lf 3211639) (lf 1107967979624464406) (lf 2617368583)) (node (lf 11745468587) (lf 123156241842254) (lf 11745468587) (lf 11745468587)) (node (lf 1679437) (lf 9371846803936382615596) (lf 1679437) (lf 1679437)) (node (lf 1108019665060905138) (lf 1098969578946330662) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 43433863667727) (lf 810734798842003486) (lf 1044925280483409956) (lf 43433863667727)) (node (lf 12282405043) (lf 7084360458003596869660) (lf 12282405043) (lf 12282405043)) (node (lf 8191327264458147414166) (lf 9150485879449511854132) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 136905641238713) (lf 1108015261108060268) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 7896026205551422750854) (lf 963864889196724268) (lf 129749620490288) (lf 7896026205551422750854)) (node (lf 1116998273120780468) (lf 6715398556030482104350) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 876647) (lf 7896125307828606435400) (lf 876647) (lf 876647)) (node (lf 3178765) (lf 972867688861040652) (lf 3178765) (lf 3178765))) (node (node (lf 88255274414894044026257412) (lf 107214598160438) (lf 140753058463824) (lf 88255274414894044026257412)) (node (lf 1441187619047702576) (lf 9371729708147047514152) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 13282196222757233557544) (lf 101165472792590) (lf 13282196222757233557544) (lf 13282196222757233557544)) (node (lf 3506497) (lf 1044913185855406094) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1122313) (lf 3539327) (lf 1044917583902015510) (lf 1122313)) (node (lf 90671650296583557193433100) (lf 1117015865977405536) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 44535523106831) (lf 7527082325669036064814) (lf 44535523106831) (lf 44535523106831)) (node (lf 16443547829) (lf 108864000450630) (lf 16443547829) (lf 16443547829))) (node (node (lf 1171593) (lf 963859941058854942) (lf 91264834207782) (lf 1171593)) (node (lf 101716973740197) (lf 7379562406379015110684) (lf 101716973740197) (lf 101716973740197)) (node (lf 761939) (lf 9372062981116543303732) (lf 761939) (lf 761939)) (node (lf 16376496316) (lf 101164196954120) (lf 16376496316) (lf 16376496316))) (node (node (lf 10478020865789331144716) (lf 864786796906020910) (lf 135252279214148) (lf 10478020865789331144716)) (node (lf 1548443) (lf 9371756724247253647390) (lf 1548443) (lf 1548443)) (node (lf 1990851) (lf 9150593979034708475980) (lf 1990851) (lf 1990851)) (node (lf 3473693) (lf 1044912086343778316) (lf 3473693) (lf 3473693))) (node (node (lf 88858040197222780681601030) (lf 105558351306816) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 55530505150469) (lf 900812289685913640) (lf 55530505150469) (lf 55530505150469)) (node (lf 16040943787) (lf 101165472841748) (lf 16040943787) (lf 16040943787)) (node (lf 3359055) (lf 6125057704176870785044) (lf 3359055) (lf 3359055)))))) (node (node (node (node (node (lf 90119) (lf 3342673) (lf 738671708118220820) (lf 90119)) (node (lf 96218610196615) (lf 1008911876090232867) (lf 96218610196615) (lf 96218610196615)) (node (lf 1630279) (lf 7896125290236420390952) (lf 1630279) (lf 1630279)) (node (lf 1941739) (lf 1044920335634071572) (lf 1941739) (lf 1941739))) (node (node (lf 9740205152082650513412) (lf 756694358065217564) (lf 9076861016248450646038) (lf 9740205152082650513412)) (node (lf 130303739125901) (lf 6198817663272125448220) (lf 130303739125901) (lf 130303739125901)) (node (lf 100949364644900102929465414) (lf 7379517380278345973806) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 69827109511255) (lf 130854233006190) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 3422724115) (lf 1008913529518686238) (lf 140748628820006) (lf 3422724115)) (node (lf 134702859493557) (lf 9150449837458353291292) (lf 134702859493557) (lf 134702859493557)) (node (lf 778267) (lf 8265006136212335362102) (lf 778267) (lf 778267)) (node (lf 14093884496544365527102) (lf 1044909887320358920) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 846763051944411276) (lf 918841538044854318) (lf 127555697705040) (lf 846763051944411276)) (node (lf 1466523) (lf 7896026205547059920926) (lf 1466523) (lf 1466523)) (node (lf 7315726437) (lf 1144031961552699470) (lf 7315726437) (lf 7315726437)) (node (lf 3473695) (lf 1153030365653811212) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1335443) (lf 3440993) (lf 118757188468756) (lf 1335443)) (node (lf 57727649128487) (lf 963880277192015907) (lf 57727649128487) (lf 57727649128487)) (node (lf 1646665) (lf 8264925065921484406828) (lf 1646665) (lf 1646665)) (node (lf 69826438324271) (lf 1062934734277804054) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1155085) (lf 900805692213452828) (lf 1044925280483147812) (lf 1155085)) (node (lf 34637770711055) (lf 7527028272577902870556) (lf 34637770711055) (lf 34637770711055)) (node (lf 12470512451469747699730) (lf 9150485876150976970798) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 140204310421719) (lf 17180876868) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 12147990677) (lf 918841537642201128) (lf 140748629082150) (lf 12147990677)) (node (lf 11437260579116744491030) (lf 1144000075715428380) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 6510338079) (lf 8265105215404137693238) (lf 6510338079) (lf 6510338079)) (node (lf 141304358772929) (lf 118756383260680) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 12953313437) (lf 864790095440904244) (lf 135247849717828) (lf 12953313437)) (node (lf 1548461) (lf 918821190637289502) (lf 1548461) (lf 1548461)) (node (lf 7449944167) (lf 891797947497889800) (lf 7449944167) (lf 7449944167)) (node (lf 3391789) (lf 738668407435853838) (lf 3391789) (lf 3391789)))) (node (node (node (lf 11074084997) (lf 3244397) (lf 8560027923010472411158) (lf 11074084997)) (node (lf 128104447385737) (lf 1008918477656555596) (lf 128104447385737) (lf 128104447385737)) (node (lf 127557845983430) (lf 7379562415175108132908) (lf 127557845983430) (lf 127557845983430)) (node (lf 140753462198504) (lf 140748495478820) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 11611119757) (lf 1144003926019784732) (lf 1098968476817063972) (lf 11611119757)) (node (lf 35737416622125) (lf 6641611578635998052380) (lf 35737416622125) (lf 35737416622125)) (node (lf 12618104422856248672326) (lf 7896026217641687826484) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 206716307161192) (lf 17181139024) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 100615985488019) (lf 864785697394393132) (lf 108856349327408) (lf 100615985488019)) (node (lf 9076653868811560468630) (lf 6641602572536254922782) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 193520556818524) (lf 963875879145553984) (lf 193520556818524) (lf 193520556818524)) (node (lf 3350935) (lf 6051207673089068548108) (lf 3350935) (lf 3350935))) (node (node (lf 1368227) (lf 1144013272338382900) (lf 1071975471858434118) (lf 1368227)) (node (lf 17114341567) (lf 7379472340983537303592) (lf 17114341567) (lf 17114341567)) (node (lf 16040911015) (lf 891797947766325260) (lf 16040911015) (lf 16040911015)) (node (lf 3424567) (lf 78070694674446) (lf 3424567) (lf 3424567)))) (node (node (node (lf 9597689991) (lf 3449251) (lf 118759605059606) (lf 9597689991)) (node (lf 8633859947400709554314) (lf 136352529055822) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 59928551661581) (lf 9371864818334892130348) (lf 59928551661581) (lf 59928551661581)) (node (lf 13724918087124272316468) (lf 12349038640) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 9961593105864873598982) (lf 864780749256523806) (lf 140748494864420) (lf 9961593105864873598982)) (node (lf 16308920467) (lf 8264952078723155656732) (lf 16308920467) (lf 16308920467)) (node (lf 15101272279) (lf 9150503893848021368884) (lf 15101272279) (lf 15101272279)) (node (lf 136904835801273) (lf 675614716265152520) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 18790662152) (lf 1008913530458210348) (lf 17181638704) (lf 18790662152)) (node (lf 499763) (lf 7895990176750040891422) (lf 499763) (lf 499763)) (node (lf 1892581) (lf 9150548940839411433544) (lf 1892581) (lf 1892581)) (node (lf 3211535) (lf 747674509326467084) (lf 3211535) (lf 3211535))) (node (node (lf 99517413499013) (lf 1008906383028650038) (lf 140753059381352) (lf 99517413499013)) (node (lf 17248559295) (lf 7527091329569755938856) (lf 17248559295) (lf 17248559295)) (node (lf 15638241449) (lf 1044920335231418382) (lf 15638241449) (lf 15638241449)) (node (lf 3227973) (lf 1153030365788028942) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1106053) (lf 3408215) (lf 81368424251412) (lf 1106053)) (node (lf 100617059360903) (lf 1116998271643877440) (lf 100617059360903) (lf 100617059360903)) (node (lf 47834057990151) (lf 1008898681950814248) (lf 47834057990151) (lf 47834057990151)) (node (lf 15906726061) (lf 738675561106538518) (lf 15906726061) (lf 15906726061))) (node (node (lf 13490004101) (lf 878296495806578716) (lf 7305658340891777351716) (lf 13490004101)) (node (lf 1062952877763674276) (lf 6715326497336932417564) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 44535523156041) (lf 8264961095818015064110) (lf 44535523156041) (lf 44535523156041)) (node (lf 69826975260727) (lf 17181376667) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 14161207443) (lf 1144003926154002462) (lf 140749837746214) (lf 14161207443)) (node (lf 103915996881045) (lf 7896107269240841109532) (lf 103915996881045) (lf 103915996881045)) (node (lf 1826971) (lf 7896107283534492270646) (lf 1826971) (lf 1826971)) (node (lf 1153061708850118846) (lf 101164197216264) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 10551960982613777399830) (lf 963865988708352046) (lf 140753059119208) (lf 10551960982613777399830)) (node (lf 4362575917) (lf 7379562407478526738462) (lf 4362575917) (lf 4362575917)) (node (lf 7315693637) (lf 9371954913417183887446) (lf 7315693637) (lf 7315693637)) (node (lf 3195173) (lf 140746884251660) (lf 3195173) (lf 3195173)))) (node (node (node (lf 872488965) (lf 3539297) (lf 118757188567060) (lf 872488965)) (node (lf 57727112224777) (lf 1117002669690388552) (lf 57727112224777) (lf 57727112224777)) (node (lf 57729796874311) (lf 7379508371979579588652) (lf 57729796874311) (lf 57729796874311)) (node (lf 13503584176538450182190) (lf 90170355744804) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 24740957888517) (lf 918841536836894748) (lf 891813892295540772) (lf 24740957888517)) (node (lf 91277957943849737030778894) (lf 9371702679952213475356) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14430134419) (lf 9150503890549486485550) (lf 14430134419) (lf 14430134419)) (node (lf 140204310323383) (lf 1062958374113345606) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 2080563219) (lf 963862685005930536) (lf 9076861025044543668262) (lf 2080563219)) (node (lf 135802102669491) (lf 9150593952646429409308) (lf 135802102669491) (lf 135802102669491)) (node (lf 8523604047) (lf 9371954895824997842998) (lf 8523604047) (lf 8523604047)) (node (lf 2105569) (lf 1044953869933412360) (lf 2105569) (lf 2105569))) (node (node (lf 15101075615) (lf 918833290969448500) (lf 130856380121156) (lf 15101075615)) (node (lf 4362592303) (lf 9371864810638310735902) (lf 4362592303) (lf 4362592303)) (node (lf 7986864231) (lf 1062934733338279944) (lf 7986864231) (lf 7986864231)) (node (lf 3506479) (lf 738668409583337486) (lf 3506479) (lf 3506479)))) (node (node (node (lf 738671712145571973) (lf 3244399) (lf 828753600967917590) (lf 738671712145571973)) (node (lf 1044928033423917192) (lf 1117004870861127756) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1044953874296258696) (lf 8265006130714777223212) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 17181819112) (lf 91269867536422) (lf 17181819112) (lf 17181819112))) (node (node (lf 7527046286980775231620) (lf 774708756708950046) (lf 972886382169604132) (lf 7527046286980775231620)) (node (lf 1369129474381430828) (lf 7527055294175667142684) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 119311441748119) (lf 7527136372163099492404) (lf 119311441748119) (lf 119311441748119)) (node (lf 136905775554745) (lf 17181638779) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 118208171532423) (lf 918828887084204067) (lf 17180426288) (lf 118208171532423)) (node (lf 106115288719529) (lf 7527046288075924013086) (lf 106115288719529) (lf 106115288719529)) (node (lf 15101321433) (lf 8265105220901695832128) (lf 15101321433) (lf 15101321433)) (node (lf 3547567) (lf 972859992279531532) (lf 3547567) (lf 3547567))) (node (node (lf 29140078370853) (lf 864791194952532022) (lf 9076861042636729712710) (lf 29140078370853)) (node (lf 12819226783) (lf 6715398561528040243240) (lf 12819226783) (lf 12819226783)) (node (lf 1908841) (lf 1062934733606715404) (lf 1908841) (lf 1908841)) (node (lf 3440955) (lf 101164599869454) (lf 3440955) (lf 3440955)))) (node (node (node (lf 10134610055) (lf 3416479) (lf 82468741349398) (lf 10134610055)) (node (lf 24741897609229) (lf 1008923970718318659) (lf 24741897609229) (lf 24741897609229)) (node (lf 15839371466) (lf 8265105209906579554348) (lf 15839371466) (lf 15839371466)) (node (lf 16443662517) (lf 14496784432) (lf 16443662517) (lf 16443662517))) (node (node (lf 11745222791) (lf 900806791725080606) (lf 140751985213476) (lf 11745222791)) (node (lf 64324987412517) (lf 7379517370382741323804) (lf 64324987412517) (lf 64324987412517)) (node (lf 136904298930391) (lf 1116991671688085556) (lf 136904298930391) (lf 136904298930391)) (node (lf 17248985325) (lf 972867688592605192) (lf 17248985325) (lf 17248985325))) (node (node (lf 1286299) (lf 1144008871808360492) (lf 140753863868464) (lf 1286299)) (node (lf 516123) (lf 6715425577628246376478) (lf 516123) (lf 516123)) (node (lf 1876131) (lf 963882476215320652) (lf 1876131) (lf 1876131)) (node (lf 3408153) (lf 101164465553420) (lf 3408153) (lf 3408153))) (node (node (lf 8412526040113757855906) (lf 1144014371850010678) (lf 9076897092324469669996) (lf 8412526040113757855906)) (node (lf 565315) (lf 7527136365566029725736) (lf 565315) (lf 565315)) (node (lf 9150634525732254580904) (lf 140747891392526) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3211591) (lf 1071934784022380558) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1597573) (lf 3359067) (lf 1098959680723877908) (lf 1597573)) (node (lf 8486285992611741450374) (lf 1144021520621748288) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 98531217821735768159698950) (lf 9150593959243499175976) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1941709) (lf 82471626866710) (lf 1941709) (lf 1941709))) (node (node (lf 1138699) (lf 878297595318222876) (lf 8781397866791225835556) (lf 1138699)) (node (lf 1433647) (lf 711654508266242076) (lf 1433647) (lf 1433647)) (node (lf 12396644407632502292552) (lf 864786791201767470) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 136905775538391) (lf 14496071707) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 3556941843) (lf 878296496611885096) (lf 1062940778772856870) (lf 3556941843)) (node (lf 9002857885867424759956) (lf 918820091125661724) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 122059885199514) (lf 7896125297933001785398) (lf 122059885199514) (lf 122059885199514)) (node (lf 17249067257) (lf 74772159954952) (lf 17249067257) (lf 17249067257))) (node (node (lf 12819095703) (lf 1008901980485607470) (lf 108857020432452) (lf 12819095703)) (node (lf 4094009373) (lf 8265006123018195828766) (lf 4094009373) (lf 4094009373)) (node (lf 6778560549) (lf 698136016694919176) (lf 6778560549) (lf 6778560549)) (node (lf 3162407) (lf 6051198666989325418510) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1409392645) (lf 3309923) (lf 140751985082388) (lf 1409392645)) (node (lf 101716168335525) (lf 1144024269602144328) (lf 101716168335525) (lf 101716168335525)) (node (lf 44535120437257) (lf 9371756731943835041836) (lf 44535120437257) (lf 44535120437257)) (node (lf 17114718439) (lf 891802896575283236) (lf 17114718439) (lf 17114718439))) (node (node (lf 9887797121270128132100) (lf 963859940924637212) (lf 1062950678135930916) (lf 9887797121270128132100)) (node (lf 131404458745999) (lf 7084324429206577840156) (lf 131404458745999) (lf 131404458745999)) (node (lf 14497235092) (lf 1144009971320078382) (lf 14497235092) (lf 14497235092)) (node (lf 9372063017957968363702) (lf 140750777180230) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 3691241495) (lf 1116999921246863400) (lf 12348686384) (lf 3691241495)) (node (lf 135802102669479) (lf 6641584558137745408030) (lf 135802102669479) (lf 135802102669479)) (node (lf 17114603743) (lf 8265042170506912530496) (lf 17114603743) (lf 17114603743)) (node (lf 3162371) (lf 1153049057083326472) (lf 3162371) (lf 3162371))) (node (node (lf 1843393) (lf 107214463942708) (lf 1108015258624950340) (lf 1843393)) (node (lf 4228309023) (lf 1144001175227056158) (lf 4228309023) (lf 4228309023)) (node (lf 7986798631) (lf 698136016963354636) (lf 7986798631) (lf 7986798631)) (node (lf 3309873) (lf 8781388847497343172622) (lf 3309873) (lf 3309873)))) (node (node (node (lf 2617319431) (lf 3482023) (lf 82467935879190) (lf 2617319431)) (node (lf 3154485291) (lf 117658683621454) (lf 3154485291) (lf 3154485291)) (node (lf 15772262603) (lf 900814488709169196) (lf 15772262603) (lf 15772262603)) (node (lf 7986896979) (lf 1044926383417786406) (lf 7986896979) (lf 7986896979))) (node (node (lf 43433863536651) (lf 783713201077731358) (lf 9076689887159191650340) (lf 43433863536651)) (node (lf 3691421747) (lf 9150368772665060474908) (lf 3691421747) (lf 3691421747)) (node (lf 135804250415255) (lf 9150449850652492824628) (lf 135804250415255) (lf 135804250415255)) (node (lf 136905775325369) (lf 1108013062084804712) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 963870386419851410) (lf 94563235029036) (lf 140750776483888) (lf 963870386419851410)) (node (lf 136902151184565) (lf 9150359766565317345310) (lf 136902151184565) (lf 136902151184565)) (node (lf 843877) (lf 9371954901322555981888) (lf 843877) (lf 843877)) (node (lf 3227913) (lf 738667309266403340) (lf 3227913) (lf 3227913))) (node (node (lf 88253503491431971867082756) (lf 900827140072210486) (lf 134154915053648) (lf 88253503491431971867082756)) (node (lf 1441187619047702576) (lf 783718699374067752) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 13282128667113555558440) (lf 738675560569667598) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3408193) (lf 891790796243107854) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13355901063) (lf 3441023) (lf 972886381230080022) (lf 13355901063)) (node (lf 33538393350157) (lf 1144031961552699459) (lf 33538393350157) (lf 33538393350157)) (node (lf 15839371404) (lf 9371954890327439704108) (lf 15839371404) (lf 15839371404)) (node (lf 16712114357) (lf 135250333057072) (lf 16712114357) (lf 16712114357))) (node (node (lf 783713206178758790) (lf 918841536971112478) (lf 9076861023945032040484) (lf 783713206178758790)) (node (lf 11363716799950764785700) (lf 8264961085922410414108) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 16711885001) (lf 9371909858729212428340) (lf 16711885001) (lf 16711885001)) (node (lf 140753864851644) (lf 747672310303211528) (lf 140753864851644) (lf 140753864851644))) (node (node (lf 1286173) (lf 878300895061114926) (lf 14497022020) (lf 1286173)) (node (lf 1564861) (lf 7896017198347805163550) (lf 1564861) (lf 1564861)) (node (lf 1990891) (lf 8265105227498765598796) (lf 1990891) (lf 1990891)) (node (lf 3375389) (lf 891789696731480076) (lf 3375389) (lf 3375389))) (node (node (lf 1368103) (lf 918839882200670272) (lf 1368103) (lf 1368103)) (node (lf 1630403) (lf 9150449844055423057960) (lf 1630403) (lf 1630403)) (node (lf 15906726091) (lf 747682760227078164) (lf 15906726091) (lf 15906726091)) (node (lf 3457353) (lf 6051207677487115059220) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 1597575) (lf 3539291) (lf 118759605043220) (lf 1597575)) (node (lf 26940786663461) (lf 109956397858851) (lf 26940786663461) (lf 26940786663461)) (node (lf 963880284776317062) (lf 7084333445201925619756) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 15906676909) (lf 891797948437413910) (lf 15906676909) (lf 15906676909))) (node (node (lf 11476770955) (lf 819744752848519196) (lf 90164517273636) (lf 11476770955)) (node (lf 61026184060943) (lf 9371657643955939688476) (lf 61026184060943) (lf 61026184060943)) (node (lf 1513262256791060552) (lf 9371810776238875213870) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 140204444672183) (lf 130852286480452) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 10537312403) (lf 878301994170105896) (lf 118758396526630) (lf 10537312403)) (node (lf 1499191) (lf 9371864809538799108124) (lf 1499191) (lf 1499191)) (node (lf 1826911) (lf 963870381587415094) (lf 1826911) (lf 1826911)) (node (lf 17249067257) (lf 891787498379329544) (lf 17249067257) (lf 17249067257))) (node (node (lf 14966841503) (lf 1144009971319988270) (lf 14496170052) (lf 14966841503)) (node (lf 12685058221) (lf 900806792127774750) (lf 12685058221) (lf 12685058221)) (node (lf 16443613413) (lf 747682759421771784) (lf 16443613413) (lf 16443613413)) (node (lf 3326247) (lf 675618013994729486) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4630683653) (lf 3309929) (lf 828752501456273430) (lf 4630683653)) (node (lf 128105521160359) (lf 112163272900684) (lf 128105521160359) (lf 128105521160359)) (node (lf 128107668906183) (lf 819749695416352812) (lf 128107668906183) (lf 128107668906183)) (node (lf 16040960233) (lf 1044925283906158628) (lf 16040960233) (lf 16040960233))) (node (node (lf 13758472331) (lf 1008913529384468508) (lf 118758262210596) (lf 13758472331)) (node (lf 1071961176664260750) (lf 7895981168451274506268) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1761367) (lf 9371954891426951331886) (lf 1761367) (lf 1761367)) (node (lf 2039929) (lf 129752774836304) (lf 2039929) (lf 2039929))) (node (node (lf 30238650327059) (lf 878297596391964716) (lf 130854232637488) (lf 30238650327059)) (node (lf 9076653869361651925158) (lf 756691604051656734) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1144037465621446814) (lf 7896125303430559924288) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 3227907) (lf 639588118269378572) (lf 3227907) (lf 3227907))) (node (node (lf 319523) (lf 1008905279020490804) (lf 1107994367903793222) (lf 319523)) (node (lf 8523341855) (lf 9150593953745941037086) (lf 8523341855) (lf 8523341855)) (node (lf 15638257863) (lf 747682759690207244) (lf 15638257863) (lf 15638257863)) (node (lf 3473717) (lf 747675608838094862) (lf 3473717) (lf 3473717)))) (node (node (node (lf 4764852231) (lf 3252619) (lf 140747555078166) (lf 4764852231)) (node (lf 11611234443) (lf 123151745400899) (lf 11611234443) (lf 11611234443)) (node (lf 59928820162629) (lf 918828887218683948) (lf 59928820162629) (lf 59928820162629)) (node (lf 2007157) (lf 1107976778201088038) (lf 2007157) (lf 2007157))) (node (node (lf 9961448981879698046982) (lf 878300893987373086) (lf 1062939679261327396) (lf 9961448981879698046982)) (node (lf 12148170899) (lf 7379508363183486566428) (lf 12148170899) (lf 12148170899)) (node (lf 9076798002144061571222) (lf 9371846808334429126708) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 136905641107641) (lf 1099009161364930670) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 1543675913) (lf 963864884029186092) (lf 130849266335792) (lf 1543675913)) (node (lf 1116994424628740264) (lf 7084333437505344225310) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 843843) (lf 9371864833728054919240) (lf 843843) (lf 843843)) (node (lf 3195149) (lf 8560027917512914272268) (lf 3195149) (lf 3195149))) (node (node (lf 99517413531813) (lf 963870386754863158) (lf 1108015258624950352) (lf 99517413531813)) (node (lf 175926223028272) (lf 7527082322370501181480) (lf 175926223028272) (lf 175926223028272)) (node (lf 16712016103) (lf 85221681168398) (lf 16712016103) (lf 16712016103)) (node (lf 3522881) (lf 140747018371086) (lf 3522881) (lf 3522881)))) (node (node (node (lf 2751537159) (lf 136350381572163) (lf 1062931982679932950) (lf 2751537159)) (node (lf 90673421238059478307651620) (lf 1144037461594194016) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 52232238784527) (lf 7896017207143898185774) (lf 52232238784527) (lf 52232238784527)) (node (lf 2007221) (lf 12349300816) (lf 2007221) (lf 2007221))) (node (node (lf 1155209) (lf 963857187447791646) (lf 118758396264486) (lf 1155209)) (node (lf 101716973740181) (lf 7527136358968959959068) (lf 101716973740181) (lf 101716973740181)) (node (lf 761931) (lf 7379562420672666271798) (lf 761931) (lf 761931)) (node (lf 2089087) (lf 74771354484744) (lf 2089087) (lf 2089087))) (node (node (lf 10478164998020038606868) (lf 864786790463569966) (lf 108863999836230) (lf 10478164998020038606868)) (node (lf 1564851) (lf 7084369466302363254814) (lf 1564851) (lf 1564851)) (node (lf 1990819) (lf 9371954907919625748556) (lf 1990819) (lf 1990819)) (node (lf 3490077) (lf 140746884153356) (lf 3490077) (lf 3490077))) (node (node (lf 88859811084653856798556166) (lf 107215269249088) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 11953832472922519257092) (lf 7896107275837910876200) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1071986469458493610) (lf 101165002874900) (lf 1071986469458493610) (lf 1071986469458493610)) (node (lf 3457359) (lf 738671705970737172) (lf 3457359) (lf 3457359)))))))
set_option maxRecDepth 524288 in
private def p35278 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x80c0a280dea6a30fc43cc886d0fca18bc01d90bca69f104c9a6c0e30ed21fc29a5c58304ca18d415f534981fa3eba9a3c1ff05a24a969528796a67312cc99c90bca68b135c19c8156a6870ce41b053418be2181296ec5bf07ee10fc96e533f8ae615d4015533d87e20c949769319260b4c143f9533b87e21e6443687e5080549962a784f884374374932821aa673164c871532b8d2a160a932d32b21be163c85e421ba1ba499410d5337838e0862932d0db2646433410e90b124ca424499ac2252145499602c83f1038e17049328219208a0cdc87292ed0fde21b43f283f1263618ba999d32921614cc619b8218a65f06ac1b0421ba1ba4cac10d532d89ae495a995c64521cd086e86e821b2646436a994c6e321cd4c9e3bc8782a64b09941c553238b7e0fdc21f84208437437c86e90cd0436436a98cc1bf0b720802385c5c124c9138e27190e08437016498d80870eb61f4c3fa83f12632424410d90e525da41142e09265216118be20190bc8437016498d80870eb61f4c42a931921221fd4369821b066e42c210dc5c1038e086c14b90e70c5e16c432190e08c5f0fc420a84bf0d721bfc38590e10be218ba990c643263f0f4c29e8710a633016498c931d810e4c6e01a90bca63316e40df87591042428c3ce81ff053a4c5e870864321cd4c5614d81fea6270a5c07b53118fe64c140ff530f82060562986c55309f14bfe97f84f8a61704f420a530988064c1e91587eea60b20843ce53038dca439a980c50d08dd4bfe2a990e6899f13442678516a5fb121487052fb853a07fa97cc3ef0b26100a271c70b21cd1386270850b09c54bde03c9242a5eb12a426f52f3864a4b5a2ecc4270bb24bc62c590bca5df00cc0178f5aa5db16d42628414a5d720843ac437f80d202521a2c5c900da108a1a1c34306fe0d12974c59b0db617ba973c59b0dba17ba972c05b0132003296bc1bf25ad4b8e0df829b03fe4b8606f92df8f361da642f8768a5bb135421152db8026003c0a952d9801e055296bc5ad00c20802367c6590d9e1aea20ec3f708390c76039842086330c741bc8318801301e4004415b89a610720abc15b0036055a96ac69f24bd4b4e0e2804b03d94b46085812a8f53215c3d452cf8b561762199c333065f0cbc1c552cd87920cf2965c10b02a94b263e9884083b306f401c827b03b14afe32c92be8d7b049c18b46b98d7215c435e52c7838e4b162e5821aa5870f0c91b52c1865621dc3e3c8670f8d4afe2e1870b0d6d4af6255865ca57704ac25c52b98392097c01552a180b24a8295bc5b908270fc420952b587e2019420a485990a22162959c2dd07154ac60e385c70b054abe3ef8752a53f10c494f52ad847a171c03582168f1f021c3c7886d0ea94aae41e87b590be1ed2954c5d703fe4a9e3ef8838a54b21ac3d8529fa53a4a7c04352a3a52a2002950c3f10826021c3f6929f90d61d4a94ec3f1037e1e5c3f682010d1a105294dc3750faa21cc3e55299875e0f6294bc3af07b521961c883da8e931d24432440187de10027a1c03900823d0a94ac86b0fd94a4e28a8470a52306f40ec528f87de162c21a8400a51b1d843c8528b8cfe1be2944c4550a3211aa943c53d07a61c4a942c5390d621c42941c70f066e0b02940c16d076e04dc0c7527f82da0eec06e8190a4fb19ec3368582a4f71bb43438700a4f315241ee9277905620b43ee4727878e14dc39387110b860e7437d85f5001549d629b872724e70f1c3895271899602d6914878480171be437d86590b3e160a002c00b000a118405a526f838a011c2d1830b048607ca39ec00d0e7a1cea212c077084949b634a871124d7142c32e52698a921c1c3b8c871104513664338770884b0fdc26c85c90849499e1e88714a4cb071c19a823f0431498e2d385daa4c316340ec525f879a1c3a92ec2e50715496e16e833ea4b3135421252578216056292ac4a90a2d2136435884ca4a737ac28b525190421fa2927c86d0f1d4936175835c8f2b16fc92447478e8e1e52052c1750149492e1fb841ea4930fdc210524387ee490a91dc5270a6231aa3c0d23b0f01491e31182be89131224922c74b0f0d490e2e68420a483172c10c523f838e086a91ec10b02a548ee4398822a473049408f802aa46f097415f523587ee1092919c3f70b9a1092918c25d0c320a4a917c7e70ec3217c3b047fd90e61ff2423c85f108d48b61d186faa45721b43f240098b9a0862000c0090002163c3028401108e217c3f3480d90e620323ffc77910491d2e3a587fe8f4f21bc3d34813905a204a914c74910211f26409882d0f91489e3f488210f2548963de88670ef5488e3f2886d1075488612e82baa43f170c35b521d868e0e14161521b8392072c1c5521984ba0a4a90bc3a70c421bf290ac3ad2409484e3eb877990de1de2908c1df073e0a32907c7d70f7721bc3dd520d87f20fec28b520b80ee1082904c2dd240f09741cf838a8ea31d4440684caa40b0b5c19548318f1a1f7e43587968e9f1d3c3ef47398e7220c42b247ad90ae1eb23d5c8730f55480e25484b8a4031f548ffc8730f0147f643d8789905a1e22438c87310e147ee1cf828ea3f30f743a6c87110e61f521f0c74d0efd0f7e1f0836507bd47de0b5851b072205fa2a6c16d0a4e0ec40c7445788ae11ba2a5c54d09f6152a8fac3ad07bd47ce2ff83890a2d) (ReplayFast.packedGroup 6 0x172c10a50dd838e4372776c6e52619056e2e4815a88070fbc2c584029803484c1eb46cf8b960cdc36740a18142428a419c1bf055207fa40dc3ef080520460df82008c5f06fc97e82a92621176603a81c706764b12004c1c70011028686d80a1260642c2086c1bf25f50286776821b014210e485e40a18c5e436c77685d9200e028426a935081433bb486d80a10c5e176480390b1103600c410d823102be411497f810d21ca2044043481b80ae4ccc0e39090902320443ad410d80ee17249a1833907d20d7c0ac86cf021a0c6a408c7d3108220ca3acc4c70a122044433881a8bb318bc86d80a11dda086c11890b10eb2134c26a90e5208a16a402a90df180249642ec50df84361b0487190e7061a0fac1b14759a1b642c431780a11dda086c1188759208a01dc0858159063e0cd419c909121ca06fc2d6805704021e7c3e988411066300425986c121c520ce10d823110651d6610d823100aa437c84887590b92171425990e521c2438c36092f3254e498a3acc21b04624c6c3ac8086a4b34b2485e4759843616b43ac88210f3a4964998533380ae0154848904500130cd400452ef8b5a4c5292cc073246921562c585a70bad18be86d8eed043608c4866843310aa42c436b86df21ca438c92c883f10421d6431786bf25dd4cc698a8faea5df016410d843304624ce485e92c9259d49662c486c1259d21568668eed00b2215286ec5cb2661028610d85cf04a64c0c050462fa66a401a050c21b0b9e093c86e904500ea02841fb85cd24b1028610d85cf04a64374822824f1dda43342258059043610cc2d583f1066a01d40e39333097e10543f6886b0ea64cd4803810b09a2016471d84cf241a18bc01692ef014200aa99ac059043610cc1188031010d4cce27c81ad02ad437610d85cf049e3bb4118805521ba01e42e69249084e42f42c590df09a643942d485d7259300d410d8231107e49a64108759010d437e03c9232a1bb3bb402a88558436173c22592ff2636086c86685ab07e210cc25f84150fda21ac3a98231010d18be10d85ab07e210cc97f84bf0c5e1052419c21b217a162c21385a90bad1f2e3ad92c90bad1086964875a843743743e585bf07ee086c213883308423bb2419c855266a43743e585bf07ee086c21390df10662154192926921c91ede3ac82cd10421eda96ec07725b94c5e2df920b87ee4c5a419c83321b5437e9059044906721540df805724d243942db82010f3221b441990dd0f96437c03b904502be401c25990e3217a19542c983ef26bd49a686d90dd0f9616fc1fb92690435215686e87cb0b7e0fdc10d842710aa4242210c06d08414c5e2138420a4d3109c0ad50df8f96086c213879521b9215603c8420909f149493447cb8f964ccc86e47cb8f96014486683f121ba4d8c776806900d6019c82290911f5e06fc2dc884f0b7616f487090e505521214262832526a9213e85193631dda42c486e821b219a092421385ef0b32437c3e580671f5e01ac8488069208a014498b829b0b7206fc1f8848526ca213c42a885f0fa61fc43cd876b082e080c0a280e6a6cb12142f88630a6bf159487386430c8a4d7a9b1d3632199211643688448f97437499987caa6ab080c9828416a65f090404a47cba19a1f2c858476590d61d923f4c85f109d1f2e1f8821b084e4374851936504924ca404a9007005a010c85e8f5b0f9616942e085bb0b7a424487090e5053a1fa49979044a68309e42c7846726814cbe07e932f1f5e0c7c24293548fd306fc1f88063020a0c94101879910da1cec97293488f97086c21390dd0bde16142cc90df04f2119c3e587e91042212430285f1262d4d967769363843610b485e5361a54a0b32932c4cf24ca145a9aec1bf263207fc18f829702a6008407b535182be41129a3c1bf268d4ca60228094a63b18c43cf87d310a91f2e85e8585007e101217fc8730f960dd210dd0dd04360bfc0398faf00da3bb403c909100a2007c86d90a3087e16fc112931d0eb220843ce93150b6e056c87242ff8436437486690b105fe4ca486d806b2122019c7d790a30536014403490450b7206fc12480ff1eb64d4c803933926a2080c18f836107d6439a9a9c105006e4d4a17fd0dd0436433417f90910b723bb49ae90a300de3ebc0288225262a1e5c435875326394d7e87085f121bd4c560df822526294d76776904526360bfc866909100a24cd49adc0870b720fc43ad87590fa620843fa879d082a04f498c47e58cb21ad217fceed05fe436a182c485269a4bf217fc0711f5e01d482290b1047e17048668051003a4c6c373815f200e0bfc1f8833721ca18bc97642ff87e238ec1af8361042a0bfc18283c307160ac487092fd0c5f1fbc43687e5267218ba97ec5b1090a104a10dc21b1dda437497e935987ee16fc2218420a6af071c0045355837e03fc07e8f5b1f5e026414d805d04064cee96f80e2a5fb437499990cd04363bb486e90b126ae4d54822870b2122092404a90bd005a09242dc8065037e4cbc07e831f21463ebc14d82030f3e4cec3e985850fea17bc95b85bb25f94d569aa9357888a436a9aac06304920fc404a8015005a011402190bd200e3d6c08280fd21463ebc9a990910b8208642f783370b0a439498492eca65f4cbc96d53538b7201940df83f101320a6c97287450e861cec3e9882110da1fd43ce8767082a)) (q (ReplayFast.packedGroup 6 0x428e0ff879b0ed2038c04c80ff1ea93e5e10e90a31f2e4b3c96f85410d7e13e486f4f97a1124a7c93d8f97063e495a96fd2df107a3eca96fc21921b620f484a529f84320fc47d390891ea606fc420927b013200dc3fa831f261e1d12872d2a3253e428c2178219212a43947af52cfa59e3eb47d29285a50a2102967c49d10021f7c94a92cf21a2210484a52cfa58a423c10c85ab08254b1602e829b0b5a07fa95bc80509394ab62e28422a55342d421790aea5473ecc2178fac8bab1b042ea529fa14210bc853529d9f6610d47d552898b56104c942d2a309394a0e02e829b03fe4b7c0734c479e7a3e9c31f82911f6a09e4623527f836e13e293dc84124eb4c1471d52618aa61b8427c5241a48213e437090d8a483154c86c50e788fa439614d80990b724112851cfad1eb2026484790a10536017485180e302161da40ac879b063e07f2871c461251d438621784292181437e10c8fb1214a424c86dc5b90536401e8038840907b16ac2ed8839107a4a5440284130932017c79e90cd88c23eaa85ec0370e7942c61e4833ea14742847d6908f200a3d640df829b00ba00dc04c80e30ece1da43cd81fd03fe0c7c2af815902061cf205dc0bb00553e5e10c8fff1f2e3ff4848cfaf0b720a6c8034fb788fa11ec7db504581c64b7c0ff50078fea4cb40ff48738b8e085a437d0cf085242fa436d33b040521ae18f815690cf17c498e485f8b9a108a42bc5bf084521462db929e906f019c924483580ba4b8a416c3cd250518be2d8862e9057014c977482180ae4c5240fc065267920661f892ec902f06f493047278e4e49d2405c52b24f51f86248928882ff05ac0bf418b82da062a0c8c16d032107760de81dc83af06f40eb41db837a076a0c0c16b0301060e0b5818282fb05ac0be43ff87de0ffa202c3ef0809064e0b68192831f05b40c7418d82da0632101c1bf040507f60df81fc882b0fc420a41ff837e07fa381c6ed0e051c2637687088e0b1bb438247018dda1c02208c3f10821105e1f884168e0f1bb4383478b8fc21e2a3bac7e10ee91f4e416882a8ee720b43b947458fa61d123b5c7d30ed51d8e3e987628eb71f4c3ad474390421d0a3fdc8570ff51fde42b87f68f43215c3d047bd90ce1ef23e7c86f0f9d1d0643787408ff321bc3fc47d190e61f423e1c8730f851f3642887cc900b217c402475f90da1d7a39bc86b0e6d159641b8564901320d42b24509903e14223e8c8170a111f3e40c8508894f202c25347cd9012129a1bac7d106e91e963e783748e831f341ba425b8f4a096a006c74100191cfe39f800c8e6f1cdc00647438e8600323a2c74500193ebe2dc806508fa104a7adc5c508393d0e02f92fc9c77019498c431d87ee0c72429c1c7255907662c881d89083019495b481d807a3d0a3f6c53124fd04460b9811084cf07241334217838e085a10ac1c70429116e1fc845a830f05bc0c341f5838a07d20f9c1c503e507be0e281ee83e307140f84213838e084a211c3f708450ba60e582e883db07140f641a382e2068a3cfc07524811c2e03a870a883f0f34942421980be01947d240a18142433410c805f0f3d086e3b287e28143028410d844121b5086e1fb80a1043601a420f84d521b51e7e97f8fae852b1564318429185220dec14a421b8142086c03590db0fda1e7c10c47ed8142436c10d806b208a018c866879f8b9a1104924421ba08a424410d90da8e77162c2eb43458a120dd499a881c843702849a480a10436018410c834521ca16b419290a3044e4b5c3cf87d3108238ec36090e310a61e64436873b0fda12cc8034e3ba666175410d47ed814206fc08280ff0fda3d6a429c3ef21791e5e04c80e28ac701b4271c5c524910d1622083f709a60d1210cc21b219a4ce486d90a30f2e4ccc10d90cd0b56138c87282192122089c94e886b1072175a10cc5630f2e42c49889007217a00fc99990cd07e24c2410c44e3a66642c42b187970d7e086c86685ab01424cc426b833921221ae411392a909c5158e10d90cd2672158c85147f3a60e104a2b1d04521be401c99990b1020a1e5c35f821b219a16ac1f880a11c764b148488219266208f43f787f321ca21b441086c10e76214c87390e307d60d8c85e8307007e4c3487080fd01fe3ebc7ad92e5090a0a7c2b18630a1bf428c866821b2672411410d90df21224bc4962d0cd0436089c2d583f125f61f4c3cf9319027a10543f98821107e4c6a86fc79721621afc050823d2662437c87247ed806e4b923cbc21b219a4ce485180a126664b140df821b219a16ac11392cf107221ac3cb81ff05364d22100c1bf0b560fc4967883910d61e5c3f6930b040148261e49208a58b086c86692c5267310ac85e477f8efe0dd499ac82d0fa14c3611e806b038e4ab42e382b105664c32962d091043643342d590b104321fcc410883f04364ccc2e9421981424cc4872823d00d6071c10d90cd0b560fc420a92ed097e411419a82190426171c96290e0a6674bc410d533180d608f486e531b843616ac98d532d8fa61e7a98dc2270bad4c46050821b00d212cc87186c121ca0ce4996530d84324c0e196838aa5ff03f405052fb843616ac42085d6a55306fc14e92a8a5934a9c2eb52c5852e055c0c480f11f5e4bf424287f10ed2039a933c53924cd49060e3833b2481498e14b81570312039a92cc1c7066e) (q (ReplayFast.packedGroup 6 0x1fce85a8f550fe642b23d1d0a7213e1fcc7a945dd80b6434485d8f59200a0fbc11a8461013204143f187e70eca1cdc3b08a27124a02dc09c80df058a4282208c0a1000a05e4099814100b601ac42f821d047a42bc23e80ff216642d42d5883d08261afc93042358076438a0a0c06b10be050404a80432195050611e903e826705e405085dd1c7204cc7d68fa702823edc07f8f3d219a18fc7da829108ee09e462a41418266177471c8fad02f2028407f8f3d219a287a099c5dd0b9e05e4002807d014220d486d83f108fa017c0a0903b17fa03fc7a88099046a1e8c3b9924101c21d9c3b487f1082610442b081330e7a00dc0b452418132017c23e83f1025e04e451384110fde1cf401d908c8283436c050847d000a05e47d787ef0fea4cb492080ff25da35842dc81bf00be0fc40a0814504060a6c0698f530e7a00ec84f52419f5e1fc43b4805f08fa40f414d80e30132437e07f8f46a1b7177471c90c3a482433a84cc12f01bd3ef607187651002126241ac21d049220d423e908b00be436c84e4835849238e485745dd82f2001441a8f9b1f4a3ecc03085ad1f4e089c7de8bff1aca04f40d688111f6213e43ef86bf0bb93ef641a824d1f623bb47de5047827a105241ac179000a02847b19099208e03fc861847d21a2423c8508f5925ca16b404c8bff027220d2861d04700b62ff497290c3212a16ac20987f1100a435e94f8498a187016c97d8faf25da1fd409b8139265a080c14d90a71ea6435484f50999ec605e400280a1043a426423e90d1211e42842d692c50fbe20e439d90baa133411c02d824d043a03fc861909921ae42547a890d52119435e93d813725d9426602d84c521be435c84a90990b561b5c209926189f21fc42a092b6a1af49ec0a292eca187434484790a11eb216b4825c09925e1411e821847d208d35965ff8139167521be14d81fe82f321bc050929d1c7205e2437c86f000a0284825806b10be359412085c1012a085c021829721ae016c93092e30dce13e42f785410b324364214847d1eae430c04c84630ed53596825806b10be3592825c86f000a02847b192fd25fe498407f904b00b64904214847d26121b9c27c81b706c20c7c7ab909f01324234436c5b9053621b2984c0a11ec64b8a39fc73f01c51dae3b580e2a5ff4bf4124886f24c242e297ecf631acb359405052fb8b5a16e486852f185364112437c86f0141201e2de86d50bdd1dae24d876b100d411e81d805d2086411c81e822721b54bbe643814519494b8e857842921594a9e2de86cd0fc9488e85a908b044e427290ec5570801435e821842920811cfe3b4873ea1ab00ec2d590e3260e10523f9c03b21c616ac3f950cb9e8e411c82190410b5611f402f803b0fe6438a864c8050fcd21be437806d10ae42fc21a90e88bbb20e42edc5dd0aae176a7cbc48108fa43527b1c06d249538e60368856988f14f40d14a2388b2029223fce370a2d06661e4921c82f70e141a340e58e861e72002c0a100d20664009802d008600140bd815502b2062418f92a701ca06ac23f8f3d1f563e9c2308a2304323e9450f85b91f6e16ec71c8fa925ce3ee42c984010fc61f7c10182c9188d38e640887991c6b48ac1ff4a238e163ea250fcfa51082288c3f8447f88fa017c976847f0f3e170410b829701ce1d9c3b4922b0fe2104c2ab85b521923d8c2dbc461080111fe02f847d1ea2423494f809901c211e63b3876924561fc41a2c4010aae104a072d2a70332004c0348155031205640bd800510ae010c01680a11f5a3d6485d809908c242841a285c1042e0a5c1ff87e30fce1d943b080e5016e120413c90d50c7e434a1a2d0a11f5a3d6404c831f211e42bc02e829b0672037c86b87690b6e4b8a0bdc069000a215c050886f24c2028486c8429219505e67d684291f5500160cc801300d20284911815502b20c7c50f8005066a3ea423e90ae800b06240228043005a02840028fb31f5a3cf47d58fa521c61f8c3ef8e3b044e3e9a002c47d08f211fc8688e351c723d6485d9005211e02641f790e3037e01743f187e70e6e1d943b08109020e001406f817b02f20a841538344943f02840cc80431f2e00b450f8fb31e7a3eac23090e31ffb1f9c511c8050931287e95380690332004c0ac81550312488c05080431f2e01140168a1f14462ff40d28b0d1ffa0cd48578f55215a400485a805f25dd3ff6972805f25da3d448468ffd212a4bbe04c90e3022a1cdc3f152ed80be3ebc3f8876901c2039c04c829b1ea54b96868908f044e42827cbc0691f2d4b8e3cd8202a54f02340cc529f9ea21184846522380d2492a872d2230e754386953873aa14742b42308f549f2f492c6b2d0e1253d066603480a12496066404a821d0482092484e908b1f5242bc2dc805d053611f4851419980d20254034924b0142087487280ff033208f47d490b5215e017c2d5847d107a104c35f87f1100a42cc24e82778a8213e20ccc21d025a09347cb827708fa3ec497181990aa63ef20ccc4f91aca0d4c36b86e51a22055c7dd8691032e06643888d6ca5c7150427c86e51f7909de8688fad211e42847ac85ad08fe017414d92c501324d1c3cd883507621ed40c782cd23fe09dc96fc7d507b54b3e39d858b007e4aa641d92a3a456206a872c21d00d2492c05092a3255208f407f90e508fa4a7e86884352175) (ReplayFast.packedGroup 6 0x1c2c0f99087061221ae0af903885130c0c14447a381fe21ac049886b043a464411e912f22d61e8c8438061049247ac2d6824321ee3e5401c8273102e1e343ef886f1fea019c0ff829d23da493c41d8fa909c6473c8ef8fb3885e175a435d1df1f2a47a44358fb31f6a02542138441088a473c8db91eb0b5600da7dac86b1f2a45ac02391b721ee0a441398fb49f6745ac028806d00d6019c8e7912f21ce3fd2435d16b1f2a1e8c84391b707de00ec2308fb301fa3fd404c805b1f6e01b403591cf225e10a423e886a9f6f1e8c8438f9522d64ca404a9039008e041487b81bd04e61cdc3ae80b69f6747a48b58427088211148e791eb00c6089c1a2912f08f611f403591ed02663fd23d1cf95232247a48b58069236e1e8c2138441088a473c8ef91eb0b56118411a87e7006e20141138499225e11ec23e833523da086c7fa47a39f2a3ecc8db916b06fe011c87b82910f4609cc8ef8fb588c211dc5e44fb3a32247a48b5821d0486092411e90f723d644bc2c682730b5a3eac3c8924f0f6a20ec8ef85d7059a109c217829d239e47b426a8f5a9f5b01748254fab807209cc9484fa98b1646da7d2c5a303e53e6e16692ab0bb53d861cf92189ebf032c23b4f5780d6025279ec22705362f4a513c59d03e12496927883b0bad214e23e92888f4708b410f91eb0f2f44bc385919085130a240f645dd8b8216742add337042e07cc90481f088f301b49ac41418b5a0502208c5ad045207fa143c5b900ca0a7423d9006807f00fc1ff421b856a084e2e3923e82670ad44394037a1ca08d2002c037000a3ec2073c18903710016050800501ce00dc2ee8fad04263e6c0318427088a3ecc7d58fa926623eec26290d50265084e01b80e7043617747d680a1000a3ec40358427088a3ecc7d582131f6e171c99b83351f51084e07f8f3d08c2289a01bc0e7006e090403580ff0b82085c14b8005088a109c050847908fa017c85f8f5d0132118401d8410806f039c0028427014211e423e805f124a4cc407f803721e63d7c2da809908261fc43b480e3052e214c878829f214d00de050847908fa017c00284270b56104c3f887690fde48ac49280e700d608f407f840704260a1c86587a3006e156c42982970f2e038c001881a8ab711f402f85ab08261fbc915855b1eae3d8440d80030979156e23e805f0b56104c3f7922b013208d425e90c4806f03fc2ad85890b16431c2598036850f028423e805f084e16ac20987f10ed203fc8528f5d013212f407190ed052e214a04fc2870bf2027a492c0a1000a109c23c89252182017c23e8f5901fe3d7a7cbc3c107d93d6601d846106893bb62a387cf10490d1624c8803100248ac94a8344924b017c23e85ab08261fc4402849901fe428a25ec05f1e860a7c9a6447981ce01ac002842701423e5c22084bd08f203fc7ac823508c21f9c40290a1124a12648698eed0c8243627cbc5dd219d3d4e17292bc8f2f41047ab805b0f2d3d4613285829ddb48cc7cb4213866a498c1094c57853e18c22eec0e700d648ca04fc09f04cd11e623c90d1088a433a23cc441088643a2073c0e71f4a028400285dd1f5a16e47d384271f6211147d984791f5517767d3842708863ecc7d585ad08f3089c39d883b245608d4099c0ff1e79039e0028427014204cc23e805f01ce424c22290950b56104c3f8880501fe435a073c13300be001421380a11f5e1fd499685b90bba0a6c101847d0fe21da407381370266017c002842701423ebc3fa932d0b72177414d847d0fe21da4071809908f2437a2eec1330142001421385dd207a427c07f8faf0fde06fc02f847d07e24bb47a98099007604bc39e45dd9f5e1fbc0df805f08fa0fc403480ff25da3d4c0c48099259605547ff8103217911e62ee80e68267001421380a108f2423c221806d0266425407f908d253e3d44513c499143f432411a49258b1e026401d8279016e48bc20044798142001450f84791f2e249432190d8943f0284002847921764284213886b01fe3d62435c29b00ba21aa492d0a1084e434497292fb258a1f7c41c873b097911e602e8441088603fc7ae90e9214a11e404c85ad044e4bc2435c09908c23ef241ec1890fe715040dc45dd831221ac1014037a456017c1f890031eae041404c80370e7911e6867806d08f1174e22f928e897b42fc22090ba806f08d401b9002893b171491a4479890248d42e290ec8437024c002417980ba42420a0d0e1258904ce24092350b8a425a002c0a1000a05e4099806b10be05047cd8fad00c6086c04a802d008601147d58f3d08c211e47d985c1097a4ba47d48fb92662164c7dd8405260e206223cc06321aa13147dd90dd1f51086e11e8fa8828304cc035885f0142050410d847d2185086e050800502f204cc035885f0282090404a802d0086170410b829708f201145fe849d097a086c37385ef09f216640db829118ae0b2c699421b80b60a5c05090ad1eaa428c04c80e304360ffa25ec5c1048242cc97384bc893b016c84f8f53214a026423092e901c642a43b385932456101223cd04320823d1c23e805f01321184208c47901c50506099806b10be05e400280a10282016c2088095005a010c02285dd08fa1fcc41e8eed21ea16ac20987f1252a201441c849d0a8213e435f86df0ba616242c590c6907b42fc87485ab08261fbc41ad22b0805)))) (q (q (ReplayFast.packedGroup 6 0x4ce7d490c0821f01cc271410b812e1e8c79c81330216109c2718fb5239d042e09980970216473c2e284e3246a13a48f4410b8266025c06b8109225e1e8c79c82a7207200c48c8810f0342421c085830b23de0adc97c91b6856f1e8c79c85b900ae3ea406b87e30fbe4a5471d8415063e12fc0ca815c821746443d18f39054e40e4018810b23d6167404b80d7021244bc02b8fa903e6012c8db85931f2a46dc7d486dd23be11dc2308bdf06c604640d88aa683431e8c79c82a710d5043e8c887a31e720a9c81c810b23d6167404b85bb01ae04cc0e28edd002607cc17e830b0606400c0148021021e19742c185fd07160adc0d080f6854f042c8f5804d21524642085d191012e035c084912f0b7204cc3d18f3900ae3ea40858fbd0612421c81c819526ba1e8c79c8031012e035c084912f00ae3ea4100d2690f39042e1009087021640e404b80d7021244bc2dc8fa9259e46da085c133038a035c026810b061e07cc0f6856d00564ae404e829284031e8c79c809701ae042489780571f52057c81c804d040104ce3d18f39012e035c084912f00ae3ea4007807300de473c843813323d610cc8c88fbd040307cc2c282010d7e0d8c1f591f08267035c0379087001e16747de81f2821301c409940d78f463ce4142912f01ae0a9c1108109009a43da153d0af0f463ce47fa8053236e00d404387530fbe0a1489782a7215e1e8c79c8ff500a646dc01a80870eaa48ac2ab881a854f21bc8b5410981ae0a1489787a31e72088411490f7232242a48f540d781ae4642083c04b03e1035e81c91e90f463ce40af8ff5200a47ac3d18f390062014c142912f0452428404387530fbe10440df85ad10220a9c06b91cf012e1714843807709aa48d206bc03100a6021c3a992950eaa0fc495084150906035c39e81050212041c19587c9099540163d18f3900620a148978ff500a6432487b8221200a473c2dc916b10de1e749758fb5010d43268b582450b3a025c2dd87a31e7200c4142912f1fea014c1129005239e47a42dc86e7104217bc3ce842724d1431e02690a88ac301d419a9336861f013418781ed074a4b42144c04d0b460c440f942858f463ce47fa8053050a158414450bd8b1a3eaa2b0c21d0f463ce48db8439006a162c84742b1a5461d52144c289012d0a167fa916b012e0a14144d1eb0c8647c2142c7a31e7208c404b85c700a63b748c88285042a4d5c99b82b30562473c00d800f218243dc85e838b05fa0ba42b581f2850b46443d18f390462025c2e380531dba0cd4198832d210e0a1414b82b1041e0e2c144802d218e43dc025804d1f2a46dc81c809907de10e42c58105010e1d54975873d107e15842eb50c7805a1e8c79c82310b1a43048e79249084e431a144d1910f463ce41188053217a473c9248427051243dc019858d218f021c3aa875725d6493c3da883f03b60b442ed82eb07aa1afc1b150c58fae0f6a144c7a31e720a241818f9503da42b413487b6a1871ed416650bd8f463ce402990c121ee0a2485e8f94a18316ac21990c0850b0cb419880970b8e1e8c79c8053042e00640078079239e10cc2d5828521ee430601985698b1a1f2a142cedd0ad242f47ca8289050942f62d587a31e7210cc01792a108fa477a2b4c1ed03e20c0c2b48267071542ee2c685a7124a3eaa856c02f00a6021a2acc2370011025e85685591f2a47b404b91eb0b4e3ea48ef8037236d42d67d4873b236d42ce01785a70f971f2c04350ad812e47ac850c7a321423ce22acc09723d61e8c79c8559214310ec8ef504b88ba100262bcfa90f46021c79c4559a0763ea43d18f3901f63fd4029808701f63fd48f6809723d6169c7d4875325d6213441f916b0bae156485a8c56832b1e8c79c815f0329410e11b9190850b0a141c5503b8f46177479c4fb7861204aa04bc7a31e72025c8e78fb5236e47b404b91cf0b621e8c79c8fa9006a4a8423d91de812f1e8c79c80970f2f015402b8797210d025e82191df0f463ce482580970bbb00d48db4097a2d647b404b91df00e63ea43d18f39010e1d543a9922b0fbe043489785dd1f6e3e522eec5dd009a43dc2db91b68bbb3b748db85b721ee08ec2ee410d8b6604327dbc0fb012f45ac7d491ed0f463ce47fa8053053e464485690b30fbe4a543b290a1225e170411f90b501c6025c04c8f951f6e473c03c9357042e0cc415f825d2076061402480cf08ba477c8258087093220143ab503b9fea46443d18f3923da45ac85987df214244bc385903aa16b12048ef50b3a32242b43d18f3900a63ea43a98087215f46dc3d18f39086e477a856c7a31e7200b4019803121ee40e4854c2450b3a428e18481f29f6f3edc7a150a18b66208284fc0770f29425e22e90958b2e10022dbc5970b6d3eee2d8802f1f75424616e83408b2747bc2c9908f903642363f5875b010d412e3d18f39086e46da0cac195210d410e8029038a083021c95781fea07b16c47ddc47b25413ea67d48fbb23d61e8c79c916b044a08ac897919121ee1c2c026903b90d6421a803c5bf0dce10fc2f750058f463ce40af908725ba47a2801c15f210d3ef63d18f3902be464418490389f771e8c79c823122d53ee62e682169f531e8c79c8fa921ee08ac8b54fb78f463ce47dac43123bd3ea63d18f3923223ea4897822522d53ea610e87a31e7245ac11891eb0b3a) (ReplayFast.packedGroup 6 0x11c6ca86311b7e08ec6e685a7267518c60ba8171053a16cc02b81ff0f361fa431880f71b6e12046e4536780b2108604384210e754d9614f80f71b6d4cf69b2933d1b9d4d9613982791c814d8e9b1829f0536396a9b1c5150a1e144c6ec829d24a54d260ba817101ed4d0e1be8389052614549a18e731b824d242398e2f04f625442318e6ca6933704739837d07120a4c28a817302ea07149ac802b08ea39a410e83f708ce163c01d8e6b26c6287420080930fd636843ad9348a6c710ac2168e71048e36829aece4f0536377a9acc17302ea4d729a1d34306fa0e24149851502e605d49ac827504f236f40e2802b08ea37141fb856d1b8e07c49a38dc9085228749afc0930bda112a820c17502e203dc14b9040a6bb07c40e2856d00554d661be838905264d0c28a8475268e25429abc3b107b525460b9817512a2254c0155351a6a2087c1158d9ea6a338b41128d9ca69b4d3411682271c594d3671f821f1cad4d0e0b98175268600ac74e837d07120a4c0e28e411b9e09cc28a8475269a25429a1c37d07120a4c9a18e591b9e05d40b883f71d3a3abc01d85b900ca4d4472082730b2e087c94893570f194d4672c83f71d5e01942dc8e9d007615b40ba817103e208749a88ed1048e36bc21680870ea64d5e3ef886f262707fc9898de8a6a3087472c83f71d5e3a7401d842b0b164d44928881aa6a316e441f8fb31d7d4d0e28a817302ea071c015856d08ea4d0c6e793511c8207c49aac2371d094d4674e827312a64d362308ebea693016404353438a2a11d49a1851508ea09d44a99347a68e371422f8dc8a68715b49a1827912a64d1e23384631d294d0e6de81f1046e370a49fc17302ea24fc49e802aa67b09d46de533b9b8a011c0268d951b7210e4967533982720632945c3a325154cd618581eea66702c40c046138c724922304c6090c26160a3cbc4910a3202c40c0879708d94cb6394916aa63b1ca41d4927b0df619a497d531b875a0c9c1ed93198f8e1f6298ac5fb0a2d4c460e481c705714c3e28d8fbca61b05240a7802aa58b185c25484e9258a12d422b927ca6171494376816b0a361f3a984c4a909c94c1e25484e9096d4bfe1889268a5fb098c15f446d8a3211b297dc6110c0e160a976c66f0cfa160a972c5250f921dc42a352e38a4214946a952d188a211242df92348f930ee43e452cb8ffe151a962c5e10832111a95cc191256f1e042a352ab8a4a149c5cd52a3a3423ca421691baa53f1cac33a927aa53b081415e45f78bee116a93dc3a90df1498e1c782c724c549a62d181f485831a7429c8710857b0b041c082bca4c7095c14052618c2e11ba92bc723248f18ec92052458e9e1422920c3d10e2548f63a68704895f12bc088522f873a1bea8f4c533077e1a448f4520b877e14cc38351f18726073c17d51ef8b4207c28f6c26b05e947ae19a8075247947a60a281938e1247f40c947af81a2491a156c7af0559477e2d081eea39f1a7c38847af8f121eba8dbc37305ed46462d185a10df91f2629287c8a2d70ea437d512f86e609ac17b510186da0bda236c45508d943de39590f38cee1be2878c683068d43a63118706a1cf180437e50e58e861592305c60b0b05438e1d990878a56421a870c3b30e09437e2fe84caa1430e9c85050db818602f401550d983be092a86bc2dd062d43562868472a1a71a0c2e786c4a1a314cc40950cd88aa11a2865c7c70f09432603882bea16b21c438350af84424402854c74f10d142863979038a10f1a1c382504388aa122a81dc071005540e630c86faa00b49142455003a3fa06422e4c5c908393fd631687069f7b04640bf4fb581ba122a7d4c385051d3e563618f398e9221da71cc4b10a2d133620484cc98af1a44382486b827a0caa409c3b90f931a2438247a381e20afa3cbc7fb0ef917f6409887a8bbb168c0f7448388b6145a187c7790edd0b4e02681ec854f04b4341834083af081415c41958b2e3eaa099c59d0217011c0f840d7888638e204bd16b0906025c7d487a31e7242bc0ca903b010e1d5c3da82d304e60a9a04bc09701ae0c3c08791cf021604cc8c8823f225e16e48b590af090640ec0ca8fa90f463ce41ea85eb010e1d543a9924f0fbe38ec0ff831f058e49340eb44838266120c08545938b7207fa187d16b0f463ce47d48195084e46dc01a830f21ee165c2c282a7854e3e522c2c78f1f550c3e099830f0215120e87b830f848a46420cac1330f461e5c79c41338f463ce409990f7032a015402b8059210e44bc8e78559232106568c88195239e025c2e280d700e6482c3d18f39061e20fc97585dd18ad0c3e8f5810b026643dc11b912f0b5a06548e791eb012e171406b8073241642d20cac7a31e7217743d18f3923d610cc2d58c570ea61f7c94a8415097e04cc87b810b061e120c84390431f52035c8978e3b063e055c92b81948907042c7d4813d232238ec11b912e861f3ea406b807100de44bc843813d1c7506560ca9038860700cc3c790bc82671e8c79c8303239e016409991ea8607035c18180fb1f290c0e8f580970b8a035c039920b0f463ce401981cd02163ea48b590bd04a6093c3c9821b25d60cd40438055210d042e8b590af0f463ce404b80d7021244bc02b8fa9021643dc01980870eaa493c1538f951f56165c8db42b78b5a16342eb42a781f6035a0d0c5370e21)) (q (ReplayFast.packedGroup 6 0x37342dd8577108610c46e44843805a01640438755245600b495245779b9a4d0c00a801706fa0e241498383043a08941158dbf1b7a210c10b859d0aee4d2a9bec02d1b9210c49b95375a67a4a446de537380b205d40b880f7056a36fc11285b92081161e02c8587046210cc2d587caa4773a6c727823126d9001e9a380068ca71e443da82cd052e4d2408040078ca61454239800700fa00049a1802d06fa0e24149817502e2040491d8ebd1d5208c4087842701ee0ad4729936d80ae16b4820523b81a209e40b88b4f02de2aec03e81750ca24db462a84510aa6318c91d80f70a364ae431d83bf18cd4db6213843b021e3ab2329c51508e6001c13c807d06fa0e241498407268e4db42188652a6db101c03e8ebd0866194e2258c54800f00049a1802d0ca61644115800700b2161421690c388623a527d5c1150e6d001e03e802d000e109c080810f0c863ada003c22b0b223eac3c8876104f216140039347016d253e75584311d75194e000827926860df41c482930a2a194c861804d03c6091423a894f26d94dbe0b7811915754db60b78abb18624dae08c8dfca3e7144c25d494f88ce39ea329c6530002253c861c6431c8d253e9a1837d07120a4c28a8513009a167423a894f266a12ea4a7c2791c9a39ec1129374909305d40b887b3856a03da329c65304764e02329c001021218c603e81008be30e1c28990dd26d900069a18015002e0df41c482930a2a143c1c183870a2647cc31882bb000208743d9822b0462210c2f88e431da6194c7434843870e144c6de8dcd1b86194e2ce85c121ba4dba2f8c5152686143c28991f307120e0c31882bb000208743d9822b046211d40168015002e0df414985f10c964d1c287851326d638cc73d8e930b3a156486e9233200e137a2f8c5f11d36163c9a08467085a212492884008be316c41f882790be217048618e311cf616742c7934108ce160c421894f0ca61ce2861c5c1070e144c38590dd218616749b7c58326db4cd432e50c38a1e101c28984e51c66383c7228467098a31823d9d0c31b2a0e249a183830c620afc3d9802d26da3692861c389070618c4423c0fd057d1ece07e8db080030e24318829726860df41498001005a211c3d98d95008e371499e8dbd0b1e430a3d9c279059a1ecc422924f268207649b2cda5008e38ca423c5151ba236c413c847526e63a7a000c631052e4d0c0168001267a211c2c890c3a52242ce861879080030e241c1863105760afc9a1837d0526145423a804d052e00b40b8800121664dbc9b28279059a1ecc422934126f738040af8e1d1cf64de619a92daa6cb37142169364a6df021c3aa875724561ed41668279254b37142c79347080142ce6e88e9f04f2119c5e482371d0d0006859805500b205cc0b892a50002054c9b783351cf94dbe02a80010ab24dba000c5f11b76000470e536f8be2370c73d800184f2119c00052a580aa01647588e290ab23a1a859c059084e4d9495290b31d614d9621390b31b8d4a9613c82cd0f6621149a08e932167173418e4847a67a36f472182cd0f6621149a08e328c634d0c1be8389052618c499e90b326de211c6ce936526f24a9471653798c624dbc42393651b3a0df41c48293268642cc99e802d26f64df491f9379270308fc718537f8a4e4ae29bcc02d1b3a4df41298e3f066a383c02a9379010e10e471953798b4e161c28a850f0a261d5c97587b5107e4de42eb8dd7084e10cc18e847ea6fb16942e685c11c6e38fc02c858708661f2a9bdc17502e22f1414f80f71bad4d966ce821d26a208c410b85c11c7d211e9b78631108e08749a8822b045a085c2e08dac908f4d941be838905264d0c31890b30be24cf42c881d90f22211c30284630f6a4de40ba817101ee378a9b2d36f06fa0e2414993430c6242cc99e802d1b7a36542c8822b25221e343ef936526f636fc02b810ca6f736f42c8802d04564a44927883b26f6373411f8dc2a6f7169c2eb84391b894dde6dc815f1b754d961be8389052605d40b8936517894dbe1be838905264d0c31890b3267a4dbc6de9377043a08b410f8dcd0fd236fa9bbc5910be200b49bd9290a6df14549a1847506fa0e241498631216617c499e936f26ee16440ec937b8f22211c9a38604a6f30a7c16653779c664dce233808d17914dbe10e93731c66119c610829d26de38b29b9c21d045a087c9b984671d361fa47275373843e164410e80450be200b40b78abb0c0a212c3a3936f03ba04646fb50b3a67a14546e88e4326e611d474f8467179208b410f90b2a6eb119c5e453739ba200b428a821d03b21e443b084731d82118c28a850f0a2605d40b88c21169e02dc069933b81ee494a318d34306fa0e24149851502de011c02684750c623a7c6e88db11c16119c13c8abb2676078c9b8c11918614cee5e48225046242ce72d8ed30fd3170410b46318a2a11d49a1804706fa0e2414985f10fd242cc6ca86311b7e085c2d285c11b9a08c499d4631844a18c2859c17502e209e4859846718424dbc07b9362a6df30842878383042e172c38a8c670c5a317a859c2791b4a4dbc72782170b9a17047498e9b00b210cc2c3823121654dbe14e822517891fa6023802d043a1fa413c936d1b4a4dbc72792a5853a16cc02b82cd254a07fa9b7c2371cf54db6233936b8b1e4d044249369a4a210123f4c21d0be2) (q (ReplayFast.packedGroup 6 0x714015804d1c0a380441b8ec382be3872702c3f704623b0c41d922b1c0a08d40af88371c413b0e42a873b0b4a16a476d8ee09b971e441fb802f046217d432085c51b961d54975922b107e391c0e285a10b063a9411a873b25f216a476186591d8938160b98175038a00ac0268e05046a38026e5c02f215a021c02b8055106e38444248dd48f2308c413990bd06061e4402980550f6a0b3414b883726923752210c2311b9610849218dbd006647ac3aa922b1b8a36f4019858d103547ae043805523d5490e118842107ee05cc0ba81c5005601346dc815f23d720dc6dd44219b8e16ac02c8dc5006a1082860cdbd1b8e3eae02c90c08be33eac6d28d950b9e05bc0b88da90c9e08d423087e7100a368c24f85410be1428e04c848509793eae76580009db7134c91a4ed9845a42f2367c4d30d9d3b2e3208db48fc700ac02684b68b47016420a41eb8bea4ac20aec2231c5d01fe0f58e711b8205c42d1815d1d9639ac2d5807f1b42011c7348e2f0856088c7328e4b1cda4cc411a93791cee1f8c70a929500c6131420a407f845e08a47178e651c9601346fc817126f201fa765c15d0b4607ac7388ed91b4208bc7658e2f009a37e276cc15d0b4639bc0f58e71008e110471782232486392a765c22f045238bc7328e4b0ab201fa0aec1eb1ce2057473484351cd920de0b9817109aa05520aec1eb1ce2168c50c802d1b8214540b7815d008e01147348e2f1bf239b4238823508c21fac3a381db02322a9c0488b0a82bb07ac73885a3143200b47378da102ba20dc0434a198b1639a241bc755245600b440d8e6882bb05cc0b8805900ae01547358e4b1c2a13540ae83351cc9174e10e822f1cca428c71745a383d639c40b981750b4600ac0e281c71c5e392c2d682230ba5184e2a985f187d606e22e9ce6d1b8239a421a80368b4739b40f58e711b8214541fb8e6908e239ac21a8461143a112c11a87e7100a118421a80fd093211f46ed458f82e605d499f45878a26336c276c67f097507be0438e350ea907ae00081d98c8a39e2027c5c10bdd0006000804f1cd101fe0af8e14809f00046e08e7326860df41c482930a2a163c2338475009e09ec7178e6f009a011c6d0802d0a2601fc0ec84010fc61f7c0f581ef0b4612ea0f5c04d1bf2011c6d0817302e208740af8e151cca4b6c0aa8237063e13547258e3b1cd507662138439085a174c738407f808e3684026837d070e078c0f5807f087210b47388e6b0b7e401c2c3831680ff078c0268df9008e36841f7802d02de10043f181d914322fec585807f01523eaa0ecc04d1bf2011c6d0817302de05c40af8e151cca4b6c0aa834909da06e2027c51508ea00046e08e7308ce4d0c1be83890526013c02681d91cc9161e21392e91cdd07668f98df906164dbc618404f8a2a11d40008dc11ce6119c2c79343005a0df41c482931c5e161c6d0804f03b239922e9c7951cd507662338171169e163c20287eb0e8e0764042822118aa392c8f58e15027231842748e6e8b0f38bc0b78abb005a01146fc8119000f07749b4879280034d0c1be8389052614540008dcf08ea3a742c38daf008e4cf4003808f1d5e3afc230842918a9001e00093430b0e36bc003808f09c5001e00093430b0e36bc0238e411d3a373c01685f1000e174c76884351d7d174e00093430b0e36bc0238e411d3a373c2f8802d0ba517c61c48383043a087c1168e591da2170410b8443106e0afa003c1950f264944003458780020df41c4829326863a746e7802d002a005c3098e41009a38242c38ed1046210e42f88ecb1be63b62765d349056a4db472c4df38b4e4b3a2f8c00106fa0e2414993431d3a005c00a802d1b9e184c720804d0b0e3b4421c82310b1637a415890ac8b0f3a743098e410be2161c213842d0f2a3aba2f8c59d0a2a0e241c1821d044a396474285c1042e17c42c185ff02124d2a2c3ce9d0c2639042ce8e091be61d543a9922b0fbe4be476d8ecb0b0e3abc9528e5904764cd474252a582ea05c42dc88212625161e2ce85bf0b0e1b6c21f85ef048a3a12765c05900ae01547578e591c4e16fc11d85611d0937ce0af80871d96389c02c92dd1d5d184e11581950f264bac6f98ed10c263abc02c842d010d37ce11581950f264bac21c90ad010e42ec6f480571db24d2415a8e588c2708ac2e9c1950f26494498b80078b6e3afa000d3430002001c2898045096d001e00080071b5515de04c80b680030df41c48293268600040038577005a14542e984731b5204043098da49087190c6da461384f2118c0b8816f02ea163c309842708021f9c3da80f7052e0b3c1ea84f30371184e62a810f0852369a2e9c5770a2a11d43099365008a380413c9347011a2f24116808f0ba63a6a309c51508ea011402382790b1e119c3298df31c0a02340478bc918aa087c2148df71c06171c30982168ca7023404785d318aa011c02291f302de2aec0168bc9023230c420286790fd631943a385d103ba38fa2e9c04523e616ec974816f15760114023837d070e092418993708aef00b46ca8047008a371499e8dbd0aee37342dd91f30b0e111497482491b85161e28984b68aef08b440b879324a2174c6e440078002001c2bb8dc70b8a4d0c2c3804d24924c1c91a4587800e01f49a1802d267a36f42c8822b0ca64dd22bbc00700024d0c016937d0b0e) (ReplayFast.packedGroup 6 0xa5405c807f03c600fc15a800108c23a4c218863f1d3e3eec112822b1c9e38cc73d90c70e1637da14ac07f03c600fc15a821b000102e6000807f03c600fc15a80b91b2a369431f8da7085200ec0ba81711b6211ec2d890a3260e365c401880101ee48ac4268297052a100205cc03f017210c421b8e92868b18fc75840b980fe00040f1803f056a02e46e380591d8a371431f83450ab311ec6e843ff88fa4dcc6db40b980fe078c01f82b5000200bc05c822b0b6e3a4c31f8fbb1d3d02e62ac807f03c600fc15a80010a2a0e241be850f0a2602e4146847f07fe08749a88e3d0e16437470784e51c8a13149498c6087ff3eec70540b98ab201fc0f1803f056a145423880b907fe125e1228e7c87ff05d40b981c502de0ffc5e48aa7124e00ac02681e71c0604645ef43ff844a215c72840b98a2a11c42ac802f00fe01642c387ef0fe21fd4915875f100a1d6c2bb80b9010e0874112849708f60ffc2d1ce9f0b46377a24bc17502e607140b884970a36317c5d38a3f0a4e00ac2a381e72572209467083650ef23ef22c3c55900fe078c01f82b50b0e00022d1c1091c9d161e02c802f0eae38d42d185871d662104209921d1c9d3ace23d847d0c7e14541c4850f0706144c0ba817105764cea2c3d0c700b21c2c31f8df71eb211ec2c34df79d8638022d1d0c70eae01643f5875b010e08942d1870b21ba3acc70e881990323a8a2d1c17302e237dc0af8e111caa4d140aa8e5f097e16d42d14eb380b21c2c1a2847b0c7e161e91d85869c6b01640178e7b1c6a08947268eb310064ba43f387610aee37740848e87260f11ec24c52e987fe39ea759d22b0ebe10042bb85571bba104c084847b1d0d38d60f78e7a8eaf016410e823b048a39347d785b9208237722acc02f00fe00040f1803f056a166413482730ab21d543a9875724564a5440292e90c7e3acc10e82451c6a39f2759d307093211ec73e8e93266a4be475953079d3e3a1c97c93351dbd4ba628a850f0a2611fc718805925d208fc38590dd1c1e206472252e980b24d447168faf0b7241046eb4e359f7600bc31f8e351d3d156603f81e3007e0ad42ac805900ae01547288e1f0e1639f22acc07f04e600bc0f1803f056a021c11285591ca238dc42bce7d0e16431c70f815f1c05156642b849910024a5420985b10ab1382e31f8e4290af11ec2acc07f04e6078c01f82b500021454238863f0ab2161e7218e87218e382a2acc15f0ab211240b9817109d218fc0aa8e288ab3044c0b78b0b0232161a15ac51502e605d40b88dcd1b5a3af4756802f086201642ac82b504e638fc0e2847108963a6c50e802b009a381c71a8755010e08940af8e57215a3a0a15acdcd1b5a3af47568559086214540b9816f02ea0ad471f81c508e2112c5858c55143a00ac02681e71c0e046466d42b58ab20164218802f02ea05c41158fbb010e161476987550aae1d7c2bb8de7208203dc15a8e568ab3118474d403f80fe078c42b8ebd1b5a37340ba817307ee00fc0e3802b005a3a6c2db8e3f009a381c3f1817502e60fdc0e3802b005a373475e85b71c7e156474147e382be38922dbc4370b6e1f8a968c6690cb9215e0008599007e143c28992e9047e002480390dd09be4b4442b52ff9d3210dc75d52e98002191474752af8a1e4a962aa924382de05c40dc421b8c8a36d201fc21b262e000410d863f248600fc6cf821b00fe0e241c182bb1b620a746d48d950a2a11c46d2846117aa17b46505243807e086c000859900fe144c10e93511b46431c80384b6807f000410d859900fe00fc10e82251c9a401c72a403f80fe086c000803f1b7e015c9218ec5010e1d4c3ef810d0c7e3742946c087255e0432921c03f1b9210dc6e2403f84364c5c01f523b82be38a28f5ce53086e393a0cacec1086e3a7a01fc07f0436000431f802f07ee05cc0ba8195038a00ac02691eb00ae021c3aa875324561f7c0868ec11d3e382c230803ea3d706540ba817307ee0714015804d217b37dc0af8e1125ba39520cac02f217a394c7278e2d032a16de91385b6a17b00bc02b80870eaa1d4c92787df021a390c0ca8e9e9043394c7278e2d08c209cc62a421b83c601fc6e68dad1d7a395c74d8057044a00bc2308437010e1d543a9922b0fbe10042ab882103fe086c6f350bb82e605bc0268fb6a15b4de47124fab9b7e396c72890a31bb13b6e15d93489d8b00bc01a8dc49c7b08ac7184e05a51a02da6e5c033005e36f23f1c22b03291ece02692fe8be31f7c4108de68843369c2158da483c7078c1f5c3eb1b5210d46d243eb887210ec74a43039d9a215474c421b852e4d220f1c07f0be208c40ba8171084200bc1f581e3043616ac02c8fab2542028423d847d1c86375c82080f7056a38b210dc2310b9e1454287851308fe0c0c85d805700a601547588e511bc2387c084821b066a094a3c8ce931f5638ca0f1c02f0462173c28a817502e211c422581e31d263a542d592a11f7611f474f8ddf0f6648ea0f1c02f03c63aa42d5936683c707140b9816f02ea118401b8a1d17f62c2c2d5802b03c6013466d81191c050fae2f8807f084205cc289817507ee0fac3c88e3d038a1f8a3c8c231060642ec02b80531d9a39544248de487d7000403f85f10842173c0b781710f22372c3278e050aa606e41f58e309c0b000403f85f10842372c1fb817302ea))))) (q (q (q (ReplayFast.packedGroup 6 0x367c2dc8d951b4236b41138da9085e00dc6d24091944e4d445e2407f81a2040201fc17302de00c46e58fb71b71002601f800903c6000201fc03f0172071c03f817302ea024410c821d048208e415a83f714750ad615a8e9b1c7e3ab4230803b04e6165c9488429244e100215ac5150a1e144c16782b5046a00dc3f585ab0e8e3b6423f42b59d2638cc2d58ed90b1a249210cc21907fe0ad4167c42f086a3a4a15ac3ff043202e400485c7042e0a5c048862303ee0ad474985a30b56017c04c847d269d0ad60ba81730172071c15a802b0ada0ffc03f82190012171c10b8297266e04240488515007e11c4000837d02de143c1c1851302e2118411a89270fce190411687b5100a127c2a081b907aa0fb416790dd0ac20d2413484e503ea001215ac3ff00fe086400080b9007e002431f810901220e241be8047051a0ad423082350fce1fac402874709323b646eb847d1c6d0ffe05c803f038e00242e3817302ea0fdc4a8802a856b011c15a87f5011e2f1a10cc0010172145401f81c708e2002431f810900fe02441c4817306fa05d474d846104320fdc0158047008a0a3471f8e0704e6165c3298ec88433379c74d817302ea3ab4214847d147e26246ad409180120004048863f1b99024603f80b9001202440848db70b8e4cdc01f81c71b8a00040b9816f02ea05c421a82190b42011c0f9802b07ee371c23e805f251215040dc83491b8508660e38dc5086a36dc0b981751b7a08b410c802b07ee371c23e892a843336f41168dc5008a36e46e190dd1ba616a49674091807e02e411e8dc2801300fc05c8009047a370c03f803f01722134004823d047239fc1be8389051a1454238809107fe110415a8219086a24fa220c515007e02e40e38471109a00241be838904720a3411e8e7f011a11021ffcead1c7e3b4c74d847b04e6118462f4091838e05cc0ba83f70b9a00ac04892488013213401f80b9038e01fc0b98175001215646e48ebd07fe0fdc7dc802b052e011c050822d21663b621ffc84d0ab23af4760803f1d2a372403f8ea90856428c1ff4559807e02e41c483830ab2011c2c788468ab301fc01f80b9109a002428a81c708e20e241be828d088215642e68951811e49222acc51508e2156462f8bcb0fea11846de822d1b991fd674d822d1c6515662ac87f508c2023c62a8429086a3ab23face9308f63a7a220c17302ea00ac4a889590c9e12443978966801309a422080090fe91106023935880130ad400484351b9a09cc71f4009838e0ad40b9850f0a2605d450f821907ee17340158045179209cc718800921ba48d4924844109bd2f266de8dcd1ba236e41168df2943f0ad40b98175080e24fc6de8dcd0ab208b44958bfd1313023c015493f84e6118471f8e43143e4c1a426c03f01720e241c182410b82211e42382168feb372413980a0856b24fc6e240b98fea02e210cc5150a1e144c6e3827308fd02e65e480b900fe00044c4821926c618fc15a88211db21e4c928823526b920866f3829b1cad0ad6716829b1bad08664c4838307120ae41be8bc9051a05bc10c893d112602c49498984843302e403f898907060e2415c821906fa2f24146803f0a2a05cc0ba847110420ad4213802b109a4d345ef82731c6610d471f4bdf811a2f12426c5150a1e144c42687951bed208605c807f13120e0c1c482b904320df45e4828d007e14540b9850f0a2605d423882b500562f7c9a68821088637de6fb8e5090434d3428a850f0a261e544108df7843e11fa5efc08f011a2f4a4c4c38307120ae410c8bc9017200fc03f8dc71b7e36dc6de821f053626225eac7170df126261fb817302ea21342c7802b2492024c48c484d8a2a11c4047808d17ae2f4c2478bd484332f2405c803f00fe0e240b9838302ea21343fa82b9043236fc6db8dbd043e11f414d8bd7131228ee046802a84330e0c1c487f505721454426837d17920a3405c803f00fe37dc2388bdf08c228ec10c8273011e315210cce2d0432375c2dc847d01320a6c9a74a3b82e605d40158951147609cc23e8dd69bef10a45efce331bbe393c139847d0536308a4c6c38907063b6a426c7f5109924fe1398e32909b0e245e480010a2a11c405c807f07060ae4426893f26c618fc9a6898d1cae393c2d5842f006d2f2605c803f00fe000428a838902e60e0c0ba81c5008e11c401582b50fea0ae4426893f26c618fc4c68e571bb2393c217847d00be3d624c6c5b90536377c2148de7044e00da49fc987131a118442bc47d1bbd21366df8db7108311f414d898c8feb03f401f42b587ee00fc03f8dc71d26118407e83f71ca20e241c182b91bc20a6c4c340b9807e05cc0ba80b91d520fdc15a8757838a011c01542b59ca6372401f807f07120df41c1828d014209cc10f80fd0572378c14d8bc5011a24fa05cce53007e01fc28980b9056a089c10f8ebd014239fc2c3d0c724de12ea1ffc0fd1bc50ad66e4807f000216e4032817502e203dc6f1809925e2121476081e38c823b1a05cc389070603f415c403f80fe078c01f82b5017200043228ec6852b08942dc92a081730a5476280b900fe078c01f82b50002161c247875708c2371c1ff85588eaf3a4c23d863f1d3d15662ac8dc68b0f0a5401f85871b8e10c403f81e3056a1d5c2d88dd126e604023abd2a1044a08ac6df8dbd1b86431c38593768b0f) (ReplayFast.packedGroup 6 0x1114994806700da03fc11a8e7f1bba393473e8e7b085201ea2dbc08b08e50a562c3815d043a0a542d18445012a019c035806d01fe08d46fe8e7f1bba393473e8dc31cf610a49a98e188b47057474045878b0e0574741458782ba15a473282271c9915a6035847289bb03e4004415d8a260574239806b00d2384470a8227043e38942c38e0e82bb057414ac00f008600220aec295025a08742878383070e144c239806700d601b40ae85990ad2137422286e7100e0d1c272927f06c11376096850f0a26137472a821f000915a631f859900da01ac03384410116201a239c0ff00111106287812d0a2613941c18389057239b46ed8e6b1c9639d473b85a305521314659415da69a39c40ae8e4a852b08742d081f3061249bc8f942358a2a11c4004806700da39b46ed8dc11cd239ac23e8bd28003000475f414382e605d40e38079005500060a18de9046a39040008dcf0a2a0e241be816f02ea3a74237804108823abc23e8429051e39cc0678473001e36bc11582951d0a4a8472c85ab0b6a3b4476e823f21b9110611a8e411d3a165c020851508de050c6f480011b9e11cc6d7843700a61104847455f82de05c4309447387120df40b7817500860a3c0674441843a08d47208221045e396476885691d090a162cb80410f1e4a4211ac0011b9e05cc0ba81c5009608d472c8285088200ac74e83f71d5e01942dc8e7308e603e46d78035044a4102239c0011b9e05d40258173088239cc0e2802b07ee3abc11a8e5907120e0c6f482b9108111062208e2708e639ca220c4411d5e0a1411a8e59025a050c6f4807b1ce511ce2208eaf050a08d472c806f00d237a46d7822502f101ee1c4838301a211f414d807b0572022c651444180a20a1411a8e590002373c025851502de05d403680731b5e37a474e846f006a033c1348e73053608943db8086850b2f14142806d08810a160008dcf009607140b9817508e600aa11ac235050a36bc035875708e70fdc220ce9d08523aba142c55f046b08d4038806b00f201d46f48e2726aa39cc1428daf1d0a431c0af8e08850b36bc76882311d5e11f42258bfc846b00046e7804b038a05cc0ba802b07ee3abc0a18de908fa289411a82390476112a11ac17502e607140008dcf009600ac1fb8eaf1bd211f407f8e8521ba0a1411a870b089508d61fb8eaf0a1e144c2728e27098a296a0a1c00101f6373a000c0a7129e37a45ef8be5088236bc00082251ce500062db84411b5e253c6f480a7046a3b44000802f00ae021c3a992950fbe1d540df8515014e11cc0b7817100e601bc7578e271d0a0fc42dc8e3b082a09140a28143167a2a1c055873c846b11046d7802f00ae021c3aa922b046a3a725f2ce5900e200222dbce410b6e3a725efc441178b157c6d745b7888236bc01785b71ce511064a78de9014e11023abc17302ea1d5a4a7c0a7129e36bc5e2847d1d5e01b40004bc5978a39640688515014e11cc1c4837d02de0e0c1498e7305720a6c5688cab0162308a5e9c4610852022c6ad4bc5929e36bc053806b0001253e06880a70c6115a638585c10a1e144c03c90dd249248d421f84de8abf10dc74e41fd855216cc2409044827f06fc3b287df03fe07f406f855f027e1cda23fc221087616b42b4444f8a660642220c06700010ad603993488433086423f800900ce00dc037807100e605bc1c1838702e20ad4213894f088206e215ac47f04320024038807300ce00dc03780d1056a113c5e24bc99cda3b040868e52978b05bc287817103722cee2798554889f05bc0b88645089e154c0dc4a3b8c8a24fa50fc989044a394c23d8e50931339b423d8e6a927f39e41128e60924b051450f42b58a1e0e241c182bb070e144c0b889250b3219144038713068e139449f82b512a226245b08c87194a4bbc50fc6911c5526260b8862d1a662e7c6b08d0d0592051470a49519cea089472d493f97a62cec5fe8c0317ca2ffc31691e8924b0e241c182bb02de05c41ff8bd316762a945f68bfd075e0e44429c7ed109b48041ed484797fa2f4c06e8b3a9087379c2178de08feb127c2d1c48108fa3ac22c7c6df09f1127e28a850f0a26378c929847b1bc111fe004847f00d6040223fc101001201b4034838904320e0c15f850f0a2605c423f84dd248615042aa86450e66127c1b193630b1e2cd45ec81391c45163e289934d24de0c2425c447f801201a410c8383070e490c04584418aa6193c2cc86e7100e0d1c1b0421987120e0c2fa863f0c820024028821908fe0404921806900d601b404585410572127c2c784410b46379c75e88211d5a194e23e8bd68b4705c42d18de31baa37842178d648b4705c42d18559059e359470f45a39ca63aa474a842b1e79110628785130881163e289934d24de42ec25d4559885e214a24fce711bb639b47258e6b08fa10bc942447f8c824aba10cc6410a1e4a9400486410bea0862220c4e509de170c1b0841f0c790ffe1ff8e4b0462395a1ffc225045239c215acca91a760b2472581f91a2508660378071003a007c1be8383070e1be436f836306c24bb42e1834683c714cc86891fd250102468608dcc806f00240078da100fe365c038803706fa0e240f1829300a236bc6ca82791086367c6d08389070636c415d829d0122087405c41e3843600da05cc29d26c2043201bc00900fe365c0398da700e2)) (q (ReplayFast.packedGroup 6 0x48ac128830b25f23b52168c2b100aa395c02b803f1ce23a6c01a807b000205bc0ba82d1001e01cc15b8de7010e38fc3aa8753051648ac3ef80cf10de117490e42d187ee0ac401f817302ea0b4471f8303838a012c01542d180aa0ac472b807b00ae3a6c01a80870eaa48ac2cb881a80ab0ac401f817106060fdc0a182d11d06015485642d1856200fc74d830307ee050c0258e3f0b2e0b42181ce9b006a01ec000816f02ea3ab402c83031c7e0a2c02580cf08ba021c75e87552456100407d85571bce11f495043039d36165c02c82d1806a01ec84742b79d36165c01a807b02de05d404382850eaa09a4915904b019d0ac615b82b1006a3a52158c2b71d2a0adc2c3807b05620c0c02880731cda0b44729430385620adc72980571cda01ec2d6904105a3378c100882a856301ec2c3858b056e0ac42c592a900f2021c168884910aa3b02168c0531bc50ade2c3803f00f60c2415b800f0092012c182841106762124201858b2552215439d85db1c8616a435f8ee11d0e0cdc963829706061f9c3f587b50e8e0b440ed83d524990c0e42a92f91dbe1b3c181440382e24dea19dc04b00920fdc03d8001067638cc7008ddf0b1a014c043875525d6493c41f81db0bae0bcc2d485a71d423a8c20a8e9e867701ec20181710fd648ac3ad883b010e1cec02980550b5237546f6833b25b510562fa86590b3e4ac2208c03f061201ec7348a1901f6376c029908e860b0adc00783090b0e01ec182808700ae015470888371ca90c1601f82b700960054184858700f64bac41f8411060a015c23f4305a5d620fc3aa922b07ee01ec0008e4f060a17d42e292f90e7639742d4859f1cbe19642c144119c6638b42c585ad0bad0ade184858707ee01ec0b981750286104422e82b70b46021c3aa875324561f7c20a928f1c66393c0e2882b005601cc6ef45a382e605d402880570056071471642b7807e0c24208858707ee050c03d85a308ba01ec3aa92eb245620fc94782b71c9d10462c383f702860c2401f807b02de05d406782690822205c3c992eb0b47021c02b805301f63762208c00102ea05bc067828b07ee050c03d8e2f1c5a015c2d680870ea64bac3ef883f1056104439d85a28613161c1fb803f00fa00040168035006600c40a183088b47377c14b82b4861338cc70085a102ba0a2c0fa830904a1161e01f807b0002161c016803500621e4470085a1051607d41848e7a8b0f168c2c3807b1d52016404387552456184c22e85d31d29184e03d8059010e1d54927800102de05d406782690516205c05045a380f6168c3aa808700b2182602980fb1bc1168e915840300f63a4c2d592a101f6215a2c3c04b00f605c42c38755010e016402b80551ca2387c9bc8e7c8b0f01ec41a8790882b1174736928f1cd10ffe13480ce8123015c007802d208100fe03d800907fe18c4038803f0b0e02446df8e511cb63eec729409180f600243188071007e0ffc2c380911d8a16b4004805100f6021c3a987df0822105414e8e6b13124a8220ac00900a201ec2d680870ea61f7c408831f252a0e0c037850f1d6238a4766881f082a3b8425f8e870dae1ae42af8712812300240288e711b9a395c769802f251900fe00085f5001218c4037807107fe01442d1809101de00fa048c0090c6201c41ff801d003e01f403d800102de18242c185a10c2a112c2c3824f01222a945e380b117f5168e03d85c30b463ab46e38e511c3e3aa475a802f0876080497945a380f6184c017878f0b46395c712881f1dad1e3e2d28433010e1d4c9759295107e176c39d88191c2238844288e2a8c2737346dd8dbf1ba610cc40f403f8012003c309802f007e370a309c07b001201441ff863100e201bc00086411d6e184c2d18e5726b638923abd0471c75184e2b880010c8217d4004805100f6143c1c184330b56021c975883f0c7a175c38885890cb23b8a305c6411bdd174e2c584008b0f161c21985a388623af22c3cead08763aa225ccdd71e86390a20dc48525410ffe004807d04290c1672b8e5b10aa393a10ac073020101ee000821d042a01ec20d85a102ba0024007821903e60c241ff8075060a08c43f18e06860b085403d83ff043a106c0ae800900ea0c1220dc41b1ce208bc717441b846208ac71f407b842a01ec10e80371b4236b40ae822d1b390c1610a821d1c2a39c41178e2f0b420574004800f0ba6057c6fc42199d0608c47324215843a161c0ae800900f600dc10a85a300e2040210ac215043a16642c3815d0012003c0f9805100f600dc28783830c7e1b5440386450ad2254410c84270e260d2435c841b143e0c141128dc11cd639b47ac8e68860b36fc7298e511eb2393a10ac21500f608742c3815d006e002403a807700de18fc04289510012014425c82251b82376c1548099060a39aa25ccfab1c95085610e858702ba01ec01b82150b82168c25c855f127d12e610a85c10b0e08742cc815d0012003c0f9807b006e168c18590c70a2612e22d1ce4d044a399210ac587043a0574004800f144e16640f9801f00f600dc1c183870b460d0451d8389070601c410a863f057d168e0e28599070e144c185865d0c150576025815c8b0f01ec10d85870c8a391a2c3c22b03b115a61c4838324b2432486e42958d620d1a0aec5a1051607c203dc07b00d211ca03dc587052a15a40ae821d0b46) (q (ReplayFast.packedGroup 6 0x40ea0adc39f1f520c520a1c6210df504361e8863b0e1d03e626087ce81231a6c995408787a6311a030c04b051607d202bc59f03d501562de86d30bdd00de0b98175060500d696481fe800719d437c4001800600046d5803500ce137201ac38307120004239806b05720224036807b1d5639bc6f28e550536194c75d40339d563a642148eba80030004019806d08e50006001807b006a109c0198da5087e36b41fb8055028600dc0248d99000237cc6d8400180063b2c00040559b4a10fc6d68da1084e367c2d681410e76365c41c80730fbe01542e282b5246a0a5c26a81ff00c2366a02ac073131900d6001803701f6000c000803300aa36b46d492dd1b3636841fb838907060e1c6cb863f1b620afc240829f0f2a056c03c8db3068e00d46cf405587d6000c01b8033000201546d680fb0562365c6d48da107ee0e241c181431b3e0ae414d863f1b6212046514055800600dc6d28da100660fdc03d80550286367c07d81411b2d01562c5800f012220ec42a85d71b6216a495684d31b6500ce043800300ae00cc2108da50b16369c2d5807b1b523ecc41d8839252a0154048d22b0b1600b440d4055800600dc048805100aa104a048c09100ab11f402a4087810e11ca048c17302ea2884512802a810f00cc02b807b07120e0c0b8806b00ce0ae40488ea91bc20b3c043409180f6015c019809100d6019c28785150002144c07c8de31bb210bc143860b24a503e603d805700660e0c035838900ce0ae40b88087085610bc74a4091870601ac1c48067057205c47358e6d1bb610bc043c089108d00ce0198ead000636b4738807b07120e0c75e847300d6019c04388430572208423e808917ad015e2db8056810f01ac0338e5702f2379a02bc0330895015607d8d968067000c0008033088a086a01fc0410b2e4a42019c00300f600041c4850f07060e1c28986450c7e1c4c01985c10b7a178c15d803f001200dc033806909ca0d1c02a93630882385202ac171166a2f745ec8925179d00fe01985c1000218fc001807b00a900ce000863f0c8a000c03d803300ae263401f8e6b1cda39d47258e691bb60194214862e807f00fc00440579b6a00241c4838301f2090415f82168067000431f800300f60e241c1803300aa01ac0388da11b4e36a46d88da51b2e0afc3fa8429053e328a02ac03f01fe368201fc0ff1b4e36a46d88da51b3e10a41434033800218fc1c1850f0c8a1c4c2cc800300f600dc033806b046a4d8c1c1806b0712019c15c8069011217bc5ee86d30dce05c41c1838905722cd41be8387067a0fb49218bcf09de24945ec40038006024403e8033042a0022019c0fb000200fc31f8003084e00fc84f83f700aa050c0ec936307060e2415c8003084e0e1c8f592ff032a056c1a38033086e377c70e8ea3090200d61928c8a806739fc2af8ec68007000c02a803f00f600041848035006608ec71b8e930c120432019c003006a0c24000803f0066125c0ae4033806a000c728805703b2000401f807b1c6e00cc04387530fbe0ada086c033010e1d54915816f02ea0a141689094806b0c2407d83f700aa050c01a805700a6376201ac3f700aa050c0ec817502e600d401581c5061200fc000807b0c7e043201ac309007e00041fb80550286076403d816f02ea0144039863f021a05741458245019e117473d803503dd043619d810d1d2a2f2401a8200867705bc0ba8e431d3e00cc142808704d21d54067922b212d04360b78175067609a4067845d068a04343cd879d100a4bac24c8087090200d46ef43459c5a393c019908d21290cee05c8e2d050a393a184c07d0012085403d81d9000600240288001007e01f46e3802f010e1d4c3ef810100e2394415bc10d0689000e01f82b7005e00c40018dcb1b72431c6e14003800200fc15b8033006a000c0ec8309014203ec6ef847d097a382a184c001007e0adc01a81d900f608ec74a8e4f02f203ec6ef42b786120cec02c840703b2015401f807b00020adc11d80fb010e1d4c94a84b907fe127c3fa8f431d810ffe02c807b010e1d54915816f02ea4a8420085b104d2033c22e90951d3d08ee11d815c856f03ec1ff84072542127c3fa82b71ca50ffe2d885b91cb50cee02c807b010e1d4c3ef8009007e01f4000863f020201c40378bc9207a4a543ef80591cb638a42dc875685a311741ff405580aa076600081d9007d0156007802d007e01ec1c4838300aa0b442e0830901220cec15f8217047e39f47438ddd0b62106a200c7550ea6493c94a84130aae16c49488e428677003c19bc0fb00110c2601f863f00010b461688055000200fc03d863f001e393c728842d005a396c4c685b108363762182c50f07061c6c38942d180aa000401f807b012218fc0fb802d001e263415b8de11bc60a1c6f542b780ae07dc04387530fbe4a540868bc91f5e3ac2048c091085a10dc7544091a1863a4a02ac00f007e015499192ff00ae00b403d8001010e1d4c3ef810d0c7e3b3202ac03f00aa02447408513001e0004287823f0e1618fc2b484df24650ac600787948123003c9914055807e003c0048049217900fe03e803f07d600fc74d84371d7900fe03d82b11ce23a6c01a80551cae0b44756803f0b72015c04380910be21d4a01fc2b100aa395c02b803f1d3600d403e807b00020adc0438e3f0eaa16840ae828b03ea) (ReplayFast.packedGroup 6 0x4f46f44e2989d64bd2713c6ed0d121c0a711cde10fa938861d983da9c3f185c37a4e1d8faa21c484340e587e20392708c3ad076634ba707c13902c5382e3bc817c9bd709346f582509c13196435b4e078c0248ba701c61d1c0319cc37a4df987820d3c1f64df78cea1bd25ffc3cb17fd10563de87a485db0bb413e4199840a0662072c06501ca10526f6cded03ad37ce32f8c469bdf1fb46354ded870a0c0a6cbcd970ef537ae02392689bd30ee434892c105a109ae13583749bbf16846ef4de7841e0ae26f2c2e30715378e2ce81f28cd719ac95e4de1a3fe113a6efc04703e537768ff887110360e143d74ddb8b3a0a426ecd21526320f5a3d7c3bf0f5d16161db85849baf1dec3de82f4865704f465c4145828a14b419590cb031d37563de87849ba7095417f4dd187860fb26e7c293051e37360258fa49b97012c02483129b271c6440b4d8d9b1a364c3468d8e9b1b1a243488d8c9b93249499384008fc71f8c3ea4dc7871e09fa6e2c87121c12f663bb887117b21c126e1c3a3002e4bb418b804d0629370629983bf031d14461d1867f0df9113e1df844e88eb11d428884ba8eab1d540b34dbf87b648044924dbd814e36f2161c25505852ee609e8137177136f608981869b77188c06882bc9b7313643c245cba4821c3c29c85cb0d7536de2e582509b6b20843834db38392071c15d4db1a27a427413d8f689b5f432c1934dada4160efc29990029b57310c63b81e318e936a610482bc9b4f1a44384414d895213a425a4147829a051c0154da5857e0ae42e3933697ab0e8c33b8bd49b4705bc8b58bcf0bea4a1a6d0c6770e2e49ea435c68d10d5367e25484ba9b3b17f42634d9b871e0f7235ec67f0d7936663c28d9789b2058a6caca47149600aa40dc533077e47fc438881a9acb0f348e7459385ba164a3adc3150b421d6a0b0c78509b205826b0c87b0e11356e126825300d648fa645cfcb04f63e9a62bc6170df9315643d878904011f8e438830885031f8c1404bfd877a2ff2381c3b510e21f0c38182fe988f13ac9014c038a76068a20dc45f08352ffe29d815103452ff64158c6a97f70f8443d4bed878e2f9639283ec97bf1f8c13e4217842e0d025eec59f0b36191a5ecc52f1a912f5e20c84e0978f14f4906430fa4260f6a11dc52d047508be1878168845308a485390af1e0d08a65e38229045e4222033c06700d60ae25e9c39f05220c440c34bcfa63e4a1c29e85c310712f267849107044242aa5e3cee904463bca33ec39f0cfa187c37b470b8e161e1240fc3bf0a66207c90542198432368a5e2c42b1e3d2cd616e833c9477178c2c142178b9601c410b4a278a5a0efc1688145103d28861de9086943f1f0c3bb4a198d061c224c6c06b266d2626129824d00d64b1a109c06b0425254634f931e8c2b0f3c90344dd8c2a13724a7d0e9057924fe09b832a924b14cc940487d875a0f6a437c67710db1ca493d485f8e0a215e2978bb290ab141c382485184ba213e1d186190dfa0c2c14748498e0a14bc635484787220e3c5604843a1ce00023fac6190e5205e2381c7f50e0521060ef8290907f186c1484839a41a002a41bc6170df520d631186830b6d20ae2978ff49043168c43e481fa3fa063a40dc309054e063a40cc5eb0c911d1e0e58746902f18ec94347afa4161ebc227481188ce45d2402c26107151cee0b691ff0f561cec17f47f586e60a8c19442df82e60b7c90347e7a4c61f8e3d4877c824701d410b411d823a048c01547cd8762213410046bd87421af23dbd20103211ed61cf838506020a323cbc13d02c51e4609e906a8f1f0e141bd83890dcd1dc6693813917111976170865c8eb70c5418b804d03e11d5e4b189670b051d563b987dc8ea71a74933474785be00aa156c7ed07760ab239dc2ab0642062a0aec15d06351c2e26c81668b571abc2d546e7a4363d441c546d787620eb45c446d38096289a34cc3af0d311b3e90983de8d471dd44344699875a323a329c2e1071518be1fb84468c270e2c90d82610b050bf61cf82fc8c1721349404609a4020f5a2f8c02102b1176e3ba88148baf04b419540a38146099a17ec28f05fa0e2a2e9c6230b6f14f41e987148b63049c0c345ab8d52160a2d1c74f07b5164e1e5838a8b0f08341264585828a14b40c745698e9e0f7a237c51108dd157e13181d68a2b1a64351858289bb0e7c0f484bd84ba0a3a25cc6350c72160a253c22b0b09127e032886c892f1bb442741fd80ba07f223fc3970f2d11ce1c9912e828310d40a0446d892211b222ec52d267111061ca8fbc887f0174437442187ea1f3212dc3f5094d07060e0825a88030e5c20043098a660c22168c3b905a105e61d181788837010484a441580ca164a030c5a100c104ce1238132882701e442f4411877e47fc43885330612063c341812d09bd100e8db827c8803147499943ff8a3a300499943eb8a3a0f6c9099332868b146c1ca85470ffe4c3a19dc125030d0c261df87048607081496642d18a56315a167c52b07661a1c91e83de856f14dc1e68710856b14942a342b18e4a49ca143c1370a990a16290851b0a8d08ee938818e846b21c438387030a0e0c8c17f421b870208561bb828e840314b409c818e83ff151c0f7c7710e09075e1e481d683b313f427d83b30d0e437c3824195a4ee15220bcc6770ded027615d82bf013a)))) (q (q (ReplayFast.packedGroup 6 0x16d48cf842b23a116d62178429235516b62da85ac920304dc09e8900a1970e645f640078082001a85ad305082d3ade1fb8eb71e323c842148f269d6f0fdc75b8431086e466275bc3f7233e10b48dc4ea58a4e0edc75040339d4a0fdc1fc83fb006643dc2a9854f08523adc28b403387ee00cc1fb90cb21693a961fb83f907f63a9485a85510066145a752c5530a9e3a94906515584e600fa897d1c3049246025e2c439178944ae014801f002e009424784931b2943fe8ff88710fda20ac483853d150543de2a9854f1d8e4832874c5e9088d439e1fb935ea1a3154c8d450c989d243242a350cb8aa24832864c5230a42296a863c53724193ba607f8f89014209cc8ac433186624c0a770cee91dc1430e13c80b8a183297448180dd132942b60bb81b897f72fec41549378bd2178449b85828c5f17a431749d7837e0392418ca310d12275a21fd275215900fe2dc821f087e20c401f50bd84ea4a4201ac05d044e0a6c01a4f5d84ea3d722d6c063098a105a01ac5ad0069358629983bd0fda18b43c48d60a177186c3264dcd874643da3cdc1371b324a02003c597000d0c2e1858dcc8ec310fc2bb87610f3542d68e591b308524762857c0c908ed42b62dc92b4a14f01040ee50979042438284ac5251d364382847c1cf2139423625a904b8a1615520f7c52503dd411e9808554a08b0e7437b5041826e0edc74f503d89ce480a81dc441264e08026f4c2d71bd1388e71183dea00709342de91949feb0ecc7e5c5490b47168c4174fc18c2e3ea27dec6170e321bd2713ce2707b53eee1ce8731106d389e73f87dc8e5b1cb47134fb987a21c3a7dbc1cf01413ece2df841c9f5f152c7d5d2771c413ea63948df69f4f0efc8434fa5871a0f6a7c6c0dd20093d6629085469ea30ef40ff4ee99dd210e421991469b470ea46d1455980be15620a0c227028119ce1d386729e871b2c95f482b877a20aa784c395261d0e261c480010c020df4149409d9b66027211ac3b90469100e1c98402827f016c09f4edd8772321275ac3911e110b9e0b982e69d673acc75a44d58a4a3b742a3407789aa01da79ec3b3075e0eb46484f2f9e3210d47974e999d2a3f047f9829d1f913a5674c8e9521fd3ce62d881b89e3f0e5c0c04f0d871e2082785c3770681006600c800f019d30e62008c389e130c3c0c04f079e06088487e4f018a4a149c2908bbc9dff0ec4100407780ee108a750cea10a913bce1df84969ddf3c2c2158f0c9dd3453421691549dc745e421691829dc33c1c77f842b1e013a6e74d887a83df07bc2a44edf8a4a0ad41d98edda16a208a76dc52521c13b5e29283b324f13b562a58ed3a4ee0f7a768c21f04563bda762c1c51d893ab61d984968b630e842d842e185c23ab2766c439233d164e0b8859287d70e5c1f54ecb8c321442764c39103013b160e4828e9d8718040004ec1877e4dfa59acb3522b93afe13a82731f193af69008d9a87ff0e5c16583fe9d770e8c97686fc83ff14940ff4eb5a14a43fc1108f049d673acc77c821f1ddd3ace115822521253aa60e28ea89d6316145004eaf818a00aa085c5a102153ab633892bc9d571a0418d4613873e184a408c811231131466a18c5108022c1a754c1c704953a8e3bc84009d431e040c74e9f8a4e4adc0c747b787621eda59acf6b08ce4522037c06f00e22cd274ed1ff2501324e0c2810097a332745e885d119253a6e3e985489d330a7c14d912a9d2b0aa48b24e939eda09ec8524e878a4e0ec4742c5490f020642194c3ad06513a0e29383b125713a0682d8f0502be405273fc7d30a9539f62e7864a9cf70b1c89c4e798a42131a2f8c0190be139de2be85730d751ebe43891ff04ba0f243d7418b877605b40c54e758802484c6cd4e0787660ec45e04dd58b0a33ca03dce0700f536be93e86f882c30b5c08c8dd51b5e08840b04dd585ae0e5408c89251baa0bd26d7c3bf026e36ba739c1391b320802738c7b9072a046417c8e6f8cbe1be26d7cdaf1249062e8ff87c305fe062c1508326977312a4208432d87160cb415c483982de20e23b8cbb90ee105661e98951058205626ecc3ad1bb115ae0f9801b0ad60ba2736c5390e2539ae0e58027003a05541a346738c3e19cc37b4145876e051219dcf390d8d03361d280cd0675369e1dc8da69cd314ec97a45dd8792377223ac5dd23be4b4c16984749ccb17748ef86f682c30ee4299813702c2063a730c6a502a938ae1ce83c11c55389e1ce800290ab0aa48834813871a0be2181c2e306051c0e43886ed10aa1c0a283c8711c4e141c4094e5f8d061b0a72ec9250d121e143e3893e9cb70edc1df8d2e9cb3095c1c98740927f0b5c49f4e5780fa059a181c353060531561df8c55210d395667d8cf903c63322729c7a70e820bbc13f4143874e050a367c6cf0881394616b83ad10fa4c641944e4f874e0e2a725c1f3052128ee2f38a3a8c1f0f4c0b8921b0c1e1bea714c69d1c51183e3078bce9c8f173c03e824e9c8b14042204e4382320e540b58dd705ea140420a477f85ae1dfa6ebc3950232375c22047e38d121f8a720c11305e936fe1df8dbe9b6b0ecc6da4e3f8772369c348813d258138f616b931a9c6f3cb481a815f21010b9e173838a9c6b47fc43887ae9c670e347104da78a56369a713c2d71c4d38be18784409c5b07140e3824c9c571cb41a883ec9bd3) (ReplayFast.packedGroup 6 0x27ae13b89d98e4a4a2a13bc27711d626ae0b88bc684ef1e0413b89238e324a2a3c0c51923e627e213bc32f13b209dc2da89f521ce0d8c8c24277865e276438c89ab0ada005c3c0853904ee439c49181f30142073c26889488f0327fc291832f248e26043c087ec93b327fc4ec83f70b6a43a44fa49d983120fdc014801f09ee13ac4fa8155140a102409c90749383208c2a549998e4a0f1c158870f0a7239da4c3c5230a4e23ea495c5450ffe3c22483d0f922de087c89847818f021512457c61b1ebd0cbe8f98541126624ac51f8493143a439c0d88927117e0cbc4a988af13b206ac48388f6915f1c940d888af117e107c522896713663c240e787771bae47fc1b681ab040223da4b3c34921950cbe1e38725147e06c44578523073606ac1f688f712ce26cc784877723fe4a043f689d9130e491c12e810d0a1e0cba4b3c725035623dc1e3839b07da06c42a088bf0692241c4ec492b92661c941e385410a3212542488a2521ce06c445a81ab11f624ac1cd83ed12ce3c244db8349120e27724b3c3c707da149c3bb877b23fe136494089dd083e0d2452d89b70272256608c8162925723ec29388b5125615b4014801f002e0094067895903e2100405887770ef647fc26c928113ba107c0aa8a5b02723d247a3822b02cd24ce90189f8920f41040b048bf8a361464457481ba106416c83b8fa321463d3a3abc0c724311bde30c932c8db74a2c25dc12b097515661d386190ded13461d3903882c3156445f84d102c228341c880170052009400f91f31b2a14740bf87790fae0f6c1d783b3076226646f88a828ab31d5c93d83a909a20fdc483818701f603fc40d89330dbe1b6c80e901b1f321564810493387ee16d42248a2c903706c41d4818701f6206c3ab80170052009400f877f1b2a13441fb8a6112660d8c8738a2d091e40d2499d01d203611f47cc4907903627040d88a0d0eae45ac30c80170ada07d44b3927b0752000c25985b5145a439c499836310a3073c165909c90374a2c3abd23d0a3e0fdc39887290e32283453e8a83076637743ab87d523fe21c440d870721c2421c3448a7113d614ec1a58a61120e24cc87f819113321214240885112ce0b2c8a84757a47a37743988a0d0e322a0c1d983a90af215cc2b6857d07b60e3c3ab80c70c322f4c37e481b8766147c43890e1210e1a2453889eb0a760b745308907103643fc1e489989bbb1cc4506871915060ecc3948a7d0a3e27041c68e1d1c4229c453087d50a7643fc8ff8871120e2664383818f032204dc31180d113d64a741e483631bb937c66c989069b3305a426c87d907b5292e77f81391b310ab612b80dd05591dfe1fc80c908e1105606485b082c30584174c731245d058630c82e902c2266477089c1072a05dc0b584d10ada00a400b896703ea095c3bf834f025627ac16b83b5082a292c17c87b90f820bfc1f085011bf609cc0c14a4b87f6197c25d44159bea105417a477f8ada005c0fa89671332270426880291266073c162812b1ffd0ba617483e98e62186491742e992ce05844cc8257073a3b844e0839502d61cc47dd8bed07da292c54183ab07821004376877f13d505860b08a830e3a0f0c1748e0c86a318ec15f42e982ee3b8477183e902c22a0c0d58907138213442b68029003e005c174834f083e24cc0f98a7102aa04e46f88ffb1fee087c0e78ff912ce097419842e994c206ac4f584d1120e14c43cd416187863b844e0873105d206ac4838e0d06b60d44499816113d538361ce83ec85d329f439886ff0dda0f0c77089c1072a05dc0b584d10ae600a42be839d1e2624cc6fc89eb05d21adc77182d707721a24706838b1ba639c2789c39d1dc227040bb84d10ada00a400b8025043a07cc7dd8a4b1dde259c06781cf016204ac7a04eef8c3212f2771c029002e04aa770c73125151346089926302260fec25d81b1141a13442e7856d07ee005c33a83a909da061c06380ff12ce07d42258a2d1dde3b84929835d058e093c102899889a3134408992431382046445f80ff24b1134608984d124c538e6064818689a3044c897927102260fec25d912f09a238e478984f89c73044c276912f09d629f41fd84bb0cbe270491e81b1034a14e45068e07071a0f6c85486c889a305bc08983fb02be499c25d9271145a134436d8a2d02de0fdc1fc83fb24ca47cc530912b20ea10b483744d187ee0fe47718e390b1e1344839842d20f149c608983fb097613a4538867f138206c40d28a0d120e49be1c687cca4cf044c8974e1d87663872789c6db0dbe3c4a931c8bf023213b44e052598752061a929c1b106c53e5e1a48f96a49b031c2d85243822613b2919c399246549061d183169ddf3bbc219843922e513b61fd84eca47f197c72f4e1d871a3874710414585ae1a340a2523d82de4832909d21302fd48ee8d484671f1d48ce16e8349062d48ae1c89296929b1ffc2a548a991522874058894c9f573eac15a418d81a20632913c3b303fd4876096868309c1480e24889fea3d306cc3978029002e47a28f9c3f924c147ae1c787cca3d344bc945812aa39f05bc86351b78e4614dc2aa519587020a328b2c6e30bdd44be1fd84b6a17b164485e4eb78a6a15522dad12f22ca3adc2da824922ee10a48c2512f87ee46648b28eb7237210d489751659d6e109c00f8017012943de1398f908b6b)) (q (ReplayFast.packedGroup 6 0x315451b481b804a150429f47a3804a47a429fc1b90a7e48f239ac38f26ad0c1601a8305218d18be1e787a28c1314dc3864581872238822bec3cd0e2509de13b8160869f0f041a74579878e254a267cfcd10aa45b2253c3c3244111fe063828c87f304dc752435b9d361f22012c3e900490d3e1a49090865f0efc10040298ae615f435b83f70052007c0a984e10a7d03e69118885045a087c8864097916a232c415889680b3149453840259f7606dc0b0805909e2016401a85730ada18bc01280970bde1cd4326409788fe00948d183f7237a18bc02c80350ae615f407c824906b60d3c79589990d6e10b451b8831012d03e623f9189004b03e40db862f0c8a129c2f58059036200942da847f000200a400b83f904920d5427c812b099e38da07cc1b702c209dc1ce862f0c8a129c6fc85eb036222fc23f803507ee0fb41d58ee113d60cbc07c92e52382478c9bf848513b9129e02c862f0ada15cc39685ee804b005c01280cf11523e3a23fc601006a1cc4326444984f609cc8ae41f191962954200897080b31cc43178449002e06dc0b081b1117e009406791d9002e15b487381f1014206dc0b084270052111423f8a45025620741fb91c11f1e46a48b08f2d0b2e0164253447f84ee16042bc85730ada007c2be933711ca24dc49d92e5123d11260db816104ee11241ea80350c1218bc222881b01a21cc43268601036206ac2458ec1119629b452a847f12e1206e00b802512920402317c0350e62193a224c427036e05841fb8029002e009422481b104ee18bc39880cf01fa06ac40d8a45025644ba40dc0350ae60fdc014801f0afa1adc0a984e111b2206a4a4c1b1019d249e217843b1e2923ee05088e59da23c1a01ac03502c206cc8f9803502c247a42a7801f002e0094850920d019e0022462d08b213a08947754885a1f6088c89d444787663ad207cca4f118a25ac23f8a66806b111c01a91f30c46221445f88e51d5a03e2472c8850e620e748f988bf088e00d4311849707560efc1dc81ab07da23941a4832e81f347cc45f8447006a149431184970a920efc1de8a0501f223ac4c088d381e22ffa442d1f3247a06c44428609088e00d429291f30c46150c41180f910e214ec4b04885888e00d431187818a4a0ecc383863d9cfe21ea304c8bf03621e022adcead1de623aa223d1f3088e00d431181ab034a24cc45f8ede888f47cc22384f189e228fc24a8a2489e312442498a1c888f00d429291f304ee150431183f70916482c1df887b09aa1e2428c88d3032228fc29f847d09d2111c32191ca891723ec24888f6848713c431741f38c123bfa01ac1f304ee00d43988a1683e709dc8f98a550916090c13b91f314aa15cc2b6801f002e3b1c8b090e7127607cc91d91e10c7e477411682270142156c89341f39d8e090c13b8035142e47cc2bc857307ee005c01281b1019e03fc30c844b03e618f2121c277146e47cc52a8495006a285c398824313c603fc31f892684870fdc4428643235247042168f2c806b09dc8f98a5507ee00d4321864114c228dc4a48495110a152c07f8825105e1de43a78a7d0522090c8c39175085645fa53eca5512e20e3c20088cb034a4d5c4894a6184ee47cc52a80350c861904530851914fa152c412877921ce24ec16482cb134225c45e380a715052f1e2b680171ec2392a53ec27723e6122c52a4a6184ee29f451b90e714c129f61fb849522b64524215915094c314641fb8949088e0f7c3ee87d32191252600f8017146e12542c5c095110900d613b91f314aa00d4245c49114d900d653e827723e6295428c86230ae615b400f801723523b1c2a488230ffa45845368455091629848ee89e30b1628dc01a912721ce24ec2ad894894c309dc8f98a5514fa14642a488250ef246a431f91e114c248ec2338a83818e3b244654a7d84ee29c62918a6c94c329544b8840122d6232a502c3b30772274a07cc6ed0c46208c41288710ffa1c1c380836f076627e450289ff08aa03e42434a4587323e5a516d0ab21ea089c84d4a0d8a4a1c024a6c94d1e1127ae53688cb1396148c4954949845a0282452c0d11b590bf64528949080227e20f9c25d0ada005c1e1839b07da0a3c17e824503e5278e1fb91a9238210ac8ee496189aa482c4b049ab874643ca4b0c3b311d5254e1ce8be4924f48ec8f04917871a21f2486c51b12552406900935691b324044f1813911c9234e91e88be8eaf0e943ab488587ee2214951842b086710cc78b488587ee465c5e291ba84ef09dc442871f0db700a400b83fb0cea1b6a442c3a904ee1c7c00147b382723a7a13bc2770b0200a400f88850e32368c91e83a924f645ac29c88370cbe18640aa87b3121a23dc46988fb09223b542a582c7104e23643a48e5f02191ece1d4927b22d618643008837247a147c3d98187014e0ec448b85191d3e151c49388250ff211b2493c13914b5245e52291eb12a51ece0c287b309663e4c8779085122e04e44b0491784e6459a1a8c3d106a122761658d9a911312442a4488584ee0f542a089ab03710cbe0d58987110a24ac46f42c187a60b0213bc2770e5a09dc0d881ab130e0cbc2a0856d0052007c00b83fb004a27ac09584b707d207d47dd80a1117e033c2a28009104a48343bc853909f2439c44e8a0d122e22242008926913b26cc4a18401113928360e78f09111d) (q (ReplayFast.packedGroup 6 0x419a289c3870136009c10c81c9003a072c1c583c502a6236c09b83e720d5026e04d8002853317ac71641c185420a6c276409b85ae009c00a83870256086435f81c70392072c0e2838b0756144c2ff816b02320e546ff9001201219e414c86cb0b0213ec3ea87d710e20bfc3bc87bb0e0a1c1c0be88130d1e0a8c2f9826f01361654332885903810a6633c8de9038e04648048dff072a05ac16b83e714020a643dc8df305f10a661f383ab23fe0bfc49288e7079e066c14c897c8cf30eac33c86cb07ce284a365c3951c5d19e628d872b14fd17fe28985ff118d144e1e385128bff37a445b8675188d0a6615082991f89144e1e9872103710e6629c8e288433005400e802702e205bc1c3812b0432054c1cc851311b604dc70c4513804e00740b8821902a6071c0e28e4d1c6238646fe832505e63a2c74486cb1d1d0e660138219002a05bc1c3812b113e4dac4d14219870605c40e3801d004e072c10c43878396071433c8314866f05bc1d4921a862f15d40e3857f03960cf41a183cd0d690c064a0811911150bf629b924685bf149c29985311b150a2e3db83de84330cf4730833e82eb1a6c34a877f1f510276303809d0e26143437d837b0bfd02761bb86fa80f316ac92f40758d5a1c32038c63b0e2901be102925a80cf05cc0ba802b066e4c4201bc3c307320fb414b826904ba0b7c180807102e2144c1c3850f02de0e246e58313062e02740e281df006e01bc321806700f23d0c10c8e8b036e032c07d82b900ea139414582fd0e8e30245f58771181e123c3468e151f3638923a3c7470a32124459f904117d11d1e59e8be7154e129e09b83b70a363a7a145cc07181a304c24882fc80e30f0c1cc921b04ba0a2c8fd81e90ca601c416f804b0972027217ed065203a057c787428b80e20f0c12e83990ca60c0414583190b3e03ec0f5c2bf03d60ae2038d2090786481c12e839924220a340f380710e8e03ac6d24071873209741e1865300e203bc17e4071a58601c4253430184ba0e641e183010f6a0e241c5407980e601e415c43018786097449b91fb07320c041c58311108524de12e83c30732012416f809d0c820fb2118c2311dd52136426818e926708e44c6491f875e244e1638e74916b22d43bb48f7a4021fb2478c2c7253123ae442871091cb1ab4353858291bf0ecc843874d0b010bf612e82fc91b3097491b82fd8572486417e828c91970e4490985808e1b14e438648bf87461be245ad1ff0fd922a629b8711110a1c4a44bcf8d0fd902de13c80b6911f19fc6cf48858b861bec2fa800a842b097410a92208b8b17d42e2858290ab000c7d4837906ee49b438786370efd20c62a38523176d184e2938ea0802f005c309481d802e3aea3a3c0170e8d206e00b8dae823b005c08e4147802e051a373c0170dcd1e3e00b878e8b57005c2d5409d802e0272048c017012100de00b803683d7005c0f54057802e015a25cc0170971145600b85148f47005c9864781802e4c723bfc01725f51c9e00b92c48db7005c97645d5802e48e22dac01721b516a600b92b08b17005c93e4589802e1c9a005c0170015160e00b85828057005c01545738ae63fcc23e91c68ae711ec2408fe28adb16a42c485d48ab721c4415453f802e3aa451d44f1804e054a276d29b07b1122e72c87d687f7233446a82c5119d0fde25484e7096901be00b83c904ba0b7490482df02ea0e246e5802b00de379a182c38506f60c4a060c017017e3aba05dc017018202ea17ec0170b4207aa13bc01325b107c60f882771f12117c7bd427788c6119c8cf41f1a3a63e4423091ac833f0b2c1ef419d905647f43f64161871a3eba04bc1bd0b2e0104872405989263eba01ac39110f900ce34390e08053146c15a8025a4ee160200bc017034a009439486da804b005c0d6816104ee01640d28171004a483429d8033104620bc01488710e9e025c01a8a172456268201ac025006a27fc52d90e314cd00d6012882b0b022602019c54723e622fa014c01702e248340cf819d035a09dc0d2882f0e9e20943bc8035246e00948f982fd03e20ecc1ed8581071e223a00fc0f1079e48da00bc017003e473c13b401f802e009418281b8802f00cc01484e702c213ac01284e9037213b42a5882323fe0fec4c380350ae615b400f801707ee27fc47589f50fda4a04227898113a6034494e85ef0b150fde019802909ce0584275802509d206e4276854b105e1d3c1fd83b309160f6c1c683f711bd122e276854b105e1d3c9ab838d09160fdc4d644ed8efe13c2245c38d071e0fdc4db89c51286124c0f1854b134a1e04411862d0f5e25da1fdc033005200942738161037213a450b8a6d122628dc1d884930a9620bc3a783db071a272c1fbc12709d900a601291e902c206e44c3912f024e122c0148a1713960e343bf8a550a32090e9ab92770a8d00a6245802523d206e4897812702c2261c2da803307f60fdc4ff89f50efe27e449985190ab6151c316882321ce090c4c0841106c6177401443f7a25e049c8f4816107ee14fc3ea88230efe151c28c8e33136514fe8ff88710a9a4874870448b804a47a40dc912f024e05844c388eb1226237c1d9877f071a122c47b83db0a320652019c7a30a7e206c0b084f3006623c22d1c5a30a8d14fe012881d0f4614fc2798033145520763d1881b02c213d427980331462) (ReplayFast.packedGroup 6 0x24c4a5416585323aa403e8e2d0b9e00240e381c901fa05944a3896903261a0c0cb88cf034a222c1c8809b07560ebc15c893c832f1a0c2e78197026e04e44a2895d0d6225b419d8308832f0ec40fc41938326233c1d8819703f3059c3b691ff031e14c44aa4197838e04b409b83431289064e0d681a512c6222c014819312d9059675480fd01fe01f471681c70392072c0b2812d03f20e3c0fd81ad032e0ae4138833f02ce13643ec83df058e21f44bc4271825a109c2e781c7038a1a0c13882c7062642947b68fc904f63a5431f91628627135c27c427193361b1c351816683f70e3c0968ea9003a03f407f807d1c5a071c0e48027039605540a981d703f60cfc26b86b1070e0c4c73d8270862739ec46a41fb838a0f340fd88d5058e36c4322914483f70eac1c781fb058e09c64ce8533109907ee1d5838f0eaa0f5a0fcc165025a3aa400e80fd00fa38b410e81c70392009c0e581f902aa054c47381d712fa07ec19f83cd14261c2c6e041fb8d061ac41388a1283f3283c21380fd038e07240e28189035a06940cb8a0911420ae428d897d03f207ec0a884f91dd2124c4fd41fb81fa15d40e3857f038a1aec4e784d722723ba48858fd1092607ec94141f9838e072c19f89cf25ca284c0c9d3210b6d059675480fd01fe01f471681c7038a07e41a18165141e273c0c9813711ce06b404381a51412284c450851b25c905960e38343084e173c0e2838f0626064c1918165063213c409b82c711aa18ec15e4319838a064c0e383430aea0074470813913be14e4924930882cb07141c3816507b636643ec81130e920d5436481b30cbe227c18c811913450d5692c81b882cb04dc487868902c90c8e0e38343039206b404381a5062e13c41638315079e0ae218bc9ef13ce00a444f4315932a267401488928627071c1a181c9038a27b427882c70326266c09b82b9079e24220fccea901fa03fc71685cf038e07240e5868303f2075c19e83170d620eac1e58313062a2a14484899b1ac2298a18ac38f0137026c1ed43138d06284c473897d04e335844fd41f98d0615d42bf81c50d6e021c0fc89cf04e2239a0fcc1c503f224244f68271826e064a0fcc38f02c9064e82a903f04e63d2a0b2c6c710d21d3c43e935711c1026e85486c6801300241e0847302ca0ddc1ab83e30362026a0b2c3e308e600241e183c1078e0f141d583770aea0074013857f0d6e064c4b6890f133a05940a981c709e20d540fc893882cb243c0b68257038e072c0e282c512720d54754831300fa0f9c0898137209e40fc8348e1b02ca0c8c13884d90f49064e2bf8009078e0f042ba86b707c611cc1e183c50756071c00e8027062a0d540a9853f07f614cc2bd8919126a1a2409b905305360a740c9457b838e07142bd8689026e412410f90528af725a4162899a8a7f071c29f857b0d1224244cd81f983f204dc826457b838e441482e81f9026e235229fc8cd126a1a2409b905c89e3450c82a832521f50f9e00e84f0862b11cc0e2800906ee072c18a43e388e600241e08377039607144a283e3123a0d5418ac67f06290f8e1e083c312f20ddc0e381cb038a0b141f18357062a03e436c914487c70f041e18979058a0ddc0e581c50a7e0f9c1f183148a7f071485583e521390f9e1e089ed0afe0f1c2ba86b7078625e4162821d13de0f140e3801d004e071429f822307ce2f248a2917122d21a1c973815313be110c22284e08a7f071c88383e521f511ce00483e300120f1423983c311aa233c3da88db078223843db88cd004e00741e3890f02a615ec2ba857f1c5a14fc2f581b10d6e242440986891fa915ee1e283c111c20f1c0e383e321f615d4716905522820c948a186cd1c1111ce239857a8f6f071c0e282c503f2073c844457b80120f1c1e1899d12da1edc162893910860f8c29fc57b0afe38b407e853e90870f1c1e1899d078227bc09b8027003a0f140a983e30362204c7ce47b7878e0f044f78137004e00741e28153108511ce3da800907861edc49e83c1078625e44ba86ed02da0f1400e802702a604dc23987831b8111ce1e083c312f20b5c1c983ab0f761d04239884387c641523dbc53300120f043db872d1086268c0db81b113ce0d1444f4843804e0f0400e83c502a615fc1e385750d6e0eac42189c30d1204dc1f1906890871bb40b682d71cb239744b447b7838e0024299887507561e0c3db81909027009c00a812b038e0714011829b20120c047dd80cf211609cc7b247b781a20eac38383e7099f188c267829f053a3f0a3dac0090cbe0ddc39886f880130cdc00a8023003a07240e5839d071600247dd80ce8e8f071c0e28906844b3bc4112909a8e5703c415c4721838e07145164715a16e44f41398f7484433bf411090fa845f046411784408d1f07240e5839b1d8a3b0c1c54679874e3b12332c3c5073a486a2ffc2c710561d3494c45f3838e072c85845138d2248121c3c3b10766243a190c3ad0d950a863e688b6846b1f5c9ab419b89ea066a10cc5550c2e43520e0ceb1139d066e3958015004e15542858675253e4aea04dc219243617cc04d83870a26269c44c83d3138e0f3c4ba839102d6065c0cd86ed038e08d409e89b909d60eb48858fd10642070211ac6ed075a071c8278f9d05360a8415483d7046a1f522f9c3870136144c013801d02a6236c09b81b909ea)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6e4018865f046a1cbc1d88027003a05540dc8023079a0f2407b82c707ae1f548ff8eff0fda295a07bc99d18aa263a011c6bf0aea071c2bf81cb038a0d1c34186b50a6e1c4c01182c701ee3bfc09c878509b21d240b38e470d8903de31d898e80470ec400e81c500460f5c3ea87d723fe1de477f88b7137239d408c863b148205f44c780f714ae185c06e8c8a832700c40b286bf0012064a0e0c159001206e40e082a08533113c6dd920a852b251446781e312d9093e479920b14a107060ac80090e5e06e2033c1590062059400481b911ce1afc2ba856f038e00540e4801d0afe072c0e2867f06ba07044be81d70792019c07e86e7049e1bc41508e6b05fa4a9a0e0c8a1134e046432f83bb03821b240e381c50b9e093c03e81690eda47fc100872f054228020e0c86123fe1fb44fd41598d7e00c432f81650012071c0e581c5035a07044508a0902b20d2c1e589a71e1204643bd84d90e92058c0b4812d00fa0d1c869824e838306b40b886bf0062059400481c7002a009c0e281c103f20f4c29e83070de21c441ae812b06720a540d180fd049e17b42c78f35210a057c81b41fd92c60b1c4ca41c18012059401881ad038203940b880150392009c0e5831706960f2c095838b0de207f44b188bb132a26f41638119203107f618c83750532151c15a852314d1070635f831f032719fc1ae40318326070401881a503fa0c6400a8027038a06b40728963137a22ec0958995023205ac1d782c704ae3ffc6fd901707ae0bbc94d41fd838200c40d2819302ca0d2c0d680e512c622ec4ca8699058e39d452383a318ad00c60e081a5038205c401883a324360eac0e581c50636044c0fc816506960c4c0c981c703fa4a2c288838f06ae0f6a018c03102ca00241ae819306320c4c0e081c7039607141e5833701ca0a641ac837506aa05445ff834701fa1a0c12785cf0a820c541d7809a86eb146c4458893118e0b1c1ef87d510e220ac458435986320f2c19b8299052a0d5428d85191f7a22aa1aacf5906a90a66412882f0ef21d3c1ed83af053225d214ac3cb038e072c0a8829486ab22dc4dc895d131e0b1c36743138382064c01881cb038a25a41c781ad034a039453c88c113360b1c1d783d70fae1de48fb8f0902260d544e141c183260704467838f006224240b2800906b206cc481833707520eac18983db06ba1f741e687d3121e0ad462b851911e50d660dc88810e5e0d643ec87490aea007401382a102aa23f446f890f0a6e155427988ed08460c048b0905f22ae10bc26286c686030b1c1804359871e0f6c1d7838706030bf446a42a189ce3ada0e0c193038e07140e082a1063249ec1d486fd0602044c9ab83578fb2191426c824f00fa05a2180c1c7038a49ec1d486fd030e03fc322824e854307041d08312838300240dc81c104b31cbc94541c183260c640138015025600240dc903d046a070415042358602292c4ae41c1a07a08d408c81c0846b1f344dc41c1949607043bc8234838340f42008a410e5e387a0c9c03102ca002400a801d004e07144a3825911ce064c50481b311420e5c0e0834b134e04ac08c903d1402055409c8ffb1fee058c1398e0b0edd0706473835d06ae044c1fb89cf140207046dc879686af072c0e2835587460c6a0c9c8e70a8206e41d4833706260d741e683c903250c4e0e581c5024e0c6a138c2a9053e43f212cca0f038e072c0e281ad034a2824450815906960f2c4d38f0902321dec26c874902d2058c03e812d049e0d1c2e786830d8d056628d8a0f02e2273c1ae92e514260e8c0fc403182ca00241ac8353033609c44a389a7139e28241c982d70062239c0d288a102d63c241f080e512fa095c1da83750dda056450940e5838e07241e7872a8063273c16b8a09076e149c09b92810f061e143c484d90f8e48a4193852702da0e4c10e81bb06aa28043d9850109fa059c0b183751cb21324018811704b20392138c16506b20c641a98271062623843e689df06ab12a427584b4862705941ac831906a6066c1898027003a054c0e383ad10fa1f543eb91ff10e20a1c46d88cf05ae0d5c46a8355027a23f41e28399121d0f1616382d7075a1bb476d8e59064a39221abc1c70646243c1ab8525129d0d5e0e381c501fa17ac1274355858e095c70b8e1305fd0c8e0e381c907a218ec15d4319871a0e3c4a04313937a279c36b8903071a04dc426853114b909c60b2835903360d4c0d28271128a25044458963075a146c365427182ca05641c781a506b2066c1a981c7038a17ac394824f01fa194432786170c460c4c18c83db04e21f5446388710a4a1c1a18cc1c703920eac15c8f3c84e30e3c1ed83eb0fae1de41384313802a00740138023117638441f58d9482b3071c00e8027038a1c5c0ac931f010e1b5407e824e85333c24449427191563c244d741fd928a222c4b683ad07221a241ed88cb0faa07ee27d8dc483f30f4c90d419791ce064e509897d033a27ea0b2cea9001205940c9809313e5064e0cb829902ca064c7548e2d043a071c0e4809301fe03f451781f9058e260c15e85f3057218ec4ea83cf1466078c47641f9838e071487d91371ed236c47e280990c7e07f489f4197853205940c98ea91c5a071c0e2809301fe03f40cb8983058e43ec6d88fc5055218fc89f4197838e07242bf82bd03ae18ec90f41939d52) (ReplayFast.packedGroup 6 0x874004803d06c2007639480148013005401181c7038a03e432180270012071c01181c501f2005400e86e12271009e0e38023057a03f4110401d852a071c01181c501f2173c00a821d0aea15bc00e80270bde08ac3228643064617cc6d9821507560f0c1e781530396088411282cb088611142708066852b071c01181c501f200542ba857f0da2190c11583231b660f2435b422b844a002614a819b04d20022112c023043a08840e381c501f215d42b785ef0886109c00a86430c8a427489e9137227e44cc89a847b0835066e19c8306807b00541f282ee806318b41564015802a0b6c00483dd128e008c01882c5033600f42c24015844a008c10e8015003a02542f48300844b008c0e381c51792008c0e38225043e08ac77d42258046071c0e282248b0b008c0e381c52172087c88743dd80620ce601182cb05290c1e011897d058a0a520cdc023052a0b2c162832312f900f6509897d01ca239c011821d06c20f240fe4031804608742ba856f038e071401e830100622f2201ec023060200f4011821d038e00740e285e926522f2201ec023043a071c00a801d038a40648558301228a2f2401e819b0d7e1b7436a874722e20bcc2ca86550cce216c9288095084e4be48a7419b8046071c0e28bc9060208742ba856f006317bc2229166804700c416d802280cf284c50780f5140100c60cd89210062039418381ad034a24644988887075e146c365891b0746019c49c83258a4a168a0fcc1192019066e0fc80318062248416d8008806323340e38307033624e41928295058e00c448c4325919a066c49c83070762071c1ee87d523fe21c414c8919033a24a20cdc307119a0ec40e386cd07ba1f548ff86c503361c5c19c8931220e24742a683250b0a45c434e892c8d8b1c6436246cd852a0b1c1918918860f07240e2838f0722245418388868d8b0f5446682db0646245448c838f058e1f348a2892d083e0d8219cc3cd06711ad63b1884a8d4b0e3c6df45f5a50248048fa4339883e1a7c4a883388a1f0e0c2878712897b02c43f38400862702641894223a31e443c11190b8867712a427384de85fb0f3c7274221838e071446282fd044107860f084bc8607193c2fa865084a31ccc75b40f58d0e0cec84340f381ea03cc0158147060509362f58251008e0932351c10500b61cda349c05b01321cfa257c2e3095d106e22f8ffd08351a3e85e8275216519e633a87291f52184430386f90dd20de42ef92bd0b05199633a886c8c2b0ea437e460f8b36166437a45cb808e3d5a2c7cbe3155e306460a8197832e3c221c4c7d50b010d4612e835082e70f2412e82b9041e0e9c1c485b502e637921c4c3a7079209741c4925d11b105d638b81750cea21520afd01f02be3c422bdc3c9070a0b940f5444988923daa2a8c617215d14fe1c68e508847019c21142198e5e0862019c525006513e60b8861489e310d45e2409d8e320272038c3d100e1135e2cb90a6898b0e043c744b58726394a23fc3b50e750cb61e4832c88e70f442e5442382e22f3a1fdc38d1bb10f9e1c68e3c87c70edc72e43c7802a370a1e2c3b7127d0e661d3860e870f14e4472871086eb14e41acc39d078e1c7447582b086af17743ea43558e3220da19cc1c71cd50cde38d88a885b70e9c16d4319819620fa14ac2950cf2186414a4307874a11fa14ac009128e008c48a82c9127a03940e5403180624d5a0fec1c7039207f20e5c009128e0c8c1c3896d119e071c0e481cb12d20a541e481fd85760ae431188a483970cdc4ae8533038e072c1838dbf109a251409686a503f90c1e183886f06310cde3e68c55060e0c644378968862f113c14f920a862b1a243814313807238149484307871e0e444454301838e1c841809107044645a2180c21f045a44b217ec1c7038a231410f822b1de90bbe347800885b71864762424f874e3bba11ad0f10e0907f61e48346833737340cd41f982e219920ddc3910a3a05fa0cbc779104a0a12037c34b00dd059627391b681ef14dc92b40318faa47fc4388298804700c433a8023036606940b2800901ee0d7419b83cd0792065c0dd890314fe07f48608e22837703dc0048023034a00c40b283a906ba0cdc1d583cd0792065c18c865f07b61f743e981bb1212243c11a85250226064c71c88f28377002401181a501ee05941ae833707560f341e4819706320f6c3ea887123fe1f5c18f81c7037607140b685270a9a064402d81f912d221fc4e18a8513361f3409786ed21c21c1c1638e5901a616bc15482db0d26422442e81d10e7907e60048023034a03dc018816507520d7419b83ab079a0f240cb831907b61f548ff8527032203443ee87d30fb21d24438865f032607e471c8113046b0f6c3ec8749038e07146cc8e470d9107e632f81c7130a093c31184cf0d921bbc73e41938a32151a0acc527250103de33f8030804700c4004802301ee25a433f8a0f071e23044e18193121206e40ac83b10aa21c6c2a987cd07b62a1453981c197721f520c9c38f035a039453c899b1e120ebc1638c0082b323044e18119141e24240dc82a1149629ca07bc6750061019e0b881f8804705940048575002a0074013815900ce07040c9834b037204ac01188cf1102236c47e81191c3a243c38d8301202a13cc809900f084623b421490108047019c0b2819306960c640e081590012)) (q (ReplayFast.packedGroup 6 0x6641f883f50a4213249148827097e070445181a71192059415a88c30a323f0445641a78a420fc41fa84c90382228c44188150e9e0f7c38c8d9307322254163888c83330fc41fa8521099220543c5816d0b0a063c1b881990a32069c451841d9f7622b20d3c1a7036215fa0d3c1b113ee0ea41aa414d816a22f405a814d034d10462948a5e829b02d42c2814c836b1b7c37286f8835f069447441a9834a24420d3c1a5120905360d88a0a816b05340db81b5071205340db8a030a5a02d450a84ed102a1e2c10083bb082102d620e8389029a0fd41f881a71406228c29581a911d20efc09c80b50401069e20e81af077e10f420e81a70272160c0c7443d883a0e2427741a7871214ac29988b9034e23fa20ec1b7083a053450881b502d60e240a68a030a560fcc1fa86ed1f8227dc28e87cf0f060cba20ec16b029a10f40db841d036a0fc428a443d871205340db8a02883b0e240a68a030dda0fd41f883f30a561a1c3ac441181ee25fa187c3bb061d0f769058481089d089645181c18356220a0ccc3f507e20f720b2c8c90b5622e20a6c14d02ca06640d681b311de229c1d8858507220f6c51487d50a6a12a420891b7146906660b2814d09ce28a42c2848882cb06b40cc814d07de0fc40e089110e46059420e919c8383175435f83890b6906660cc85d50d7e06cc2c28a590a6a139c0e091b714d506660cc8389036615ba0ccc2250722066421e80f70e4616140b28531076206241f883f313221fb406e878723fe1d2c3ea848d07ae188c16390bb0bf910f62c28a7707131cbc15041998a620ec42ea83ef07e2162c0ce838923fe21c40c8818f24160c24068812d0c46120434185810fb61fdc21e85d106761a0c4c881990b890cee29a833a844b11ac1d885d50c1246dc529858b148614d4254872f2516104411289b08c1311ac27386088bab1a742ea81ad0aa6242c15086548d3b17540d6890b0caa19e629a85888ccf19fc90b46558b0a29d2304c5851485175623581ad1f8223d42c28251148502d605a84c88b93193433481c88b131cbc2aa441d8e4610742e485d488d7162429b872308d615522c4c5890e5e06b415089110b0a29da2f9c72f0cea42322c4c46b0e5e42840d683b30366162446883eb110515d628e86ca88d7139c2ba846b14ee16140d689108adf161445c446b8be6428429b8553248e139c0a681ad0bfa1824235856f11dd18261d783b111ad17f64af858511a111ae945851d07de0fcc05884010efa1fec235848f14b226d481d88f88be706cc27388b90b0a06b444145d58c6e18222e5c5330fa115d62ba84f509ce06b42da45c58b561a244f045b5921616ac47f457589ea139c1ea857483330664497456f829a16142738a28891306b4477438387223004220430f81ba1222112c7d51c6508661c1837d044905360a685370e462cea0a6c14d035a24442b7814d214223441c783b30e5e06cc44184f30aaa14d447f88df1216373446e811907d60c3c47a80a704310fee09e83fa8b570ecc2c5459586ce21aa2c5c3f507e214ac3438d9d210d0f761ee880f099115be0db814d036b06b447441af835e06d4441414d829a162c27991b70add053627991b7029912261f883f30a6212240c8414d8b16053453544578c0218520a6c3b10b1613cc29881b311920e442ca8191031e1fb4940820101a204b44cf89f114ee14d42aa83db0fae1de497a86b302e625bc2008a53029a1bbc22b80268b2b162c0d988c9072224022c5c72f0b15070653288b311be16040e08a588b1713cc0db85550a6a14342c59261148616144fb458b89e61cbc2c4c5550a6a06dc0d985751356162445c88a324de226a2c4c533077e1bb40b683f507e614743e885890eee04e422089ba8aeb15d429986ed02da0fd41f98a03036622e42c0851d248915d629983bf0dda15d409c858903661474461458982da0fd41f985090f16063a2c2c52d1dfe160e3c2922909d915d61f885150ae915fe6e0818f076228522bac16d07ea0fcc29687cf101e13b22b7c1b7142914561c385fd1f4d13be0da88b889db0fd41f8813909910a9e0b182a70d850576288867f02b9041e16e90d706360d2c08344b987661bb412b838f09d909462778250862f47fc438831688930b74920444584ba072440c8dce8887186420dc71922d50f962208a1f24090f761f983f50f9d0e1e27e84fb0d0e131a1bac38d02320c3e187817c86b33afc22443398c2e11da19bc62d092d0c8e0268de2860f03c415e4239835a2e920edc2390b9503ce11681da801300240794301801219e20bac00902e905ce004817285df00241ac42db80120dd2156c009070d01e60048078852b00242e2422b80122392114c0091109089600483368177002405d40c180120302110c00910390856004881a823b002408e41fd801220e20a3c009028d072e00485aa8123002404841c9801212e20e3c0090a29071600487a2833700243c040f980121dfa072c0090e4d019e00486da807b00242ea402b801216d2013c0090b15008e004858880170024005401d8012160a00ac02b0013007400a80090dc6008c10e8645007a14441b1401d802a1cbc011821d038a019c0e38229001200f400e836301fe3ce40118009043a00f41b1802703920e8c2c94067804e002401e833903360f2419180e5142607f447340278046) (q (ReplayFast.packedGroup 6 0x1b2c4da40c993b6089403f86b102a20322112c22500b205942848a150286146c0d342258a1208940a140b5816a050a160c71f058102d6290841c80ff02d41b5807f11fd0dae02c80b502ca23a40a1851b0a42069a03fc0b500b2050c28d836b00fe151a1b5c059016a05944748509122220bc3a7803509de238a0b2c0590286146c0b583f507e605941f782ef0a3e3bb20b2c0b50a1206ac48840b58286149c28480590a3605942a3836b104620948ff877902fe044c05a8441250227244f881a70cfe48cc50a40b58312150c02c82db02ee02d40dc45438312142402c81430a3605dc05a816506e23a7c0dc83ef027229da1f7c3ef0e3a3a9a284c1430a4a016428d83f507e61bb40b58eec89db0e7410a44c98c224112234c0270de9109691a842500e6021a172c69f1aca142c17292d50c6e18cc07c8e0100390b9617292d088230c0430886070d421a5c00e429584c6051a0a1c0b5052a282c02c81431502160426484fb016a10445248469052a282c0a18a810faa21c48708fc114f6297c2d58689105629bc4f488d3132d132605a841114920a54505805902862a041d986cb137e131e30b85108823016428e80b502862a04376816b07ea0fcc26384110fa9131e05a81431502016414a8581141511a605a8295215a016214ac0b502862a04376805902d60fd41f98a5f0a5e3eec524851d052a14243bb878b035624143f68925088210044cb89e9137e259421ec349006d104627687d0852b02d40a18a81087a11a20a1c143016a197c0dd8a0b0a86241402c8391052a20543a783db075e364c4cb4295816a150c48281430cbe06ec505829514de131c043812d07ea0fc420884c8898f01641c880b5052a29bc0788a5f132e131c1d792de8a8702d414a8a6f0286197c0dd8585141506ee1ce871d0df1050e05a829514de01641fa83f114be14a40a18a0b05de1c7429e928b120a26fc09c81190992176c0b14143816a297c49189bf00b20e4405a829514de161408c89050a7a131c3bb87b90faa06ec17c8a4906da1c64923814307ae265c1638964898f14a41fa83f107e61ff440684c9025a021c26380d10d06174c24642958e32150c29c871106ee1c341f783f10df21bec33d866d052a46722a1c6a70d5a1c6407c86f5004e1456319809c819316dc254853d010e032426f44d38d6201c2234c1ab120910f60b683f507e61bb42e541c1822649620d7c53b038a068a0a6c1c90c9501fe29188f880b301fc28a852500b205340d783a909a623fc1df81c1148606c471c8a03024e26ec1c68fa51b6a1f543ee91ff0fa6113c2a5848114b10706376851902c906be02c81b100fe145402c81c1035e15441d985250dda0fbc1fa83f3087a15fc28c8543104620943e887f908d2180430a84b31d2d15fe2a5882f09121d3c7d289b0887b0ecc0898525087a12244d8838d1f4a36d43ea87d923fe21c426c8edb02c61a0c0968a3d0902124c2278a1b11ea13a4734443d8a3210f20d7c07f0a2a1bb402c857f035e27da2bfc55100b1070602c807f0a2a14943328583038212246cf865f0b16146452689b1071a38cc6da87d90c461d2436485cf0afd162e03f843d0a29160e1d486ed035e38e44fb41af8a3205940d7451580fe01640a680b50a2a29ba2b7c7311489145605a81b11416199453d81a5120a14543ec874909b21f548ff844f01a215bc32f86c90b9e14cc43883bf0e0e188c2bfc64b0dde193a2b7cd9f0a5b044c0b4807d1925145605a93571c660e3c4df8ecb12c913b62978a5e80ff01640a680b500fe29bc0d48a808913049c447407f80b21224276851900fe294c0d4c71922d649ec3038027021f18dc03a407f80b20ea41aa807e81931394274810e80ff01640d4805909da06c450a83a909f60ec40648e390b62044c4e4838d1f4a36643ea807d23fe01fc0c844ed80b206c4244805909da28540d288e920822744277c719083d13b60d385230a4e23e4269c1a500b112260a6805914ee122450183a9034a23fc29381a70a320d54521448983620162235c52313f910762918a58844b148c535416587ea0fcc0b685271dd9016605a88bd02ca14644568225029a22e420e88a3091222cc0728059114d107605a88bd02ca146420e4165816a22f411285250dda0fd41f9846b02ca06ac451446b816a22f4112843d8a4a069a0b2c16511050c3e75c84d31d9d089646482251106053445c85390e32491c44a88b3016a22f40a688b9087a0c3a112c8b3044a053445c80b5117a10f62488493115a03944534225829a22e405a88bd0a9622cc41187fd07a614e405a88bd07e20fcc29184870c461c64389419981da03a400a416582da3bb20a6c199027210f41128199027210f4441812d029a148425f83f507e20fcc459846b1186059404380d101e222541d781a70a3222b424483db0faa1ff4406848d106a39e2244c38d071e226c333888c834f0fd41f98547034e208c1b583690fa111ae7e08729115a4a2c28c846b113510f60d2843c88d70e340d3443d829a06640d881390a4212fc474843d0192031c47a85fd0a320e3c0d3443d8a420fbc2d888dd071a069c28c88f50752496462b84b3215e1bbc8d941a787ea0fcc2d1836f06e23bb20ccc14d07e20fd429084c92452209c2a38519034e066440a877502c6044c0e081a511e907061d48e38834f) (ReplayFast.packedGroup 6 0x7f40128719083e150431e83b100ea188c27f84a1187913fe29385f5250204dc16387871d4a317c3a584ff1f6915c60fe84ef0762149c01285410a32152441191ff050e15c438c863d083e128460e457189de149c28c8549104647fc0fe8287105e1d3c74380250a82037419387190c7a107c61f44ef83fa009427785410a961c6431e882f083e2d143a7848316b913be0fe80250d42145438c854100ea18dc1d78ed51c4e0b1c1c68391168e2a24033927a80eb145438c85390e1a01d4736422b8eba02ca0fec025045632545af85270a32152441191ff250213bc642407580ea0ddc0fe81b884571a84277802504562e4468081371d4a146c0d48afe8457009428a87190bb614642a48823104a47fc3bc85fd25022d2c2008a9122d649ec308822b0ae2009a350c0250a8218f233eca9108822dc231ec443037117f65bf87ed1a05176e2918527172515161dd86b689bf3fc4893829b22c112861c78e2686d3146c2a58823104a21c43bc8c5101d2351410dd2e51a0103a620080e90f92314a0cac401088230b2074cc3915d900960d282ad01d200940ca8cab159e148c28d8549105e1d3c3504195832a086c55d8b17034e2c7a10dc51b043635d426f8c5e84370e4428d83af0a46152493c8823058e21c44158c66832b065458b8b1f0c7a20aa0cac3af0a361b2c1b4851b0a461524411887110563b2c6744025855a03a40ca8519004a086c2918889104a20bc3bc874f09422ac456c84e5871e3882250c4010b0230a2012c5190942009455e8b2709bf0e3c1638ed6804b146448f802518d912861d785190a460594444882f0e9e48ac56282c71b35065628c82ad01d2065434f8369164e14942a4882f0e9e3e947658ae286d31b2c1b4852508b73b2c678436987223f2a10dcad1196e009629280250a91065628c82ad01d2148c22a88891046209441787790e9e086c20886190a76116c56b8ad9032a0d6c37683b31d5a42541ed8ac71592188c3418369079605445ff87d1212203ec250864b0696139426f85e5200d116e1d3853b02e23b2405383378526097c130845b24a9086e30c85190a462224417874f02ca0ebc7d2886515d63b541648aaf1082077c06180bd04360cda241c38f10f90cde07d81ae81d306940748c9515fe34f4291851b0a8a24ac4118ccf10e2248c4158d4481d3104428c853b02e20cdc64b8acb0a4611542a2892b1046209463c88710ef20e8c2008c1f0bfa327c98585db09422ffc2c980e904c2120a2fecc970a4614642a288250ef2100460f892b0cfa31e2275c6cf16110cde156851909d62c0419b8b0889d714642fe83cb02a22ffc06880ed09d6353429283bd03de151449584970da31a0c4128cd10c464244304877906961fa4200864b0c32312a275c5190a4615144958823104a1ff43bc86c5080218b427545fd8a321b3429185451256208c41288710ef2100441584eb99b23b2c62942ad87a61c6428a931f055a1ab43088468866f0ef419b441189d610447d44327871e23c2151c2a3064d176e29285db0bf91b3e5768b0706b714941ad46cd9a9635349728d0283eb047492c404d83ea013402592588ad715ac6d246c58a46410a20bc5b9082d17962cc8dda8b432ebc8208d1c889b13a401384190bca1132257c14b095d136e84f84da844f3c0c77b82271e510a3614985a1051908ae28a822b003a18dc38646c185ae046417c46b781ba1a4a358c539248d1a8e1d983ad17191a862c08cb08d3f0ecc1d78cb68cfb14ec1e987190e224a1c33e86330455065629281951c65134e29c84d28d3b18b458042fd84ba0bf234bc38d15c11a5630c8fa88d27149c742467383be47ea11bc527174d05ee1488293046e05ea084c1090c11199e16483de8cab1f546da84811bc1182616e83468bfb1c1c2ea862d193a1f246424433a54613c421991968bb70ef476e44e589ca1a0c91345d59a961f2468145d38c3218522e5c63b0ea5171634492c10f9111167848cf485770cc492e81c9057510760e5810c80c349a4030861485db1ca41d386190ab219cc3348444813b0fcc3ce40918c760274086869b0d2a024407c8e00812302447dc41d38f4e0e341d7825705da39620e8c1d103a61072171c2e3002916d628d85191631147e28f8ad286d70ecc1b5434f869e31a22d5c725248d16162938584883b0fcc20e458b98e21a2462045858a462ec22c1c5eb0dd515fe1d983ad1a5515961d983b117790c3e1d8830e8a8710943c6451f965a20ac590405980b21a8a284c0590d25025e02c8096801b0164006446b80b21d12212c0590e6d107602c85648807016440443f580b21ce21f9c0590e850fc602c873c87df0ec41d78b6686d70ebc65d434f981a073c675430f875a2e1a119d1010e090896292849108aa1fb406e862d2009069e1d9838f10560b1c8fc4165892218b47564143858e17d2064c3b1058e3af43f640b5839e08cc36091f11b7a100a03fc683025a0d3a02cc165016a050c0d380590a46032202cc22500fe016451e87191b2615644c5891f12ad069e05a8fbd044905960b2814308d60326112807f00b2050c28d816b07ea0fc41f98eed0e324a1c98f8eb90b860c3c21240b582ca01640a180b5019219fc1a289a8819301640a1851b034e02d60b281430a4627f40a1852306d6032405a436b80b2050c28d83ad0cfe)))) (q (q (ReplayFast.packedGroup 6 0x1bf20bdca9500522eba0adc3af07660ec45b641438a3200a436583eb16fa3b2c5ac40b581f607d2012c41103aa00940f78cab075e15046b9815b174e05b429381431aea1bb401481e3162e34541d4848919c20e347d28db5109a1f543eb87db0fb2188c09691ff10e20c5c3d387bb0f421d240c88edb05520a94341874102f60b5462f80b5180a063c2e786c90cbe115c25a418f8c9e192c30086ef096a4af4881820d01f1050e5d387190c7a107c62f81431a29056e0ea802503de0ab40d28d7500522c5a012c1d502b600942498ca10a82125c5ce818f033a357a0eac411004a12540ad849103de328c28c81d5173e096c2938d630516151a0eac025092a056c24881ef055a06946b180291619056e208829302b609845d3852703de32ac1d78a39084e00942a08d73031e35d40148b17091233841c68fa5109a36d43ea87d7093204d4097862b0c4e47fc43887bb100620040c88edb01a61a141f883f50236075433182fa8517208c41783170ad1098629180250526056c0f78541064a0ec40c7845b04c21224145819d184231f41c786551f490a2e6588c6701ba0b1c14541fd83fa32c2226c7190a2a08fa192c5230526056c0f78b63075e0c945d7845b034e09845a743258a8218f45a7838f0b46146c0d48a948527104428c80250922056c0f7825b0d3e0a4c5b28cb70a4e00a42d18ad1071e0984611429383de0094248815b04b61a7c28c832504c20a4c226838f09de2d42226c52507fb14642d14293976e31b42938289871e168a130c3a90c32031c2e9925905220a4c144826101261132192c69f0a320ff42b88391064915c654b84ef89aa4dfc15a829f1da5096e28c8025092207bc2a084ef16ca149c1d8863d04b6168a277c025092207bc2a087f300ea18f428a87190c6e107c93d916b047e167c31f835d009a45146ad82c9058e2f2a250c5230b45056e0d2815b03de125c58b8029055a35d224bc1a503de0ab422dc45b075e0ecc658445b8a46116c5678b1f0c5a069c55d8db51d961a5a22dc5230807146c1c885a282b7104401281ef034a0ab4248869f0a320ff4274853b056a489c41786830e9e4bd47d2815102b6348c01a8b2482b70ad4417874f00524b941ef8ad115c62bcc16482c702a22aa40ad8abc87fb1a7c28c8cb7164e247c365845b18d90e065af8f5117350cc607d818685470eec0b68925026e0b5c3c18785103e1d043e382a2861b0eec0fec0dd26fd07be0fe81ef061a34f46a28b91033a3252186c025092212540f781fd255635345c98c971a661fcc186916b0c0e0ea41df85191d3e07fc096868309d22f5c10a430d9a9a0efc28c87290d9a13549bf8e9f0a8e07fc14f82a901a2209441487a70f761e843948d4b0d0604b41d484e9091233440bd8c4b016a2fc40498c931d0107f60f781fd1a8a32541de8d3d034a18b457f82a78a36135211fc3a300ce1be20fec02503de125424885191a66069458081fd0822325c6a683bd0a4a1b341e5815117fe0d147a884d501da334434186230c9e18242f687e883fb325c6a683bd0a4a146439486cd079605445ff83450a8e3d4426a80ed0da107be1568541031f06a40dc409f8802314a012c411004a063c04f81fd03de1464244816118f907be012818f03de0ec4293809f0a923a1c413882f01a213643a78fa5047e389c1c78c1b018e4964089863102d1096e1c78c22847f122401241fd804a0ea40c781ef0762027c0fe8cc11962389c28c854b20820e3c1c68827192230a464184d90e9208fa012c0250fe507be0c7809f03fa00945b18b6d0a320ecc2928549105e1d3c7d28b5b03de1224545423f85ba031c2e992590cbe044c1868311232a0a9a0f7c58116d9063e208809f004a2d7c0fe8c9f077e4aac64a85190a92208c8ff818f025e04d441384d9104a07bc24b85af0d2625ec25f8c9d0d0a08fc63c8c97005f1fe40b685190dda115406a86250f9e096c210846b0806046c1fe8169005e1f8211fc09f004a07f464a823f09122b2a11fd2ab0a32152441287790a8210044a68c1f0ae231e204fc411013d070641188710381027e0fe8025013e0ebc11f83310702146428d8a95091205845b943819daa0c5c4e043318a32146c58f8e2709120e34674423f813e0ebc11f85250a9220bc3a78667064e208c756862d066200942928549105e1d3c7d28b7516a22cfc2c0861909422a5a198c31707bd08fe04f81fd004a08fc1d78bb71daa389c16482c720823a7c1c68c1118da3494096815b19e108fe1d785230a92208c41791ff0e9e1fb419386671f4a2d645be8b431c4e18641c88841018e2a7a04fc1fd004a027c28c8b911a8a067469e409f89de0eec01281fd2556152441191ff0fda4a0434980d11a9a07bc34184970552188c18b818f025a20a43d088250f761e9c3bc85410bfa352c2fa8cd1129a2c040b783a902f6312c05a8bf121fa44dc11e823f0662040404f864a82f70ea430c85d3018e4964149829109660e04144817b227117d669e8571189610042448b008ae318640dc85d3018e2f4a27fc215004e190430a44ef804a07f49558549104621c45cd81c190562e4a0a5c12d0296058c05d81c0868312bc05d415b8c320b7433981df06960e04130815b06821acc03344a1818e21020fec571094207f427783b1004a1504713838f0c7a3082250c57109de) (ReplayFast.packedGroup 6 0xb8c2928b7d04ea0bda171c38f0b4638841b68b7d05ee09d41ef422b80ea134c0a58b5903eb38cc5a34125805e1974185800d0cca04945c9414b87520f240b782dd020e4c940a5822101f212b4355851282970f2431c86b3057a1824077814a824b20945cc882709b21fe40a6846d014e4964296811f824a047c07580ef0029053641387490c02185432f86c90b9e1854336867b0299033628c80d508da433401d8425045501d61e4816f04ba05cc72780cd01d603bc171402f8cba199432e830b001a150401781f50c7601d20fac5d50a4e14640fa85470762149c411882f23fe1d3c9408fa509121cd461541f58a4e14640c983c90baa0ea41d8852702de208c41791ff06821d3c2a68191025a034433982dd264a041c15e83470c721aac07c8220820f05bc1d483c905ba0e2c13193250422083c110806703ea047430881068ce70ec47d28527051230da146c3c902de0e9412e80c70eae497414681ea805f003431e800d0a4e19741858519005e064c413904109b2342c2d7c3a90a5a03ac07780fb007a061a296c52d017512be1e482bd25fa083c01e40bba4b2367c257866d0cf619cc05d402f801a149c32e830b0d2e208c412882723fe21c426c9281089e37049058309026a04bc2d783411a121a1401745d5818e0b92017c9cd0a4e12fc2448cc3005e175234bc52703250d061e491ff10e238d414c837b04c6083c01e8341030d1a4e01e867b0cda03bc339c20f03920af232ec30b0fe5195e1c78ab28cab2a1c4a68b368c7b1c643584143971a2a7c5cd83ad0285027e04f8b08861706c41854631904620948ff8779250211042008c2a8b571de4309430b8e5a0c2a2c6c823104a47fc3bc928109c10c361ce8dd104ba15641278619109e373c122865086170034274851906160c3454f8a9d25ca0e743988a8f148a171c6fc8a8d15122a1c73281cf0b1a0282186c30b001a13a428c85ab073a1cc414e8a450b8e37e45758ac5155e39940e7830d014116ae29385190a8e00341e1882323fe21c471a829906f609942d587311ba23b841af8209042916ae00683c30b56208a185c00d09d21464185863107d210643bc8825106118c628c8525006e064c41287790802184c5ab873125ca29145a44613888210045a340378a4a146412e81931046209443887790882171c01b85e196de1f245bd430b801a13a428c8527061617840c98823104a47fc3bc928109c217d62b785c48bc30034274830b0a4e17d48ff85e1250214642a38519104a1de422084011dc230aa2fac5270a32208c2a345e1801a0f0c2d5d1ff10e238d414c826504221cc4276430b8a4e0f0c28c825d0326208c71a825d0b8e16ac01bc24f05ca1cc430c85590ce60c2c01b45c782e603ec17245c58882100461b45ab904620948ff8779250216862208cca8b1b124454b453988b6064a274c5390b5511ae23587ea861b12445934281880202c414042b1814e11b45db41fd861a2ebc29385a10e6229140d88ce9068a2c7a012c34515290036006802503fa32ac29184e9196214e40d882b10c6e2b3c226834518f913a60d58b630e62148c274872d195d13a60f18c89148a06c463e8345159d07f6012800d0b1a0c340d581fc861b0b6c28d84e883fb0094006858d0b8a148c0fe853903620ac431b830d152a11341a28b728b8b0b6c6ba458d804a1cb4006802503560ef43988569033a18b426a851b03622a522b4c5251ae62e9c0f18d15148a06c42b4457198fa110456741fd975e0eec0fe4569962e0d1467044e983622c7a267cac306b62ad224ac7ff07e9116e2918525176d115e5ba8f09152d10862f38650853b410457d42298a9620943bc822884e3116c1388fc7053a3efa091c5c7024508a64a6840118350036012872d004a1cc411484570a32003424a8421036206ac3988519099e2c545d290410a4e344c1a28a4519bd133e0d587310a3214941de854709aa209431187790c9a193c30c860709da170426780d126fe2d342008a92884332a4653852525ca321c52281b118f60d14566400d804a06c4006802508ae152c4128779104647fc398851903560fa427484190fda1082274c54b104a1de44118871105613a418b916089d32d442008a96801b00940d8802508ae1cc428c81ab0ad206ac2a588250ff21de441188710e620e7428c84bf0dda149477083e90df613bc300845508da433401d84e90ae205b41df83090d26184c77686570132036c097800c8ae32a2c4a68b5a89d322444a6897289c32bec2008c4489931784327441996b2100454f4229804a06c4012851908ae132424881ab0e621084292839d251613a437d860709da10642f0864f0c4608a4270812d103e2a5c1a28b748a27019c32e4421976e149c82085471a4a20945228779036233c42208b26801b108400644c98992144a2b4c49715b229144a68c828a2713a48ec44ef95a2100461144c98e62009224cc52307e90a7e8ea9159053e3fa224bcc9120822db222dd15f224a0a6c7f7445785b60092213c3b90b89059628c816482bb0e8c0ae43f58a322222192c4910d890c561ca86c080c3012c03040f38b1a03ca0eac3b903a90bb61d886a285cb0e9c91842a58fea0bb2048c71701210a4e38c82e484c31cc4264425b84ba075a037c3c900dd08361da831483df0ec442641d5827a144a0c7c3a70c32)) (q (ReplayFast.packedGroup 6 0xde14288250ef2100441188710a32125c1688037169215bc309434980023c0428c8349068a151c2968cf7104a10f43bc85f4869300047808519073a1cc41868dd125961464220840118e230cc97283491881023628c8001011a0e0422281ab16122b2c1de869d09a9111628c8f0109a611147158547104621c42a4849705a22a3a269cb0916062a4424bc3bf0f65111654c8b2d15a608945904381811a00041c081ab0e5214642228285104a1de434a928b032911161c081ab25c6146434a8547104a1de420084d287772e6c64f802f1aa50e062a082378e5a06e20a5cfa902870c043088607038d023628c8001011a050c11b81ab1612052c5814237828608dc7808547104621c41c08c5514422a2a1c0cf010a8e208c438851e82870eec29c408d8a32000404681ab25c6151c411882510e21de422081430702027c7658cd88703100428c844103560e045108c1f1d9631e21c0c1ab193220ac6a341438a32000404681ab25c6151c4118871193a35644158d4a811b14647808381011a0d142a38823104a1de422284970a5a00bc0a183e90831111643892e50a2634147708cc6811b3c0404684e91a522eec6a892810f061de4770844487033c0428c8547104a1de420083810a9a15a464f802f173515a628c83e90be915366a983e918e50e06780854d0a8e208c43883450ad231543438a21070215bc5ad45698ad230cc7708c4c8ad315041f481b88a9b3c04046854d050a208c41291ff0ef20cbc2208b990ade2dea2a6cd510e62291496584448a930a7454f453995ae2cac0178a9c8a5b34ac8208bbc811b02345e1451398aa28845ae44e9850a208c8ff887105a20cbc5c5414b82962b2a269c1ab1899133e0d58b08877706ac583435b8a46361a11bcb2d15b200bc54f414b8d0e3d42046ccc11b2200be1dd87b2801b148c11b4001882202340d2802f0002052c262808d001a17541ad863d18ce2ebc1c785270c1606a468e435b805e00041a084c5099e2d3c1ad8b82899f1494017800103c630f41c78db51c42389c3ea91ff089e120468a434198ca0e3c1a044c5875a0ec45c14341975a346c29383b10c15052e006808d00ea000401784d30296319c5d7838f06824d5a0a5c00d000202340a5838f1c420d063ec84d90b5d052e006808d00ea00040178b4f06821db43ea814b1c6630c2000c00d000208ac0464001811a0694000802f172200040178d43011a131468081e303523512262c00d000200bc04684d31a8a0d043b685ae895b03ac07780fb09590d9e1c8851b0487149c121421b8882333a046c411011907f61c78391157502f610d8d42811b00340178001017a07f41e780f1011a2ffc6018d45163e3474096851b075a00d475a87d9014e136472b810082f72c7c5d784a71a3902f6006802f000202f40fe80f117fe05ec28d8aff163a2bc455d835b871e0b063e4874d1c4105ee2928547105e1d3c0bd92e51a021604578417b905e1d3c412877918a2160458e40c382f62e4205ec00d05ca030c05e81fd079e03c40d741fd8fe600060d8872d035600bc000800d09d207f2000c1ab05821cc4000802f0ad20d6c28d8b1d152a078c578435b86b60792160c00d0e6229142928001005e15a42498025073a0b0428d922f0df22c2c3038125004d0b061df82c100010d6e1df82c189aa12049bf41e5975a4b945c14001882200020e2ca9508822dca000c02f001a13a40d58731078606c40fe8525073a37440e2851b245e2c7454a86010c0e18440f180010a962bc415d8823070a47fc0c641c58e62003401781ab078613a40fe839d1ba214942a4882323fe21c40e282c103c90716017800d09d206ac39883c3036207f42928549104621c48ff839d1ba229140e282c19c6a0a64132820883cb2eb41ad8b82838b2a544a68b72804b00945b9402f86ce00bc006808d8a7601c435686a70c76134c27482c1079e03c415e862f010e4bf43cf838506f613140e285e703ca0234129835d02523aaa110c23f0c8208821b4c5230a4a35321b3c411005e00341e780f11806053c0a481a517fe14642e58369099e12441b385131a4a0eb41f58b268a270e3c28c8faa86cf0f3c0788c03025a06945ff854d18da0d9c1c88ab5084e2b0a267c519099e0e3c29c838f0a3214947fa44cf899e2b1462283910a59133e01484ce89d716045614369801a00bc1e780f1180605240a785cb034a06ac5ff85190a260da427545cb80560b922a6cfab18d914e6713854b075a20943bc84e08a5b0eb4713451389221b3201ec03d0d2603bc93d86150c8212ba264c6391b5112b601e925886170f24959418d8e620f0c27682090c721acc1a382bd025a0632104c7311dc213b4108820906bd049631c84c8805f003401781250c7a14e20fac87d071e2d1a092c30b024a00bc32e800d095a172c417874f05da3e9437b81f510de0e3c7108b7c895b18f44118871105e1d3c1768fa5091217845be430b8616199432e430b801a0c2c0178125095a14642ed8546895b2dfc5cc882310e21f2431e8b9a824b0494017800d0a32134c2a58491056a2eda115c19b0e5218e42ef864e83eb2d6443781f4824b0494417874f104e136441287f90f7600bc32e800d04560e3c28c84d309120f7c1ed836d05c638845be8bb708da029c1398e4124b10b8e1c783db06da0f7c30086150cbe) (q (ReplayFast.packedGroup 6 0x47208fc2050752075c15e84c904ca13fa08ec1a5023a14645ac819f16860b8c01e82b124b100f608f855f007904760d28b59064e2db208dc089020f31cc08381a50ac9041e05a838f07f9022628c81070a42151c411882f23fe1d3c77f811b0112069403a8b6d0cce2d0a08dc075020e14642908547104647fc77f882f0e9e045c7d281a502b5045e0d28b7c820f031c05a810700de16c467b4089818e0d2c0ef9211060a097c08e808904164362083c36b0aca03c414640b5834a3c02037cfa50fba1f4c1fa8d86801300d401b8519000201bc00480b5165a2bec5628521075a0a2205ac391016a0a14412882f0ef21d3c43e84e0816b15fc1f58c728013000401b803500de146405a85210a8e208c412882f23fe1de43a78eff0832041c562832715b203c400483df0746164c13182dd02e20f2c99282cb155e042e1a584c91bda0f1c0a340098a3201bc05a85210a8e20bc3a78ac5064e2b6441191ff1dfe20943bc8419104e1d2426c87fd0a822bac7d2819f06de0dc42c78205060e002459386230276115424884871dda13042078409081a130c36186c702ce058c331811b0f95041e01a8037000201bc05a85190a42151c41191ff1dfe20943bc8419072217148fb818105ba044c05383a30cfe144486b831b0b260d2c8f785f90216004408080f104cd02d65968c7306b610043bc8825032501be08385191d9601bc2908547104a1de405a83ad0b422bea037c57f00dd041e7658519020e045c2908547104620948ff87791dfe05340b280f102e5059654f844116f905366418f0915b104ee599844119f9045e28c8cf7165a11043bc88250932361a083c519075e01bc29080b58a8e20bc3a78fa510ca2baa037ccf70d962cb201ac0370a320ad4417874f09ca041c01b8117006a01bc28c92270d0e125c43781a516ad01be28c82b5105e1d3c272820f0a320ad4417874f244e1a1c2754035822e041c01b800100de00d428c814d0a321394437858b244d00d628c814d09ca310401a8abe80df041c01b80010a320534037813b074205bc1d9851909aa188c05a8c25071e3eaa09dc06f0a320c9c0d28b5305160ad2037c519027605341d98519244e0ad434188250ef202b40378581157e2274555413b8a32059409d814d8fba1f4c15a413b864e31a208bcecb020f00dc0008117027614649138687092e041c34a814d1f560e3c0d28b46829b146415a882f0e9e0ecc2c0865707b5041e083802915d104ee08b851900523eac15a8ae5071e208c4178c330e9e06942ea83df16ee0c5c63f41178a4a0ecc28c838d0b45041e0d28b7a81df0e3416581cf1b8e0dcc17a400986a60814126800903ae0a546f640e98d22437a056cc2508022b4a04bcb9507f23412030cc7f121a2b4a029ca9908822dda01bc03700a608ac030408d8922351a030c037000206c40d292e30a320eec10884970a8e07045af4053806e069428c8001006e02340d892e30a8e208c8ff816f01d217540568d5917361ecc820845d0756342c06883a900a60b740839325057a18e411040538a32151c4128c53104647fc22e87b306e204e40b688270e9213643fc8cd902ce058c0298113022e496405380611a9a1154248846d0fc203543e880a10c06128c17980970d161b0a056c5190a8e208c438816f05a2125c5cc8b7f1016188c1d480ad016b0c2c0838263057a03bc05a40ad8a32125c2a388251696208c438880b210e0dbc34388270e9213643fc8b710d8e1b0c2d3865f0cc2053430a8611009a2e4c376851908aa12442368625219a1f4405080ad094a0bcc04b813b02c503a628c92e30a8e208c43891ff1aa635445ca830d25ca0a641348d05040a17740838362811b00dc0d28519000202349718547104621c41dd80e904232e5464c82251a8d03a624b8b5f14422e62046c1b1006f1464000808d006e03a439692e316122c0c269854710462c043fe88710dda146422a84910462188c10842318e5218bc1bd800284231c1c506848706de13043e840e98a321cb497182a501d20a144128779032a083e39489aa81d3146462692cb0801027e41286310b5500de0468519000200dc04f92e316122c0c58384d30a8e1a1c97283cf01e2208c4138aed10e21d244058623246e18bc183929d070a0dec108820f0d8e1b0c2e7865f0c9603e4074875b066a437493581a281d32a8c55b8add06c6477c0e7908f000a08c204fc1ab0a32150404f8b2d153e1ecc7ac829d06ca0db441287bb01d22b141ce8731148a37e4575858f039e39bc17b40e98b8e0a7204fcf010a32027c24b8547153a208c413868710e21d2438086230e621b1c2e7864e813f0f0c28c8a991656078c1df8af509aa4dfc1ce87310c46034415e82bf0422099410a4037811a1464000803702e20f3c078834925c6151c4128779088203a404f8cd904ba10f491b40e98a324b8c2a388250ef2100422088270e92208c43880f1079e05c41c0844518a206540748687210e202c16e83650c4605fc0c0862f253a044c053837b0d8e1b0c2e7865f0636192c26ec10b0201111612e92370c46202c66b843d89ba0e7c32981c8870335446698c4d25ca13741cf825d246e341492e81c8869306ac01bc08d0a8200dc0dc430d9aa22e5462692e50f5e341201bc0011e0214641a48285104a1de420080370e620c345ac85f50b19) (ReplayFast.packedGroup 6 0x2403f80a301b60e8c7ac8823104a21c43bc81ab1a8a2bfc6a180bd210e288416e8365192a13e40bf81810226029c288867f0636435c078834b09b9036e7ac88250ef2030e0d5821b15fd028e03f8009000206ac69f407f80fe002405180c30a361cb457f40c38e523d6406d8823104a47fc3bc8441251607141978ce8814701fc00480a30a362c7c58e8c551529028e03f80011e02002405180c30e6229140bd849703c9030e6a284970185036e58f84971529028e7ac88250ef2208c8ff8025065e2c7c2208ce880ff000478080091af616d458c8d3f000200245d4807f0e5a35e203fc3bf25ca0d140ff8e9f1a2e01fc6714097871a0f5a048c1191b2d01869438633102e4c7c1e981710cb2196c2ac838b04ce028c030408d8a2a18ec20e86110c1e1922038c39d00e1021e12b82c504fd019e2f583530c9e19441818611038e1bac33480571bd5014e1d1867702f20d3416e86110c0e1d6c0e38582806b37dc27b8142802f034426440098002002400b803500ce025c0d28519010e1f543ee91ff0fa612647ac8bb1050e0a4c0488052810f14640438f59104647fc77f871f03363684149869b0c6e1c3c1d58fa503ea2dba043c09107de3e946d08c33064e31fa033c035034a00d41d480170012146400080670a42151c4118827105e47fc3e187490e9e3bfc04b8087011a036c5a483270e322d7437c923f0219036e0048035019b0ea4056c5150e321bec30880790c6e0852043c3a916ae0e3c193887d16d601c45c54067875214642c2844300ce0e3c2d183ef061e01c628a8719083a184437d40678a3216142a388250ff205dc634895b16a612441d88e831d3e036c09780cd0c02106a01ac035012e005c0048519000201c42908547105e1d3c043838f064e21f403385150e32364c943931f1592027e31b86a901f211a2043c5190a42151c41191ff1dfe2a240438d931561021e2908547105e1d3c1d78fa50e324a2c55940718a322afc590838f0a46168c04383af075a2b4c0388af4806b005c04b8001001200d414288250ef220bc3a7922b0a32110420080670e32364c9458c1a806b0d9c01a809f015a10043bc88250932364c65940ad813e364c612409f872214641d7891f094231a201ac0351762161424a408784862a62038c53d01e218ec0388087057a4a743cf409780ea0022046c3ad0b2a21f203ac71909a101be1d78fa480cf0f543f940618be2021a00bc0091246005a01bc2dd024e16c435e834b02b900d654c840116a5005e01a81a5006e005c01a81b10012146400083a90e321bec308804d02ea1c641d486f90cbe1bec30885150a42151c413874900c218ec086841d0d06196400585bd06ba11cc80186c304462fda030c5150e3214842a3882323fe009c31b807902ae0d743c88074806f00d40d8800900020ea438c851524f61bec2cf8d47172a149c28c849107ea025c411841d23fe1fb464c4035802e002428c8001006a06ac03085210a8e20943bc81950a3214842a388230ffa364c38c8acb263e4a1c580862309220c9406880870bb2137a01ac5410372005c00480010a321c9401a85210a8e20943bc806702ae027c0378491011a00dc09e9080811b04e4840406f88ae410457940678af20e7428c85210a8e20943bc882323fe1c946fc8e6500de1244056845d00ce0232056c5190c262a2432a8fb71519023628c802f04522ac45638fb7154101be28c85210a8e20943bc882323fe115c017845d09de019e068863b105900d62c2803503261464411809f23fe2a640ac8af4806b161439285190a2a064c41280350ef202b431d841d17ba098201ac823104a47fc3bc8034802f005c92680171dc200243f987190ab2145498f92870b86019a029c519191a347c5c384910a89005e00b800900020fa4029806f034a175428c80c70a42151c41384d9104647fc1d2818702261e5c03ac5fd190901be02981a50a32023404b40538a32018403785210a8e20943bc8053208219f431d801e80df018428c808900dd014e6618f0915d900de547844116dd00d601a87ed00a5005e01b924d00ea00dc00487f3002e077c0834017873e164c12f83cd05ba05c44028109063619c43408017039618dc2db4109825204840a38199010d041e1cf859304be0f3416e8171100a07a40f381cb028e16dc084808680eb00dc4b38008806f00dc03a80370012000408380610a3214842a388250ef2208c8ff835101a203c422e867c820f00dc004825d073618ec3928bed1f72143c19940378012110c0048001006e02261d385150e32108a030cb0319a602344a640378a3200dc030806f8a42151c41384d9104a1de433e802f1c1e31e408c8aca80c30e6c3929038806f00dc2c28192806f208c41291ff0ef200dc5bb8f09153100de28c8037092200d201bc5270a3201843f68035964211046754009801200d401b85190002022403781070a42151c411882f23fe1d3c77f81a516b2120c5c6410798e60e3c2bf8d2b07b61f548ff8287034a2ef205ac38f071a30da037d24d00de0694176406f8a3201bc29087b30b460e3408b406f99ee02d40374089801200d401b85190002022408d81070a42151c411882f23fe1d3c77f81a516b20b741ef82cb16860d2c35e411b800200dc01a80090112146408d85210a8e208c412882f23fe1eec3fc874f1dfe))))) (q (q (q (ReplayFast.packedGroup 6 0x34c5b48b55034e2eca069c0b5009a14cc0698c271326320465e838f1c661f546da81ef23fe21c409a812f196a113c1848625090218a40f280d98d0a074405040d3839601340ce8c6b0a6605b437f8257058e0e3c19384b91c4636d40f787d50fae070c06c80d30c56189c09788710f4e0c24342818703a2371c13e8601014e185492c84b32149072e63a82c700623622033c72900cd02d60e58d57197e31dc67d80b5075e0b1c19387d704622f040d28b3102d608ea119ccbf18ee355c16383af016a33ec1198bc1064e069473187d7166208ee73a81d31afe08de053833883971c6428a80cd005e06e498f86a9039603e42104233831206e40668cbf18ee08c66ab80c91b1508a608c87970d1a14a4038c07900e21db2112c51d18c5088e6478c8107c632f2110cc0908022ab201bc0370371086e0b583b30dda0e3c2c083750faa09b417f4211871e21f4107c7d909b22562105c3ad071e0f5c0f387d682f705ec63541e782d6079a0facb1b02d607d2103cb3116520b3c59741e782320b5c0f341f59636339468c8119012e0b5c0fa419587aa0d740ca8cf283eb079c3eb41e9876632fa0e9c7791e3e05f428081d283cf1eec3bc817f02fa0bd417c850104f609bc25a41e581aa034c65a41e19baa33220efc60d0c3a072a09dc16b071e046409d41d99c2207165e08d2f05be182a0e0ce11178234bc67d8cbf02da025c08387d50a0a3a720ddcae716520fec57b41b586ba0134129419f9b1e36fc693419987620e341ed87d523fe05b40c4817b1a424a042828106832b32e46938c6f02ae1dc470d8106809b0ea48c8804c83271c641cc809f16f1061e67d819d19d905ee47b812682f32da428387d5024d05de3438f95144105ce42b90e082df1c64086800b0b7a36da0b3cd2f1b262e220b2ccfb1b262de20b0c6230c5d002e28a800b021905765988d931535056e1ab83da82b320ac690414d80622c8a0a1c77723fe37ba090c5150e3211a40138611024203e2061c0c319d9043e38c810f089904ee28e80b11e3e1dec3de83e105ae0bd41358e748253313c0588b04824f4d5c1ed83af16d104860e58f52805700ac148411d85920f6208dc66f01f1045e7338106821302c45ef8400820f0ebc16b848b064d03a63f18e32811b1c6404640dba41e0bea061c8b5080102f612e820705660b9c0154091874e187c0f04061a63e018435d407981221102038c4fd0ea1009600089230069003600089d90069000600680350012000401281a500e21c5c0d5931f0d0601e429080c3032e2bc457f813d122e4c6490a40799a2e16d458c8ce3064234fa038c035004a069429e800d0012000403880790a4202f4061ccc515c2333c1d68402817b148408382d7017a0eb448b84030faa03a458e40bd868a2bfa03cc079163100960068035001200040ab8025075206c40618717017a02b484281b520d5030e004800d000202f405680c3198a2dcc67380db09fa4102061c0c3098a49bc7d28b83175a1f5416b80e98f8621aa061cb911a0205146a140bd9a2e2ea46718d3f026e149c1c681ee804b003400080090a8208dc05e8521004a03a4061879b020f0d1457840e9998a129c57040c382322bc40a28b1c817b2c645d48ce30a4e0d12056c13d02722e0a04fc7190a2a08fc017c567005d003600683a9015a00d2006c035001a1c6428a9287013e4c7a03ccce3068a148c6b7407185de00d2006c541001a06e44b38034801b00d40048001001a2c6454a8ae124de2bfc38e8515037613b433d802f8c6e01e2006c0090002146c006802f1eb2208c41291ff0ef2110405e402f9a7e0d9c5d4400d8a3600d4004800100e2003401280c31eb200bc41287790ae1030e1a28ce2817b333c77f81c480ff14941dc8691017a13f40ff40538a36125a01ac035034a0024029803500fe19946c080011af613f45d7813901b6030c68e40db876e1a3411d40c39af600dc674926f03623512029c035034a00d4332803500fe000400480530362030c07480371d960d0406d81d9027a2e0a074c0e9175a38745b940e998aa49bc67340db944e315468d40c3972231546a1405389f635e45d481e3077e345c01b8ce300a638cc1c681610faa36d48ff8191090235ba05ec2d1027a03a203fc001001201fc6bd80351eb2208c8ff80bd1a8a3bfc0d28bae817b06c401a407f806a002403f80bd10de030c24b92270d0e06945d640c3806a02f403f800900023eac1c78ecb18c102f603f80090002199405e8f59244e20bc343874f1c66339a05ecce3071a3eaa051c74f1c6501fe004800100a6125c0d281b11721014e0d88d3e806b0024000807f00a6146c2da8b1f076600d49458ecb0e5207f458e8821006500d65708e331bd238743ee8af1163a1f4c394854b006a2c2c2498b1680a701fc004800101462c6458f8f590766489c41786870d221d3c58e8af11f4a1ca457087f500a5028e000800900fe0e441b380a31eb2209441787790f4e1d3c8fb844110fa044c0148baf19d234741d185111d9619fc16e85930c02319c224831b04aa0d2c0e6827f0596302a051c0291af501fe004800100fe13ec28d85b515fe2c7c1ce872d1dc20fa439886f9163a2b8455d865f0d0e37a41c98af10d8637e44308863154e21c43dd81cf046501fe05e80a300fe00247ac88250ef21ca494580c2817b) (ReplayFast.packedGroup 6 0x30e7198b3081771c6428a931f250e170c234409d801606e204bc3930f7647b43a0408d966210046bf407b95ee0fac68c4071803a04ec0838cac803b323c4898d18801719941d4801d00e2069463a8031188630d46278b5501d2002c63b4071803a00c40d28c75188630d46278b5502da03a40a28c7703520652026cc8f0bfe348200ec03106ba01341d4801d034a01c4046800b00f63952043ccf903c633ea03dc3a900f6002e38c863b001604342de864e80e30074018835d009a01c4046816d010e326c5fa82c5211d02360c18b96810f214409380d3022e2faa038c01d006233545f08c8116f21a641c7811d00e21f5200ec0310752069400e8087011a33ec66a8cc90d4a2de2046c0310752013400e808700f70e4c0d2808d00f606941c9808d012e2e245cb83ad10fa1a243ea887110bd025e1c983e31cb614cc68389e51b6a07bc1ed8135025e1f5469091ff10e21894314844f0612035424080d8811b07646ab408786ba1c64005816f01fa132203dcd55007b2efc6df8d2c803b00c41ae81a5003a33546648c8116f20e3c12b8327058e1f54733847f01ba33b200ec03106ba00f493d916b0cf619b4303801d0bc606d46f582130c9d00f61c980310e3201ec376803d197a2efc1518d2c80f7355c65f82c7038100f61c98031007a2e240bc8b96807b00c41f182230332341a018c0311c5606ac398839d1f760f040d88df91cca0fb401e808d010e30d45e68b5518c62b0463b807b0a3a0efc299844120761ddc63791ff012e113a043c08d0e620e741e083ed035606c46fc8fbb1c56021c5f08ae716f2339467d807b08020efc299877723fe08042278cf3012f0344196838504ca0632043c731073a0f041f68df903623eec7158393010e01ec0e7922f0df2167c303865f0cda0aec276820903920e1415e80fd11f604943278807068e04b404b811905f61f043b98162812f2c6c591848f1621021e0468731073a0f041f68df903623eec0d58e2b16822ab41108c1902321ddc1df85331ce647fc0c88c1301a248bc37c859f0c0e15ec0c6403d806206ac7dd81b1007a30d46138b5518c62b0428e8143088100f60d88fbb035600f46408ae716f2030c6724071a3fe1fb4676403d8e620e740d88fbb072600f40e7802f245e1be4300865f00e2046417d87bf0f821ea41f08401010e32b2038c1ab15aa2cc454d82c5029900f6398839d1bf206c47dd81ab17b62d04110877723fe1fb46074031812e313c66a803d17ea073c1c98031013a2c1403880af1a821004094851d0efa375c3d48373050618047d44071812e02745828cd5007a2fd4018808d1aae0f246aa81b901e22ffc6a7852b0d0e01c409681a30a1a02ec9308d4081772c1462781cf080214743bb8dd710e20db4843409d812e313c66a803d17ea073c018808d0456069402683631aaa2e5c847809d095a0ea405d8185095e3d5431a863904f208543208714813b355c62a8d4e812f00c4046809718ee00f404e822b019a06e2057c7290c2e380c2e486f4813b0ecc61a838d06c602bc0ad88d316a9025e018809d012e0336078872907923ea400186070c2215ec1bd81c70cd607aa04bc0970371027604b8031011a027467d8ae719f206e446f80f117fe33ca04ec03d06c6025c018808d037203c45ff809d0596214410382d303f1027660b8c19155a237c6094097871e00c4046803d0456069402683631c0e060c04b885102b633ea04bc15b183100c604b8cd500622c14627803d17ea073c64d82c504ae0e4c0848d411f82025c0188b05189e335401e8bf5039e326c12b83631aaa06e41e5802f1aae0ef40e58e4302a22ffc16a8217067900c604b8c4f007a326c0668d5717ea0b140d28b970062352204bc03d013a0a4c0908097184e31dc1de817a812f048404e803d024e0a4c0c38fc101de025a0c3ccfb15ce0ecc73a8fc119c9025e04b832703d103be3eb87bb0f4e1de40938221039e3ea430080ef1b8e046412b8ad482f730d46138bcd15820b241c18fc10449049e16582c717b50486332809c81a732044288bda813b02740cd803d06c608cc017c7190a2a00bc090409d807a0d8c02680cd034a02740698c35184e2d541c6817a81a7060c1c7812701a61f520c1cb4110a22de2069d1ff089e034c428811f830e3202069cbdb01ba303a04eccbf18ee08c45e0403d813a081401e80f1060e13240eb863506f6085401386410df900f60dc809d075200f4198811e816b2c14094851d030502be61a8c751c3a31ba054c6070429027603380d3037205c405a86ed043a0c7c0cd8a07189e335464d8b051aaa0ef408c81cb097e2ffc29d80d11a9214bc31684a90a2e114c415816b04ae0e4c43a88790ef21d043d6874b02fa0b64157848d015202bc21f8e3b081602720e5ccd5160a04641de83931a9e14ac3438d490c5a1c2443a8779080205f411b8d4080e3046403881628337211c1d9819b197a33e463a8b2f058e0c9c0b58e750fae35f411b81d28387029c23b419b8766211c1ed87d510e2066c5fe8c2683370ecc1ed87d70ef206e40cd8c8115aa10041ba82371959066e1d983db0faa21c484387ab07961bb40d38257058e360c0a88bff01a233b459182ab02d60e0c0fb82ff09f60b5411a40d3834a013406983530bd6161c0cd40d3816a034c64d8b97033b06746a440d3816a)) (q (ReplayFast.packedGroup 6 0xf3c17e8635057215ac05e80910b51002e0058037193635046838071160a147466a8d0700e22c14001861905ae0ed41d380751aae1bb408c839502d6375c0bf81cd0eee374c147407180061bdc0d284431aaa02d45cb40378016000c01b8cc90c3201c47d48ce515ce1474001861919920e9c67c807519f6078c46f844716f233cc05381710a760cda038c0030dee110c0438070806f000c34a8003031e197c268871900161a6403d8037071a3e943ea87d710e21eec0448315165e141c598408982b234ba03dc619018e496430a8291022601ea01ec1470345002e001803d0016326c66a8d41172e06940448b051aae352428e8bfb0881002e01e807100160ecc01b808d15ce16043ea855b19d902361d9803707663e943ea887110562c8c2ba8d70801700f4001808d075e002c0c98cfa811b000c65f808916d1002e01e807100ea002c6bf407580ea000a038c0030c32069406392590886174c5bc82910226381c03d403d831201c464d81b90006110c01e4071831202340dc86ff0762000c30c80c724b2174c14881130cbe0734038811e811b0ec407380030c32031c92c84430ba60a440898cfb00f7197c0e68071871a036c1ed4037995a2b542ba8c80801715d459840038016131c00140319f7606e2001c00b1dc2002c1d180310e52000a018c031189e002c49180371b562d5463b8c7518861a241d981a5158216043ea8871109100de0188c4f18ea002c4918c7718c600dc0d28ac10a3a237c4658c6f0226223a018c0310e5226ac005403180163b84038800b006201846ab8d411aaa01ec68383b90d1206945828bd9080101ee038800b006201846ab8d41034a2c1403d8bff01e235242008bfb193501ee0388031034a2c1400583a30b2609546a0812900c2355c6a78d550d0e0e5c20087770efa1dec43887a90e92202c5108623193603c494e8bf50d8e173c3258601050208b414140618e32027c0304071801601c4945406187464a1c087863700c101c601881a5011a0ecc03880c3071e02341d983db0faa21c40d2807b0d124384297809680e300c404683b3034a027403880f117fe02ec061cd7d07d62cba05dc3b3071e0f6c3ea87d710e21de48438d7708022ca204ec1a70766025e59183eb1ae102360d2871902e2002c1d18097011a0eac70883af0ef20b742c98cbf0fae4c9413180f107be0b2c0858c18806300c401b8d071aaa2e5c04e80b583c6355a04ec923001500f60ce8d568063002c01b8031013a1b5c03d838f07b600f40f187d715363a8c5d5409d8dae4a2c04bc7191afe0fac5984031806e025c36b838f07b600f43ea8871006221c484386ff071e002c244819e812f002c94586d7071e1c640e24071995a0fac56a4037806e002a018cb890d1205ca00ec6170e3214541aa846906ee18dc38785bd0c8d005e37a864d0cf619b40e4400b80161cb400581ab002e2d540188c43186a31d403883e318ed005e005872d002e002c7dd839d0e6206ac01881b10df2197c038801d15ce2de46728dc919f5007604b801d062a1ee43e091ff07c224942008baa812f2cc40469225062901c6398922f0c0e0e7437c80270af218dc1af85e30c9d007654d83e3165d005e005803119920e4c7dd8d1903562e241ce873103622bdc08c84010eee1dec8ff87bd245e1be4303865f004e0be48f8836d17d639cc69382db1a420b7c3f68191002e323a005c031001600746278c3518862b041d68097082205d47e08c6f18ee318c348813d00e1025e6278ac118860eb461a8c750372025c63b8e330d121f540fd86ca812f0ab46358c6f009b04f4114401d801600c400e8cd519922b9c0268729082205d47e080031f5233cc67d8ce506f6180420084bd0eee32048ff887103c2369c0b08b78809b33545738cc919f206e402685810d121f5443890e10a5e33b2026c18915ce33241d6838f19f6059405d8c810c02185c16384bd03e90076005801d160a00c4683804d082205d47e08d4f1aae3504348813d077201c628e83e4809b00740058b05023205ac0188d0705ae02741c9835d1aaa01346c980f1079e355c37683b90d1201c4601812d240a1f1404b81e680e3341c6aa8d570d120ee437682d70d72353c8a181d5012e1f12026cb05023205ac68382d70726326c12b83b51c8607340e78bf5009a355c37682ff0eee02d40be8d41014e09cc30b8db0809b1c6498f9287017618fc4c4401d813a002c018804d0e5210440ba8fc100063ea433a8e1106f20ddc1bd8611003a0b5c061816b0232082c163807101e20ae40f581f7257a1a0c19487c50ef2391404b407182d6384465f86ed00e1030e5948b310d2238fc0dd8623058e18bc56a401d9c222bdc6938d2f1a3214ac200801d0eee03c4317887103d6188c50c92bc809b0e4c1ae804d075a0b5c06680f1018605ac08c820b01a21bb404b90c481a3013406680f10186082c08c816b079e364c1d6839301a2300c096820f07b5034616b86b91b1a363c7468797012e1dba061c3cf1b260b5c1d68189165e05740618e1d0d121f5459487c30bae300a066c2d70726033410582c7043632fc10882ad065503361d68b2f15aa0c9c3ea87c310d62ca4156820d166101360c48d2d15ee046402680f1079e059c70e8e331a4e1f6460184d9025a058a026c3930d32323c1638e751a32185c05d804d1a5d) (q (ReplayFast.packedGroup 6 0x2b0c03f8ac518aa2afc01984e700e901fe0198723006601d403d84e715862af403f8abe81131a0c19d407f876200cc09c8eff0f0a1e24914887b210e2b142798ab901b61a0c34682b7156901ee03a84f5006501d603a8ab7006601ec5618251157e04e477f87850f8e3734180814b15661a0c90a8ab480f701d455b80330e5e4a2c55991b705422b1470e8abe80eb06dc01940038c961934122859d22c90006000800280df00043b540438002344201ec0011a6d00d60008c6280670004560403180022c42014c001093500960008d6c803f00046b5400b814a002a00ac3d10341003638a827504f23d52004c0150012474421b91aa801310ec766400180ea00947dd8001004a0034078801f0062002404480350066007c0148cd2806b03c467b80338c2e01ec0628043020100c600480a301122bac012800100662acc00f80af1f762b945748add07660e3c5718e211c4e0b043ea80c715b6234c5464009801214941a28009006200d40128fbb0a4a1bb40518001007a140c03783b905ae01fc045808d079e03c4601812d084e023c1c68e331b6a0f9c3ea862303ee0b0c17f408f88222c1a046c001004a00cc0518a8915220e4c16080af1539022e012800101462c0c1c682c1015e2caa037c02501462bb471987dd15e61f4c2a58493003e2bbc0728af4807b009400080330a4a028c0448547105e1d3c7198aed156e4b941c980af0119002601880350112002428d8f090ef21f5c41285470a46349448b803d0356025a01ec08906d10026051808915f62a7c59384cf004a022405189170fba1f4c2a58009003e2cb2018c0251f7600c201ac0251f76009400083c9012200340788617007900c6051883c801b028c3f940098112124c0728b148003003403780310012022c0008e330fae1de478480a301122b441d9838d006a3f0404780e51c4e124c566400181161494051806f0001022e051806f006200240448ad9196e146c7848523259501be01881ab011200d403783bd0a4a00c400480a301160e347198db50faa1f5c311862d10e21de43828f090d06007c590853b1f82185c0728b2505822bcc5ff815101da4c243ca864a811702d40448035003e14942a3854b0a36022c0728b02816b208c412882f10e21de43a7882b1e1238cc580406f806206ac044803500620024051801f016a0ebc1c6806f0fae1de47848b2d164e039458a84931c4d02d6044803100122c241b483448063028c01285410061000600083451595029e2e08342813f142c19184b6813701a40aa407981fa0012038c3791e15014e09e80788067032c31083a72431007e04480a3001a01c400f807500662dc466c805315b900ce038801f004a3f0403a803306ce2df446f8b7a80672a345758c5515d1007e044802500e2002405781ab006600940388009003e01d40d28add185a185c142851b072e20943bc809a806701c403a81a500662ba40148cfc806700940388009003e069401982850a360e4441287790c2e026e0e18180806701d45758ab300660ecc786408d960e3eac5994071811201c47e0802480e3028c0068071032e00940468617013502360468b0924de2a7a04dc0250122065c17584bf079e03c400f80bd0726027c5848b33007a1ae41ae8afb0d1a14fc1d6809b22fa450c7ea81412315027e0cb802501e20f3c048807f013e00f4576409f832e009401e809e80e3003403880a38aa20092038c197004a01c445780bd0726023458487cd153d02360468c5524de2c1a046ca911c3a2a72038c0250c2e14840388b0916660e340538fa50b461f5427e880d011a2bec1e58477017e03ec01e4071897e00940478071115e02f2038c3bd00e2028c58381a70169028e28183bd0dda05dc70e8a2101ea21d443b887b0b9e396426c92290fa60bc41c3854b02d2101c045807d089501c6290854700e220bc0518b06817b02f455b408f81822b2a01ec477018a4c0401e401f81e20f3c00f825d01960c6406a825b0c72023c15c40d58c360c6406a80cb1ec1036e29484cc81b314c444b4043808611da06ac8af08e9034e27a85f281a30d6405040cd819a3a4c13c8f5c819b43ac87b9162818f47fc43883dc818704b40f740c18182000205ac0b5164d03065698e1d15ad02f65618e1d158902ee1d98bb6813f387404f8af8816b387459240a7875e0ecc56c409f85a21d3448b409d8e3e491a04bc52708b5024613180eb08b202fc052408f9266040203dc0f1079e300c0a78149035e030403d4087a5c2080a03dc263144501863c681dc800301840008fbb00c200245ad8c7906ce2b1c2a8800080c30184006cfbb001901860048025082a1fca004c1ab00f60024043806118f101ee0d58009010e01ec63c40098356021c04780910012333a048c01d0356023c0438cd919a20ef431681a5054e2b72047c06100f5023609e868d0995022e580849315f9021e043807501160694563408b810e01d40128029003a320a043c087011301d400e8000810f01d40448035010e069430b8aeb034e3d7c55940898722146c1d784a100ea00a46784087834a2b8a03dc4c7006901865ea806080eb131c01240718d0e07fa025c3b103e500567978f268017023c04580148007000c45780031d96000c1f4800a806f003c095400b8006002c2ea81b905ca093c02585c704ba0e9c0b8862f01e2) (ReplayFast.packedGroup 6 0x3ec7bd40038142000c0a240e5818a3be4799808b063a3b9200ac0150d1d01068d680e523a5005600a80411e3101ee0508fb121da424c04590ea803716fc0838fb3015e04942088123028e043c2cd85ef25ee11e43ca807b02ba006c704834b049505760a381230622006a0adc125249505668a4914d017e451a0aac0f508c241b405f907282a3454405a9148829f46fc8ed80b5234d053688d80b5222103ae2308312819b03dc05e80f7027603ac07e80ff004a03dc32185730c8a03340f881db057a3a6465540eb81fa03fc07b915923723e247f4805f013204ec321919f053e475424280e30ece21149a0864501d5030623b84710c8a14340854097815a025a05ec0bd01823c640518f20818302f406080c52331052e89484792239033614880cc829301648374147895212da0a2d18522ee03147884143a302461405191768283454c8ac80a3229504ee09d919f233202fc8d5413b827646e405a91d08277028c06191c2826b028405190ce8003162400040e581ca0002017c02f000101d603a8000825b412c000412b8cf20002094d0d10001049e59d8000824b0a84000412387ee0002090d0470001047e2738000823b13d4000411b89e6000208bc72f0001043e3918000821b14dc000410b8aaa0002084c54f0001041e0d9800081ef154c00040f5a0de41d405a907c81e301ac439407186f201c4091833e819b03340f88030814f17bc02a80a681ab024406a40ef8c0a1ad405b40ed88f203ae8e991ad01464712074c23d0ac1039e233827b0061035606a91a880cb019420b40bda33e3c9c05e91b881cb031479d85531e6100c60188c4880e7193c039801c8123024405180c11e39024679280c5233900d62c88597234500c601a8c64803f0244018801e81bb47648d980c50186028c79a91e708f2472a06dd14b22b2031478240d9a2ea02d48bf40d59e5a02f48e040d388f611f47e940cb823622fa064cf5b0039022e24085b301160aa44334035806a06cc01981fd006a032c63380f701923082065c03511be0e2463040c9819206b45a740c9875e214c62f4083a392475c05191b0802b020c00a40c788720052062c4370029030e21a80148103020400a40c18862005205fc42f002902f62168014816b10ac00a40a38852005204ec43b002902362e8801480ff16e403f408b80ba028a042c259000101fe03290b50405012e819804b1e8900de7b18fb30011006e00d803680f74bd425484da80eb16ec2a9854f0c7e1bd423484b12629014e010812a8027004c00d8094809b4284000404382be419a01ec5cd0b820072004c00908a20052018c463102100be39788368047021400a401f81223dbc22f8f72803b112c04680158046005400e8025003e34c428e803d006234ec38d928b199a01342738d3500a600bc021404d803a009401e80311a761c6c29b8074803f0074012803d006234ec8db801d004a34cc01e80311a76086438d85370046005494584e709ea333469a801f009a010c15b857d03be1abc237931508d100c6033801f004a00740188b8f011601ea03ac01d004a155401e4031803a00940d6803c804b06dc0004023836600740d8803c803b00c40008025003e01d405e80b5000206cc00a871b251601fc850801d005e010c04e820b004631ea05ec3af00fe00041d881ad16c100963998175004902d6033807f0062000400f90a1016a010c0178c5d058e32a205ac0010e5e06b403f8031013a0b1c6548b6112460a8463d814519490276000872f214206b40188b4d18ba248c1508c2f028a316203fc00101ee01d6018807500010096150802480eb0e240124031800200c41c8808b00fe14cc033801f00021cbc85083b318aa01d46da83eb0c46357430b864c81170e24000407f80ce007c000872f214206b45a6838f00fe0a845d0407b98aa34d200fc01f0e5e0a8400f872f00f62e8c0458d391ace4a2c9378cdc811706dc00f407b835a007a03acc5918aa316a012cd6900ea005403d8d3b004a022c11c407b836e009203ac1b30049019e06980008097119c2319024806306cc00a4023985e244c66d4015816a2a4c01880151626019c58a853700462bf402590a100ea02741638acc80cf012c05f8afd00f6010c05a8a93006200545898dcd214201d41658067154901ee01880151626373456f80bf15fa0e3405a8dbf1525012e01880bd016a2a4c01880151626373456f838d009609445874015806201ec0608b0f002a315458a40c1871200c200ac03100f600c40118afd0e361afc1d880c115be0e347d2926f0faa2c3c3e1841f00860d7416b8137078a3a44341818b002a2b32060c0310e364a2a05fc1b7006102f60db8afc80ff14ac03f40b5835a00c203dc1ad1525010e05a8cff008606b45c0807b214203dc61d8c870192343203dc0b519fe010c0d98aef072206b45c08d130a6601ea05ac1b70085022622a80d880f702d43e6807b0112343a05acb810a66030a057c535000102b60d6800080e701cc24e40a5869e04e409e8b84811f023c0568d16801b00346d8400785e609cc00340a38b6620ca04bc27706fd0236046843309e2249a048d17b231211847ba408f815a04dc5d4408d8866023421b84291e45023678d84312335022e1c887cc80ff1a1c03dc3b3212d00ce03a8a89035a00ca03ac03300ea06dc55b407580f6)))) (q (q (ReplayFast.packedGroup 6 0x2640148015006e402c019c5c10c1e17ba014c09908fa018c051810500b214241f88801052e1d9c3f780290fd203842d684630272019488b91190b32015200dc0a3017e193c019801b20e605647be8fdd063e041423e80350a12445414b80f08063047c0158039008e01e40de8045005a046c07b802301fe03f404b80090062006c01d80c30b2e3f947c2907908c2026402d810508d6101201dc1bd02b2466c8368fd71eee016c0828ed90132150a018c11f0056046c07b802301fe025c00480ad004a00ea00fc01f006100ee08e811f02364a2c307836320c63dc4053803a8073046c07b802b023e008c07f80fd012e00240568025023a4a2c026836303da01bc03c860f014e17bc2dd803920c63dc401dd17308c2023a01cc0a301a60294830403588fa026424f403386c201ba015c00901ee046c048811b01ee047c7d9803c801303dc004811b023e00f47d980f70012004e08d80d48013046c08f80f7004603fc07e80970026041c012811d00720254994802d008e01e40de80090056034401a80310066012c08c81dd0f1a3e3c02e803b1fc2018c7d0403b8156052423380ab00b241fa004c11d004a002408d811f012e03f407f803926520254016804700f200fc01d8599009d00fe0de915b20fa3fac7c591a1230e40c404c82730b2e0d8c02c82eb00c100ee08d811f01ee008c08e928b00bd00e607b811d023e046c035803b004603fc07e80250ca219342dd85ef0b3a179403c80d100622cd401f8f791fb2444401c821f011500fe02080e71f023cfc01f8f66808346f47f6803f224500ee03580510236047c07b802301fe03f404b800900d2456c82c8fc71ed6452487e91510c7e026401d85b904e20102034c11d0012046c08f809701fa03fc07b802300a201ac03685990c7e17bc13885a5224e04a48408ff11f1e0264034406da0fa3fac7c591a1237644842dc8099053601a601d804080bf03fc07e80251bbe0d8c02f80791ee63f3c8ba917f22aa4422011c06d00d1002607b8025023a046c2e7864f00ee00241b1856301b100262e780f70c9e046c08f8077012e01f4011811d00120254036812900af02d48e0400985d6173c3278651004a003c016804700d201e400480f30f1a493c06c87df10760d8418f92d7029a4cc40a782e10ada015c8f2407781ee173c08f811b007b032432740238b9e047c08d8023007a089c209801c807b173c01e811b011a01dc01180f70c9e041c056811d023e01f403f8bad153a1474117928b16f501fe1d881391af22cac1ff804d18e101f608d856301e901de07b85cf0c9e02b40128109023a047c08d807d004602345cc8d511a8604e401e8ee701fe158c0aa8f4c807b046c011811f012e01dc01e822680fb2fcc5fb8bef167201f462a8bf880fb173c3278623248e2f440448bf080ef047c08d809700ee007203dc06d02b501be03780a30186460a037d179017e45ca034c0d7255a193a02fc363226d01760de8115016202ac1f9879303b9006e00d80bf0186408a00dd02d014640a200ad00f01464042004c15122b5001e2cb827301d5000e00480b90142006c00380150006017c02e911e80bf02e4050801b002a000c00380090b9e017c02e814a80bf02e4050801b002a000c00380090146444c02ec5c101d2050a00acfdb1fc6028c7f44003814203fc00d805d0006026400a405d9f123dec0518f828007028400d80070012000c016837f0bd6033406e4015814203fc00d8141001200542ae85570b7216cc8dc91991f06471c230863f01da09e40774015814203fc00d81410536017400380b9001202b400a805f23323e0c230806f0ae618fc07682790ec2087410f837f008e433a02fc069014611f47bd849f1f5a0c7c10e801302a50056050801b02820a6c8dc80150206004c10e89d6802b028407f801b23723e240a0829b00ba001c0348009015a026c0a984bf063e01fc10184850f3247543af863f01da07c405b4007814203fc00d814101720024003919f1f123fa483d91b90076026402f8015223e0a6c2dc8041808204bc0988086808306fc1f983f10f3a1d9c101813701bd005607f8f89013200ec03e81db002a04d47748045037a40bc02c875d0f1a15dc05984d708ca08ba003c0a101fe006c0a080b90012001c7ed8f7b20e2466404c847d006e444c03581db04821fa400a90bf052e00b402281bd0a120414813403788fa017c14d849f01c604f43b487f100c9001e05080ff0036050405c800901463f8c7c19077013200ec230805b000e40ac0228015223a06fc14d806f0ae618fc07680b70eba1d9484c8424802b01ac9974007814203fc00d80a31f06118401d80b91fc600240a085cf0286092400a814b0b82076c97390cf000e020a00ac1050132028400d8141017200240df829b00b214243ae8573016e0202001c009018200dc07f80fb015e02f408585bf0c8a190c02092f71d32005410e8002802b002406080fb006e02bc085864301fe02f432292f71d32010406d88af0da63acc00a807a806f03fc01b80bc81430284004401b8036002205cc00901fa028600d80bc81170a6c04c805d01160284139868f0172468c31f91a481170a6c0998247008e09a41bf82cd20de04fc3d840818c7e03b2004c009027601b427181170c9d000e06d8015000603948898f19235e020404590c31fb6) (ReplayFast.packedGroup 4 0x9405680030036351c5908d6f001a0fac0268c68802b045c01280ad0006006c09680151a9a2edc5258113096d005608380ad002e005446f8c55152d005601280ad0006006c00a801780ce005c0128d4a802f005c0838117024a361477f878509b204e45928959010a33ba00bc0ad176900566a68c55172500361d880ba8017008c2dd804d0c7e0ba432180ad002a1bd437d916b06f20ddc1bd837d003e00ac00b802700ea14542fd8003000204b43f285ed013e01c40ab800b00520032005c0430222002a015c6430249007e31f86430df60df42dd801505d2008c1b185ed00ea000a006c00d003d00a60248053019d008e08e85e90005002e07f80fd0015007623d84851f9d0066327801d0046006424e402380e6040200dc10f021a049a00ac0cb2459004e78e809d2369003e07b801301ee003c05180c32399004e094805723b9003e094919d017e46d2004c0090672047c08d800f01ee3ecc7ad864e801f03fc07b80128013046c07b8009005603fc01880a31efe046c08e802501ee0024015811f012e03f407f8023007200b4022804700f206f4018801b0146003c82b8f9f08fa00cc82885b9043e3eb2007c11b023a009407b80090056047c04b80fd01fe008c01c802d008a011c03c81bd0062006c051800f1fbe046c05181bd023a)) (q (ReplayFast.packedGroup 3 0x3c00680091e490036007800d1e6d003e007801323b9003e0078013801a0352007c0c5002500360928fb28017003c09d40098012101c00580d48013002c07e8008801703dc00140098006101c007800301fe0024124800b002a0032005c63f08ee002a00ac01d232500060018025020e00042869261010a04ac026811700ce46341b180930bda0062008c00900050036083800d022e049408d8017002a002400585e3002202a432640178c9e3d6c007401186fa00540428109001201d42f1864d01f21bcc25585170bee004401084ba802b00bc30b837d0c9a01d4328400d822e003430b8120801b045c0928015020e) (q (ReplayFast.packedGroup 1 0x3dc002807b0019001600681250016004407e821d048e03fc0028009233a47048ab8fe7000e3e1a006c00d001e031c04e91a8801f3cb40618f1c801b) (ReplayFast.packedGroup 0 0x6046c00040038006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35278 : (runProg 6 (evenMask 217) (s35278,get4 s35278 0) p35278).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1.H1 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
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
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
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
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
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
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3963 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4133 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4291 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6179 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6245 := (m.poolC false [10, 23] [12] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6247 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6251 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [12] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6401 := (m.poolC false [18, 23] [12] 0 0 (by decide))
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
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6527 := (m.poolC false [27, 58] [60] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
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
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h12 h28 h44 h62 h64 h72 h76 h80 h88 h98 h103 h104 h106 h120 h126
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u106 Z2361 106) 109) 126)
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have good : Claims4 f s35278 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3689,(R Z7204 u28 28),(R u1 Z3 1)⟩,⟨Z960,Z4530,Z960,Z960⟩,⟨Z1735,Z5379,Z1735,Z1735⟩,⟨Z2734,(R Z6194 u98 98),Z2734,Z2734⟩⟩,⟨⟨(R u12 Z150 12),Z4122,(R (R Z7376 u64 64) u104 104),(R u12 Z150 12)⟩,⟨Z1119,Z4707,Z1119,Z1119⟩,⟨Z1987,Z5516,Z1987,Z1987⟩,⟨(R u106 Z2992 106),(R (R Z6506 u28 28) u44 44),(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩,⟨⟨(R (R (R u72 Z402 72) u88 88) u104 104),Z4232,(R Z7572 u88 88),(R (R (R u72 Z402 72) u88 88) u104 104)⟩,⟨Z1341,(R Z5140 u103 103),Z1341,Z1341⟩,⟨(R u45 Z2300 45),Z5654,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R Z3232 u64 64),(R Z6820 u88 88),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R Z695 u16 16),Z4380,(R (R Z7698 u28 28) u44 44),(R Z695 u16 16)⟩,⟨(R u93 Z1490 93),Z5248,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2520 113),Z5815,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3460,(R Z7001 u104 104),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3756,(R Z7242 u28 28),(R u65 Z28 65)⟩,⟨Z992,(R Z4558 u103 103),Z992,Z992⟩,⟨(R Z1814 u103 103),Z5422,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u126 Z2780 126),(R Z6262 u104 104),(R u126 Z2780 126),(R u126 Z2780 126)⟩⟩,⟨⟨(R u65 Z227 65),Z4146,(R Z7503 u88 88),(R u65 Z227 65)⟩,⟨Z1160,Z5074,Z1160,Z1160⟩,⟨Z2083,Z5542,Z2083,Z2083⟩,⟨Z3033,(R Z6558 u98 98),Z3033,Z3033⟩⟩,⟨⟨(R u106 Z495 106),Z4270,(R Z7606 u104 104),(R u106 Z495 106)⟩,⟨Z1374,(R Z5166 u103 103),Z1374,Z1374⟩,⟨(R u45 Z2383 45),(R Z5682 u103 103),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3296,(R Z6849 u44 44),Z3296,Z3296⟩⟩,⟨⟨Z767,Z4420,(R (R Z7742 u98 98) u104 104),Z767⟩,⟨(R u93 Z1532 93),Z5271,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2555 113),(R Z5982 u88 88),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3512,(R Z7060 u104 104),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3800,(R Z7310 u98 98),(R u1 Z45 1)⟩,⟨Z1025,Z4598,Z1025,Z1025⟩,⟨Z1853,Z5448,Z1853,Z1853⟩,⟨(R u120 Z2868 120),Z6382,(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨(R u72 Z284 72),Z4178,(R Z7525 u98 98),(R u72 Z284 72)⟩,⟨(R Z1199 u88 88),Z5097,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2203,Z5585,Z2203,Z2203⟩,⟨Z3054,(R Z6614 u104 104),Z3054,Z3054⟩⟩,⟨⟨Z525,Z4318,(R (R Z7640 u28 28) u88 88),Z525⟩,⟨Z1409,Z5203,Z1409,Z1409⟩,⟨Z2435,Z5720,Z2435,Z2435⟩,⟨Z3323,Z6903,Z3323,Z3323⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4452,(R (R Z7775 u64 64) u104 104),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1580 93),Z5306,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2605 113),(R Z6054 u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3569,(R Z7100 u44 44),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3858,(R (R Z7343 u28 28) u98 98),(R u1 Z102 1)⟩,⟨(R u93 Z1077 93),(R Z4632 u103 103),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1937,Z5475,Z1937,Z1937⟩,⟨Z2950,(R Z6446 u64 64),Z2950,Z2950⟩⟩,⟨⟨(R Z322 u8 8),Z4206,(R Z7542 u104 104),(R Z322 u8 8)⟩,⟨(R u93 Z1287 93),Z5118,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2239,(R Z5617 u103 103),Z2239,Z2239⟩,⟨Z3095,Z6694,Z3095,Z3095⟩⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),Z4348,(R (R (R Z7666 u64 64) u88 88) u104 104),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨(R Z1464 u76 76),Z5225,(R Z1464 u76 76),(R Z1464 u76 76)⟩,⟨(R u49 Z2498 49),(R Z5762 u103 103),(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3375,Z6955,Z3375,Z3375⟩⟩,⟨⟨Z922,Z4491,(R (R Z7811 u64 64) u104 104),Z922⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),Z5347,(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,⟨(R u120 Z2660 120),Z6134,(R u120 Z2660 120),(R u120 Z2660 120)⟩,⟨Z3620,(R Z7137 u104 104),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3703,(R Z7216 u28 28),(R u1 Z11 1)⟩,⟨Z969,Z4534,Z969,Z969⟩,⟨Z1770,Z5385,Z1770,Z1770⟩,⟨(R u120 Z2763 120),Z6214,(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨(R u72 Z173 72),Z4128,(R Z7489 u88 88),(R u72 Z173 72)⟩,⟨Z1138,Z5058,Z1138,Z1138⟩,⟨Z1999,Z5523,Z1999,Z1999⟩,⟨Z3006,(R Z6522 u28 28),Z3006,Z3006⟩⟩,⟨⟨(R u1 Z415 1),Z4242,(R (R Z7580 u28 28) u104 104),(R u1 Z415 1)⟩,⟨Z1347,Z5147,Z1347,Z1347⟩,⟨(R u45 Z2312 45),Z5660,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3237,(R (R Z6828 u64 64) u88 88),Z3237,Z3237⟩⟩,⟨⟨Z724,(R Z4390 u103 103),(R (R Z7707 u28 28) u104 104),Z724⟩,⟨(R u93 Z1496 93),Z5253,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2524 49),(R Z5829 u103 103),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3465,(R (R Z7009 u44 44) u104 104),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3761,(R Z7251 u98 98),(R u65 Z32 65)⟩,⟨Z999,Z4567,Z999,Z999⟩,⟨Z1819,Z5430,Z1819,Z1819⟩,⟨Z2804,Z6278,Z2804,Z2804⟩⟩,⟨⟨Z255,Z4152,(R Z7509 u88 88),Z255⟩,⟨Z1167,(R Z5080 u103 103),Z1167,Z1167⟩,⟨(R u109 (R u106 Z2110 106) 109),Z5550,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨Z3038,(R Z6570 u104 104),Z3038,Z3038⟩⟩,⟨⟨(R u106 Z505 106),(R Z4282 u103 103),(R Z7612 u44 44),(R u106 Z505 106)⟩,⟨(R Z1382 u28 28),Z5178,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u45 Z2393 45),Z5695,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨(R u126 (R u120 Z3301 120) 126),(R Z6857 u104 104),(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨(R u80 Z807 80),Z4427,(R (R (R Z7747 u64 64) u98 98) u104 104),(R u80 Z807 80)⟩,⟨(R u126 (R u93 Z1536 93) 126),Z5279,(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R u49 Z2577 49),(R Z5998 u104 104),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3531,(R Z7084 u28 28),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3816,Z7318,(R u65 Z66 65)⟩,⟨Z1035,Z4603,Z1035,Z1035⟩,⟨(R (R Z1866 u98 98) u104 104),Z5455,(R (R Z1866 u98 98) u104 104),(R (R Z1866 u98 98) u104 104)⟩,⟨(R u120 (R Z2888 u88 88) 120),(R Z6401 u88 88),(R u120 (R Z2888 u88 88) 120),(R u120 (R Z2888 u88 88) 120)⟩⟩,⟨⟨(R u72 Z288 72),Z4187,(R Z7529 u98 98),(R u72 Z288 72)⟩,⟨Z1206,Z5103,Z1206,Z1206⟩,⟨(R Z2211 u44 44),Z5593,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R (R (R Z3078 u28 28) u44 44) u64 64),(R Z6630 u44 44),(R (R (R Z3078 u28 28) u44 44) u64 64),(R (R (R Z3078 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z551,Z4328,(R (R (R Z7644 u88 88) u98 98) u104 104),Z551⟩,⟨Z1440,Z5210,Z1440,Z1440⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z5727 u103 103),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3333,(R Z6920 u88 88),Z3333,Z3333⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4467,(R Z7779 u44 44),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1590 93),Z5318,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2615 113),(R Z6070 u104 104),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3578,(R (R Z7111 u44 44) u88 88),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3864,(R Z7351 u28 28),(R u65 Z116 65)⟩,⟨Z1095,(R Z4646 u103 103),Z1095,Z1095⟩,⟨Z1945,(R Z5482 u103 103),Z1945,Z1945⟩,⟨(R u126 Z2973 126),(R (R Z6454 u88 88) u98 98),(R u126 Z2973 126),(R u126 Z2973 126)⟩⟩,⟨⟨(R u72 Z328 72),Z4211,(R Z7546 u44 44),(R u72 Z328 72)⟩,⟨Z1304,Z5124,Z1304,Z1304⟩,⟨(R u106 Z2270 106),Z5624,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3099,(R Z6794 u88 88),Z3099,Z3099⟩⟩,⟨⟨(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),Z4358,(R (R Z7677 u64 64) u88 88),(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44)⟩,⟨(R u29 Z1471 29),Z5230,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u113 Z2507 113),Z5778,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3385,(R (R Z6971 u28 28) u88 88),Z3385,Z3385⟩⟩,⟨⟨Z927,Z4495,(R Z7825 u44 44),Z927⟩,⟨(R u80 Z1644 80),(R Z5355 u103 103),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u120 Z2671 120),Z6150,(R u120 Z2671 120),(R u120 Z2671 120)⟩,⟨Z3639,(R (R Z7145 u44 44) u104 104),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3719,(R Z7229 u88 88),(R u65 Z20 65)⟩,⟨Z980,Z4543,Z980,Z980⟩,⟨Z1787,(R Z5396 u103 103),Z1787,Z1787⟩,⟨(R u126 (R u120 Z2771 120) 126),Z6242,(R u126 (R u120 Z2771 120) 126),(R u126 (R u120 Z2771 120) 126)⟩⟩,⟨⟨Z183,Z4133,(R Z7493 u104 104),Z183⟩,⟨(R Z1144 u88 88),Z5062,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2032,Z5531,Z2032,Z2032⟩,⟨Z3018,(R (R Z6531 u28 28) u64 64),Z3018,Z3018⟩⟩,⟨⟨Z455,Z4251,(R (R Z7589 u98 98) u104 104),Z455⟩,⟨Z1353,Z5152,Z1353,Z1353⟩,⟨(R u109 Z2322 109),Z5667,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3260 u125 125),(R (R Z6832 u28 28) u44 44),(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨(R Z748 u16 16),Z4399,(R Z7725 u28 28),(R Z748 u16 16)⟩,⟨(R u29 Z1503 29),Z5259,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2529 49),Z5861,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3491,(R Z7017 u44 44),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3765,(R Z7266 u104 104),(R u1 Z37 1)⟩,⟨Z1008,Z4580,Z1008,Z1008⟩,⟨Z1825,Z5434,Z1825,Z1825⟩,⟨(R Z2810 u56 56),(R Z6358 u28 28),(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨Z267,(R Z4158 u103 103),(R (R Z7514 u28 28) u104 104),Z267⟩,⟨Z1187,Z5088,Z1187,Z1187⟩,⟨(R u106 Z2165 106),Z5558,(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨Z3044,Z6586,Z3044,Z3044⟩⟩,⟨⟨(R u12 Z515 12),Z4294,(R Z7631 u64 64),(R u12 Z515 12)⟩,⟨Z1391,Z5186,Z1391,Z1391⟩,⟨(R u45 Z2397 45),Z5708,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨(R u126 (R u120 Z3305 120) 126),(R Z6864 u44 44),(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨(R u80 (R u72 Z817 72) 80),Z4435,(R (R Z7751 u44 44) u98 98),(R u80 (R u72 Z817 72) 80)⟩,⟨(R u29 Z1556 29),(R Z5286 u103 103),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2587 49),Z6014,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3545,(R Z7088 u44 44),Z3545,Z3545⟩⟩⟩,⟨⟨⟨Z88,Z3823,(R Z7322 u98 98),Z88⟩,⟨(R Z1040 u88 88),Z4618,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R (R Z1870 u98 98) u104 104),Z5461,(R (R Z1870 u98 98) u104 104),(R (R Z1870 u98 98) u104 104)⟩,⟨(R u120 (R (R Z2892 u88 88) u104 104) 120),Z6414,(R u120 (R (R Z2892 u88 88) u104 104) 120),(R u120 (R (R Z2892 u88 88) u104 104) 120)⟩⟩,⟨⟨Z300,Z4195,Z7533,Z300⟩,⟨(R (R Z1226 u8 8) u56 56),(R Z5107 u103 103),(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨Z2222,(R Z5600 u103 103),Z2222,Z2222⟩,⟨Z3083,Z6654,Z3083,Z3083⟩⟩,⟨⟨Z557,Z4334,(R (R Z7652 u88 88) u104 104),Z557⟩,⟨Z1446,(R Z5214 u103 103),Z1446,Z1446⟩,⟨(R u80 Z2471 80),Z5740,(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3341,Z6946,Z3341,Z3341⟩⟩,⟨⟨Z900,Z4471,(R (R Z7797 u44 44) u104 104),Z900⟩,⟨(R u93 Z1594 93),Z5329,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2648,Z6086,Z2648,Z2648⟩,⟨Z3595,(R (R Z7121 u28 28) u44 44),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3880,(R (R Z7355 u44 44) u98 98),(R u65 Z126 65)⟩,⟨Z1106,Z4676,Z1106,Z1106⟩,⟨(R (R (R Z1972 u98 98) u104 104) u110 110),Z5496,(R (R (R Z1972 u98 98) u104 104) u110 110),(R (R (R Z1972 u98 98) u104 104) u110 110)⟩,⟨(R u106 Z2982 106),(R Z6470 u88 88),(R u106 Z2982 106),(R u106 Z2982 106)⟩⟩,⟨⟨(R u72 Z334 72),Z4216,Z7553,(R u72 Z334 72)⟩,⟨Z1317,Z5129,Z1317,Z1317⟩,⟨Z2276,(R Z5631 u103 103),Z2276,Z2276⟩,⟨(R u126 Z3197 126),(R Z6805 u64 64),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4368,(R (R Z7687 u64 64) u88 88),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1476 29),Z5236,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u113 Z2512 113),(R Z5791 u103 103),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3434,(R Z6983 u28 28),Z3434,Z3434⟩⟩,⟨⟨Z932,Z4511,(R Z7848 u64 64),Z932⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5365 u103 103),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2682 49),Z6170,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3645,(R (R Z7151 u64 64) u104 104),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3735,(R (R Z7237 u64 64) u88 88),(R u65 Z24 65)⟩,⟨Z986,Z4553,Z986,Z986⟩,⟨Z1799,Z5411,Z1799,Z1799⟩,⟨(R u126 (R u120 Z2775 120) 126),(R Z6250 u28 28),(R u126 (R u120 Z2775 120) 126),(R u126 (R u120 Z2775 120) 126)⟩⟩,⟨⟨(R u1 Z195 1),Z4138,Z7499,(R u1 Z195 1)⟩,⟨Z1149,Z5067,Z1149,Z1149⟩,⟨(R (R Z2053 u8 8) u56 56),Z5536,(R (R Z2053 u8 8) u56 56),(R (R Z2053 u8 8) u56 56)⟩,⟨Z3029,(R (R Z6542 u44 44) u98 98),Z3029,Z3029⟩⟩,⟨⟨(R u12 Z471 12),Z4258,(R Z7595 u98 98),(R u12 Z471 12)⟩,⟨Z1357,Z5159,Z1357,Z1357⟩,⟨(R u45 Z2331 45),Z5675,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u126 (R u120 Z3292 120) 126),(R (R Z6841 u44 44) u98 98),(R u126 (R u120 Z3292 120) 126),(R u126 (R u120 Z3292 120) 126)⟩⟩,⟨⟨(R u80 Z757 80),Z4404,(R (R Z7734 u44 44) u98 98),(R u80 Z757 80)⟩,⟨(R u93 Z1527 93),Z5265,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2549 113),Z5962,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3500,(R Z7042 u28 28),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3793,Z7285,(R u1 Z41 1)⟩,⟨Z1018,(R Z4589 u103 103),Z1018,Z1018⟩,⟨Z1834,Z5443,Z1834,Z1834⟩,⟨(R u120 Z2820 120),Z6367,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R Z273 u8 8),Z4167,(R (R Z7521 u28 28) u64 64),(R Z273 u8 8)⟩,⟨(R Z1195 u88 88),Z5092,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R (R u106 Z2185 106) u110 110),Z5572,(R (R u106 Z2185 106) u110 110),(R (R u106 Z2185 106) u110 110)⟩,⟨Z3048,(R Z6599 u64 64),Z3048,Z3048⟩⟩,⟨⟨(R u12 Z519 12),Z4310,(R (R (R Z7636 u28 28) u44 44) u88 88),(R u12 Z519 12)⟩,⟨Z1396,Z5197,Z1396,Z1396⟩,⟨(R u109 Z2420 109),Z5714,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3318,Z6876,Z3318,Z3318⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),Z4446,(R (R Z7769 u44 44) u104 104),(R u80 (R Z826 u76 76) 80)⟩,⟨(R u29 Z1566 29),Z5298,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2591 49),Z6034,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3563,Z7092,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3847,(R (R Z7335 u88 88) u104 104),(R u1 Z92 1)⟩,⟨(R u29 Z1050 29),(R Z4627 u103 103),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R u109 Z1906 109),Z5467,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2921 113),Z6430,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z317,Z4200,(R Z7538 u64 64),Z317⟩,⟨(R u29 Z1260 29),Z5114,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2235,Z5607,Z2235,Z2235⟩,⟨Z3089,Z6674,Z3089,Z3089⟩⟩,⟨⟨(R Z562 u76 76),(R Z4340 u103 103),(R (R (R Z7660 u44 44) u88 88) u104 104),(R Z562 u76 76)⟩,⟨Z1454,Z5221,Z1454,Z1454⟩,⟨(R u49 Z2491 49),Z5751,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3357,Z6950,Z3357,Z3357⟩⟩,⟨⟨Z906,Z4480,(R (R (R Z7802 u44 44) u64 64) u104 104),Z906⟩,⟨(R (R Z1628 u28 28) u64 64),Z5334,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨Z2652,Z6118,Z2652,Z2652⟩,⟨Z3616,(R (R Z7129 u98 98) u104 104),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3884,Z7364,(R u65 Z130 65)⟩,⟨Z1111,Z4698,Z1111,Z1111⟩,⟨Z1981,Z5510,Z1981,Z1981⟩,⟨(R u106 Z2988 106),(R (R Z6490 u64 64) u88 88),(R u106 Z2988 106),(R u106 Z2988 106)⟩⟩,⟨⟨(R u72 Z380 72),(R Z4223 u103 103),(R Z7565 u64 64),(R u72 Z380 72)⟩,⟨(R Z1330 u28 28),Z5135,(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R Z2293 u76 76),Z5644,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨(R u126 (R (R Z3207 u110 110) u125 125) 126),(R Z6811 u44 44),(R u126 (R (R Z3207 u110 110) u125 125) 126),(R u126 (R (R Z3207 u110 110) u125 125) 126)⟩⟩,⟨⟨Z688,Z4374,(R (R Z7691 u28 28) u98 98),Z688⟩,⟨(R u93 Z1485 93),Z5242,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2516 113),Z5804,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3452,(R (R Z6993 u98 98) u104 104),Z3452,Z3452⟩⟩,⟨⟨Z941,Z4520,Z941,Z941⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5372,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2714 113),(R Z6186 u88 88),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3672,Z7175,Z3672,Z3672⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3690,(R Z7205 u98 98),(R u1 Z4 1)⟩,⟨Z962,Z4531,Z962,Z962⟩,⟨(R Z1736 u42 42),Z5381,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2744,Z6198,Z2744,Z2744⟩⟩,⟨⟨(R u12 Z156 12),Z4123,(R Z7379 u44 44),(R u12 Z156 12)⟩,⟨Z1120,Z4708,Z1120,Z1120⟩,⟨Z1995,Z5520,Z1995,Z1995⟩,⟨Z2999,(R Z6510 u28 28),Z2999,Z2999⟩⟩,⟨⟨Z406,Z4234,(R Z7575 u88 88),Z406⟩,⟨Z1344,Z5142,Z1344,Z1344⟩,⟨(R u45 Z2301 45),(R Z5655 u103 103),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R Z3233 u64 64),(R (R Z6821 u88 88) u104 104),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z696,Z4382,(R Z7699 u28 28),Z696⟩,⟨(R u93 Z1491 93),Z5249,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2521 113),(R Z5823 u103 103),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3462,(R Z7002 u44 44),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3758,(R Z7248 u98 98),(R u65 Z29 65)⟩,⟨Z993,(R Z4559 u103 103),Z993,Z993⟩,⟨Z1815,(R Z5423 u103 103),Z1815,Z1815⟩,⟨Z2787,(R Z6266 u44 44),Z2787,Z2787⟩⟩,⟨⟨(R u65 Z232 65),Z4147,(R (R Z7504 u88 88) u104 104),(R u65 Z232 65)⟩,⟨Z1161,Z5077,Z1161,Z1161⟩,⟨(R u45 Z2095 45),(R Z5543 u103 103),(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z3034,(R Z6562 u98 98),Z3034,Z3034⟩⟩,⟨⟨Z502,Z4272,(R Z7607 u104 104),Z502⟩,⟨Z1375,(R Z5167 u103 103),Z1375,Z1375⟩,⟨(R u45 Z2384 45),(R Z5684 u103 103),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨(R u120 Z3298 120),Z6850,(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩,⟨⟨Z776,Z4422,(R (R Z7743 u98 98) u104 104),Z776⟩,⟨(R u126 (R u93 Z1533 93) 126),Z5274,(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R u113 Z2557 113),(R Z5986 u28 28),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3514,(R Z7061 u44 44),Z3514,Z3514⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3810,Z7311,(R u65 Z62 65)⟩,⟨Z1029,Z4599,Z1029,Z1029⟩,⟨Z1854,Z5449,Z1854,Z1854⟩,⟨(R u120 Z2871 120),Z6386,(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨(R u72 Z285 72),Z4179,(R Z7526 u98 98),(R u72 Z285 72)⟩,⟨Z1200,Z5099,Z1200,Z1200⟩,⟨Z2204,Z5587,Z2204,Z2204⟩,⟨(R (R (R Z3075 u28 28) u44 44) u64 64),(R Z6618 u104 104),(R (R (R Z3075 u28 28) u44 44) u64 64),(R (R (R Z3075 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z528,Z4320,(R (R Z7641 u28 28) u88 88),Z528⟩,⟨Z1410,Z5207,Z1410,Z1410⟩,⟨(R (R Z2456 u44 44) u64 64),Z5722,(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,⟨Z3325,(R Z6907 u98 98),Z3325,Z3325⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4458,(R Z7776 u44 44),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1581 93),Z5311,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2612 113),(R Z6058 u28 28),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3572,(R Z7106 u64 64),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3859,(R Z7344 u28 28),(R u1 Z103 1)⟩,⟨(R u93 Z1082 93),(R Z4638 u103 103),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1940,Z5476,Z1940,Z1940⟩,⟨Z2961,(R (R Z6449 u28 28) u88 88),Z2961,Z2961⟩⟩,⟨⟨(R Z323 u8 8),Z4207,(R Z7543 u104 104),(R Z323 u8 8)⟩,⟨(R u93 Z1292 93),(R Z5119 u103 103),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2240,Z5619,Z2240,Z2240⟩,⟨Z3096,(R Z6706 u64 64),Z3096,Z3096⟩⟩,⟨⟨(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),Z4350,(R (R Z7668 u44 44) u88 88),(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44)⟩,⟨(R Z1465 u76 76),Z5226,(R Z1465 u76 76),(R Z1465 u76 76)⟩,⟨(R u49 Z2501 49),(R Z5767 u103 103),(R u49 Z2501 49),(R u49 Z2501 49)⟩,⟨Z3380,Z6957,Z3380,Z3380⟩⟩,⟨⟨Z923,Z4492,(R (R Z7814 u64 64) u104 104),Z923⟩,⟨(R u80 Z1638 80),Z5351,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u120 Z2661 120),(R Z6138 u104 104),(R u120 Z2661 120),(R u120 Z2661 120)⟩,⟨Z3632,(R Z7138 u44 44),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3706,(R Z7217 u98 98),(R u1 Z12 1)⟩,⟨Z970,Z4535,Z970,Z970⟩,⟨Z1772,Z5389,Z1772,Z1772⟩,⟨(R u120 Z2764 120),Z6218,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R u72 Z174 72),Z4130,(R Z7490 u28 28),(R u72 Z174 72)⟩,⟨Z1140,Z5059,Z1140,Z1140⟩,⟨Z2001,(R Z5524 u103 103),Z2001,Z2001⟩,⟨Z3007,(R Z6526 u28 28),Z3007,Z3007⟩⟩,⟨⟨(R u65 Z434 65),Z4243,(R (R Z7581 u28 28) u44 44),(R u65 Z434 65)⟩,⟨Z1348,Z5148,Z1348,Z1348⟩,⟨(R u109 Z2318 109),Z5662,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3242,(R (R Z6829 u28 28) u98 98),Z3242,Z3242⟩⟩,⟨⟨(R Z745 u16 16),(R Z4391 u103 103),(R (R Z7710 u28 28) u104 104),(R Z745 u16 16)⟩,⟨(R (R u93 Z1499 93) u125 125),Z5255,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u49 Z2525 49),(R Z5831 u103 103),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3467,(R Z7010 u104 104),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3762,(R Z7258 u44 44),(R u65 Z34 65)⟩,⟨Z1001,Z4568,Z1001,Z1001⟩,⟨Z1821,Z5431,Z1821,Z1821⟩,⟨Z2805,Z6286,Z2805,Z2805⟩⟩,⟨⟨Z256,Z4154,(R (R Z7511 u64 64) u88 88),Z256⟩,⟨Z1169,Z5082,Z1169,Z1169⟩,⟨(R u109 (R u106 Z2115 106) 109),(R Z5551 u103 103),(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨Z3041,(R Z6574 u44 44),Z3041,Z3041⟩⟩,⟨⟨(R Z506 u76 76),(R Z4284 u103 103),(R Z7614 u44 44),(R Z506 u76 76)⟩,⟨(R Z1383 u28 28),Z5180,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u45 Z2394 45),Z5697,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R u126 Z3302 126),(R Z6858 u104 104),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),Z4428,(R (R Z7748 u44 44) u98 98),(R u80 (R u72 Z811 72) 80)⟩,⟨Z1553,Z5280,Z1553,Z1553⟩,⟨(R u49 Z2578 49),(R Z6002 u44 44),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3536,(R Z7085 u98 98),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3817,(R Z7319 u64 64),(R u65 Z67 65)⟩,⟨(R Z1036 u88 88),Z4604,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R (R Z1867 u98 98) u104 104),(R Z5456 u103 103),(R (R Z1867 u98 98) u104 104),(R (R Z1867 u98 98) u104 104)⟩,⟨(R u120 (R (R Z2889 u88 88) u104 104) 120),(R Z6402 u88 88),(R u120 (R (R Z2889 u88 88) u104 104) 120),(R u120 (R (R Z2889 u88 88) u104 104) 120)⟩⟩,⟨⟨(R u72 Z289 72),Z4188,(R (R Z7530 u64 64) u98 98),(R u72 Z289 72)⟩,⟨Z1212,Z5104,Z1212,Z1212⟩,⟨(R Z2212 u44 44),Z5597,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3079,(R Z6634 u44 44),Z3079,Z3079⟩⟩,⟨⟨Z554,Z4330,(R (R (R Z7645 u44 44) u88 88) u98 98),Z554⟩,⟨Z1441,Z5211,Z1441,Z1441⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),(R Z5729 u103 103),(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,⟨Z3335,(R Z6921 u28 28),Z3335,Z3335⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4468,(R (R Z7781 u44 44) u64 64),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1591 93),(R Z5319 u103 103),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2616 113),(R Z6074 u44 44),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3589,(R Z7113 u88 88),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3866,(R (R Z7352 u28 28) u64 64),(R u65 Z117 65)⟩,⟨Z1096,(R Z4647 u103 103),Z1096,Z1096⟩,⟨Z1946,(R Z5483 u103 103),Z1946,Z1946⟩,⟨(R u106 Z2975 106),(R Z6458 u88 88),(R u106 Z2975 106),(R u106 Z2975 106)⟩⟩,⟨⟨(R u72 Z329 72),Z4212,(R Z7547 u44 44),(R u72 Z329 72)⟩,⟨Z1307,Z5126,Z1307,Z1307⟩,⟨(R u106 Z2271 106),(R Z5626 u103 103),(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨Z3100,(R Z6795 u28 28),Z3100,Z3100⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4360,(R Z7680 u88 88),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1472 29),Z5232,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u113 Z2508 113),Z5780,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3390,(R (R Z6974 u88 88) u104 104),Z3390,Z3390⟩⟩,⟨⟨Z929,Z4496,Z7835,Z929⟩,⟨(R u80 Z1651 80),Z5358,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u120 Z2672 120),Z6154,(R u120 Z2672 120),(R u120 Z2672 120)⟩,⟨Z3641,(R Z7146 u104 104),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3722,(R (R Z7230 u88 88) u104 104),(R u65 Z21 65)⟩,⟨Z983,Z4550,Z983,Z983⟩,⟨Z1788,Z5403,Z1788,Z1788⟩,⟨(R u120 Z2772 120),(R Z6245 u88 88),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R u72 Z186 72),Z4134,(R Z7494 u44 44),(R u72 Z186 72)⟩,⟨(R Z1145 u88 88),Z5063,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2035,Z5532,Z2035,Z2035⟩,⟨Z3023,(R Z6534 u98 98),Z3023,Z3023⟩⟩,⟨⟨Z459,Z4252,(R (R Z7590 u44 44) u98 98),Z459⟩,⟨Z1354,Z5154,Z1354,Z1354⟩,⟨(R u109 Z2324 109),Z5671,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3261 u125 125),(R Z6833 u28 28),(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨Z750,Z4401,(R (R Z7729 u28 28) u64 64),Z750⟩,⟨(R u29 Z1505 29),(R Z5260 u103 103),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2530 49),Z5867,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3495,(R (R Z7021 u44 44) u64 64),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3767,(R Z7267 u104 104),(R u1 Z38 1)⟩,⟨(R Z1011 u28 28),Z4586,(R Z1011 u28 28),(R Z1011 u28 28)⟩,⟨Z1828,Z5437,Z1828,Z1828⟩,⟨(R u120 Z2815 120),(R Z6362 u98 98),(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨(R Z268 u8 8),(R Z4159 u103 103),(R (R Z7515 u28 28) u44 44),(R Z268 u8 8)⟩,⟨Z1192,Z5089,Z1192,Z1192⟩,⟨(R u106 Z2178 106),(R Z5560 u103 103),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨Z3045,Z6590,Z3045,Z3045⟩⟩,⟨⟨(R u12 Z516 12),Z4296,(R (R (R Z7633 u28 28) u88 88) u98 98),(R u12 Z516 12)⟩,⟨Z1393,Z5191,Z1393,Z1393⟩,⟨(R u45 Z2398 45),(R Z5709 u103 103),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R u120 Z3307 120),(R Z6865 u44 44),(R u120 Z3307 120),(R u120 Z3307 120)⟩⟩,⟨⟨(R u80 (R u72 Z818 72) 80),Z4436,(R (R (R Z7753 u44 44) u64 64) u98 98),(R u80 (R u72 Z818 72) 80)⟩,⟨(R u29 Z1557 29),(R Z5287 u103 103),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2588 49),Z6022,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3546,Z7089,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3824,Z7330,(R u1 Z89 1)⟩,⟨(R Z1041 u88 88),Z4619,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1871,Z5463,Z1871,Z1871⟩,⟨Z2893,(R Z6418 u104 104),Z2893,Z2893⟩⟩,⟨⟨Z314,Z4196,Z7534,Z314⟩,⟨(R (R Z1227 u8 8) u56 56),Z5109,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨Z2223,Z5602,Z2223,Z2223⟩,⟨Z3086,Z6658,Z3086,Z3086⟩⟩,⟨⟨(R Z559 u76 76),Z4336,(R (R Z7653 u44 44) u88 88),(R Z559 u76 76)⟩,⟨Z1448,Z5216,Z1448,Z1448⟩,⟨(R u80 Z2480 80),Z5742,(R u80 Z2480 80),(R u80 Z2480 80)⟩,⟨Z3351,(R Z6947 u88 88),Z3351,Z3351⟩⟩,⟨⟨Z901,Z4472,(R (R Z7798 u44 44) u104 104),Z901⟩,⟨(R u93 Z1595 93),Z5330,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R Z2649 u56 56),Z6094,(R Z2649 u56 56),(R Z2649 u56 56)⟩,⟨Z3613,(R Z7124 u28 28),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3881,(R Z7356 u98 98),(R u65 Z127 65)⟩,⟨Z1107,Z4682,Z1107,Z1107⟩,⟨(R (R Z1974 u104 104) u110 110),Z5498,(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨(R u126 Z2983 126),(R Z6474 u88 88),(R u126 Z2983 126),(R u126 Z2983 126)⟩⟩,⟨⟨Z340,Z4218,Z7555,Z340⟩,⟨Z1327,(R Z5130 u103 103),Z1327,Z1327⟩,⟨(R u106 Z2279 106),Z5638,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨(R u126 Z3202 126),(R Z6806 u88 88),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4369,(R (R Z7688 u28 28) u98 98),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1477 29),Z5238,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u113 Z2513 113),(R Z5793 u103 103),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3437,(R (R Z6984 u28 28) u104 104),Z3437,Z3437⟩⟩,⟨⟨Z933,Z4514,Z933,Z933⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5367,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2694 49),Z6178,(R u49 Z2694 49),(R u49 Z2694 49)⟩,⟨Z3649,(R Z7154 u44 44),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3737,(R Z7239 u28 28),(R u65 Z25 65)⟩,⟨Z988,Z4555,Z988,Z988⟩,⟨Z1800,Z5418,Z1800,Z1800⟩,⟨(R u120 Z2776 120),(R Z6251 u28 28),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R u1 Z200 1),Z4139,(R Z7500 u64 64),(R u1 Z200 1)⟩,⟨Z1154,Z5068,Z1154,Z1154⟩,⟨(R (R Z2054 u8 8) u56 56),Z5537,(R (R Z2054 u8 8) u56 56),(R (R Z2054 u8 8) u56 56)⟩,⟨Z3030,(R Z6546 u98 98),Z3030,Z3030⟩⟩,⟨⟨(R u12 Z473 12),Z4262,(R Z7597 u104 104),(R u12 Z473 12)⟩,⟨Z1358,Z5160,Z1358,Z1358⟩,⟨(R u45 Z2333 45),Z5677,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u126 Z3293 126),(R Z6842 u98 98),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R u80 Z758 80),Z4410,(R Z7735 u98 98),(R u80 Z758 80)⟩,⟨(R u93 Z1528 93),Z5267,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2550 113),Z5966,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3501,Z7054,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3794,Z7307,(R u1 Z42 1)⟩,⟨Z1019,(R Z4590 u103 103),Z1019,Z1019⟩,⟨Z1837,Z5444,Z1837,Z1837⟩,⟨(R u120 Z2822 120),(R Z6370 u104 104),(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨(R u72 Z275 72),Z4170,(R Z7522 u98 98),(R u72 Z275 72)⟩,⟨(R Z1196 u88 88),Z5093,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R (R u106 (R Z2187 u98 98) 106) u110 110),Z5576,(R (R u106 (R Z2187 u98 98) 106) u110 110),(R (R u106 (R Z2187 u98 98) 106) u110 110)⟩,⟨Z3049,(R (R Z6602 u44 44) u104 104),Z3049,Z3049⟩⟩,⟨⟨(R u12 Z521 12),Z4312,(R (R Z7637 u28 28) u88 88),(R u12 Z521 12)⟩,⟨Z1406,Z5198,Z1406,Z1406⟩,⟨(R u109 Z2421 109),Z5716,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3319,(R Z6877 u64 64),Z3319,Z3319⟩⟩,⟨⟨Z830,Z4447,(R Z7770 u104 104),Z830⟩,⟨(R u29 Z1567 29),Z5300,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2602 113),Z6038,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3564,Z7093,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3848,(R (R Z7336 u44 44) u88 88),(R u1 Z99 1)⟩,⟨Z1065,(R Z4628 u103 103),Z1065,Z1065⟩,⟨(R Z1920 u103 103),Z5470,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2934 113),Z6434,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z318,Z4202,(R (R Z7539 u44 44) u104 104),Z318⟩,⟨(R u29 Z1261 29),Z5115,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2236,Z5608,Z2236,Z2236⟩,⟨Z3092,Z6678,Z3092,Z3092⟩⟩,⟨⟨(R Z563 u76 76),Z4345,(R (R Z7661 u88 88) u104 104),(R Z563 u76 76)⟩,⟨Z1457,Z5222,Z1457,Z1457⟩,⟨(R u49 Z2494 49),(R Z5753 u103 103),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3359,(R Z6951 u104 104),Z3359,Z3359⟩⟩,⟨⟨Z907,(R Z4483 u103 103),(R Z7806 u104 104),Z907⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),Z5335,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R Z2653 u56 56),(R Z6122 u88 88),(R Z2653 u56 56),(R Z2653 u56 56)⟩,⟨Z3617,(R (R Z7130 u44 44) u98 98),Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z139,Z3885,(R (R Z7370 u44 44) u104 104),Z139⟩,⟨Z1114,Z4699,Z1114,Z1114⟩,⟨Z1983,Z5511,Z1983,Z1983⟩,⟨(R u126 (R u106 Z2989 106) 126),(R (R Z6494 u28 28) u98 98),(R u126 (R u106 Z2989 106) 126),(R u126 (R u106 Z2989 106) 126)⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),(R Z4224 u103 103),(R (R Z7567 u28 28) u88 88),(R u80 (R u72 Z381 72) 80)⟩,⟨(R Z1333 u28 28),Z5137,(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨(R u45 Z2297 45),Z5646,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u126 (R (R Z3208 u110 110) u125 125) 126),(R Z6817 u64 64),(R u126 (R (R Z3208 u110 110) u125 125) 126),(R u126 (R (R Z3208 u110 110) u125 125) 126)⟩⟩,⟨⟨Z689,Z4377,(R (R Z7692 u28 28) u98 98),Z689⟩,⟨(R u93 Z1486 93),Z5244,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2517 113),Z5806,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3454,(R (R Z6994 u44 44) u98 98),Z3454,Z3454⟩⟩,⟨⟨Z954,(R Z4522 u103 103),Z954,Z954⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5373,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2719 113),(R Z6187 u88 88),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3675,(R Z7176 u88 88),Z3675,Z3675⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3691,Z7206,(R u1 Z5 1)⟩,⟨Z967,Z4532,Z967,Z967⟩,⟨(R Z1737 u42 42),(R Z5382 u103 103),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R Z2757 u56 56),(R Z6202 u104 104),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R u12 Z161 12),Z4124,(R (R Z7382 u44 44) u64 64),(R u12 Z161 12)⟩,⟨Z1127,Z4726,Z1127,Z1127⟩,⟨Z1996,Z5521,Z1996,Z1996⟩,⟨Z3000,(R Z6514 u28 28),Z3000,Z3000⟩⟩,⟨⟨(R u1 Z408 1),Z4235,(R Z7576 u88 88),(R u1 Z408 1)⟩,⟨Z1345,Z5143,Z1345,Z1345⟩,⟨(R u45 Z2304 45),Z5657,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R Z3234 u64 64),(R (R Z6822 u44 44) u88 88),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u80 Z708 80),Z4386,(R (R (R Z7705 u28 28) u44 44) u104 104),(R u80 Z708 80)⟩,⟨(R u93 Z1493 93),(R Z5250 u103 103),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2522,(R Z5825 u103 103),Z2522,Z2522⟩,⟨Z3463,Z7003,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3759,(R (R Z7249 u98 98) u104 104),(R u65 Z30 65)⟩,⟨Z995,(R Z4560 u103 103),Z995,Z995⟩,⟨(R Z1817 u103 103),Z5425,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2801,Z6270,Z2801,Z2801⟩⟩,⟨⟨Z244,Z4148,(R (R Z7505 u44 44) u88 88),Z244⟩,⟨Z1164,Z5078,Z1164,Z1164⟩,⟨(R u45 Z2096 45),Z5545,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨Z3035,(R (R Z6566 u64 64) u98 98),Z3035,Z3035⟩⟩,⟨⟨(R u106 Z503 106),Z4273,(R Z7608 u104 104),(R u106 Z503 106)⟩,⟨Z1380,(R Z5169 u103 103),Z1380,Z1380⟩,⟨(R u45 Z2385 45),(R Z5686 u103 103),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R u120 Z3299 120),(R Z6855 u64 64),(R u120 Z3299 120),(R u120 Z3299 120)⟩⟩,⟨⟨(R u80 (R u72 Z805 72) 80),Z4424,(R (R Z7744 u98 98) u104 104),(R u80 (R u72 Z805 72) 80)⟩,⟨(R u93 Z1534 93),Z5276,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨Z2575,(R Z5990 u98 98),Z2575,Z2575⟩,⟨Z3522,Z7082,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3811,(R Z7312 u104 104),(R u65 Z63 65)⟩,⟨Z1030,Z4600,Z1030,Z1030⟩,⟨Z1864,Z5453,Z1864,Z1864⟩,⟨(R u120 Z2877 120),Z6394,(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨(R u72 Z286 72),Z4180,(R Z7527 u98 98),(R u72 Z286 72)⟩,⟨Z1202,Z5101,Z1202,Z1202⟩,⟨Z2209,Z5589,Z2209,Z2209⟩,⟨(R (R Z3076 u28 28) u44 44),(R Z6622 u104 104),(R (R Z3076 u28 28) u44 44),(R (R Z3076 u28 28) u44 44)⟩⟩,⟨⟨Z531,Z4322,(R (R (R Z7642 u28 28) u64 64) u88 88),Z531⟩,⟨Z1411,Z5208,Z1411,Z1411⟩,⟨(R (R Z2457 u16 16) u44 44),Z5724,(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,⟨Z3327,(R Z6909 u104 104),Z3327,Z3327⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4460,(R Z7777 u44 44),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1582 93),Z5313,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2613 113),(R Z6062 u98 98),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3574,(R (R Z7107 u28 28) u88 88),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3860,(R (R Z7345 u28 28) u104 104),(R u1 Z104 1)⟩,⟨(R u93 Z1083 93),(R Z4639 u103 103),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1942,Z5478,Z1942,Z1942⟩,⟨(R (R Z2967 u42 42) u62 62),(R (R Z6450 u28 28) u88 88),(R (R Z2967 u42 42) u62 62),(R (R Z2967 u42 42) u62 62)⟩⟩,⟨⟨(R Z324 u8 8),Z4208,(R Z7544 u104 104),(R Z324 u8 8)⟩,⟨(R u93 Z1293 93),Z5121,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2241,Z5620,Z2241,Z2241⟩,⟨Z3097,(R Z6741 u44 44),Z3097,Z3097⟩⟩,⟨⟨(R (R (R u12 Z589 12) u28 28) u44 44),Z4351,(R (R Z7669 u44 44) u88 88),(R (R (R u12 Z589 12) u28 28) u44 44)⟩,⟨(R u29 Z1468 29),(R Z5227 u103 103),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u49 Z2505 49),Z5774,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3382,(R Z6960 u28 28),Z3382,Z3382⟩⟩,⟨⟨Z925,Z4493,(R (R Z7816 u64 64) u104 104),Z925⟩,⟨Z1639,Z5353,Z1639,Z1639⟩,⟨Z2664,(R Z6142 u44 44),Z2664,Z2664⟩,⟨Z3633,Z7139,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3716,(R (R Z7227 u28 28) u88 88),(R u1 Z18 1)⟩,⟨Z971,Z4536,Z971,Z971⟩,⟨Z1782,(R Z5391 u103 103),Z1782,Z1782⟩,⟨(R u126 Z2768 126),Z6226,(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨(R u72 Z179 72),Z4131,(R Z7491 u98 98),(R u72 Z179 72)⟩,⟨(R Z1142 u88 88),Z5060,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2003,Z5526,Z2003,Z2003⟩,⟨Z3009,(R Z6527 u28 28),Z3009,Z3009⟩⟩,⟨⟨(R u65 Z446 65),Z4244,(R Z7582 u28 28),(R u65 Z446 65)⟩,⟨Z1349,(R Z5149 u103 103),Z1349,Z1349⟩,⟨(R u109 Z2319 109),(R Z5664 u103 103),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3258 u125 125),(R Z6830 u28 28),(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨(R Z746 u16 16),(R Z4392 u103 103),(R (R (R Z7717 u28 28) u44 44) u64 64),(R Z746 u16 16)⟩,⟨(R u29 Z1501 29),Z5257,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2526 49),Z5854,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3488,(R Z7011 u104 104),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z35,Z3763,Z7259,Z35⟩,⟨Z1002,Z4572,Z1002,Z1002⟩,⟨Z1822,Z5432,Z1822,Z1822⟩,⟨Z2807,Z6350,Z2807,Z2807⟩⟩,⟨⟨Z257,Z4155,(R (R Z7512 u28 28) u98 98),Z257⟩,⟨Z1172,Z5083,Z1172,Z1172⟩,⟨(R u109 Z2121 109),Z5554,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z3042,Z6578,Z3042,Z3042⟩⟩,⟨⟨Z512,Z4290,(R Z7622 u64 64),Z512⟩,⟨Z1388,Z5182,Z1388,Z1388⟩,⟨(R u45 Z2395 45),Z5699,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R u126 Z3303 126),(R (R Z6862 u64 64) u104 104),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),Z4432,(R (R Z7749 u44 44) u98 98),(R u80 (R u72 Z812 72) 80)⟩,⟨(R u29 Z1554 29),Z5282,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2579 49),Z6006,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3540,Z7086,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3818,(R Z7320 u88 88),(R u65 Z69 65)⟩,⟨(R Z1037 u88 88),Z4611,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R Z1868 u98 98),Z5458,(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨(R u120 (R (R Z2890 u88 88) u104 104) 120),(R Z6406 u28 28),(R u120 (R (R Z2890 u88 88) u104 104) 120),(R u120 (R (R Z2890 u88 88) u104 104) 120)⟩⟩,⟨⟨Z290,Z4190,(R Z7531 u104 104),Z290⟩,⟨(R (R Z1224 u8 8) u56 56),Z5105,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R Z2214 u44 44),Z5598,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3080,(R Z6638 u44 44),Z3080,Z3080⟩⟩,⟨⟨Z555,Z4332,(R (R Z7646 u88 88) u98 98),Z555⟩,⟨Z1443,Z5212,Z1443,Z1443⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),(R Z5731 u103 103),(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,⟨Z3337,(R Z6924 u104 104),Z3337,Z3337⟩⟩,⟨⟨Z883,Z4469,(R Z7786 u64 64),Z883⟩,⟨(R u93 Z1592 93),Z5322,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2617 113),Z6078,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3591,(R (R Z7117 u64 64) u88 88),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3868,(R Z7353 u98 98),(R u65 Z118 65)⟩,⟨Z1098,(R Z4648 u103 103),Z1098,Z1098⟩,⟨Z1948,(R Z5487 u103 103),Z1948,Z1948⟩,⟨(R u126 (R u106 Z2978 106) 126),(R (R Z6462 u88 88) u104 104),(R u126 (R u106 Z2978 106) 126),(R u126 (R u106 Z2978 106) 126)⟩⟩,⟨⟨(R u72 Z331 72),Z4214,(R Z7548 u44 44),(R u72 Z331 72)⟩,⟨Z1315,Z5127,Z1315,Z1315⟩,⟨Z2273,(R Z5627 u103 103),Z2273,Z2273⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z6798 u104 104),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4366,(R (R Z7684 u64 64) u88 88),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1473 29),Z5234,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u113 Z2509 113),Z5782,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3432,(R (R Z6975 u44 44) u88 88),Z3432,Z3432⟩⟩,⟨⟨Z930,Z4502,Z7844,Z930⟩,⟨(R Z1654 u88 88),Z5363,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u120 Z2673 120),Z6162,(R u120 Z2673 120),(R u120 Z2673 120)⟩,⟨Z3642,(R Z7147 u104 104),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3724,(R (R Z7231 u44 44) u88 88),(R u65 Z22 65)⟩,⟨Z984,Z4551,Z984,Z984⟩,⟨Z1789,Z5407,Z1789,Z1789⟩,⟨(R u120 Z2773 120),(R Z6246 u88 88),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R Z191 u76 76),Z4135,Z7495,(R Z191 u76 76)⟩,⟨(R Z1147 u88 88),Z5064,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2041,Z5533,Z2041,Z2041⟩,⟨Z3026,(R (R Z6538 u98 98) u104 104),Z3026,Z3026⟩⟩,⟨⟨(R u12 Z460 12),Z4254,(R Z7591 u98 98),(R u12 Z460 12)⟩,⟨Z1355,Z5156,Z1355,Z1355⟩,⟨(R u109 Z2326 109),(R Z5672 u103 103),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3263 u125 125),(R Z6839 u98 98),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u80 Z755 80),Z4402,(R (R Z7732 u28 28) u64 64),(R u80 Z755 80)⟩,⟨(R u29 Z1506 29),Z5262,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2531 49),Z5954,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3496,Z7029,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3771,(R (R Z7271 u64 64) u104 104),(R u1 Z39 1)⟩,⟨(R Z1013 u28 28),Z4587,(R Z1013 u28 28),(R Z1013 u28 28)⟩,⟨Z1830,Z5438,Z1830,Z1830⟩,⟨(R u120 Z2817 120),Z6365,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨(R Z269 u8 8),(R Z4160 u103 103),(R Z7516 u28 28),(R Z269 u8 8)⟩,⟨Z1193,Z5090,Z1193,Z1193⟩,⟨(R (R u106 (R Z2183 u98 98) 106) u110 110),(R Z5561 u103 103),(R (R u106 (R Z2183 u98 98) 106) u110 110),(R (R u106 (R Z2183 u98 98) 106) u110 110)⟩,⟨Z3046,Z6594,Z3046,Z3046⟩⟩,⟨⟨(R u12 Z517 12),Z4302,(R (R Z7634 u28 28) u88 88),(R u12 Z517 12)⟩,⟨Z1394,Z5194,Z1394,Z1394⟩,⟨(R u109 Z2409 109),Z5711,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R u120 Z3308 120),(R (R Z6868 u44 44) u64 64),(R u120 Z3308 120),(R u120 Z3308 120)⟩⟩,⟨⟨(R u80 Z819 80),(R Z4439 u103 103),(R (R Z7758 u64 64) u98 98),(R u80 Z819 80)⟩,⟨(R u29 Z1564 29),(R Z5289 u103 103),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2589 49),(R Z6026 u64 64),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3547,Z7090,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3825,(R (R Z7332 u28 28) u88 88),(R u1 Z90 1)⟩,⟨Z1042,Z4620,Z1042,Z1042⟩,⟨(R u45 Z1873 45),Z5464,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u49 Z2895 49),(R Z6422 u44 44),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z315,Z4198,Z7535,Z315⟩,⟨Z1254,Z5110,Z1254,Z1254⟩,⟨Z2224,Z5603,Z2224,Z2224⟩,⟨Z3087,Z6662,Z3087,Z3087⟩⟩,⟨⟨(R Z560 u76 76),(R Z4338 u103 103),(R Z7654 u88 88),(R Z560 u76 76)⟩,⟨Z1450,Z5217,Z1450,Z1450⟩,⟨(R (R Z2482 u104 104) u110 110),Z5744,(R (R Z2482 u104 104) u110 110),(R (R Z2482 u104 104) u110 110)⟩,⟨Z3352,(R Z6948 u28 28),Z3352,Z3352⟩⟩,⟨⟨Z903,Z4474,(R (R Z7799 u44 44) u104 104),Z903⟩,⟨Z1606,Z5331,Z1606,Z1606⟩,⟨(R Z2650 u56 56),Z6106,(R Z2650 u56 56),(R Z2650 u56 56)⟩,⟨Z3614,(R Z7126 u28 28),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3882,(R Z7362 u104 104),(R u65 Z128 65)⟩,⟨Z1108,Z4683,Z1108,Z1108⟩,⟨(R (R Z1975 u98 98) u110 110),Z5500,(R (R Z1975 u98 98) u110 110),(R (R Z1975 u98 98) u110 110)⟩,⟨(R u126 (R u106 Z2984 106) 126),(R Z6478 u88 88),(R u126 (R u106 Z2984 106) 126),(R u126 (R u106 Z2984 106) 126)⟩⟩,⟨⟨Z343,Z4219,(R Z7556 u64 64),Z343⟩,⟨(R Z1328 u28 28),Z5132,(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨(R u106 Z2280 106),Z5640,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨(R u126 (R (R Z3205 u110 110) u125 125) 126),(R Z6807 u28 28),(R u126 (R (R Z3205 u110 110) u125 125) 126),(R u126 (R (R Z3205 u110 110) u125 125) 126)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4370,(R (R (R Z7689 u28 28) u98 98) u104 104),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1483 29),(R Z5239 u103 103),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u113 Z2514 113),(R Z5795 u103 103),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3439,(R Z6987 u28 28),Z3439,Z3439⟩⟩,⟨⟨Z934,Z4516,Z934,Z934⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5368,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2708 113),Z6179,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3651,Z7165,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3739,(R (R Z7240 u28 28) u104 104),(R u65 Z26 65)⟩,⟨Z989,Z4556,Z989,Z989⟩,⟨(R Z1812 u103 103),Z5419,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u126 Z2777 126),(R Z6254 u98 98),(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨(R u65 Z221 65),Z4140,(R (R Z7501 u28 28) u88 88),(R u65 Z221 65)⟩,⟨Z1155,Z5070,Z1155,Z1155⟩,⟨(R (R Z2055 u8 8) u56 56),Z5539,(R (R Z2055 u8 8) u56 56),(R (R Z2055 u8 8) u56 56)⟩,⟨Z3031,(R Z6550 u98 98),Z3031,Z3031⟩⟩,⟨⟨Z491,Z4266,(R Z7598 u44 44),Z491⟩,⟨Z1359,Z5162,Z1359,Z1359⟩,⟨(R u45 Z2338 45),Z5679,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u126 Z3294 126),(R (R Z6847 u64 64) u98 98),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R u80 Z759 80),Z4418,(R (R Z7740 u64 64) u98 98),(R u80 Z759 80)⟩,⟨(R u126 (R u93 Z1530 93) 126),Z5268,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R u113 Z2552 113),Z5974,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3505,(R Z7057 u28 28),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3795,(R Z7308 u88 88),(R u1 Z43 1)⟩,⟨Z1023,(R Z4591 u103 103),Z1023,Z1023⟩,⟨(R Z1839 u44 44),Z5445,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R Z2839 u103 103),(R Z6374 u44 44),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u72 Z276 72),Z4171,(R (R Z7523 u98 98) u104 104),(R u72 Z276 72)⟩,⟨(R Z1197 u88 88),(R Z5094 u103 103),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R (R u106 (R Z2188 u98 98) 106) u110 110),Z5578,(R (R u106 (R Z2188 u98 98) 106) u110 110),(R (R u106 (R Z2188 u98 98) 106) u110 110)⟩,⟨Z3050,(R Z6606 u104 104),Z3050,Z3050⟩⟩,⟨⟨(R u12 Z522 12),Z4314,(R (R Z7638 u28 28) u88 88),(R u12 Z522 12)⟩,⟨Z1407,Z5199,Z1407,Z1407⟩,⟨(R u109 Z2424 109),(R Z5717 u103 103),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3320,Z6887,Z3320,Z3320⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4450,(R Z7771 u104 104),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1568 29),Z5302,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2603 113),Z6046,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3566,(R Z7094 u64 64),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3852,(R Z7341 u88 88),(R u1 Z100 1)⟩,⟨(R u93 Z1070 93),(R Z4630 u103 103),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1924,Z5472,Z1924,Z1924⟩,⟨(R Z2942 u125 125),Z6438,(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨Z320,Z4203,(R Z7540 u104 104),Z320⟩,⟨(R u93 Z1281 93),Z5116,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2237,Z5614,Z2237,Z2237⟩,⟨Z3093,Z6682,Z3093,Z3093⟩⟩,⟨⟨Z564,Z4346,(R (R Z7662 u88 88) u104 104),Z564⟩,⟨(R Z1462 u76 76),Z5223,(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R u49 Z2495 49),Z5755,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3372,(R Z6952 u44 44),Z3372,Z3372⟩⟩,⟨⟨Z908,(R Z4484 u103 103),(R (R Z7807 u64 64) u104 104),Z908⟩,⟨(R (R Z1630 u16 16) u64 64),Z5339,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R Z2654 u56 56),(R Z6126 u28 28),(R Z2654 u56 56),(R Z2654 u56 56)⟩,⟨Z3618,(R Z7131 u98 98),Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z141,Z3886,(R Z7371 u104 104),Z141⟩,⟨Z1116,Z4700,Z1116,Z1116⟩,⟨Z1984,Z5512,Z1984,Z1984⟩,⟨(R u126 Z2990 126),(R Z6498 u28 28),(R u126 Z2990 126),(R u126 Z2990 126)⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z4230,(R (R Z7570 u88 88) u104 104),(R u80 (R u72 Z384 72) 80)⟩,⟨Z1335,Z5138,Z1335,Z1335⟩,⟨(R u45 Z2298 45),Z5651,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u126 (R (R Z3209 u110 110) u125 125) 126),(R (R Z6818 u28 28) u88 88),(R u126 (R (R Z3209 u110 110) u125 125) 126),(R u126 (R (R Z3209 u110 110) u125 125) 126)⟩⟩,⟨⟨(R Z692 u16 16),Z4378,(R (R Z7695 u28 28) u98 98),(R Z692 u16 16)⟩,⟨(R u93 Z1487 93),Z5246,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2518 113),Z5808,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3455,(R Z6995 u98 98),Z3455,Z3455⟩⟩,⟨⟨Z957,(R Z4523 u103 103),Z957,Z957⟩,⟨Z1731,(R Z5374 u103 103),Z1731,Z1731⟩,⟨(R u113 Z2720 113),(R Z6190 u28 28),(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3680,Z7202,Z3680,Z3680⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3696,(R Z7207 u104 104),(R u1 Z8 1)⟩,⟨Z968,Z4533,Z968,Z968⟩,⟨Z1765,Z5384,Z1765,Z1765⟩,⟨(R u126 (R u120 Z2762 120) 126),Z6210,(R u126 (R u120 Z2762 120) 126),(R u126 (R u120 Z2762 120) 126)⟩⟩,⟨⟨(R Z164 u8 8),Z4126,Z7390,(R Z164 u8 8)⟩,⟨Z1131,Z5057,Z1131,Z1131⟩,⟨Z1998,Z5522,Z1998,Z1998⟩,⟨Z3005,(R Z6518 u28 28),Z3005,Z3005⟩⟩,⟨⟨(R u1 Z414 1),Z4236,(R (R Z7577 u64 64) u88 88),(R u1 Z414 1)⟩,⟨Z1346,Z5145,Z1346,Z1346⟩,⟨(R u45 Z2305 45),Z5658,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R Z3235 u64 64),(R Z6823 u88 88),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R Z722 u110 110),Z4388,(R (R Z7706 u28 28) u104 104),(R Z722 u110 110)⟩,⟨(R u93 Z1494 93),Z5252,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2523 49),(R Z5827 u103 103),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3464,(R Z7008 u64 64),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3760,(R (R Z7250 u44 44) u98 98),(R u65 Z31 65)⟩,⟨Z996,Z4565,Z996,Z996⟩,⟨Z1818,Z5426,Z1818,Z1818⟩,⟨Z2802,Z6274,Z2802,Z2802⟩⟩,⟨⟨Z247,Z4151,(R Z7506 u88 88),Z247⟩,⟨Z1165,Z5079,Z1165,Z1165⟩,⟨(R Z2107 u42 42),Z5548,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z3037,(R (R Z6567 u64 64) u98 98),Z3037,Z3037⟩⟩,⟨⟨(R u106 Z504 106),Z4280,(R (R Z7611 u64 64) u104 104),(R u106 Z504 106)⟩,⟨(R Z1381 u28 28),(R Z5171 u103 103),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u45 Z2386 45),Z5693,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3300,(R (R Z6856 u44 44) u104 104),Z3300,Z3300⟩⟩,⟨⟨(R u80 Z806 80),Z4426,(R (R Z7746 u98 98) u104 104),(R u80 Z806 80)⟩,⟨(R u126 (R u93 Z1535 93) 126),(R Z5277 u103 103),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u49 Z2576 49),Z5994,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3528,(R Z7083 u88 88),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3813,Z7314,(R u65 Z64 65)⟩,⟨Z1031,Z4602,Z1031,Z1031⟩,⟨(R (R Z1865 u98 98) u104 104),Z5454,(R (R Z1865 u98 98) u104 104),(R (R Z1865 u98 98) u104 104)⟩,⟨(R u120 (R Z2887 u104 104) 120),(R Z6398 u64 64),(R u120 (R Z2887 u104 104) 120),(R u120 (R Z2887 u104 104) 120)⟩⟩,⟨⟨(R u72 Z287 72),Z4186,(R Z7528 u98 98),(R u72 Z287 72)⟩,⟨Z1203,Z5102,Z1203,Z1203⟩,⟨(R Z2210 u44 44),Z5592,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R (R (R Z3077 u28 28) u44 44) u64 64),(R (R Z6626 u64 64) u104 104),(R (R (R Z3077 u28 28) u44 44) u64 64),(R (R (R Z3077 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z550,Z4326,(R (R Z7643 u88 88) u98 98),Z550⟩,⟨Z1412,Z5209,Z1412,Z1412⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),(R Z5726 u103 103),(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,⟨Z3328,Z6918,Z3328,Z3328⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4466,(R Z7778 u44 44),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1583 93),Z5317,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2614 113),Z6066,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3575,(R (R Z7110 u88 88) u104 104),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3861,(R (R Z7346 u28 28) u44 44),(R u65 Z115 65)⟩,⟨Z1091,(R Z4640 u103 103),Z1091,Z1091⟩,⟨Z1943,Z5480,Z1943,Z1943⟩,⟨(R Z2970 u42 42),(R (R Z6451 u28 28) u88 88),(R Z2970 u42 42),(R Z2970 u42 42)⟩⟩,⟨⟨(R Z325 u8 8),Z4210,(R (R Z7545 u64 64) u104 104),(R Z325 u8 8)⟩,⟨(R u93 Z1299 93),Z5122,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u106 Z2269 106),Z5622,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨Z3098,(R Z6771 u104 104),Z3098,Z3098⟩⟩,⟨⟨(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),Z4352,(R (R (R Z7672 u44 44) u64 64) u88 88),(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44)⟩,⟨(R u29 Z1469 29),Z5229,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u113 Z2506 113),Z5776,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3384,(R Z6963 u104 104),Z3384,Z3384⟩⟩,⟨⟨Z926,Z4494,(R (R Z7822 u44 44) u64 64),Z926⟩,⟨(R u80 Z1642 80),Z5354,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u120 Z2667 120),Z6146,(R u120 Z2667 120),(R u120 Z2667 120)⟩,⟨Z3635,(R Z7144 u64 64),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3718,(R (R Z7228 u88 88) u98 98),(R u65 Z19 65)⟩,⟨Z979,Z4542,Z979,Z979⟩,⟨Z1783,(R Z5392 u103 103),Z1783,Z1783⟩,⟨(R u126 Z2769 126),Z6238,(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨(R u72 Z180 72),Z4132,Z7492,(R u72 Z180 72)⟩,⟨(R Z1143 u88 88),Z5061,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2031,Z5527,Z2031,Z2031⟩,⟨Z3012,(R (R Z6530 u28 28) u64 64),Z3012,Z3012⟩⟩,⟨⟨(R u65 Z447 65),Z4250,(R (R Z7587 u28 28) u64 64),(R u65 Z447 65)⟩,⟨Z1350,Z5151,Z1350,Z1350⟩,⟨(R u109 Z2321 109),Z5666,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3259 u125 125),(R (R Z6831 u28 28) u104 104),(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨(R Z747 u16 16),Z4398,(R (R Z7722 u28 28) u64 64),(R Z747 u16 16)⟩,⟨(R u29 Z1502 29),Z5258,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2528 49),Z5856,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3489,(R (R Z7015 u64 64) u104 104),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3764,(R (R Z7265 u44 44) u104 104),(R u1 Z36 1)⟩,⟨Z1005,Z4578,Z1005,Z1005⟩,⟨Z1824,Z5433,Z1824,Z1824⟩,⟨(R Z2809 u56 56),(R Z6354 u88 88),(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨Z264,Z4156,(R Z7513 u28 28),Z264⟩,⟨Z1174,Z5087,Z1174,Z1174⟩,⟨(R u109 Z2122 109),Z5556,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3043,Z6582,Z3043,Z3043⟩⟩,⟨⟨(R u12 Z513 12),Z4291,Z7625,(R u12 Z513 12)⟩,⟨Z1390,Z5184,Z1390,Z1390⟩,⟨(R u45 Z2396 45),Z5701,(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨(R u126 (R u120 Z3304 120) 126),(R Z6863 u44 44),(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨(R u80 Z813 80),Z4434,(R (R Z7750 u44 44) u98 98),(R u80 Z813 80)⟩,⟨(R u29 Z1555 29),Z5284,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2586 49),Z6010,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3542,(R Z7087 u104 104),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3821,(R Z7321 u28 28),(R Z87 u98 98)⟩,⟨(R Z1038 u88 88),Z4612,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R Z1869 u104 104),Z5459,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u120 (R (R Z2891 u88 88) u104 104) 120),(R Z6410 u98 98),(R u120 (R (R Z2891 u88 88) u104 104) 120),(R u120 (R (R Z2891 u88 88) u104 104) 120)⟩⟩,⟨⟨Z298,Z4194,(R Z7532 u44 44),Z298⟩,⟨(R (R Z1225 u8 8) u56 56),Z5106,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨Z2219,Z5599,Z2219,Z2219⟩,⟨Z3082,(R (R Z6651 u44 44) u64 64),Z3082,Z3082⟩⟩,⟨⟨Z556,Z4333,(R (R (R Z7651 u64 64) u88 88) u98 98),Z556⟩,⟨Z1444,Z5213,Z1444,Z1444⟩,⟨(R u80 Z2468 80),Z5738,(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3339,(R Z6925 u44 44),Z3339,Z3339⟩⟩,⟨⟨Z894,Z4470,Z7789,Z894⟩,⟨(R u93 Z1593 93),Z5328,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2628,Z6082,Z2628,Z2628⟩,⟨Z3593,(R (R Z7120 u28 28) u104 104),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3875,(R (R Z7354 u98 98) u104 104),(R u65 Z125 65)⟩,⟨Z1101,Z4675,Z1101,Z1101⟩,⟨(R (R (R Z1971 u98 98) u104 104) u110 110),Z5494,(R (R (R Z1971 u98 98) u104 104) u110 110),(R (R (R Z1971 u98 98) u104 104) u110 110)⟩,⟨(R u126 Z2979 126),(R (R Z6466 u44 44) u88 88),(R u126 Z2979 126),(R u126 Z2979 126)⟩⟩,⟨⟨(R u72 Z332 72),Z4215,(R (R Z7551 u44 44) u64 64),(R u72 Z332 72)⟩,⟨Z1316,Z5128,Z1316,Z1316⟩,⟨Z2274,(R Z5629 u103 103),Z2274,Z2274⟩,⟨(R u126 Z3195 126),(R Z6799 u44 44),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4367,(R (R Z7686 u64 64) u88 88),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1475 29),Z5235,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u113 Z2510 113),(R Z5790 u103 103),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3433,(R (R Z6982 u28 28) u98 98),Z3433,Z3433⟩⟩,⟨⟨Z931,Z4510,Z7846,Z931⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5364,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2678,(R Z6166 u64 64),Z2678,Z2678⟩,⟨Z3644,(R Z7148 u104 104),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3733,(R Z7235 u88 88),(R u65 Z23 65)⟩,⟨Z985,Z4552,Z985,Z985⟩,⟨Z1791,Z5409,Z1791,Z1791⟩,⟨(R u126 (R u120 Z2774 120) 126),(R Z6247 u88 88),(R u126 (R u120 Z2774 120) 126),(R u126 (R u120 Z2774 120) 126)⟩⟩,⟨⟨Z194,Z4136,Z7497,Z194⟩,⟨Z1148,(R Z5065 u103 103),Z1148,Z1148⟩,⟨(R Z2052 u8 8),(R Z5534 u103 103),(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨Z3028,(R (R Z6541 u44 44) u98 98),Z3028,Z3028⟩⟩,⟨⟨(R u12 Z462 12),Z4256,(R Z7592 u98 98),(R u12 Z462 12)⟩,⟨Z1356,(R Z5157 u103 103),Z1356,Z1356⟩,⟨(R (R (R u109 Z2328 109) u110 110) u125 125),Z5674,(R (R (R u109 Z2328 109) u110 110) u125 125),(R (R (R u109 Z2328 109) u110 110) u125 125)⟩,⟨(R u126 Z3291 126),(R (R Z6840 u98 98) u104 104),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R u80 Z756 80),Z4403,(R (R Z7733 u98 98) u104 104),(R u80 Z756 80)⟩,⟨(R u29 Z1508 29),Z5263,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2532 49),Z5958,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3498,Z7039,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3773,(R (R Z7277 u44 44) u64 64),(R u1 Z40 1)⟩,⟨Z1017,Z4588,Z1017,Z1017⟩,⟨Z1831,Z5442,Z1831,Z1831⟩,⟨(R u120 Z2818 120),Z6366,(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨(R Z270 u8 8),Z4166,(R Z7517 u28 28),(R Z270 u8 8)⟩,⟨Z1194,Z5091,Z1194,Z1194⟩,⟨(R (R u106 (R Z2184 u98 98) 106) u110 110),(R Z5565 u103 103),(R (R u106 (R Z2184 u98 98) 106) u110 110),(R (R u106 (R Z2184 u98 98) 106) u110 110)⟩,⟨Z3047,(R Z6598 u64 64),Z3047,Z3047⟩⟩,⟨⟨(R u12 Z518 12),Z4304,(R (R (R Z7635 u28 28) u88 88) u104 104),(R u12 Z518 12)⟩,⟨Z1395,Z5195,Z1395,Z1395⟩,⟨(R u109 Z2411 109),Z5712,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3317,(R Z6873 u64 64),Z3317,Z3317⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),(R Z4440 u103 103),(R Z7761 u98 98),(R u80 (R u72 Z823 72) 80)⟩,⟨(R u29 Z1565 29),(R Z5291 u103 103),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2590 49),Z6030,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3550,Z7091,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3830,(R (R Z7333 u88 88) u98 98),(R u1 Z91 1)⟩,⟨(R u29 Z1044 29),(R Z4626 u103 103),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u109 Z1905 109),(R Z5465 u103 103),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2907 49),Z6426,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z316,Z4199,Z7537,Z316⟩,⟨(R u29 Z1255 29),Z5112,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2225,Z5605,Z2225,Z2225⟩,⟨Z3088,Z6666,Z3088,Z3088⟩⟩,⟨⟨(R Z561 u76 76),(R Z4339 u103 103),(R (R Z7659 u64 64) u88 88),(R Z561 u76 76)⟩,⟨Z1452,Z5219,Z1452,Z1452⟩,⟨(R u49 Z2490 49),Z5746,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3353,(R Z6949 u98 98),Z3353,Z3353⟩⟩,⟨⟨Z904,Z4476,(R (R Z7800 u44 44) u104 104),Z904⟩,⟨(R (R Z1627 u16 16) u28 28),(R Z5332 u103 103),(R (R Z1627 u16 16) u28 28),(R (R Z1627 u16 16) u28 28)⟩,⟨(R Z2651 u56 56),Z6114,(R Z2651 u56 56),(R Z2651 u56 56)⟩,⟨Z3615,(R Z7128 u98 98),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3883,(R Z7363 u44 44),(R u65 Z129 65)⟩,⟨Z1109,Z4691,Z1109,Z1109⟩,⟨(R (R (R Z1976 u98 98) u104 104) u110 110),Z5502,(R (R (R Z1976 u98 98) u104 104) u110 110),(R (R (R Z1976 u98 98) u104 104) u110 110)⟩,⟨(R u126 Z2985 126),(R Z6486 u88 88),(R u126 Z2985 126),(R u126 Z2985 126)⟩⟩,⟨⟨(R Z352 u103 103),Z4220,Z7559,(R Z352 u103 103)⟩,⟨(R Z1329 u28 28),Z5133,(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨(R u106 Z2282 106),Z5642,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R u126 (R Z3206 u125 125) 126),(R Z6810 u104 104),(R u126 (R Z3206 u125 125) 126),(R u126 (R Z3206 u125 125) 126)⟩⟩,⟨⟨Z671,Z4372,(R (R (R Z7690 u28 28) u44 44) u98 98),Z671⟩,⟨(R u93 Z1484 93),Z5241,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2515 113),Z5802,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3451,(R Z6992 u98 98),Z3451,Z3451⟩⟩,⟨⟨Z936,Z4519,Z936,Z936⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5370,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2713 113),Z6182,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3656,Z7174,Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3741,(R (R Z7241 u28 28) u44 44),(R u65 Z27 65)⟩,⟨Z990,(R Z4557 u103 103),Z990,Z990⟩,⟨(R Z1813 u103 103),Z5420,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u126 Z2778 126),Z6258,(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨(R u65 Z226 65),Z4142,(R (R Z7502 u88 88) u98 98),(R u65 Z226 65)⟩,⟨Z1158,Z5072,Z1158,Z1158⟩,⟨(R (R Z2056 u8 8) u56 56),Z5541,(R (R Z2056 u8 8) u56 56),(R (R Z2056 u8 8) u56 56)⟩,⟨Z3032,(R Z6554 u98 98),Z3032,Z3032⟩⟩,⟨⟨(R u106 Z492 106),Z4268,(R (R Z7605 u44 44) u104 104),(R u106 Z492 106)⟩,⟨Z1360,Z5164,Z1360,Z1360⟩,⟨Z2382,(R Z5681 u103 103),Z2382,Z2382⟩,⟨(R u120 Z3295 120),(R Z6848 u104 104),(R u120 Z3295 120),(R u120 Z3295 120)⟩⟩,⟨⟨(R u80 Z760 80),Z4419,(R (R (R Z7741 u44 44) u98 98) u104 104),(R u80 Z760 80)⟩,⟨(R u93 Z1531 93),(R Z5269 u103 103),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2553 113),Z5978,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3506,(R Z7058 u98 98),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3799,(R Z7309 u28 28),(R u1 Z44 1)⟩,⟨Z1024,(R Z4592 u103 103),Z1024,Z1024⟩,⟨Z1852,(R Z5446 u103 103),Z1852,Z1852⟩,⟨(R u120 Z2867 120),Z6378,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R u72 Z277 72),Z4172,(R (R Z7524 u44 44) u98 98),(R u72 Z277 72)⟩,⟨(R Z1198 u88 88),Z5096,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2189,Z5580,Z2189,Z2189⟩,⟨Z3052,(R Z6610 u104 104),Z3052,Z3052⟩⟩,⟨⟨Z524,Z4316,(R (R Z7639 u28 28) u88 88),Z524⟩,⟨Z1408,(R Z5200 u103 103),Z1408,Z1408⟩,⟨(R Z2433 u103 103),Z5719,(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3321,(R Z6893 u104 104),Z3321,Z3321⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4451,(R Z7774 u104 104),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1569 29),Z5304,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2604 113),Z6050,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3568,(R Z7099 u104 104),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3854,(R (R Z7342 u64 64) u88 88),(R u1 Z101 1)⟩,⟨(R u93 Z1076 93),(R Z4631 u103 103),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1936,(R Z5473 u103 103),Z1936,Z1936⟩,⟨Z2946,Z6442,Z2946,Z2946⟩⟩,⟨⟨(R Z321 u8 8),Z4204,(R Z7541 u104 104),(R Z321 u8 8)⟩,⟨(R u93 Z1286 93),Z5117,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2238,Z5616,Z2238,Z2238⟩,⟨Z3094,Z6690,Z3094,Z3094⟩⟩,⟨⟨(R u12 Z567 12),Z4347,(R (R Z7663 u88 88) u104 104),(R u12 Z567 12)⟩,⟨(R Z1463 u76 76),Z5224,(R Z1463 u76 76),(R Z1463 u76 76)⟩,⟨(R u49 Z2497 49),Z5760,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3373,Z6953,Z3373,Z3373⟩⟩,⟨⟨Z920,Z4490,(R Z7810 u104 104),Z920⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),Z5343,(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R u120 Z2659 120),(R Z6130 u98 98),(R u120 Z2659 120),(R u120 Z2659 120)⟩,⟨Z3619,(R (R Z7136 u64 64) u98 98),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u12 Z149 12),Z3963,(R Z7372 u104 104),(R u12 Z149 12)⟩,⟨Z1117,Z4706,Z1117,Z1117⟩,⟨Z1986,Z5515,Z1986,Z1986⟩,⟨(R u126 (R u106 Z2991 106) 126),(R (R Z6502 u28 28) u104 104),(R u126 (R u106 Z2991 106) 126),(R u126 (R u106 Z2991 106) 126)⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z4231,(R (R Z7571 u44 44) u88 88),(R u80 (R u72 Z390 72) 80)⟩,⟨Z1336,Z5139,Z1336,Z1336⟩,⟨(R u45 Z2299 45),Z5653,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3211,(R (R Z6819 u88 88) u98 98),Z3211,Z3211⟩⟩,⟨⟨(R Z694 u16 16),Z4379,(R (R Z7697 u28 28) u104 104),(R Z694 u16 16)⟩,⟨(R u93 Z1489 93),Z5247,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2519 113),Z5810,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3456,(R (R Z7000 u64 64) u98 98),Z3456,Z3456⟩⟩,⟨⟨Z959,(R Z4524 u103 103),Z959,Z959⟩,⟨(R Z1734 u42 42),Z5376,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R Z2731 u125 125),(R Z6191 u28 28),(R Z2731 u125 125),(R Z2731 u125 125)⟩,⟨Z3684,(R Z7203 u88 88),Z3684,Z3684⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35278 ok35278)
