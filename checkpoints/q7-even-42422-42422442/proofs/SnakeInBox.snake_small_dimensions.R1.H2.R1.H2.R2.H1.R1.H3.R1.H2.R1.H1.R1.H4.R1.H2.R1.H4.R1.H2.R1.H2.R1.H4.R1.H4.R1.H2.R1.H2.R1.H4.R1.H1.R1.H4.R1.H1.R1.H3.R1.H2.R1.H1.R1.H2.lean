import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s40423 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 14020088513050675347516) (lf 7305793433487435923464) (lf 57349)) (node (lf 57728185999397) (lf 100066497314856) (lf 57728185999397) (lf 57728185999397)) (node (lf 565315) (lf 7084324429206577840156) (lf 565315) (lf 565315)) (node (lf 794719) (lf 8855401037858544992332) (lf 794719) (lf 794719))) (node (node (lf 1122313) (lf 3408159) (lf 9076861015148939018260) (lf 1122313)) (node (lf 96218744414351) (lf 1008905283517022260) (lf 96218744414351) (lf 96218744414351)) (node (lf 119311039013061) (lf 918834384642424872) (lf 119311039013061) (lf 119311039013061)) (node (lf 9003074085041038983332) (lf 96767426281486) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 1224988445433233416) (lf 3440973) (lf 1044949474571255888) (lf 1224988445433233416)) (node (lf 65424633258007) (lf 1080976073842098252) (lf 65424633258007) (lf 65424633258007)) (node (lf 1071978771065159878) (lf 8855401020266358947884) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 132507057873069) (lf 118758397141030) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 10537312397) (lf 3539325) (lf 10537312397) (lf 10537312397)) (node (lf 2056381) (lf 1080958476085461008) (lf 2056381) (lf 2056381)) (node (lf 12618104422856248573974) (lf 8265105214304626065460) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 7986913395) (lf 1130537660177088582) (lf 7986913395) (lf 7986913395)))) (node (node (node (lf 1597579) (lf 16913400000) (lf 7674584201973245181964) (lf 1597579)) (node (lf 11745452171) (lf 138549404860456) (lf 11745452171) (lf 11745452171)) (node (lf 13758963909) (lf 7896017197248293535772) (lf 13758963909) (lf 13758963909)) (node (lf 1843423) (lf 1135030259856408672) (lf 1843423) (lf 1843423))) (node (node (lf 2885804043) (lf 3375401) (lf 792724804888477732) (lf 2885804043)) (node (lf 105564995961004) (lf 1008906378532118582) (lf 105564995961004) (lf 105564995961004)) (node (lf 1663051) (lf 1008918473160097832) (lf 1663051) (lf 1663051)) (node (lf 16040911047) (lf 138003206012948) (lf 16040911047) (lf 16040911047))) (node (node (lf 1946329107) (lf 3318163) (lf 972891881070002232) (lf 1946329107)) (node (lf 100617327796375) (lf 117658683949142) (lf 100617327796375) (lf 100617327796375)) (node (lf 62128917192721) (lf 8264961095818015064110) (lf 62128917192721) (lf 62128917192721)) (node (lf 9298240007368015970476) (lf 114361021718608) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 319523) (lf 107214463729680) (lf 319523) (lf 319523)) (node (lf 4094074925) (lf 1008905279020367888) (lf 4094074925) (lf 4094074925)) (node (lf 9076798001593970114710) (lf 8855337975369133785142) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 68727329300533) (lf 138004682965102) (lf 68727329300533) (lf 68727329300533)))) (node (node (node (lf 10000343173) (lf 3482023) (lf 1062968268711362572) (lf 10000343173)) (node (lf 95119232770189) (lf 963864884029186092) (lf 95119232770189) (lf 95119232770189)) (node (lf 13490512007) (lf 8855355975473992138780) (lf 13490512007) (lf 13490512007)) (node (lf 1876131) (lf 882790748243132424) (lf 1876131) (lf 1876131))) (node (node (lf 42334217805837) (lf 3506485) (lf 8560226089090658467876) (lf 42334217805837)) (node (lf 8929043885775664726162) (lf 1008911880586788928) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 100344237589254090412032012) (lf 7527055302971760164908) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1080992019110461640) (lf 1062934734277804054) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 188423) (lf 3309929) (lf 1044953873959944260) (lf 188423)) (node (lf 4362543159) (lf 138549404876924) (lf 4362543159) (lf 4362543159)) (node (lf 1761491) (lf 8855355985369596788782) (lf 1761491) (lf 1761491)) (node (lf 16040943791) (lf 1130517868027969592) (lf 16040943791) (lf 16040943791))) (node (node (lf 99517413499013) (lf 123158389325840) (lf 99517413499013) (lf 99517413499013)) (node (lf 1564735) (lf 1080969471201902608) (lf 1564735) (lf 1564735)) (node (lf 2056413) (lf 1080963974583681078) (lf 2056413) (lf 2056413)) (node (lf 7986667575) (lf 792710509358055432) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 2617368583) (lf 3457297) (lf 9076861011850404134926) (lf 2617368583)) (node (lf 8707709976289488437388) (lf 963877534318641198) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 57729796874249) (lf 900815587817930792) (lf 57729796874249) (lf 57729796874249)) (node (lf 7852630117) (lf 738675560435449868) (lf 7852630117) (lf 7852630117))) (node (node (lf 7527046286980775231620) (lf 3195205) (lf 7674737338654227218470) (lf 7527046286980775231620)) (node (lf 103916265447573) (lf 1008916280780783688) (lf 103916265447573) (lf 103916265447573)) (node (lf 8707854107422429315212) (lf 8855256905078282829868) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 68727060930667) (lf 118758262923300) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 3825393685) (lf 3178869) (lf 1108013066178445416) (lf 3825393685)) (node (lf 105565532897460) (lf 100059182333968) (lf 105565532897460) (lf 105565532897460)) (node (lf 16443449493) (lf 8855256909476329340980) (lf 16443449493) (lf 16443449493)) (node (lf 132507192074417) (lf 1044942876092203076) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 88859811120685952352403462) (lf 918841536836894748) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1441187619047702584) (lf 1080987063388209168) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 8389369933) (lf 1080969472141819968) (lf 8389369933) (lf 8389369933)) (node (lf 7986815033) (lf 6789149491433807593480) (lf 7986815033) (lf 7986815033))))) (node (node (node (node (lf 77978150488493595035746308) (lf 16980549869) (lf 7674737322161552801800) (lf 77978150488493595035746308)) (node (lf 10920940896786378440740) (lf 109964249595944) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 1614019) (lf 8264916049926136627228) (lf 1614019) (lf 1614019)) (node (lf 15101321431) (lf 9298167931624653324364) (lf 15101321431) (lf 15101321431))) (node (node (lf 2751537157) (lf 3522847) (lf 828759098526203926) (lf 2751537157)) (node (lf 131403384938639) (lf 1080971125033140276) (lf 131403384938639) (lf 131403384938639)) (node (lf 119310502109321) (lf 1135007169977434152) (lf 119310502109321) (lf 119310502109321)) (node (lf 7047274535) (lf 1130531059349127182) (lf 7047274535) (lf 7047274535))) (node (node (lf 1204243) (lf 3211601) (lf 129756869034092) (lf 1204243)) (node (lf 93696104730989123407855638) (lf 112158642372675) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1071978771065127054) (lf 1008900882987483180) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 132507057823949) (lf 1062940781927301158) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 157234323701774) (lf 3441023) (lf 157234323701774) (lf 157234323701774)) (node (lf 2056383) (lf 819750793317302288) (lf 2056383) (lf 2056383)) (node (lf 135804653084887) (lf 8855446060660679245876) (lf 135804653084887) (lf 135804653084887)) (node (lf 16577896691) (lf 1044949473161969744) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 1089541) (lf 138554573062336) (lf 828759097855115276) (lf 1089541)) (node (lf 24741897609229) (lf 783720904101576748) (lf 24741897609229) (lf 24741897609229)) (node (lf 13490495621) (lf 7896026204447548293148) (lf 13490495621) (lf 13490495621)) (node (lf 15101272273) (lf 1130481580922486792) (lf 15101272273) (lf 15101272273))) (node (node (lf 11476787339) (lf 3375405) (lf 8560036937906308562980) (lf 11476787339)) (node (lf 131954281685166) (lf 1135007172595253302) (lf 131954281685166) (lf 131954281685166)) (node (lf 13758980235) (lf 1008923970718318632) (lf 13758980235) (lf 13758980235)) (node (lf 15503777959) (lf 1130533258775068692) (lf 15503777959) (lf 15503777959))) (node (node (lf 29139004465157) (lf 3473761) (lf 1044953873154637880) (lf 29139004465157)) (node (lf 135802505322663) (lf 1080987068958376032) (lf 135802505322663) (lf 135802505322663)) (node (lf 15101206733) (lf 7379562416274619760686) (lf 15101206733) (lf 15101206733)) (node (lf 69826572574827) (lf 127555161251944) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1368227) (lf 109955994902544) (lf 1368227) (lf 1368227)) (node (lf 8389107757) (lf 864791188308672528) (lf 8389107757) (lf 8389107757)) (node (lf 15101272265) (lf 8265060179407863906358) (lf 15101272265) (lf 15101272265)) (node (lf 16443662517) (lf 1130533264412213352) (lf 16443662517) (lf 16443662517)))) (node (node (node (lf 11074117765) (lf 3178761) (lf 792723703900438542) (lf 11074117765)) (node (lf 97318390243469) (lf 1135001675037114412) (lf 97318390243469) (lf 97318390243469)) (node (lf 15503777927) (lf 963856090620674076) (lf 15503777927) (lf 15503777927)) (node (lf 1892515) (lf 936833943771676680) (lf 1892515) (lf 1892515))) (node (node (lf 81000834017453136196747268) (lf 3391803) (lf 9076734923155465437220) (lf 81000834017453136196747268)) (node (lf 64325255864357) (lf 1135012670153392192) (lf 64325255864357) (lf 64325255864357)) (node (lf 100344827939109294114897932) (lf 9297942734051098345516) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 131957033582792) (lf 1107970730551590934) (lf 131957033582792) (lf 131957033582792))) (node (node (lf 5838921751) (lf 3162479) (lf 8560226107782356140102) (lf 5838921751)) (node (lf 466999) (lf 774704900767711248) (lf 466999) (lf 466999)) (node (lf 14430134419) (lf 8855401021365870575662) (lf 14430134419) (lf 14430134419)) (node (lf 62129856946281) (lf 1130531062167699512) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1026919682631049378) (lf 138546787147792) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 8523358271) (lf 1080973869248479248) (lf 8523358271) (lf 8523358271)) (node (lf 2056415) (lf 8265042170506912530496) (lf 2056415) (lf 2056415)) (node (lf 69826975031351) (lf 7674512142180183867400) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 4765048839) (lf 3375385) (lf 7674584206371291693076) (lf 4765048839)) (node (lf 34637770711055) (lf 1135002774548742190) (lf 34637770711055) (lf 34637770711055)) (node (lf 12101532530700077023240) (lf 1080959575597105192) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 7852564517) (lf 1130504670935449612) (lf 7852564517) (lf 7852564517))) (node (node (lf 1140973575) (lf 3162439) (lf 118759605272632) (lf 1140973575)) (node (lf 103915996881045) (lf 1135017070347386952) (lf 103915996881045) (lf 103915996881045)) (node (lf 14966988999) (lf 7896071249239915102252) (lf 14966988999) (lf 14966988999)) (node (lf 59930564993069) (lf 1062939682415673380) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 153933104447496) (lf 3375481) (lf 9076870070726705397868) (lf 153933104447496)) (node (lf 516157) (lf 117653515862032) (lf 516157) (lf 516157)) (node (lf 1098999269854691524) (lf 8855301945472603127860) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 16175177961) (lf 1130534361507938372) (lf 16175177961) (lf 16175177961))) (node (node (lf 819750800901554310) (lf 1008913529384468508) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 175926223011896) (lf 131949851967504) (lf 175926223011896) (lf 175926223011896)) (node (lf 15101305037) (lf 918844283602698312) (lf 15101305037) (lf 15101305037)) (node (lf 206716105818168) (lf 882802293115224072) (lf 206716105818168) (lf 206716105818168))))) (node (node (node (node (lf 1335429) (lf 14093884496544902529118) (lf 8560226073697495678984) (lf 1335429)) (node (lf 3154485291) (lf 117658683621416) (lf 3154485291) (lf 3154485291)) (node (lf 1613893) (lf 7379481341585722294300) (lf 1613893) (lf 1613893)) (node (lf 1585320401457348688) (lf 1135019264740130892) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 79791760605864921497911300) (lf 3309861) (lf 972878684648570902) (lf 79791760605864921497911300)) (node (lf 8781442908838841073806) (lf 864791194952532022) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 128107132035209) (lf 105561572507688) (lf 128107132035209) (lf 128107132035209)) (node (lf 7986798663) (lf 1130494775867523092) (lf 7986798663) (lf 7986798663))) (node (node (lf 10134659219) (lf 3408215) (lf 1108015262517346412) (lf 10134659219)) (node (lf 101717107957911) (lf 1008923977362178134) (lf 101717107957911) (lf 101717107957911)) (node (lf 62127843418185) (lf 7084360467899201519662) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507057627309) (lf 1130538757541249062) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1288081174635397134) (lf 112163272884259) (lf 1288081174635397134) (lf 1288081174635397134)) (node (lf 1400987) (lf 1008901980485435408) (lf 1400987) (lf 1400987)) (node (lf 135804250415255) (lf 1080962875072053300) (lf 135804250415255) (lf 135804250415255)) (node (lf 16577880243) (lf 1130534362313244752) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 4630585349) (lf 3219847) (lf 7231952416195958210572) (lf 4630585349)) (node (lf 59926403915789) (lf 819749701120606252) (lf 59926403915789) (lf 59926403915789)) (node (lf 8412634141899923931268) (lf 7896071240443822080028) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 876645) (lf 738675560167014408) (lf 876645) (lf 876645))) (node (node (lf 15944059559947) (lf 3457327) (lf 1044931881579905060) (lf 15944059559947)) (node (lf 7717969971) (lf 900825483422752832) (lf 7717969971) (lf 7717969971)) (node (lf 59928820162635) (lf 1080987063388209192) (lf 59928820162635) (lf 59928820162635)) (node (lf 7047258153) (lf 138000521674774) (lf 7047258153) (lf 7047258153))) (node (node (lf 12147925139) (lf 3162467) (lf 9076861034940148318264) (lf 12147925139)) (node (lf 9076653869361651925142) (lf 123156242088032) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16175079633) (lf 7527172397661583638574) (lf 16175079633) (lf 16175079633)) (node (lf 69826438324271) (lf 130853696135278) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 29140078370853) (lf 112155286855696) (lf 29140078370853) (lf 29140078370853)) (node (lf 12953559197) (lf 1008906378532012048) (lf 12953559197) (lf 12953559197)) (node (lf 761931) (lf 8265105215404137693238) (lf 761931) (lf 761931)) (node (lf 16443547829) (lf 1071986464089030764) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 13221798021) (lf 3178765) (lf 936845489046421518) (lf 13221798021)) (node (lf 103915460010125) (lf 864786796906020910) (lf 103915460010125) (lf 103915460010125)) (node (lf 57729259987013) (lf 783720896249823272) (lf 57729259987013) (lf 57729259987013)) (node (lf 1990851) (lf 1044920334828765192) (lf 1990851) (lf 1990851))) (node (node (lf 95118293049477) (lf 3375425) (lf 936845490657034278) (lf 95118293049477)) (node (lf 93091568025198314593337380) (lf 918844280247222307) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 130306155323589) (lf 7896017206044386557996) (lf 130306155323589) (lf 130306155323589)) (node (lf 109412288176133265261412394) (lf 96768030367780) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 118209782145159) (lf 3309935) (lf 1044953874765250640) (lf 118209782145159)) (node (lf 3825639465) (lf 918820090991050768) (lf 3825639465) (lf 3825639465)) (node (lf 14564352149) (lf 9298167915131978907694) (lf 14564352149) (lf 14564352149)) (node (lf 1657386792662171752) (lf 1130537659237564472) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 1368103) (lf 13087260688) (lf 1368103) (lf 1368103)) (node (lf 516143) (lf 1008918473160097808) (lf 516143) (lf 516143)) (node (lf 1728667) (lf 7896125303430559924288) (lf 1728667) (lf 1728667)) (node (lf 135805928259798) (lf 972859992011096072) (lf 135805928259798) (lf 135805928259798)))) (node (node (node (lf 13355786375) (lf 3490073) (lf 7674674278363839266836) (lf 13355786375)) (node (lf 11142328850567594852366) (lf 95665967882286) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 128106595147973) (lf 864790088797028392) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638241477) (lf 118757658820620) (lf 15638241477) (lf 15638241477))) (node (node (lf 9961448974183116652550) (lf 3342663) (lf 1098979475960266808) (lf 9961448974183116652550)) (node (lf 9002857885867424759956) (lf 963882476215304227) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14966988943) (lf 8855337969871575646252) (lf 14966988943) (lf 14966988943)) (node (lf 62129722466349) (lf 1130538757407031332) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1286299) (lf 3187075) (lf 1286299) (lf 1286299)) (node (lf 516139) (lf 783720896249823248) (lf 516139) (lf 516139)) (node (lf 1098999269451923604) (lf 8265042163909842763828) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 16175177905) (lf 118760544624710) (lf 16175177905) (lf 16175177905))) (node (node (lf 8486322024707295297670) (lf 1135014318951071772) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1581247) (lf 819740897712603164) (lf 1581247) (lf 1581247)) (node (lf 2072797) (lf 963880279876485192) (lf 2072797) (lf 2072797)) (node (lf 1024123) (lf 1044931879700856840) (lf 1024123) (lf 1024123))))) (node (node (node (node (lf 1335431) (lf 16980517057) (lf 792711609138135052) (lf 1335431)) (node (lf 90068884478223274941366282) (lf 123151745310760) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 11953832472922519257092) (lf 8855220867485170778140) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 193520556818512) (lf 9298239994716249522262) (lf 193520556818512) (lf 193520556818512))) (node (node (lf 109960357789828) (lf 3227943) (lf 972891878788300822) (lf 109960357789828)) (node (lf 106114751783085) (lf 963870381587218467) (lf 106114751783085) (lf 106114751783085)) (node (lf 8560226109437932765320) (lf 1080973869248479272) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16577798375) (lf 882790749048438804) (lf 16577798375) (lf 16577798375))) (node (node (lf 14161207443) (lf 3539287) (lf 8560172056890246201400) (lf 14161207443)) (node (lf 135802505339063) (lf 1135024762163740707) (lf 135802505339063) (lf 135802505339063)) (node (lf 62127843418129) (lf 8855247898978539700270) (lf 62127843418129) (lf 62127843418129)) (node (lf 139104127393965) (lf 107763951951940) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 15033958556) (lf 107213926793232) (lf 15033958556) (lf 15033958556)) (node (lf 4362575925) (lf 819754091852234768) (lf 4362575925) (lf 4362575925)) (node (lf 8191327264458147414166) (lf 8855301946572114755638) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8389566579) (lf 138004280311912) (lf 8389566579) (lf 8389566579)))) (node (node (node (lf 2483200005) (lf 3326211) (lf 972885281047347212) (lf 2483200005)) (node (lf 11068532865973856059404) (lf 918828892922937388) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 98531217821732469624815622) (lf 8855337961075482624028) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1892581) (lf 96767426232328) (lf 1892581) (lf 1892581))) (node (node (lf 24740957921293) (lf 3326259) (lf 8560118002699601379364) (lf 24740957921293)) (node (lf 16308936883) (lf 918841539252813888) (lf 16308936883) (lf 16308936883)) (node (lf 59928820162573) (lf 131949851967528) (lf 59928820162573) (lf 59928820162573)) (node (lf 7047028777) (lf 1130517865746268182) (lf 7047028777) (lf 7047028777))) (node (node (lf 12147925125) (lf 3309923) (lf 972891881875308612) (lf 12147925125)) (node (lf 1515577) (lf 1135039060579942512) (lf 1515577) (lf 1515577)) (node (lf 132506252353737) (lf 9298059828740921819182) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507192090799) (lf 135251742646390) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 55528357404677) (lf 117653516083216) (lf 55528357404677) (lf 55528357404677)) (node (lf 16980091061) (lf 900825483422728208) (lf 16980091061) (lf 16980091061)) (node (lf 12765696389844770111562) (lf 8855446061760190873654) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 8523800679) (lf 1130538762238869612) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 1543577607) (lf 3244303) (lf 7674674275065304383502) (lf 1543577607)) (node (lf 8707709976289488486564) (lf 918841538044854318) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 57729259986953) (lf 1008900880973791272) (lf 57729259986953) (lf 57729259986953)) (node (lf 7315726437) (lf 1130534357481406472) (lf 7315726437) (lf 7315726437))) (node (node (lf 774704907278172292) (lf 3506497) (lf 1107982276497424422) (lf 774704907278172292)) (node (lf 99517816152213) (lf 963880277192015907) (lf 99517816152213) (lf 99517816152213)) (node (lf 130305886822541) (lf 810742499382820908) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040943819) (lf 882795697320525860) (lf 16040943819) (lf 16040943819))) (node (node (lf 963870385950048390) (lf 3441009) (lf 8707908152260916215888) (lf 963870385950048390)) (node (lf 532537) (lf 85770362912784) (lf 532537) (lf 532537)) (node (lf 16443482329) (lf 1135002772065714222) (lf 16443482329) (lf 16443482329)) (node (lf 132507192107241) (lf 936856485035114564) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 88858040197222780681601030) (lf 864776894858919964) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12953575599) (lf 1008923970718318608) (lf 12953575599) (lf 12953575599)) (node (lf 1810525) (lf 9298122889031309770816) (lf 1810525) (lf 1810525)) (node (lf 135805122822326) (lf 7674584199774221926408) (lf 135805122822326) (lf 135805122822326)))) (node (node (node (lf 11208417415) (lf 3473693) (lf 972885281584218132) (lf 11208417415)) (node (lf 97318524477583) (lf 900818886352863267) (lf 97318524477583) (lf 97318524477583)) (node (lf 114912455614601) (lf 1135006070465789992) (lf 114912455614601) (lf 114912455614601)) (node (lf 15906676901) (lf 1130533258238197772) (lf 15906676901) (lf 15906676901))) (node (node (lf 9346855575561) (lf 3457353) (lf 118760410579012) (lf 9346855575561)) (node (lf 1499191) (lf 1008918473160097859) (lf 1499191) (lf 1499191)) (node (lf 16040681615) (lf 8265060173910305767468) (lf 16040681615) (lf 16040681615)) (node (lf 68726792233005) (lf 1130504672680280102) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1279055281468375052) (lf 3416479) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 1564861) (lf 900814488306286608) (lf 1564861) (lf 1564861)) (node (lf 12618104422856248672326) (lf 8265060178308352278580) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 132506789224625) (lf 1130531063107223622) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 31338833174537) (lf 94568939094056) (lf 31338833174537) (lf 31338833174537)) (node (lf 12953526449) (lf 1080949679992406044) (lf 12953526449) (lf 12953526449)) (node (lf 16980353181) (lf 9298239987019668127816) (lf 16980353181) (lf 16980353181)) (node (lf 2056435) (lf 7674674271766769500168) (lf 2056435) (lf 2056435)))))) (node (node (node (node (node (lf 90117) (lf 14020088513050675216444) (lf 7674728314962298044424) (lf 90117)) (node (lf 57727112224777) (lf 105564055535656) (lf 57727112224777) (lf 57727112224777)) (node (lf 581699) (lf 7379472334386467536924) (lf 581699) (lf 581699)) (node (lf 8523604055) (lf 9298122895628379537484) (lf 8523604055) (lf 8523604055))) (node (node (lf 1140924423) (lf 3440927) (lf 7674584207470803320854) (lf 1140924423)) (node (lf 131403384971431) (lf 1008905279020490804) (lf 131403384971431) (lf 131403384971431)) (node (lf 128107132035269) (lf 963870381587218472) (lf 128107132035269) (lf 128107132035269)) (node (lf 1892455) (lf 138000521609230) (lf 1892455) (lf 1892455))) (node (node (lf 1225023080250851340) (lf 3457357) (lf 1062963873080770640) (lf 1225023080250851340)) (node (lf 65425170161703) (lf 1135019264605519939) (lf 65425170161703) (lf 65425170161703)) (node (lf 999913480043151502) (lf 9298122878036193493036) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 139104127639757) (lf 138003206160422) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 12684861589) (lf 3359103) (lf 12684861589) (lf 12684861589)) (node (lf 1564851) (lf 1135001672419213328) (lf 1564851) (lf 1564851)) (node (lf 119311441748167) (lf 8855401024664405458996) (lf 119311441748167) (lf 119311441748167)) (node (lf 7852679219) (lf 1130538759688732742) (lf 7852679219) (lf 7852679219)))) (node (node (node (lf 1335443) (lf 16913268928) (lf 8707601870102859120652) (lf 1335443)) (node (lf 15772016811) (lf 138551552344104) (lf 15772016811) (lf 15772016811)) (node (lf 125907840344261) (lf 8855247889082935050268) (lf 125907840344261) (lf 125907840344261)) (node (lf 15101305049) (lf 1135039055949430896) (lf 15101305049) (lf 15101305049))) (node (node (lf 9597722763) (lf 3424553) (lf 6789149506826970382372) (lf 9597722763)) (node (lf 1080969475564880044) (lf 1008913531129298998) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 7181279307) (lf 1080976068271767592) (lf 7181279307) (lf 7181279307)) (node (lf 16040911015) (lf 1044920335634071572) (lf 16040911015) (lf 16040911015))) (node (node (lf 3556941843) (lf 3375457) (lf 8560226100085774745656) (lf 3556941843)) (node (lf 135801968418983) (lf 117656200593475) (lf 135801968418983) (lf 135801968418983)) (node (lf 12396644407632368042000) (lf 8855256906177794457646) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 9298226494919463764140) (lf 138002669371472) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 352291) (lf 100066497314832) (lf 352291) (lf 352291)) (node (lf 4094074909) (lf 1080962874132037648) (lf 4094074909) (lf 4094074909)) (node (lf 15101272279) (lf 9298059833138968330294) (lf 15101272279) (lf 15101272279)) (node (lf 13724936101522781798452) (lf 138005085618292) (lf 13724936101522781798452) (lf 13724936101522781798452)))) (node (node (node (lf 11074084997) (lf 3514795) (lf 8707908114877520871436) (lf 11074084997)) (node (lf 130303739125925) (lf 963877534184423468) (lf 130303739125925) (lf 130303739125925)) (node (lf 127008023060679) (lf 918820094346887196) (lf 127008023060679) (lf 127008023060679)) (node (lf 1925351) (lf 1130511267736879112) (lf 1925351) (lf 1925351))) (node (node (lf 80999653353768227677749252) (lf 3359031) (lf 8707800041680603316260) (lf 80999653353768227677749252)) (node (lf 1482805) (lf 1008913531800387648) (lf 1482805) (lf 1482805)) (node (lf 100344827885064449117683724) (lf 7895990184446622285868) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 131957033582820) (lf 1130533258909286422) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 450583) (lf 3342697) (lf 1062968272469459012) (lf 450583)) (node (lf 4362543159) (lf 138546921832515) (lf 4362543159) (lf 4362543159)) (node (lf 1990867) (lf 9298077843139431333934) (lf 1990867) (lf 1990867)) (node (lf 16040911023) (lf 118759605100600) (lf 16040911023) (lf 16040911023))) (node (node (lf 125906229502117) (lf 131948912074768) (lf 125906229502117) (lf 125906229502117)) (node (lf 4362592311) (lf 105561572507664) (lf 4362592311) (lf 4362592311)) (node (lf 1810587) (lf 1135007170112225334) (lf 1810587) (lf 1810587)) (node (lf 69826975260759) (lf 6789032397843495747592) (lf 69826975260759) (lf 69826975260759)))) (node (node (node (lf 4764852231) (lf 3490065) (lf 7305586274501646270484) (lf 4764852231)) (node (lf 1433647) (lf 1008901984982138926) (lf 1433647) (lf 1433647)) (node (lf 12101532530700077023300) (lf 918829986595848232) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 7315693637) (lf 1130494775330652172) (lf 7315693637) (lf 7315693637))) (node (node (lf 918828892453707908) (lf 3227973) (lf 1044953871946678310) (lf 918828892453707908)) (node (lf 101716973625493) (lf 1080973869248479299) (lf 101716973625493) (lf 101716973625493)) (node (lf 8707854109071898083468) (lf 819749698637578284) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 62129722712141) (lf 138003206144036) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 3825393673) (lf 3277173) (lf 1108015265201700972) (lf 3825393673)) (node (lf 12416630964) (lf 105557411561488) (lf 12416630964) (lf 12416630964)) (node (lf 16443482309) (lf 7379562419573154644020) (lf 16443482309) (lf 16443482309)) (node (lf 16175194321) (lf 1130531062973005892) (lf 16175194321) (lf 16175194321))) (node (node (lf 100617059360903) (lf 963856087935901724) (lf 100617059360903) (lf 100617059360903)) (node (lf 1441187619047702584) (lf 1135030259721961488) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 6241755165) (lf 8265060189303468556360) (lf 6241755165) (lf 6241755165)) (node (lf 7852597305) (lf 972868788104249352) (lf 7852597305) (lf 7852597305))))) (node (node (node (node (lf 1106053) (lf 16980549853) (lf 972886380290555912) (lf 1106053)) (node (lf 10920940896786378440712) (lf 112155286634531) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 1630403) (lf 8855211860285916020764) (lf 1630403) (lf 1630403)) (node (lf 1843423) (lf 1008918475173527628) (lf 1843423) (lf 1843423))) (node (node (lf 2751602697) (lf 3178789) (lf 118759068188694) (lf 2751602697)) (node (lf 131404458745999) (lf 98966986276916) (lf 131404458745999) (lf 131404458745999)) (node (lf 128106595131529) (lf 100064014286888) (lf 128106595131529) (lf 128106595131529)) (node (lf 7986864231) (lf 1062934733740933134) (lf 7986864231) (lf 7986864231))) (node (node (lf 1543675923) (lf 3244369) (lf 130856380661870) (lf 1543675923)) (node (lf 93696104703966975552176150) (lf 112163273293900) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1071978770662473870) (lf 9298239971626505338924) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 132507057823917) (lf 1130533259983028262) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 157236471185422) (lf 3473791) (lf 157236471185422) (lf 157236471185422)) (node (lf 1466539) (lf 900815587817930768) (lf 1466539) (lf 1466539)) (node (lf 122610110881943) (lf 9298167918430513791028) (lf 122610110881943) (lf 122610110881943)) (node (lf 16443662547) (lf 1130531063778312272) (lf 16443662547) (lf 16443662547)))) (node (node (node (lf 872488965) (lf 3162371) (lf 936845488912203788) (lf 872488965)) (node (lf 59926403964965) (lf 878297596391964716) (lf 59926403964965) (lf 59926403964965)) (node (lf 15369609413) (lf 8855256896282189807644) (lf 15369609413) (lf 15369609413)) (node (lf 1843417) (lf 1130484879457419272) (lf 1843417) (lf 1843417))) (node (node (lf 13624270987) (lf 3391789) (lf 828759099465728036) (lf 13624270987)) (node (lf 131954281685164) (lf 100066497904694) (lf 131954281685164) (lf 131954281685164)) (node (lf 1925323) (lf 1080981565829988392) (lf 1925323) (lf 1925323)) (node (lf 9076870068535266164902) (lf 1130537656821645332) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 10182836931262867980292) (lf 3490145) (lf 1071975470918910008) (lf 10182836931262867980292)) (node (lf 135801968320663) (lf 1135030262339436640) (lf 135801968320663) (lf 135801968320663)) (node (lf 16174948557) (lf 7896071250339426730030) (lf 16174948557) (lf 16174948557)) (node (lf 62129856929839) (lf 138004279984232) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1400995) (lf 109955995164688) (lf 1400995) (lf 1400995)) (node (lf 8389107741) (lf 900819985864507408) (lf 8389107741) (lf 8389107741)) (node (lf 123159866687688) (lf 8855355989767643299894) (lf 123159866687688) (lf 123159866687688)) (node (lf 16980549861) (lf 1130534363923857512) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 13221601413) (lf 3211529) (lf 7674584203072756809742) (lf 13221601413)) (node (lf 130304007577765) (lf 1135014320024813612) (lf 130304007577765) (lf 130304007577765)) (node (lf 8486466154191170060422) (lf 9298239962830412316700) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1990891) (lf 1130517864806744072) (lf 1990891) (lf 1990891))) (node (node (lf 95118293049483) (lf 3473723) (lf 1044953871812460580) (lf 95118293049483)) (node (lf 64325255864341) (lf 1135014321366990912) (lf 64325255864341) (lf 64325255864341)) (node (lf 114912724082885) (lf 783720901618548780) (lf 114912724082885) (lf 114912724082885)) (node (lf 131957033566408) (lf 1130538756467507222) (lf 131957033566408) (lf 131957033566408))) (node (node (lf 3691175955) (lf 3211631) (lf 8707800060372300988486) (lf 3691175955)) (node (lf 4362543157) (lf 783712100156669968) (lf 4362543157) (lf 4362543157)) (node (lf 16309182611) (lf 9298122879135705120814) (lf 16309182611) (lf 16309182611)) (node (lf 62129856946257) (lf 1062950677531951160) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1026915284114751620) (lf 138551552344080) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 4228309039) (lf 1135017065582231568) (lf 4228309039) (lf 4228309039)) (node (lf 1826971) (lf 8855337980866691924032) (lf 1826971) (lf 1826971)) (node (lf 113039213249465437307715638) (lf 972858892499451912) (lf 113039213249465437307715638) (lf 113039213249465437307715638)))) (node (node (node (lf 9597689991) (lf 3408153) (lf 972868788909555732) (lf 9597689991)) (node (lf 61026049777679) (lf 1135014320159031342) (lf 61026049777679) (lf 61026049777679)) (node (lf 12101532530700077006856) (lf 1135002771930857512) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 6778560549) (lf 1130511268005314572) (lf 6778560549) (lf 6778560549))) (node (node (lf 3154255887) (lf 3211591) (lf 1044936280431722552) (lf 3154255887)) (node (lf 134702322458773) (lf 109962102554696) (lf 134702322458773) (lf 134702322458773)) (node (lf 16040730823) (lf 7527172396562072010796) (lf 16040730823) (lf 16040730823)) (node (lf 62129722662989) (lf 1130533259848810532) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 153935386165268) (lf 3408249) (lf 9076897092324469669996) (lf 153935386165268)) (node (lf 499763) (lf 123151745089552) (lf 499763) (lf 499763)) (node (lf 990910679371776148) (lf 864790092957876276) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 132507057856721) (lf 1130537660042870852) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1035927981531652258) (lf 1080949679992627228) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 106115691389105) (lf 138546921832464) (lf 106115691389105) (lf 106115691389105)) (node (lf 16980386013) (lf 8265105225299742343240) (lf 16980386013) (lf 16980386013)) (node (lf 206716105719864) (lf 891809492369981448) (lf 206716105719864) (lf 206716105719864))))) (node (node (node (node (lf 1597573) (lf 14093884496544902398014) (lf 8707800026287440527368) (lf 1597573)) (node (lf 3020251147) (lf 117653516083240) (lf 3020251147) (lf 3020251147)) (node (lf 55530505183301) (lf 7527055294175667142684) (lf 55530505183301) (lf 55530505183301)) (node (lf 1585320401457348688) (lf 8855446079352376918102) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 9195012228) (lf 3326245) (lf 8560117995003019984918) (lf 9195012228)) (node (lf 8781505959783715651726) (lf 900819991971561526) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 128107668906121) (lf 918844280247222312) (lf 128107668906121) (lf 128107668906121)) (node (lf 7986798631) (lf 96767426330644) (lf 7986798631) (lf 7986798631))) (node (node (lf 12013707411) (lf 3424599) (lf 7305793459875714990136) (lf 12013707411)) (node (lf 135802102669491) (lf 1080981565829988387) (lf 135802102669491) (lf 135802102669491)) (node (lf 44535388905489) (lf 7379508373079091216430) (lf 44535388905489) (lf 44535388905489)) (node (lf 139104127590605) (lf 101166882185272) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 15101075613) (lf 85766403489808) (lf 15101075613) (lf 15101075613)) (node (lf 2056363) (lf 1080959575597105168) (lf 2056363) (lf 2056363)) (node (lf 118211661586583) (lf 1135006070600597556) (lf 118211661586583) (lf 118211661586583)) (node (lf 16309182643) (lf 1130537660848177232) (lf 16309182643) (lf 16309182643)))) (node (node (node (lf 1409392645) (lf 3227907) (lf 7674674273965792755724) (lf 1409392645)) (node (lf 11068316684945203691532) (lf 864785697394393132) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 1630279) (lf 7527172387765978988572) (lf 1630279) (lf 1630279)) (node (lf 827427) (lf 1130493675550572552) (lf 827427) (lf 827427))) (node (node (lf 24740152582155) (lf 3195187) (lf 1098975077108449316) (lf 24740152582155)) (node (lf 92487031301390908245950482) (lf 900827140743299136) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 42336231399437) (lf 1135030259721961512) (lf 42336231399437) (lf 42336231399437)) (node (lf 7584161865) (lf 1130504671606538262) (lf 7584161865) (lf 7584161865))) (node (node (lf 99516339626117) (lf 3195235) (lf 7674737355146901635140) (lf 99516339626117)) (node (lf 9076626847213796245654) (lf 123153758814275) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123709085556937) (lf 7896107279136445759534) (lf 123709085556937) (lf 123709085556937)) (node (lf 110621361578709332567834670) (lf 138004682637422) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 24741763391493) (lf 112163272884240) (lf 24741763391493) (lf 24741763391493)) (node (lf 16980123837) (lf 1080963973643681808) (lf 16980123837) (lf 16980123837)) (node (lf 1007709) (lf 8855401025763917086774) (lf 1007709) (lf 1007709)) (node (lf 1135041812513980596) (lf 1130534364192292972) (lf 1135041812513980596) (lf 1135041812513980596)))) (node (node (node (lf 7231862348606289805445) (lf 3195149) (lf 118759068123150) (lf 7231862348606289805445)) (node (lf 130304812884133) (lf 878307492130979886) (lf 130304812884133) (lf 130304812884133)) (node (lf 40136939708425) (lf 810742494416699432) (lf 40136939708425) (lf 40136939708425)) (node (lf 1990819) (lf 1130531058946473992) (lf 1990819) (lf 1990819))) (node (node (lf 112710479093893) (lf 3408193) (lf 118759068319782) (lf 112710479093893)) (node (lf 93091568025198314593222676) (lf 918844286085726280) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 114912724033677) (lf 8264952087519248678956) (lf 114912724033677) (lf 114912724033677)) (node (lf 16040960235) (lf 138000521789476) (lf 16040960235) (lf 16040960235))) (node (node (lf 100065692762246) (lf 3342703) (lf 1062968273274765392) (lf 100065692762246)) (node (lf 466997) (lf 963856087935844368) (lf 466997) (lf 466997)) (node (lf 16443400389) (lf 1008901982499110958) (lf 16443400389) (lf 16443400389)) (node (lf 1657386792662171728) (lf 1130538758749208632) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 30239724216359) (lf 89620666974236) (lf 30239724216359) (lf 30239724216359)) (node (lf 8523341871) (lf 1080976068271767568) (lf 8523341871) (lf 8523341871)) (node (lf 2056395) (lf 8855355995265201438784) (lf 2056395) (lf 2056395)) (node (lf 135805928259766) (lf 6125057697579801018376) (lf 135805928259766) (lf 135805928259766)))) (node (node (node (lf 10134610055) (lf 3375389) (lf 972878684514353172) (lf 10134610055)) (node (lf 97318524510375) (lf 107214061682734) (lf 97318524510375) (lf 97318524510375)) (node (lf 110514274869385) (lf 900818886352863272) (lf 110514274869385) (lf 110514274869385)) (node (lf 15638241445) (lf 138003205947404) (lf 15638241445) (lf 15638241445))) (node (node (lf 11745222795) (lf 3375433) (lf 1107986675215024184) (lf 11745222795)) (node (lf 9002839869819446395028) (lf 963882476215304259) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16040730767) (lf 9298059827641410191404) (lf 16040730767) (lf 16040730767)) (node (lf 68726792429645) (lf 96768164585510) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 1269907) (lf 3219847) (lf 1269907) (lf 1269907)) (node (lf 1007679) (lf 810742494416699408) (lf 1007679) (lf 1007679)) (node (lf 1098999269854576788) (lf 8855337974269622157364) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 132507057660081) (lf 118760544362566) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 31338833174565) (lf 89620667678748) (lf 31338833174565) (lf 31338833174565)) (node (lf 12953559217) (lf 900805692213231644) (lf 12953559217) (lf 12953559217)) (node (lf 1810589) (lf 8855446071655795523656) (lf 1810589) (lf 1810589)) (node (lf 1040507) (lf 1098975075229401096) (lf 1040507) (lf 1040507))))) (node (node (node (node (lf 1597575) (lf 16980385985) (lf 6789041407241773760524) (lf 1597575)) (node (lf 11745468587) (lf 123158389325864) (lf 11745468587) (lf 11745468587)) (node (lf 97926681079912863791333380) (lf 9297942725255005323292) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 193520556802128) (lf 1080981566769725526) (lf 193520556802128) (lf 193520556802128))) (node (node (lf 13422895238) (lf 3260711) (lf 8707800033984021921814) (lf 13422895238)) (node (lf 132503030849709) (lf 963870386754863158) (lf 132503030849709) (lf 132503030849709)) (node (lf 8560262138234951729288) (lf 1135017065582231592) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15638257863) (lf 1130511268542185492) (lf 15638257863) (lf 15638257863))) (node (node (lf 14161436819) (lf 3359067) (lf 8707746009480191049784) (lf 14161436819)) (node (lf 101717107859607) (lf 1135024764781297750) (lf 101717107859607) (lf 101717107859607)) (node (lf 62128917192777) (lf 9297969756748374245422) (lf 62128917192777) (lf 62128917192777)) (node (lf 9298240007368016167116) (lf 138001864065092) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 1835200) (lf 95668450738192) (lf 1835200) (lf 1835200)) (node (lf 4362575917) (lf 900818886352863248) (lf 4362575917) (lf 4362575917)) (node (lf 9076798002144061571222) (lf 7527172402059630149686) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 7852679221) (lf 129756868862060) (lf 7852679221) (lf 7852679221)))) (node (node (node (lf 4630683653) (lf 3350935) (lf 972891878117212172) (lf 4630683653)) (node (lf 11068532865973856010252) (lf 918841537910636588) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 12027736550504384708614) (lf 9298059818845317169180) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1925349) (lf 138000521560072) (lf 1925349) (lf 1925349))) (node (node (lf 42333143965709) (lf 3375413) (lf 7674728330355460833316) (lf 42333143965709)) (node (lf 12282388627) (lf 963875879145439267) (lf 12282388627) (lf 12282388627)) (node (lf 51132458639373) (lf 138546921832488) (lf 51132458639373) (lf 51132458639373)) (node (lf 108807456308923179341512744) (lf 138003206029334) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 810733704834072708) (lf 3342691) (lf 8560226106682844512324) (lf 810733704834072708)) (node (lf 35737953558581) (lf 131952335110256) (lf 35737953558581) (lf 35737953558581)) (node (lf 1080987069898653896) (lf 900815591442022446) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 16175194343) (lf 138005219508342) (lf 16175194343) (lf 16175194343))) (node (node (lf 88255274378863047984037892) (lf 117660831105040) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12684992669) (lf 918839882200645648) (lf 12684992669) (lf 12684992669)) (node (lf 1827037) (lf 9298167919530025418806) (lf 1827037) (lf 1827037)) (node (lf 8523800663) (lf 1130537662861443182) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 2617319431) (lf 3375377) (lf 972878684111699982) (lf 2617319431)) (node (lf 8707655931444491223180) (lf 963865983540641827) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 57729796874309) (lf 94566456066088) (lf 57729796874309) (lf 57729796874309)) (node (lf 7852597349) (lf 1130537656016338952) (lf 7852597349) (lf 7852597349))) (node (node (lf 918820095354028164) (lf 3522881) (lf 7674674288259443916838) (lf 918820095354028164)) (node (lf 134702322573477) (lf 963880277192015939) (lf 134702322573477) (lf 134702322573477)) (node (lf 8707854109071898132676) (lf 7527091331768779194412) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16040943787) (lf 1130512369127571492) (lf 16040943787) (lf 16040943787))) (node (node (lf 117659959222406) (lf 3457393) (lf 9003074071839315427408) (lf 117659959222406)) (node (lf 466985) (lf 94560953106448) (lf 466985) (lf 466985)) (node (lf 14832836757) (lf 7084369478396991160372) (lf 14832836757) (lf 14832836757)) (node (lf 16175194349) (lf 1130517868833275972) (lf 16175194349) (lf 16175194349))) (node (node (lf 88859811120685952419553314) (lf 900805692213452828) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 12819292335) (lf 1080981565829988368) (lf 12819292335) (lf 12819292335)) (node (lf 6510321741) (lf 963875881829974080) (lf 6510321741) (lf 6510321741)) (node (lf 1112522164304265398) (lf 972867688592605192) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 13355901063) (lf 3490077) (lf 9002893894868871446548) (lf 13355901063)) (node (lf 131403519221927) (lf 918841538447507508) (lf 131403519221927) (lf 131403519221927)) (node (lf 128107668906183) (lf 98964502642728) (lf 128107668906183) (lf 128107668906183)) (node (lf 16443547845) (lf 1130537656284774412) (lf 16443547845) (lf 16443547845))) (node (node (lf 44531361898509) (lf 3539273) (lf 936857585956028486) (lf 44531361898509)) (node (lf 31339772698647) (lf 1008918479804039244) (lf 31339772698647) (lf 31339772698647)) (node (lf 14966907023) (lf 9298077842039919706156) (lf 14966907023) (lf 14966907023)) (node (lf 110016824881924623630630988) (lf 1130511269750145062) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 1279072873654419468) (lf 3441021) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 1548467) (lf 918828887084204048) (lf 1548467) (lf 1548467)) (node (lf 12617996332616565440534) (lf 8855355988668131672116) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 16174948529) (lf 1062958374113345606) (lf 16174948529) (lf 16174948529))) (node (node (lf 57728185999399) (lf 107213926793256) (lf 57728185999399) (lf 57728185999399)) (node (lf 1581241) (lf 1134992876326158364) (lf 1581241) (lf 1581241)) (node (lf 1826911) (lf 1080973870188331080) (lf 1826911) (lf 1826911)) (node (lf 2056427) (lf 972878683709046792) (lf 2056427) (lf 2056427)))))) (node (node (node (node (node (lf 90119) (lf 14020088513050138345532) (lf 972885280778911752) (lf 90119)) (node (lf 57728185999369) (lf 109955994943523) (lf 57728185999369) (lf 57728185999369)) (node (lf 614467) (lf 7527046286976412385308) (lf 614467) (lf 614467)) (node (lf 778327) (lf 963882478899740748) (lf 778327) (lf 778327))) (node (node (lf 2751537159) (lf 3473695) (lf 972867689532129302) (lf 2751537159)) (node (lf 131403384971407) (lf 1008913530995081268) (lf 131403384971407) (lf 131403384971407)) (node (lf 114912455598217) (lf 1008906378532012072) (lf 114912455598217) (lf 114912455598217)) (node (lf 7449944167) (lf 1130511268139532302) (lf 7449944167) (lf 7449944167))) (node (node (lf 1225023080250851336) (lf 3490125) (lf 1071971072335528016) (lf 1225023080250851336)) (node (lf 65424633159703) (lf 1135019269370642508) (lf 65424633159703) (lf 65424633159703)) (node (lf 1071971074081079438) (lf 963864886713696300) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 139104127639725) (lf 1044926383417786406) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 14832345229) (lf 3383707) (lf 14832345229) (lf 14832345229)) (node (lf 1564843) (lf 94566456066064) (lf 1564843) (lf 1564843)) (node (lf 119311441748119) (lf 9298122882434240004148) (lf 119311441748119) (lf 119311441748119)) (node (lf 7986896979) (lf 118761215713360) (lf 7986896979) (lf 7986896979)))) (node (node (node (lf 1597587) (lf 138554573062336) (lf 792724803277864972) (lf 1597587)) (node (lf 8633859947400709554314) (lf 10939777064) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 112713432342661) (lf 810733703289798684) (lf 112713432342661) (lf 112713432342661)) (node (lf 1843421) (lf 129752774959212) (lf 1843421) (lf 1843421))) (node (node (lf 11476770955) (lf 3457321) (lf 7674593222366639472676) (lf 11476770955)) (node (lf 131953275027628) (lf 1080963973643681827) (lf 131953275027628) (lf 131953275027628)) (node (lf 1679563) (lf 1135019264605519912) (lf 1679563) (lf 1679563)) (node (lf 16577781959) (lf 1130531059751780372) (lf 16577781959) (lf 16577781959))) (node (node (lf 29139004465171) (lf 3408225) (lf 8707800052675719594040) (lf 29139004465171)) (node (lf 135801968418967) (lf 117660831432790) (lf 135801968418967) (lf 135801968418967)) (node (lf 12396716465226405969936) (lf 9297978763947629002798) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 9298240007367613317292) (lf 14496956571) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 417827) (lf 105564055535632) (lf 417827) (lf 417827)) (node (lf 8389107765) (lf 1135006070465789968) (lf 8389107765) (lf 8389107765)) (node (lf 14564384969) (lf 900819989488533558) (lf 14564384969) (lf 14564384969)) (node (lf 16980549875) (lf 138005219836022) (lf 16980549875) (lf 16980549875)))) (node (node (node (lf 13221568645) (lf 3547567) (lf 9076861010750892507148) (lf 13221568645)) (node (lf 130303739125901) (lf 1008913530458210348) (lf 130303739125901) (lf 130303739125901)) (node (lf 15503909063) (lf 8855401011470265925660) (lf 15503909063) (lf 15503909063)) (node (lf 1990887) (lf 891797947497889800) (lf 1990887) (lf 1990887))) (node (node (lf 81000833945388945089052676) (lf 3424567) (lf 8781587017975575740452) (lf 81000833945388945089052676)) (node (lf 29140480991253) (lf 1080969474624847936) (lf 29140480991253) (lf 29140480991253)) (node (lf 100344827939109294114947084) (lf 8264925065921484406828) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1080992019110461640) (lf 1130534358420930582) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 712727) (lf 3359083) (lf 9076861041537218084932) (lf 712727)) (node (lf 3825655849) (lf 138551552360572) (lf 3825655849) (lf 3825655849)) (node (lf 1728659) (lf 918829989951537198) (lf 1728659) (lf 1728659)) (node (lf 1080995317913796782) (lf 138003206307896) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 125906229436549) (lf 131954482479120) (lf 125906229436549) (lf 125906229436549)) (node (lf 4362592303) (lf 918844280247222288) (lf 4362592303) (lf 4362592303)) (node (lf 1827027) (lf 7527172407557188288576) (lf 1827027) (lf 1827027)) (node (lf 69826975260727) (lf 792711608869699592) (lf 69826975260727) (lf 69826975260727)))) (node (node (node (lf 2617434119) (lf 3522833) (lf 7674521155976508391444) (lf 2617434119)) (node (lf 25841409253391) (lf 1008913530592428078) (lf 25841409253391) (lf 25841409253391)) (node (lf 12101424440460528091144) (lf 963865983540641832) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 7315693605) (lf 96767426265100) (lf 7315693605) (lf 7315693605))) (node (node (lf 1171471) (lf 3293509) (lf 9076861025044543668262) (lf 1171471)) (node (lf 134702591025317) (lf 1080973874818842696) (lf 134702591025317) (lf 134702591025317)) (node (lf 14027415751) (lf 7379562415175108132908) (lf 14027415751) (lf 14027415751)) (node (lf 68726792478797) (lf 1044925283906158628) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 3825377289) (lf 3252619) (lf 1108019663248212084) (lf 3825377289)) (node (lf 12886417590) (lf 109955994943504) (lf 12886417590) (lf 12886417590)) (node (lf 14832672917) (lf 7527136372163099492404) (lf 14832672917) (lf 14832672917)) (node (lf 16175194289) (lf 1062957274601717828) (lf 16175194289) (lf 16175194289))) (node (node (lf 127005875364007) (lf 963856087936163868) (lf 127005875364007) (lf 127005875364007)) (node (lf 175926223028284) (lf 123153758814224) (lf 175926223028284) (lf 175926223028284)) (node (lf 8389369885) (lf 8855355999663247949896) (lf 8389369885) (lf 8389369885)) (node (lf 206716105818216) (lf 8560036922513145774088) (lf 206716105818216) (lf 206716105818216))))) (node (node (node (node (lf 1138821) (lf 16980484285) (lf 8560181037701221892104) (lf 1138821)) (node (lf 10920940896786378424328) (lf 112161125400616) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 1663171) (lf 774704906270769180) (lf 1663171) (lf 1663171)) (node (lf 1827031) (lf 9298239989218691383372) (lf 1827031) (lf 1827031))) (node (node (lf 4899086345) (lf 3195173) (lf 1107982275423682582) (lf 4899086345)) (node (lf 7010555477762724118670) (lf 98964502765620) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 128107668971721) (lf 900825483422728232) (lf 128107668971721) (lf 128107668971721)) (node (lf 7449927751) (lf 1130533258372415502) (lf 7449927751) (lf 7449927751))) (node (node (lf 5570207763) (lf 3277139) (lf 134154915545204) (lf 5570207763)) (node (lf 93696104730989123407757334) (lf 1008923975214694486) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1712209) (lf 1080958477025542188) (lf 1712209) (lf 1712209)) (node (lf 139104396091597) (lf 1130534359494672422) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 157236471513110) (lf 3506559) (lf 157236471513110) (lf 157236471513110)) (node (lf 1466523) (lf 918829986595848208) (lf 1466523) (lf 1466523)) (node (lf 135804250415303) (lf 1008905281033994292) (lf 135804250415303) (lf 135804250415303)) (node (lf 16443662515) (lf 1062963871671484496) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 1409359877) (lf 3187075) (lf 118759068106764) (lf 1409359877)) (node (lf 59926403964941) (lf 810742501865848876) (lf 59926403964941) (lf 59926403964941)) (node (lf 13758931077) (lf 819740902544556060) (lf 13758931077) (lf 13758931077)) (node (lf 1843409) (lf 698140414741495816) (lf 1843409) (lf 1843409))) (node (node (lf 7453250302387237781643) (lf 3457325) (lf 936845490522816548) (lf 7453250302387237781643)) (node (lf 1466419) (lf 100064014393398) (lf 1466419) (lf 1466419)) (node (lf 1663115) (lf 1135024762163740712) (lf 1663115) (lf 1663115)) (node (lf 1908841) (lf 1130538756333289492) (lf 1908841) (lf 1908841))) (node (node (lf 99516339626131) (lf 3514795) (lf 1098997068683182136) (lf 99516339626131)) (node (lf 7010591510958326464662) (lf 1135030259721961539) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101206729) (lf 8265006131814288850990) (lf 15101206729) (lf 15101206729)) (node (lf 69826572574823) (lf 129754184507500) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1466531) (lf 109964249595920) (lf 1466531) (lf 1466531)) (node (lf 12953559221) (lf 918834384642424848) (lf 12953559221) (lf 12953559221)) (node (lf 778333) (lf 9298077847537477845046) (lf 778333) (lf 778333)) (node (lf 139104664461493) (lf 1130537662458789992) (lf 139104664461493) (lf 139104664461493)))) (node (node (node (lf 11074183301) (lf 3293449) (lf 792724803412082702) (lf 11074183301)) (node (lf 103915728511117) (lf 94568939765804) (lf 103915728511117) (lf 103915728511117)) (node (lf 1646665) (lf 1080949680932519964) (lf 1646665) (lf 1646665)) (node (lf 1925315) (lf 118757658787848) (lf 1925315) (lf 1925315))) (node (node (lf 112710479093899) (lf 3506491) (lf 9076861023945032040484) (lf 112710479093899)) (node (lf 64324987297813) (lf 105564056043584) (lf 64324987297813) (lf 64324987297813)) (node (lf 112713566560397) (lf 7379508371979579588652) (lf 112713566560397) (lf 112713566560397)) (node (lf 7449976939) (lf 747687708499165220) (lf 7449976939) (lf 7449976939))) (node (node (lf 5838921751) (lf 3244399) (lf 1044953874094161990) (lf 5838921751)) (node (lf 4362543157) (lf 819740897712504848) (lf 4362543157) (lf 4362543157)) (node (lf 14564352197) (lf 963865986225324078) (lf 14564352197) (lf 14564352197)) (node (lf 62129856913489) (lf 1130533261190987832) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1026919682161262724) (lf 10939777040) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 516151) (lf 109959619084304) (lf 516151) (lf 516151)) (node (lf 1728715) (lf 9298059838636526469184) (lf 1728715) (lf 1728715)) (node (lf 135805995245751) (lf 6789077433839769534472) (lf 135805995245751) (lf 135805995245751)))) (node (node (node (lf 10134560903) (lf 3424537) (lf 828759098391986196) (lf 10134560903)) (node (lf 11142112669538808283150) (lf 95665967710243) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 114912455614661) (lf 95665967710248) (lf 114912455614661) (lf 114912455614661)) (node (lf 15906709733) (lf 1130512367516958732) (lf 15906709733) (lf 15906709733))) (node (node (lf 3154239499) (lf 3227975) (lf 1062950678941237304) (lf 3154239499)) (node (lf 6936804533563976614036) (lf 109959619084355) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14027382927) (lf 7896107278036934131756) (lf 14027382927) (lf 14027382927)) (node (lf 68727060930637) (lf 1130534359360454692) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 153935386165256) (lf 3424633) (lf 153935386165256) (lf 153935386165256)) (node (lf 499755) (lf 131948911853584) (lf 499755) (lf 499755)) (node (lf 1098999269854691476) (lf 7527172400960118521908) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 132507057856689) (lf 1130538759554515012) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1035923583015338118) (lf 1080971123422527516) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12953575609) (lf 774704900767809564) (lf 12953575609) (lf 12953575609)) (node (lf 15101304989) (lf 8855401035659521736776) (lf 15101304989) (lf 15101304989)) (node (lf 206715971502136) (lf 936845488643768328) (lf 206715971502136) (lf 206715971502136))))) (node (node (node (node (lf 1138823) (lf 14093884496544365527102) (lf 1044953869933412360) (lf 1138823)) (node (lf 7181017131) (lf 117660831105064) (lf 7181017131) (lf 7181017131)) (node (lf 42336097181701) (lf 7895990175650529263644) (lf 42336097181701) (lf 42336097181701)) (node (lf 193520556818524) (lf 9298167937122211463254) (lf 193520556818524) (lf 193520556818524))) (node (node (lf 109960357789828) (lf 3162407) (lf 9076626829067826954262) (lf 109960357789828)) (node (lf 8781505959783715618958) (lf 918834384642424867) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8560262142083443769540) (lf 963880277192015912) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 6912794663) (lf 138000521658388) (lf 6912794663) (lf 6912794663))) (node (node (lf 14161191059) (lf 3473751) (lf 7674728341350577111096) (lf 14161191059)) (node (lf 105015777091751) (lf 1080981565829988419) (lf 105015777091751) (lf 105015777091751)) (node (lf 62128917192781) (lf 7896017207143898185774) (lf 62128917192781) (lf 62128917192781)) (node (lf 139104127590573) (lf 101166881923128) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1573020) (lf 10939072528) (lf 1573020) (lf 1573020)) (node (lf 2056347) (lf 1135002771930857488) (lf 2056347) (lf 2056347)) (node (lf 135804116066455) (lf 7379562420672666271798) (lf 135804116066455) (lf 135804116066455)) (node (lf 9224480056519836713138) (lf 1130538760359821392) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 2483134469) (lf 3260675) (lf 972878683977482252) (lf 2483134469)) (node (lf 11068532865973856059428) (lf 864785690951942188) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 12027736550504451858498) (lf 7896107269240841109532) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 843843) (lf 747682759421771784) (lf 843843) (lf 843843))) (node (node (lf 24740957888523) (lf 3277107) (lf 7674674287159932289060) (lf 24740957888523)) (node (lf 12282405043) (lf 918839888039215168) (lf 12282405043) (lf 12282405043)) (node (lf 59928820162629) (lf 123153758814248) (lf 59928820162629) (lf 59928820162629)) (node (lf 7584161833) (lf 882790749182656534) (lf 7584161833) (lf 7584161833))) (node (node (lf 10537312389) (lf 3228003) (lf 972886384317087812) (lf 10537312389)) (node (lf 9076653869361651826838) (lf 123158389571680) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 132505178579145) (lf 8265042160611307880494) (lf 132505178579145) (lf 132505178579145)) (node (lf 13503521126143666995246) (lf 134152231018612) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 29140078338053) (lf 117653515821072) (lf 29140078338053) (lf 29140078338053)) (node (lf 12685058221) (lf 1135007169977434128) (lf 12685058221) (lf 12685058221)) (node (lf 778323) (lf 9298122883533751631926) (lf 778323) (lf 778323)) (node (lf 2023543) (lf 1130537662727225452) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1105927) (lf 3244301) (lf 1044931880103510030) (lf 1105927)) (node (lf 130303739076749) (lf 918829986595848227) (lf 130303739076749) (lf 130303739076749)) (node (lf 57729796874311) (lf 900814488306286632) (lf 57729796874311) (lf 57729796874311)) (node (lf 8929278100447367282850) (lf 1062934733338279944) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 112711552835717) (lf 3440961) (lf 1044931881714122790) (lf 112711552835717)) (node (lf 101716973740197) (lf 918844280247222339) (lf 101716973740197) (lf 101716973740197)) (node (lf 130306155323533) (lf 8855247897879028072492) (lf 130306155323533) (lf 130306155323533)) (node (lf 15906726091) (lf 828752501791981604) (lf 15906726091) (lf 15906726091))) (node (node (lf 117657878806662) (lf 3375473) (lf 1098997070293794896) (lf 117657878806662)) (node (lf 4362543145) (lf 1008892084880637968) (lf 4362543145) (lf 4362543145)) (node (lf 14161584277) (lf 9298239972726016966702) (lf 14161584277) (lf 14161584277)) (node (lf 1657386792662138960) (lf 891820488761327684) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 30239724199943) (lf 810737553593761820) (lf 30239724199943) (lf 30239724199943)) (node (lf 1040447) (lf 1135019264605519888) (lf 1040447) (lf 1040447)) (node (lf 1663131) (lf 918839885556187200) (lf 1663131) (lf 1663131)) (node (lf 135805928128694) (lf 792723703497785352) (lf 135805928128694) (lf 135805928128694)))) (node (node (node (lf 11208351879) (lf 3391773) (lf 8560117993903508357140) (lf 11208351879)) (node (lf 97318524510351) (lf 864790095440904244) (lf 97318524510351) (lf 97318524510351)) (node (lf 119311039013063) (lf 918833285130780712) (lf 119311039013063) (lf 119311039013063)) (node (lf 16443613413) (lf 1130531059214909452) (lf 16443613413) (lf 16443613413))) (node (node (lf 11745222791) (lf 3408201) (lf 891820490170613828) (lf 11745222791)) (node (lf 9002857884217955877012) (lf 963882483530252364) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16040681671) (lf 900814491930394668) (lf 16040681671) (lf 16040681671)) (node (lf 68726792429613) (lf 138000521805862) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 1269899) (lf 3375485) (lf 1269899) (lf 1269899)) (node (lf 417835) (lf 819749693805658128) (lf 417835) (lf 417835)) (node (lf 1761367) (lf 9298059832039456702516) (lf 1761367) (lf 1761367)) (node (lf 16175145169) (lf 138003206422598) (lf 16175145169) (lf 16175145169))) (node (node (lf 22542605918217) (lf 85770363232284) (lf 22542605918217) (lf 22542605918217)) (node (lf 1581245) (lf 918820090991149084) (lf 1581245) (lf 1581245)) (node (lf 16980353229) (lf 9298167929425630068808) (lf 16980353229) (lf 16980353229)) (node (lf 1007723) (lf 7231952413996934955016) (lf 1007723) (lf 1007723))))) (node (node (node (node (lf 1204363) (lf 16175079617) (lf 972859992279531532) (lf 1204363)) (node (lf 11611234443) (lf 131952334995496) (lf 11611234443) (lf 11611234443)) (node (lf 11953940559313576148996) (lf 783712105525526556) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15101321433) (lf 1135024762298269782) (lf 15101321433) (lf 15101321433))) (node (node (lf 13422895236) (lf 3309863) (lf 1108004265656238102) (lf 13422895236)) (node (lf 132504104607919) (lf 963870381587324982) (lf 132504104607919) (lf 132504104607919)) (node (lf 8560262142083443769480) (lf 109959619084328) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15638257831) (lf 1130512368053829652) (lf 15638257831) (lf 15638257831))) (node (node (lf 7748434236364146507923) (lf 3391835) (lf 7674737348549831868472) (lf 7748434236364146507923)) (node (lf 135802102669479) (lf 1135024762163740739) (lf 135802102669479) (lf 135802102669479)) (node (lf 53331750363153) (lf 810743598894448686) (lf 53331750363153) (lf 53331750363153)) (node (lf 9298240007368016167084) (lf 108863463579718) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 15033958556) (lf 107214061027344) (lf 15033958556) (lf 15033958556)) (node (lf 4362575901) (lf 918833285130780688) (lf 4362575901) (lf 4362575901)) (node (lf 9076770979996205891734) (lf 7896107283534492270646) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 68727329415221) (lf 138004548747372) (lf 68727329415221) (lf 68727329415221)))) (node (node (node (lf 4630814725) (lf 3416479) (lf 8560226075896518934540) (lf 4630814725)) (node (lf 97318390292645) (lf 963864884028997667) (lf 97318390292645) (lf 97318390292645)) (node (lf 14430052551) (lf 900805695837372444) (lf 14430052551) (lf 14430052551)) (node (lf 1990885) (lf 828747552714588168) (lf 1990885) (lf 1990885))) (node (node (lf 42334217707533) (lf 3391797) (lf 7674737337554715590692) (lf 42334217707533)) (node (lf 16308953267) (lf 963875884313002048) (lf 16308953267) (lf 16308953267)) (node (lf 59928551661581) (lf 6641611587432091074604) (lf 59928551661581) (lf 59928551661581)) (node (lf 132506789404873) (lf 1044920335768289302) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1237015) (lf 3178857) (lf 8707800059272789360708) (lf 1237015)) (node (lf 3825655861) (lf 131949851967555) (lf 3825655861) (lf 3825655861)) (node (lf 1728595) (lf 7896125293534955274286) (lf 1728595) (lf 1728595)) (node (lf 132507192058031) (lf 1130511270958104632) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 88255274414891845003001860) (lf 123156241842192) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 16980091053) (lf 963875879145439248) (lf 16980091053) (lf 16980091053)) (node (lf 1810643) (lf 1008906380545622070) (lf 1810643) (lf 1810643)) (node (lf 8523800631) (lf 1130538762373087342) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 4764803079) (lf 3408145) (lf 972891878251429902) (lf 4764803079)) (node (lf 8707709976289488486540) (lf 963865988708352046) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 44535120437257) (lf 810743593928343592) (lf 44535120437257) (lf 44535120437257)) (node (lf 7047258181) (lf 1130538755527983112) (lf 7047258181) (lf 7047258181))) (node (node (lf 918828891447050372) (lf 3547567) (lf 8560118003799113007142) (lf 918828891447050372)) (node (lf 134702322573461) (lf 963880284506996808) (lf 134702322573461) (lf 134702322573461)) (node (lf 8117504253868195217548) (lf 7896026213243641315372) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 9224444023324234301610) (lf 936838892849070116) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 963870385950048390) (lf 3482023) (lf 9076861048134287851600) (lf 963870385950048390)) (node (lf 106115288719541) (lf 95660598951952) (lf 106115288719541) (lf 106115288719541)) (node (lf 16443449541) (lf 7896026217641687826484) (lf 16443449541) (lf 16443449541)) (node (lf 16175194345) (lf 118760410406980) (lf 16175194345) (lf 16175194345))) (node (node (lf 88859811084653856798556166) (lf 900827138327379996) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1581121) (lf 1135024762163740688) (lf 1581121) (lf 1581121)) (node (lf 8389402717) (lf 8855446067257749012544) (lf 8389402717) (lf 8389402717)) (node (lf 7986913385) (lf 8560027915313891016712) (lf 7986913385) (lf 7986913385)))) (node (node (node (lf 13356032135) (lf 3522845) (lf 972886381095862292) (lf 13356032135)) (node (lf 105015240155279) (lf 963869282075574307) (lf 105015240155279) (lf 105015240155279)) (node (lf 119310502125705) (lf 864791188308672552) (lf 119310502125705) (lf 119310502125705)) (node (lf 16443547813) (lf 1130538755796418572) (lf 16443547813) (lf 16443547813))) (node (node (lf 44531361898505) (lf 3375437) (lf 118760544796742) (lf 44531361898505)) (node (lf 65424767508519) (lf 1080976068271767587) (lf 65424767508519) (lf 65424767508519)) (node (lf 16040648847) (lf 918828890439909420) (lf 16040648847) (lf 16040648847)) (node (lf 110016382146554406048989228) (lf 1130512369261789222) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 1279072875734867988) (lf 3473789) (lf 1279072875734867988) (lf 1279072875734867988)) (node (lf 1548459) (lf 963864884028997648) (lf 1548459) (lf 1548459)) (node (lf 12618104422856248672278) (lf 9298077846437966217268) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8892402629997261095088) (lf 1130533262130511942) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 57727112241161) (lf 95668450738216) (lf 57727112241161) (lf 57727112241161)) (node (lf 1581233) (lf 85770363011100) (lf 1581233) (lf 1581233)) (node (lf 6510338135) (lf 1135017065716875336) (lf 6510338135) (lf 6510338135)) (node (lf 2072701) (lf 8560117987306438590472) (lf 2072701) (lf 2072701)))))) (node (node (node (node (node (lf 548871) (lf 114852565098911132447113276) (lf 8560172030501967134728) (lf 548871)) (node (lf 10920724715757726105608) (lf 109962102112296) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 680003) (lf 7895981168451274506268) (lf 680003) (lf 680003)) (node (lf 1040479) (lf 8855446073854818779212) (lf 1040479) (lf 1040479))) (node (node (lf 1140924421) (lf 3490079) (lf 792724803948953622) (lf 1140924421)) (node (lf 105015105872015) (lf 1080962874132160564) (lf 105015105872015) (lf 105015105872015)) (node (lf 128107668906181) (lf 1080963973643681832) (lf 128107668906181) (lf 128107668906181)) (node (lf 7047274567) (lf 1130517865209397262) (lf 7047274567) (lf 7047274567))) (node (node (lf 1225023080250834952) (lf 3178833) (lf 127557845778536) (lf 1225023080250834952)) (node (lf 93694038668630720082395158) (lf 112161125810252) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1071978771065159822) (lf 8855446056262632734764) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 130307900154029) (lf 1130531060959739942) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 8117414155484147122316) (lf 3408255) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1564827) (lf 810743593928343568) (lf 1564827) (lf 1564827)) (node (lf 122610110881991) (lf 963869284760207412) (lf 122610110881991) (lf 122610110881991)) (node (lf 7986896947) (lf 138003206504528) (lf 7986896947) (lf 7986896947)))) (node (node (node (lf 7158066364012550996100) (lf 16107962560) (lf 8707610877302113878028) (lf 7158066364012550996100)) (node (lf 1417261) (lf 13087260712) (lf 1417261) (lf 1417261)) (node (lf 15369576645) (lf 7379517370382741323804) (lf 15369576645) (lf 15369576645)) (node (lf 15101272273) (lf 1130480481410842632) (lf 15101272273) (lf 15101272273))) (node (node (lf 13624254603) (lf 3195179) (lf 972868789983297572) (lf 13624254603)) (node (lf 1080969475564880044) (lf 1080963973643788342) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 15772262603) (lf 112158642372648) (lf 15772262603) (lf 15772262603)) (node (lf 16577781927) (lf 1062934734143586324) (lf 16577781927) (lf 16577781927))) (node (node (lf 3557007381) (lf 3440993) (lf 9076734934150581715000) (lf 3557007381)) (node (lf 105015642742935) (lf 1080987066810892384) (lf 105015642742935) (lf 105015642742935)) (node (lf 14027432137) (lf 819750798149206062) (lf 14027432137) (lf 14027432137)) (node (lf 1957999) (lf 16846094512) (lf 1957999) (lf 1957999))) (node (node (lf 1351843) (lf 105557613084688) (lf 1351843) (lf 1351843)) (node (lf 4094009373) (lf 98964502642704) (lf 4094009373) (lf 4094009373)) (node (lf 123709622509769) (lf 7896125297933001785398) (lf 123709622509769) (lf 123709622509769)) (node (lf 139104664576181) (lf 1062977065811017832) (lf 139104664576181) (lf 139104664576181)))) (node (node (node (lf 10000375941) (lf 3383707) (lf 792716007318929422) (lf 10000375941)) (node (lf 103915728511141) (lf 1080971124496269356) (lf 103915728511141) (lf 103915728511141)) (node (lf 14430036103) (lf 9298122869240100470812) (lf 14430036103) (lf 14430036103)) (node (lf 1892547) (lf 1130512367248523272) (lf 1892547) (lf 1892547))) (node (node (lf 81000834017446539126980612) (lf 3359035) (lf 9002947946860493013028) (lf 81000834017446539126980612)) (node (lf 31339638464533) (lf 1080971125838446656) (lf 31339638464533) (lf 31339638464533)) (node (lf 100344827939107644646129676) (lf 8855220876281263800364) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 128108541542600) (lf 1130537656955863062) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 5838659591) (lf 3244397) (lf 972891882009526342) (lf 5838659591)) (node (lf 3825655849) (lf 85764591550480) (lf 3825655849) (lf 3825655849)) (node (lf 16309215443) (lf 8265105211006091182126) (lf 16309215443) (lf 16309215443)) (node (lf 1974385) (lf 1044936279022436408) (lf 1974385) (lf 1974385))) (node (node (lf 810742502000967812) (lf 138549404860432) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 532543) (lf 1008916274136809488) (lf 532543) (lf 532543)) (node (lf 1827019) (lf 7896107289032050409536) (lf 1827019) (lf 1827019)) (node (lf 65428660084791) (lf 6789041405042750504968) (lf 65428660084791) (lf 65428660084791)))) (node (node (node (lf 4764917767) (lf 3277077) (lf 972859992816402452) (lf 4764917767)) (node (lf 61026049810447) (lf 1080959575597105187) (lf 61026049810447) (lf 61026049810447)) (node (lf 12101532526851584983048) (lf 1008901980485435432) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 7852564549) (lf 138000521592844) (lf 7852564549) (lf 7852564549))) (node (node (lf 1140973579) (lf 3342661) (lf 936849889374634040) (lf 1140973579)) (node (lf 134702591025301) (lf 1135017065582231619) (lf 134702591025301) (lf 134702591025301)) (node (lf 14027415695) (lf 7527136367765052981292) (lf 14027415695) (lf 14027415695)) (node (lf 68726792478765) (lf 1130531060825522212) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 1261038683465875464) (lf 3309943) (lf 9076861061328427384936) (lf 1261038683465875464)) (node (lf 12886417588) (lf 112155286634512) (lf 12886417588) (lf 12886417588)) (node (lf 16443285653) (lf 7896071253637961613364) (lf 16443285653) (lf 16443285653)) (node (lf 132507191877809) (lf 1130533261996294212) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 127005338427527) (lf 1008892084880957468) (lf 127005338427527) (lf 127005338427527)) (node (lf 175926223028280) (lf 1135039055815114768) (lf 175926223028280) (lf 175926223028280)) (node (lf 1843421) (lf 9298077857433082495048) (lf 1843421) (lf 1843421)) (node (lf 1693418338862825528) (lf 828759097586679816) (lf 1693418338862825528) (lf 1693418338862825528))))) (node (node (node (node (lf 1204357) (lf 9335178535360133824700) (lf 972891877848776712) (lf 1204357)) (node (lf 1400875) (lf 112163272884264) (lf 1400875) (lf 1400875)) (node (lf 1728707) (lf 6641611578635998052380) (lf 1728707) (lf 1728707)) (node (lf 1843297) (lf 1080976069211586636) (lf 1843297) (lf 1843297))) (node (node (lf 4899282953) (lf 3227941) (lf 7674674279463350894614) (lf 4899282953)) (node (lf 8781505959783715651750) (lf 107214464335924) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 119311039013001) (lf 963875879145439272) (lf 119311039013001) (lf 119311039013001)) (node (lf 7449927719) (lf 1130493676355878932) (lf 7449927719) (lf 7449927719))) (node (node (lf 3422740499) (lf 3359063) (lf 135254427172982) (lf 3422740499)) (node (lf 101717107957927) (lf 1008923970718318659) (lf 101717107957927) (lf 101717107957927)) (node (lf 53331750395977) (lf 1135001672554086444) (lf 53331750395977) (lf 53331750395977)) (node (lf 139104396091565) (lf 1130537658029604902) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 157236471513102) (lf 3539327) (lf 157236471513102) (lf 157236471513102)) (node (lf 2056371) (lf 963865983540641808) (lf 2056371) (lf 2056371)) (node (lf 119311441649815) (lf 9298239976024551850036) (lf 119311441649815) (lf 119311441649815)) (node (lf 16577880275) (lf 1130533262801600592) (lf 16577880275) (lf 16577880275)))) (node (node (node (lf 2483101701) (lf 3195139) (lf 1062946278478807052) (lf 2483101701)) (node (lf 33538124849165) (lf 878300894926897196) (lf 33538124849165) (lf 33538124849165)) (node (lf 15369543813) (lf 7379562406379015110684) (lf 15369543813) (lf 15369543813)) (node (lf 843877) (lf 1130485978969063432) (lf 843877) (lf 843877))) (node (node (lf 1155085) (lf 3359023) (lf 118759068303396) (lf 1155085)) (node (lf 3691421747) (lf 107214598553654) (lf 3691421747) (lf 3691421747)) (node (lf 1679437) (lf 117656200593448) (lf 1679437) (lf 1679437)) (node (lf 7584161893) (lf 96767426347030) (lf 7584161893) (lf 7584161893))) (node (node (lf 10537312403) (lf 3539297) (lf 1108004267937939512) (lf 10537312403)) (node (lf 9076653869361651925158) (lf 1135030264486920288) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16174948553) (lf 864786794422992942) (lf 16174948553) (lf 16174948553)) (node (lf 69826572574767) (lf 138004548419692) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1351717) (lf 112161125400592) (lf 1351717) (lf 1351717)) (node (lf 12953559213) (lf 963870381587218448) (lf 12953559213) (lf 12953559213)) (node (lf 761939) (lf 918834387998048310) (lf 761939) (lf 761939)) (node (lf 16980549813) (lf 1130538761970434152) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 13221666949) (lf 3326217) (lf 828759097989333006) (lf 13221666949)) (node (lf 130304007577741) (lf 107213927465004) (lf 130304007577741) (lf 130304007577741)) (node (lf 44535120453701) (lf 1134992876461064220) (lf 44535120453701) (lf 44535120453701)) (node (lf 1925283) (lf 138003205914632) (lf 1925283) (lf 1925283))) (node (node (lf 112711552835723) (lf 3350935) (lf 828759099599945766) (lf 112711552835723)) (node (lf 93089501971846011145191444) (lf 105561572532288) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 121510062301381) (lf 7527082324569524437036) (lf 121510062301381) (lf 121510062301381)) (node (lf 7449960491) (lf 1130494776941264932) (lf 7449960491) (lf 7449960491))) (node (node (lf 118209782145171) (lf 3285391) (lf 9076861042636729712710) (lf 118209782145171)) (node (lf 3825639465) (lf 900805692213133328) (lf 3825639465) (lf 3825639465)) (node (lf 16443449555) (lf 8855446057362144362542) (lf 16443449555) (lf 16443449555)) (node (lf 62129722695761) (lf 1130534360702631992) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 8412526040113556504708) (lf 8456265744) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8523341879) (lf 963882476215304208) (lf 8523341879) (lf 8523341879)) (node (lf 2056403) (lf 900825487046672448) (lf 2056403) (lf 2056403)) (node (lf 135805189939383) (lf 7674521149379438624776) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 11208302727) (lf 3473689) (lf 118759068172308) (lf 11208302727)) (node (lf 11142328850567594852390) (lf 95668451393582) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 119310502125765) (lf 819754091852234792) (lf 119310502125765) (lf 119310502125765)) (node (lf 16443580645) (lf 1130517865075179532) (lf 16443580645) (lf 16443580645))) (node (node (lf 3154239495) (lf 3293511) (lf 1071957878195994680) (lf 3154239495)) (node (lf 9002857885867424759972) (lf 109964250038344) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16040845521) (lf 8265042159511796252716) (lf 16040845521) (lf 16040845521)) (node (lf 68727060930605) (lf 1130537657895387172) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 153935386148872) (lf 3449251) (lf 153935386148872) (lf 153935386148872)) (node (lf 516147) (lf 8456044560) (lf 516147) (lf 516147)) (node (lf 1098997070428668052) (lf 7896107282434980642868) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 16175177937) (lf 1130517868967493702) (lf 16175177937) (lf 16175177937))) (node (node (lf 1035927981061849222) (lf 1134992876326379548) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12953575601) (lf 783712100156768284) (lf 12953575601) (lf 12953575601)) (node (lf 1810637) (lf 9298122893429356281928) (lf 1810637) (lf 1810637)) (node (lf 2056315) (lf 118759068073992) (lf 2056315) (lf 2056315))))) (node (node (node (node (lf 1204359) (lf 16980517089) (lf 9076861008551869251592) (lf 1204359)) (node (lf 7181033515) (lf 123156241842216) (lf 7181033515) (lf 7181033515)) (node (lf 11953940561512800755778) (lf 8264925057125391384604) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 1585320401457348688) (lf 1008923972731666518) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 109960357789828) (lf 3211559) (lf 7674728322658879438870) (lf 109960357789828)) (node (lf 8781505959233624260750) (lf 918834390481076278) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 7969930299079227113608) (lf 1008916274136809512) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16040927463) (lf 1130504671472320532) (lf 16040927463) (lf 16040927463))) (node (node (lf 12013723795) (lf 3490135) (lf 972885284000137272) (lf 12013723795)) (node (lf 105015777091735) (lf 1080981571400237142) (lf 105015777091735) (lf 105015777091735)) (node (lf 53331750395921) (lf 8264952088618760306734) (lf 53331750395921) (lf 53331750395921)) (node (lf 130307497500845) (lf 138001058758712) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1835164) (lf 94568939094032) (lf 1835164) (lf 1835164)) (node (lf 9224227824150015983770) (lf 95665967710224) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 9076798002144061571270) (lf 7896071254737473241142) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2007157) (lf 127557845606504) (lf 2007157) (lf 2007157)))) (node (node (node (lf 4630618117) (lf 3293443) (lf 8707691942095406694412) (lf 4630618117)) (node (lf 11068532857727317475340) (lf 900827139401121836) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 12027736542807803314182) (lf 8265042150715703230492) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 106994141370981130044981282) (lf 1130494775062216712) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 42332338626565) (lf 3309875) (lf 972878685588095012) (lf 42332338626565)) (node (lf 12148170899) (lf 918839882200670272) (lf 12148170899) (lf 12148170899)) (node (lf 44535388872717) (lf 1135039055815114792) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129453998121) (lf 1130511268676403222) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 12147990677) (lf 3260771) (lf 8560181070686570725444) (lf 12147990677)) (node (lf 9076653868811560468630) (lf 1135039055815114819) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 132506252353741) (lf 8855337970971087274030) (lf 132506252353741) (lf 132506252353741)) (node (lf 16175194347) (lf 138005085290612) (lf 16175194347) (lf 16175194347))) (node (node (lf 55528894341157) (lf 117658683621392) (lf 55528894341157) (lf 55528894341157)) (node (lf 12685058205) (lf 100064014286864) (lf 12685058205) (lf 12685058205)) (node (lf 778315) (lf 963870384271835190) (lf 778315) (lf 778315)) (node (lf 8523800691) (lf 1108015261108060268) (lf 8523800691) (lf 8523800691)))) (node (node (node (lf 1006706695) (lf 3211535) (lf 1107982274886811662) (lf 1006706695)) (node (lf 6936768500368374268044) (lf 918829992434565166) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 44535120453641) (lf 918828887084204072) (lf 44535120453641) (lf 44535120453641)) (node (lf 1876069) (lf 1130533257969762312) (lf 1876069) (lf 1876069))) (node (node (lf 112711552966797) (lf 3473729) (lf 1098975077242667046) (lf 112711552966797)) (node (lf 101716973740181) (lf 918844288233209928) (lf 101716973740181) (lf 101716973740181)) (node (lf 121509793800333) (lf 9297969755648862617644) (lf 121509793800333) (lf 121509793800333)) (node (lf 15906726059) (lf 1130504672546062372) (lf 15906726059) (lf 15906726059))) (node (node (lf 117659959222418) (lf 3408241) (lf 1108004269548552272) (lf 117659959222418)) (node (lf 4362543145) (lf 1080949679992307728) (lf 4362543145) (lf 4362543145)) (node (lf 14832836805) (lf 1080959576537169966) (lf 14832836805) (lf 14832836805)) (node (lf 1657386792527921232) (lf 1130512371275055172) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 56628540203047) (lf 864780749122306076) (lf 56628540203047) (lf 56628540203047)) (node (lf 12953575607) (lf 112158642372624) (lf 12953575607) (lf 12953575607)) (node (lf 9224371956932425629850) (lf 8855401031261475225664) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 1112522164304265398) (lf 6789140484234552836104) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 13355835527) (lf 3440925) (lf 7305793440084505690132) (lf 13355835527)) (node (lf 105015240155303) (lf 864790088998453300) (lf 105015240155303) (lf 105015240155303)) (node (lf 128107132035271) (lf 1008905279020367912) (lf 128107132035271) (lf 128107132035271)) (node (lf 15906676933) (lf 1062934733606715404) (lf 15906676933) (lf 15906676933))) (node (node (lf 95667109314694) (lf 3424585) (lf 936856486444400708) (lf 95667109314694)) (node (lf 9002857885867424645268) (lf 1008918477656555596) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 13624729743) (lf 7896125292435443646508) (lf 13624729743) (lf 13624729743)) (node (lf 59930162339885) (lf 828753601303609382) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 1286173) (lf 3391869) (lf 1286173) (lf 1286173)) (node (lf 11585104751533025017898) (lf 864785690750451728) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 65426780905495) (lf 900818889976905780) (lf 65426780905495) (lf 65426780905495)) (node (lf 16175145137) (lf 1044943975603830854) (lf 16175145137) (lf 16175145137))) (node (node (lf 57727112241189) (lf 107212853723164) (lf 57727112241189) (lf 57727112241189)) (node (lf 12953526449) (lf 963856087935942684) (lf 12953526449) (lf 12953526449)) (node (lf 14832738461) (lf 1008916276150272072) (lf 14832738461) (lf 14832738461)) (node (lf 2072827) (lf 7305739390291907379208) (lf 2072827) (lf 2072827))))) (node (node (node (node (lf 1335435) (lf 16913400032) (lf 792723703766220812) (lf 1335435)) (node (lf 15772000427) (lf 131954482479144) (lf 15772000427) (lf 15772000427)) (node (lf 11953940561512599404548) (lf 7379508363183486566428) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 15101321425) (lf 1080987064327864416) (lf 15101321425) (lf 15101321425))) (node (node (lf 1006739467) (lf 3326247) (lf 9076861016248450646038) (lf 1006739467)) (node (lf 132504104607917) (lf 1008906383028650038) (lf 132504104607917) (lf 132504104607917)) (node (lf 8560262142083443753096) (lf 963882476215304232) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16577847527) (lf 1130517865612050452) (lf 16577847527) (lf 16577847527))) (node (node (lf 1220629) (lf 3539291) (lf 972886383511781432) (lf 1220629)) (node (lf 135802102669463) (lf 1135024766928781398) (lf 135802102669463) (lf 135802102669463)) (node (lf 62127843385361) (lf 7896026214343152943150) (lf 62127843385361) (lf 62127843385361)) (node (lf 8855504637150434525356) (lf 138001998282822) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 303139) (lf 98966985670672) (lf 303139) (lf 303139)) (node (lf 8389140541) (lf 963869282075574288) (lf 8389140541) (lf 8389140541)) (node (lf 9076798002144061472918) (lf 8265042165009354391606) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8389566517) (lf 130856380489838) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 9463472261) (lf 3449251) (lf 8707800028486463782924) (lf 9463472261)) (node (lf 97318390292621) (lf 963864889196724268) (lf 97318390292621) (lf 97318390292621)) (node (lf 15503794375) (lf 7896125283639350624284) (lf 15503794375) (lf 15503794375)) (node (lf 1876163) (lf 1130504670667014152) (lf 1876163) (lf 1876163))) (node (node (lf 42333143932933) (lf 3424565) (lf 972891879727824932) (lf 42333143932933)) (node (lf 16308920467) (lf 963875879145463872) (lf 16308920467) (lf 16308920467)) (node (lf 100344827939109294114947140) (lf 6715398563727063498796) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 132506789388489) (lf 1130531059885998102) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 188435) (lf 3211625) (lf 9076734940747651481668) (lf 188435)) (node (lf 3825655861) (lf 131954482593904) (lf 3825655861) (lf 3825655861)) (node (lf 12470512451469747699730) (lf 8265060175009817395246) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16175194287) (lf 1130512370469748792) (lf 16175194287) (lf 16175194287))) (node (node (lf 88255274414894044026257412) (lf 123151745310736) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 16980091037) (lf 1008911876090232848) (lf 16980091037) (lf 16980091037)) (node (lf 1810635) (lf 9298239977124063477814) (lf 1810635) (lf 1810635)) (node (lf 7986798679) (lf 1130538762775740532) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 1543626759) (lf 3440913) (lf 8707800029585975410702) (lf 1543626759)) (node (lf 8707709974640019669132) (lf 963865983540813870) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 57729259970569) (lf 819750793317302312) (lf 57729259970569) (lf 57729259970569)) (node (lf 7047258149) (lf 1130484879725854732) (lf 7047258149) (lf 7047258149))) (node (node (lf 918828892453707914) (lf 3178821) (lf 9076626837863919976486) (lf 918828892453707914)) (node (lf 103916265447589) (lf 1008916274136809539) (lf 103916265447589) (lf 103916265447589)) (node (lf 8707854109071898132620) (lf 8264961094718503436332) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1941613) (lf 1130517866685792292) (lf 1941613) (lf 1941613))) (node (node (lf 1543675913) (lf 3539313) (lf 1099005866923688040) (lf 1543675913)) (node (lf 105565532897460) (lf 98959536488464) (lf 105565532897460) (lf 105565532897460)) (node (lf 14564237461) (lf 8264961099116549947444) (lf 14564237461) (lf 14564237461)) (node (lf 132507192074449) (lf 138003206406212) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 88859811120682653817520134) (lf 918820090991370268) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1441187619047702584) (lf 117656200593424) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 6510321693) (lf 1008911878103760960) (lf 6510321693) (lf 6510321693)) (node (lf 7986913337) (lf 792724803009429512) (lf 7986913337) (lf 7986913337)))) (node (node (node (lf 7305658333200028598407) (lf 3359007) (lf 972891878654083092) (lf 7305658333200028598407)) (node (lf 131403519221903) (lf 963869287243235380) (lf 131403519221903) (lf 131403519221903)) (node (lf 128106595147913) (lf 900819985864507432) (lf 128106595147913) (lf 128106595147913)) (node (lf 15369543845) (lf 1130494775464869902) (lf 15369543845) (lf 15369543845))) (node (node (lf 44531361882121) (lf 3391821) (lf 118761215885392) (lf 44531361882121)) (node (lf 65424767508503) (lf 1080976068271767619) (lf 65424767508503) (lf 65424767508503)) (node (lf 16040845455) (lf 8265105209906579554348) (lf 16040845455) (lf 16040845455)) (node (lf 132507057873101) (lf 1130517866820010022) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 1279072875734867980) (lf 3506557) (lf 1279072875734867980) (lf 1279072875734867980)) (node (lf 1548443) (lf 1008900880973791248) (lf 1548443) (lf 1548443)) (node (lf 12618104419007622332438) (lf 918833288486420532) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 1990771) (lf 1130534361642156102) (lf 1990771) (lf 1990771))) (node (node (lf 31338833158153) (lf 98966985670696) (lf 31338833158153) (lf 31338833158153)) (node (lf 1597507) (lf 6420241642551826022428) (lf 1597507) (lf 1597507)) (node (lf 8523620447) (lf 8265105227498765598796) (lf 8523620447) (lf 8523620447)) (node (lf 14020088513050675347548) (lf 9076626821371245559816) (lf 14020088513050675347548) (lf 14020088513050675347548)))))))
set_option maxRecDepth 524288 in
private def p40423 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xfdc0ca52f9805e00ac81052f78d2215dc21c52f59242213219ac6a500e2112a199c33307060cd2979c03f254d4bc633786c6a4b3067c92c52ef83424b82976c04325d701c404c52e9913221664b28858a5cf163c22552e5801e002c0a952e380160552970c68900ca077a17bc49301350bce17b837b05e54b7e3f985ff07aa204c96ed18103194b6e306843d0b2d479e03e91e6a5b3120c33886c082b700fc049801501b9055e0ad801702ad4b5e0d38049038d49261e3860124914b5625285028e4b044409d47218e4a18ec39052d38a6617a427152d18fe2178405e924b0df208e4967c97d115b257445652cd8a12140405580f6a59724f4964c971258f23a494a52c58cfe073a961c5550bad4b0605180d8a57f1e2433d87b2a57b02f481f52bb87b60cb295cc653004d45568aa9150a56f04440aa52b58c724ace31d8744a32709c43f991929287233c4a152b18cee4742957c97111d24a4a870c6870d1243820ddc19f006a08c40dd5155a2aa1f8c89052ad8f12260a955c13705e14aa605180f6a54f028c06e47d98fee208a3eac7d50c8a1f620f8c6a703e113261ec84c8918b25bc46252a58fa61f441958598a5470c7c2cc52a18146036a94fc17502e2036a94ec5430f2908760d5821d004d4a6e02e927ca5330bf40ef52978032195294ac6952527100c21b5165a2ca1f8c8975291880601a421c4963929e258a947c2b5072d4a363ef9128a51706a43518654a513465442452878c16140a942c6a300de07b2446c091111a4a0e4b9884aa503465449e527fa4ce241a93ec403086e02444748971109149ee3ee8f3aa4f3118422a8e46a4ef086c1464eab9ea20b1c75552758caa1fe43c785d6a4e7100c0d0889511d2077c3e08438a4e31a5c361526f86920d646ca526d8b5220a24bbc3c507c120f64bb883d12db249430a483f907e25b2935c5dd0ffd49a6200841a886b100c21a526792e223a2932c5c30baa1372931c2fd18fd49860cf81ba90031fc4400525f80da02523ffc7f10ffd1e2e3fc878aa4bb100432e845b0835496e2a985d68f171e2c2eb5259858e197c01c81bca4af086c05480f681bf037c00680e2a4ab145c0815249a4921852929c5ef08421372928c3cd02860632911c3c52445493e3d587a50ca949363f987bb1021492e1d486f9100949261f285b1925624b446c44c984360a6414944c3898616c426449578bc21bb44ab52478c0a05140c592458afa20c64898882813b069c021867d05ca073204dc09d0016026a417c009106220ba921c617102a49068bf8922a47f249c91ec96f10d948a6314858f245148ee32f81baa47306a491c48938816224a91cc31b03dd48de3bc84770d9148d62c6844aa467154c2b185d6a46306a434e81eca4230cac908522f81520a0407b522d8cde1b0a915c19b0bda0652914c4750b55489e15e8396a44b0ad41975221a44203da911c39f07c9455e89091510fc2455a910c01d02a9477e0b891de82b304440ac521f87fa18b40cd43f387e60e5a90ec409034e0144013521b8a82175a90cc5ef0bad25264b8894889d3139427485930bad485e33f80510861239649088e4a42b054c00e80f6a42725cc44652118f121f5a907c2c306c1224e2c78475089520ee41d8892815b05d4056427384ee09cc1cb520da3ae1072905c0bb017a302a8efc5d70702061a43fd1df10fd482635086a9051d481e2f484a50a521372901c4ed240547de8fb887ea40b1c9c149484790fe211c4918616a40713ac149520187f642228ffc6a703dd47f60d481f0a3f7045c0a951f98222054a8fbc985124547d609a812f004d47ce10d8292a3e317bc2b551efa3c2185a8f6c1a90d5207c28f5c5e90a66137242ac96510a9219e4a78866928f25944a351e992e623828f3c6a903dd47964a3896511c5243e4c2890ea3c721d449248ab92f222aa8f0d18b1249477e4c28974922f24b448b4913907e244a8eec8e5124222428edc5f509c147661d791c0a3af23844b9893ea3ab1e7c1d28802a3a71ad40d890b0a3a31b4c38e51cf92b61d4a8e6c21b051d1b2e31c87d28d931b2431c86caa39721ec4bf51c9815e1b7c8e049838d3e1f4a4adc983130a2552420c84112b546a61d391a8a38f45fc4ba51bb874646ea8e2c33707160a5a8e1c1ab035a0e5a8e0c21b04b946fe25485d6a37b1fdc1de8719101d46663f89198a3771fc42f2879f1005466e1e1919aa37303948dbc84110c2040a8dac8d310eb25e443a4863a33a0f82421c84310c546ce1cf839b19e522f64bc88bca363103420785d6a35f0b548d151ad823e1e5c2b651ab8dde08e28d4c5e50dde20128d3c2b5234546961cf839d1875468e10d83b5072d46862f2817ca33f1fc41a6879f07c220048ced18b11a5466e1578308a33317944015197911646564b88894926345e41f448db931e0f84422c84511b520b641689310c6d464e40a898b11632574458519187b22082457c985115d463e0888026a31b15042b649578ea620144ab918b92f225da8c4c3c707ca461e0c7918591a2460e4c2887ea3032634443c92d110d45fe4c28982a2fb02bc12e517b876a09628bcc983130a234243dc84310f545de05c817f22eb040c8b9c87512f221721f4c3e906d20f9a30dc5df073a05f230cc61b0b5a18628b8c34107860f9a8b7c6dd0722175a8b6c4ab0a01) (q (ReplayFast.packedGroup 6 0x22686080890c621a6c071865724da42b2319c6330c5e4c2e17d81dea04317342cb49518812012c99c4631a17a42fc9b290b5215a022c02e80e30c5e18c41fb836505f24c2c8108951214a167c999530b87ee0d9c1b282b505f2017476f8edd262e41a40af908306360c5c852824d26660a84155889f04c61d1c3b088cf261643129b2c0e302ca41a49a6c55f0ac24d3485d536385c20d9a9b0c2630e694d7e2528506a533068494c535d8d9a1bf29adc18101b54d663bb82a8a6af15d43ea40e38116038c85e9355a15a42fc9a5c47b26571ddc364531783024bea97cc18103294b9e34d840b08f64b9a4a8c0f9215a412c189c2792461038e1898951005200c401692f9217641a485684d90302093c07150c38c8e1924013495192a20c4c336869d265642b2189c08721860c4c4a8c95121494b86201830525ee4ccc939d31711dd2546856805d258e25c446f90bf00ba100c9a590b507ee0d9417c927326650c4e18990c90d22017421980810d3a42b491890e104c64b8486288ef0d9a2542189d0ad0d320c4c9a9c66d26554d0e205866d009611c499cc4d908610c4e18993392179135e26b84cd0bad4ce691a90bea64b19c49a14313862642fa989c60d0bad0c4e99290a5218642b434c9339216a0c4c9895339a64a4294990840300b64d4c99982f905f64ce29a9c89712e623849a5c165269549ce939889ea6a3100420e523588161a6423d9234a5974b2c85a52e1a1c24314426c68d25250226860884d011149b621b86c321761db433190c2909b4b849a890a5217e42b40fc90b5109a1db436484872176199c93690c68b3f167c44f526d87f249b29a8c6570d3a1b0c36393512176198c3b490c2a6a3121c85f534d8cce431a99ac80910414b86426934925c14cae3b686c286530c8c1948396a5c318bc85e932b217d4b26317929a909b430c33190bb0cc2431c2ae90be81134304426808926761a7485290bf215a07e485a876d2591259e4b989330c6d1f2e348840325ee15dc47787cb1242259a964c3f90c56209a936c80924d9022604490be886f1a6c23893368113022423d86c90eee42b2044d0bd00ba430c21b90b5269a42949648089217e430c34b90c50d9a1a6486486950342100c94a88eb12e624cc470863726521e0497052c9a15a42fc990934d214a017499a867121764b24201841ca69f23ac94a4313a64201742018edf1dba0c7c18983192106057c83483f706ce0b841cb823f20424cd433890bb097a106c964d2c911bd08fe0238181014a08fc06c534d80ba100c0d4869d247207bc841831d21924bdc475897311c242fc201932102be4d2e9969068886f42f402e8403010207e485290ad03521a740f690e104c64314366868d086e23bc4a8c92112a21cd43a386c30d9219c424b862b26370ff40cd484da182213498d93498ed21a6c9a3c66d0d854d160d0805b25331a4c94c534388e21b029a0c31d03dd4cfe336933ca67719b499d533d8ed21b0299dc7690d854ce60b2908320d216440ac484da182430c98d884d217d4cde33886c6a647088c1cb5283a5062382426c69b081611ec225858f0b1a420c86480592646213c42688cf1242254c44e9337214a0684349830503bd4cde34d840b08f6112c2c690c9035207b436482630e8e1cfc86286cd0d161cd298dd0bd217e4c6c86053358eee1b0a999c1a10d2a077a998c69d24714c6e990931b21924cbe348929aa65b157c994c41d21754c6e98d90a5264b4c948419329063a058c85a532ba6424a6a994c69d264f06a40f753258d3a06a419581eea6370174990931b01214c86018802d26414c8e048815f00624c86834855f21754c7e016929a8faf100c0d0869503be10e417c85750fad4c76477931703b94c6e4279273919e23c494a50e184f648c244ac89521c249cc7ec5315889a026a986c5410b4149ce85f84890135438644a90e1217e157c834815f210642b493990c90fba4b862ae90c6a4e70fdc18f8364a1c3225485a8165217e157c8344895a1c24c5485a8fd9112a01ec03b931b210522568709315216a3f6476f8edd112a07f485690a507ee01d482580f906ca40840f18315061e0a84126c24d047e0e5a44ad0bd0d0e1ab4870849921763f6422f80310802015444a8079214a42fc97090c924e625c446f841ca5c31644474c62b0b55225685e868721c2430c98a90b521763f6422f803108020154841931d214a0684986893d12e2225447492e1029210e298ed08300ea4c6e82580f9215a40841fb815f217e41a4315818103394c668f488eaa62b1f8c85f90c71fb205942b09068a597058c84150e1a1764b2c01d803720d240840378071217a1144870840100aa002c00a818101b612bc98a8416a6270fdc1b252cba17601c485e806f214a01b484190e12186015496581fb216a4c4c85653179242227298ad2af11bd4c4e03886ad01361254988c3f7261f18ac0cd52cb88a24b2c986c1a108a2100435d87470e9243149868897113e25cc467893311c223c420d843925ee1b8c2ba90c90c6e1a7c3bf87d0a61b06840ef92fd03ba0be486482630c971a7c4c1858b8c961d122c2c58b0b0a175a985c9530e694c269499307a4ce24f2982c4010cce10722cfc8cf11e24a4a2cec59d0b8a167a981c5410b354c063c4867b0ca94bfe023818125414bf618292eea5f7) (ReplayFast.packedGroup 6 0x1fec8b7495d875246aa4a7c4091fb125360358092928b1a5c4a6463380ca18ca49dc409260124e603492e0926f100c97b493580d24dda496c7dd251924ae0cf923a92431fc4925491f8c064932403c7f1100d06fe0cf81be837b067c0de44178802105a20cc4010831107e200841e923b0cec8cd41e1834207820ecc1a103b110e6201843883bb06840ee41db8342076a409c7f3102520463f9881092371fc48d448dd8fe24752401c7f1100510ee201843a900b1fc440248158fe62052444c8dd111121f646e887c90cb23744324905925a24aa467c92d120921c64968870914f233c4534839919e20e2427c8cf109d20de490883691df2484477490392ba240a47cc95d11f122964ae88a490c3257443048f792de23da45fc96f117d228e4b788a2917325e445c48b592f222d247fc97911fd1b464c286d09193261446448c3930a230a29fc94f0a7d20d64a788349217259448548b392e622ca10cc9730431214e4b98852905725c441546d1928a1b4231bc93b0c6d243649c8636919b24dc31b48cb926a18da2dcc91f0b71232648d85b8917324742dc453f921a14fa1bbc8cd06ed22de4658376916b23241bb42b3916e0aca459c8b30565229e45c82b2906b22d41594219914e0862004c835001120ce4198008905720ac0044837906e002241cc83900112136031884ca53b01b4936529580d24cca942c1a7258949660d49284a4731fe494e41bb8cca06ea917c0692529485e1009258a3ff01e491c489380f6224a8f6c075245d04760b9811c8f2b1fe43ca4225835608920f6c1a903d907ae0d481ea830f05c40c341cf834e073a0e6c1a7039907260d381c88397069c0e541e9835207a236ec7fb0db9112e205844a858306b416041c7834e071a407c7f7101d46661d591988863102421851bd80f247fa852c6a52149432603c9330862701d418950bf80fa47b285ac409242d42b62fa91bc9fb3134c2184edf87160e1419742e7804e191c0f6407f9fb20b9c036809300fe3b7c85690b51fb21ab402285a5092942d67ec82e700da42d404950bb8a82165a85ac00f02a942b67ec82e7217e11f49a6426180de06a413c81ec84b7096c1be8260a10716fc28350698e7e1df276fc09b1fb13b76022847301312efe04f80f0912b060409d886d803a03622b9c47d01350cd623e840b0b1a0cd218cc6d30e350b9e84182e720d2058485a90ad07ee4c3c85f42e7a17e15cc85a82e7219242b47ec90b52176010408f808100fe3b7c76e83f702de024c1b2836710da0ad418c896f27162354493861907d218ac3b88895177d4e3e0378092a71b011424a49518cee25429c5c2a923460aaa9c4c2a90556469e1ed91a6a70f011404950bba17601fa9c2c06f258d227e467889ea7070fe41b3530b83f64c2a20dc037017a106a9c0c3fb03354dfe25284dea6fb01ac04a537b8d3e1f42940d2810d754dae369916ca3ff06a419591fea6cf4c2435d5307a60e1aea9acc5cd0b414d56252850083df06a40f781ed061e09ca963c1a9258d4d362c788e8883b100432e841ca62346d41ef4fd99fb242fa961c3fd033915962b292c283bf06840ef530b83421a2498550bb8cb642ea7eccfd9262242b298ec31b06c9431e0d0884d04d64c727ecd0b51fb205942b99068a177431c32e855d21754d0607c809083e301e40d4832b03e14ca63439292a3cf06a48f3532181e6009a173c07f0fba431c17392e787f60d9a8f3c31b23cd15ce03f87e30ae54b1e3539340a41b1b542eb50c1880200c49064943909e250c35d407fa18201fc22686c9215a1ddc8605243913e18dc467893aa18b01ec97345518aa2175a85ec4fb0bad4296205807b0b2a112a825c6cd12671cd431b894b12e624ca6eec5ef0ad925662ff9242929b1d8436245c782ee14261ee81948a0b14142e3850891c325944a648c7808a0252271c985118e0dda1f3c5ef09c501fe860935500fd0b5e1fb82aa85071a6c992407fa1824dac03f90be8113190c361407fa1823f649908089258e0a0c85290bd0d2a01fc8568073209604f40d08339080601541fb836706ca0ad417c82d7023e05ac436896f12b2235449383e703c24d3444b43e7a15a4304134826b218a1d84315875507ce18646ee42d78d2a068420182d703c2225c44f8973119e2384478884d218a1a5c3b086c30cae19c499442d784c609ac86286970ec21b0c151866f04eb0ed417a407f9fb2420c963815f20d20a0c03f90bd214a1a540d0840300aa42b41fb836706ca0b5c17c8275087223bc490889d03c2098c9ac4275a58e0fdc1b28367217a3b7c76e857721920c649ac8275032a0edc1cb532d8f121f42141cfd9050642fa965d36710990a0e03c9083258e1a7485e805500324c840af90690506100c18e90c925964bda141c4031dbe3b741b1836503d60b5c17083d9072e0a0c862884d25974d3447552c7a6d642f47ec90bf216a01549658079214a4c84201816520d24b1c4b888df26594d364b988e1265b4d3499653798c5e4a4a9bbc2fb266502260448fd926d643029bac1a923cd4dce0208094a6e34ba4078536f88fe026a2b9c561218d15be2b785bd0ae54db61d78256a6d7026c24990bea6d30104049536781e2216447653658d321b0a9a7c5cd0b8e165a99cc8e112e601a49a7526d807e024a318c69500d2167a071c03f0129))) (q (ReplayFast.packedGroup 6 0x3edca0b909f02c6057c898908103de0fdc9b15417a18a458a91bc00b04c2405c0fe8205040643948989111219a01440268049228a4204822845f246e453c02e9417213e0c6c0f4826304f2418404f80f92595505e130815f202d48de1309017040a44c40fe90e523ce20be0af909e818745a4a0b9045105e030a864c44d04c2405c36483eb0ef2453c22b915c905f0984047901687d7098480b8437246e451422e915c85c3098480b845708a645748a2877925b1030e130901700563ee47db80850186459c1f590cd033e07d40ff90e5222244c434e83132192418484f809f02be42048b1855f07ee45141b3840105c207bc03e914f109a23ac09f882e87d7098480b8fb91f6e19cc0e681cb076a09cc84f943f21ca07e48989111047a0faaa1fc07928210fae139909f1f723edc16a839707d60c5c1b2427384c2405c0b1815f22620b8c84040c384c2405c045802b1f723edc0fe8205040643948989111219a09cc00b807d00f201d48a7909f20c2057c04f884d210223ac1718853038e04ec1138177018509ce12381ef0c7207340e582d5047a09cc1cb831503d1091e12382df038d50f62388430a8771aa40f65439839a072c16f823d072d505e1309017282e433410181f503fe459ca1bd0e5222244c4a1ad0c9213e4c5e130901702be4c5c84054338eee0aaaa0bc261202e50d4898941721ca07f4a19543584c2405c1029433a222459c1249422a82f3ee47db91110c77505c12481cb25ae18e431d82d503de09cc00a81eb044a0c541cb543182be4202a0bc2df282d21464158851018d4c662579293263249a28ebd26923ae1aea9d5d3ab21c950be01d82c7037950b632d91450aba45aaa15c55f210150a633e81cca84f18e40e55425876a4702a11c67303955086333803b27f5507e2a09312a83b17bc9bf541b91ce20ec0de426184c24442a0cc2c722614eb69d686baa82f09440e353978d2e4e5aa0ac0430129504e021825aa8231a74339940da64e07b40e691a70395502633f81cca6170e1412e4261a62a4c2c872937922d201bc13090612812453c031884d11d623b48f48859281a411404f941122ba03ec07882632462459c9469145008a4e3aa08d163281f123c04d540da6164394037803f012e50342479162a81b4c2c872826126f25024282540b8cfe072aa04c09b08fa458aa03c24903954c2e9859162a80b0fdc150530ba62a4c2c840809b091211f42499145229e459c01d865d27f5500e0de90cca803089c12490cd03ee24aa9ffc043038d4fe6306935ea6174c2c8a7807122c611f49b9530b80824e3c872809b22c612248a2849322ce123c8ae826120c2018c343844d252623ac8f4928d208a23c444f804126d201b484f930b22624fe40fb90cd04920b8c0e353f980c61a1c94988f1113e07744bc8263277245a29fbc60d0b2d485e23f809684c301ac9fb806b01260984872809b089a485c0148043219a19ac0fb93f922cd4fee99c935084c34fec898809b089a01ac189826104f2459c34186a903d24fb48a7831b208a427c033929311d60fdc8f482a9251a14bc8ae53fba42e4fec86693fd80d64f9a9fdc20103e6459c18990e4a42f01ac8b19217228a01142448096a42f458c4a6809b089a11f4249848f229e459c8ae8687242d4fe623f93512672453a9fbd38722894fd61fc822705554fce0359386a7e309e407b53ef89a614ea9f6c06b24d9485e0218041007e43348409045251a4cc4473874d107645a4888921704fe4ee489853eb896e2d9a9f4c03d26a14f9e0218092a7cb1a240fe81dca7c71c443be5333a71612942dd8500a3530a248d45331a6624a322a8c55b0aa148463539210920f00dc25b89069213185445c8924920f1494484890723d2499c99953e1856a0bb29efc6a703d94f764c38814a7b7088c32a53d98b8a173428353d787ba066a9adc4a5095a4d6a9eac31b02ad4f4e2e585d50a054f46321871a814b029411253cf87f64f36307819aa797183c0cc53c98d2e19b43ac86c2a78f06549158186a7130fdc1b2938906cd4f160388092a78712d492e53c1896e4ce420c527fa45e49fc29153bf8ec249c29dec4a509b54eee3078196a7730fe43b282a8a76f01b404953b582ee06729d9c06526151e3e3c7937aa763179c2b553af87f60672983d2930e9a4c1a9d6c93d2757499c91753a9894a494a9d3c13102394a3601b928ca74b05140a18d9ca4e7077c939843890af215c0784833906603c29d1c045274319c4218539f8d321b1a9cec04525d54e6e01d9304a7330bec96253978eba1b029cac06f012d4e4e34c932ca3ab4754855483390b220ca9c8c56b0b9a13729c5c4a509b94de603791aaa6ef19dc9bf44a9895202b28e2c3db23894d3625b9268a6674de49345331a3ae4b82987d2e10cba00ec49f9301a3d24d4297bd18303194ba62568506a5c3197435d52d18d42112a962d22f254b49cc94a528d896e497290ad215245d493633b8430a4971e5432a523b8b8a1734281522181e24ba40ee521591e2227c0ee51d5a16207ec85051ab84f646a635181eca18f16ec863519b8c164b528bbc6a9089545be34d844aa18f16fc28147d780d21f5a7ecc6a72549255e3f88956930b0e9c8bb4895808e225220dc401083525e634690c68f97019c3e5497387524b424b8c073242925be039922092cb) (q (ReplayFast.packedGroup 6 0xac00191672452212c8f484cb083b10748a244cf82ca44c2265d1690006459c90f874d22ba458c313884d213e3ee47db8481216a133c26585850b55487e8b1922925ea250490f53c187fa0aa2914c84d213e0ba416b904522d2000c8b386850186098480b922900aa016c02b805d21ca41849c1d14f09da45743a69331228a458c2c7846f22ed48a61748261202e0b5c822802b0186024407f9458909b098480b884d219a058c1399228a6e30b940e6521f85d245a400191670d0a030c35d92e12859250e93382e922d2000c8b3868509da4a4c8a7484d8006459c8b480c305d2197c130901705ae411402c858328b1161e90f91108b0700ac34280ff0e9a155e4a1809085d30ba42ab909e85d30b5c822800322ce098480b846122ba11648a7916305d245a444986a909da4394830805b04d6027c9b893668aaf000c8b38261202e458c22f914502be50aa2a6c5870b06175a174c261202e03e4a2042d78006459c130901705ae118422c845f22ba453c8b191450aae18e42af889327810b5e001916705d2433432f884d0186153416b884b242606f41618353245344449c191308a9b098480b805500b6015c8729061255209e488842d7909a030c130901701224444001916705d2433432f884d05ae453c8b486850186098480b922922ba1d3407e86bb20c224fc49e80772426465449581bd044e0b0c44a908102be059484f91312552479c2a6522985ae453ca13909f2452458aa0dc04703021c94161941b26a1509e130901702be058c8409163226206049fac62907ee0672174c84d05ae453c0618261202e01241749081285e418402b93f50122057c8b180fd213e457488888930492509a9fad42f20c24fd4888542f80920b5c8a7840b034e01dc051802705d2420413090171f723edc8888249254e4b042fb90bd023220ba174d1111f723edc1248181047e225417482d9072e0fbc0ca53f584c2405c02b80490006459c8b48849232a516c872936784d64f92426c261202e00bc01890cd228a19fc88882492895155e236894e85af098480b805d22d2000c8b3868501860b5c014804b0092011c8a290cd210219749b391690006459c130901700ba1a14a21800322ce44443a3865d01862244a17892b27ea44c22a6c26327ca439216bc261202e01748b4800322ce1a14061854d20c225e442690e511d623bc90989410aae4444a2d90cd0cbe24ac0de86bb044e0d4c3a382d72261516e00191671f723edc12481cb0c7619f489893098fc645aa2abc4330a0a098480b802f006243348a2867f129e12048b1454d9f723edc98491450aae45742a691628aaf098480b805d22d2000c8b380c3260e195c32f90cd280e44422a6c5570a9a139c27885d6a60f1a1498353098006459c32e8261202e01748b4868501864c2435d874d28b34444a2bd21f22b95156866866b26a1000e0019110a8a719ac9349261095e089c95352afa55e222aa28c6710906253aa23c3b1030d253e025894ea17b13dc85e541783024b02995c673246f0b8c0e6441b8592106a864c68f005603e491b441b8cd206f2001c003265503c6229929280074324866800308364572001c44d04c2405c0019045005603c4061916901fe024442591e927f651448a253fb8cd64d3220dc44d2192433413090170006411401580f1018645a42418477228a453c335868d28a64abc44588df08364982864c261202e000c82280c321924fec341869b229e505ca23915ca7f719cc9fd915d0ef21b0aa29d1690d1a098480b8003208a00ac061929aa7f74fec8a28261202e000c82280c30a1a513607f84b707ce2d9a9fdd0c90ce6000c82280c322d2098480b93fb289a457407f8b6528a311c48a7944f8d1a505aa26c779286b120c36253fba192000c82280c304c2405c341869b229e505c8ae848327f5505e01580ff25354fee3bc86c8894f129c36e534b856a0cc298bc66727f50faea20914e81e3098480b805b00ae439418990608007511c8ae8261202e4c5c898800321ca0c4c83080fd01e2458c13090170626418402b80c322d20fac8a2803101222124933884d2696453a1f5c261202e157c0b2908081e3098480b845d08ae451421b914e800744c4061916904c2405c02d868f07d6418407e826b03ba226442c80f100064b2c22e8165228a50ac8b143eba2d21a3c89880c301460faca0b9435229e11ec8b15435a2d21a3c130901700b6030c949939911e2427c44f807303ba098c07b54178146098480b805b286a505c03980f7229e098c90a543583a244c484f833328670bec63f43eb84c2405c22b83eb229d4c5e1fb9317286a439298bc261202e457486494330492433401780c322d23ee47db92cb20c2028c98b909f00e60d941b380f7062e0c448d1544b84c2405c014802f039643320f7c07d03dd50de3389144a5971a3c02d80fd246f09ac048928903b9030e8b48261202e030c91b916728964b2c8228049219a07d40ff9436a897432488852cba59644429e0d431213d4b2e91b91670052002c1309017259643940fa90cd00a201348a2908126c6453ca2393c122b951268f48418a88f1de48b19445891a1b222cfc59f03c1510e4779292a88313b4830543f8d3611ec363536384c2405c0af9417213d4b2e1309017062648c4830826300ae027c07c92cb229e1a7413090171f72) (ReplayFast.packedGroup 6 0x444218ac24d219a197c1309017005e03140618003062a0c5c4459261044e0a96888827f05490c5e1748630862b0934866865f0006030c11f90e50d2a0ba4062874727590ba6061800304c2405c27e914f08b2459c001869704c2405c22b863b05d10936061800304c2405c126844d09fa453c22c845722ce457434b867304e71d7c362424d8006030c12684fd229d09361268003018608fc8728261202e3ee47db827322ce19cc18a9081005a133c31986db213e1c9416a82e505be45ac41781cb109a4c148a28409043a0e5c18b8152909b098480b869500b6031446f919524ce4a5421c82f90aea0572417c261202e00b4028931722891c9613991670ce607340288049208a45140018697018a098480b86c30ebe51348ae46db84c2405c18a94308c67133c1309017062a420413991670ce6000c34b80c3049a069c7dc8fb7001e073416a82e505be20bc012801d02321e5432a86db072e0a2c07b44cf84c2405c18a84cf21010c56139916700060934061823f21ca0134995831502221a54130901700b603140aa91f90aea0be493946318006030c11f93aa84e7098480b82732262059484082d7261109ce00180c3047e439434a8261202e016c06292e704e6427c318929503ba0be413189708c63000c061823f0c624392126c261202e030c03b8073229e427c126916708b20c5413992e68aaf19fc240894e862b000c061823f21ca427c0629399226109360618073213e002c339827303990316061800304c2405c11f90e503ea0314866423f80ea46a2062c00304c2405c0fe884d22cd030e13090170186439411f80c503ea45a402690cc818b03141268261202e418402b920f228a00c491480911092465406190e5062a077c88882f90aae459c32e863307ee0d82319c0c5049a098480b906100ae483c8a28031245202444259213047e0b0c17194028aaf030c8728261202e418402b824d241e45140189229012221248ca831503be0be4062884b242608fc3c690cd06c619ac16181bc862b0934130901720c2015c9079145006248a4048884b23d218bc9a840c5a262155c1268261202e418402b920f228a00c491480911092499c4258853047e030c87281770302411404f80c5096e457400184eb0629155e1268261202e418402b920f228a00c49148091109647a411f8557009a51522abc24d04c2405c8308057241e451401892290122212c8f4823f0c66155c866935105d6199c8b54633849a098480b906100ae483c8a28031245202444249195109647a411f80c321ca1c9484f863326a148a68b1906104c2405c07c9045047e060407e915d243f18a40cb424da41e45140018261202e1174229824ca41f08fc2af916284d3197c017868900ae212c4249213232a24ac0de93e503be0abc1d0826504d247f627188a9047145a611f80c321ca098480b81f503f207f486691312656459a11fc261202e420411f84ce883b01240e5423fa10208fc8b142a3a41e06f211fc23f22ce44441309017005a030c872906100ae000c15180f901fa41148ae83f70c521d9c20e914508be19748b48475229e48bc47588f12426227ca0093e504c60a9a8b4c0030a7613ac257914f21c34ce4934441d89024fba151c261202e057c830823f22ce098480b802d00ae030c87281fd05460244344931f229e000c42591e9213e01ec2c792d108de10724a1c3f70c52066a11fc23f22210b863af92d8847f098480b916326c6453c06190e5128643340fa80030d2e00b483080570ec20b8411f9445012203f48ae463b8ebe457211fc0030ec218ec0018761109647a411f4315a45e453a11fc261202e00b411f86570ce20c524a1c003109b19cc9df91108f1b0134995463b889a1b222abc66b27d1132e3c682c087e719fc028940c862b4d448a242a384c2405c22c82a3229d0b5e026867d05d60732061c0c322210a8e001826105ae405a123c0912602212a11ec65f0aad030e00186a304c2405c7dc8fb704f6030c0f681eb002a002c151876122ce08141019131219a0c541878247072e08f41f5c6db04490a8e001827b0d464acc001827b0d4607b400581eb04c2405c7dc8fb7047e459c10282032262433418a830f287108fe93880028187000c13d86a320c2030c8b390e10ec201f48a782e9047e212c909927100061d8413090170cae19cc33790cd22d600bc93081bd0592089c89883f905450ba61309017089a114ca1b86c48187000c8308261202e030c11f846108b209368ae84eb229d08fe001827b0d46098480b80571f723edc2c2904505d24334017809101fa45743b39427213e01e48ff91fd22620c9c1908165049a4204153823f07e50ba6001827b0d46098480b8fb91f6e01240f6863b00f244c40b1909e85af1184275915c8187098480b906100ae098480b884924ce000c13d86a303da01f48a784592651000e001921f2221000e8b480c30006459c17484cb219a0b5c32f86850d761d348ae8261202e015c02e83ea85af213484f82e905ae41148b4800322ce1a140618261202e250497a858520c201cc4a1805b00ba4e0c872494384c2405c06182d7208a0ba44a092f50b0a418449e91690006459c26590cd0cbe160c4a1915ca43f098480b91690186000c8b382d7208a0ba426590cd0cbe160ca2b45858056015c9a044cb85d2098480b82d7208a)))) (q (q (ReplayFast.packedGroup 6 0x107c1708f1d0d3a3bcc94a815f05f24b9475746659cca3cb476882311d260dfc1c8825d0baa170c1c684df1e4212e42ae8f3505ea0b3466742e18ce23b4479681bb111619940cf8e93083e3c7417084031e5a17542e585c30ba2259479886550d9a1a343bf441fa18a07160af8eae810b3994796875f06fe0e4412e85d50b86104433184bd09c2107c1188ed11e4a013420885c30ba202140e480b58cfa15c2042c0431c720714042845f08a63ca4a1f8f1c810b013474980431c721004014817124d2237c4728ad1192630cc04280b5296923960268e93008638e40b9817102be05947578f1325ca05541ae85a70331107e2e185d5082213847328f2d097a1d7c1bf839104ba107c021804d1c723a4c47281651e2523964728e9305ca52c466748e5882252ba20fc5c30baa10442708e651e5a12f4331875f00520dfc1c8825d1da206fc71c8053083e38e476884bd1e2607fc62b441f897a198c20f88e7107606ec04781f519d63bcca178eaf028a33dc2d28f24837f3b440b88c05005201047498127037e239444854c196f2300c05d8ceaa97f52e47cd54bd808a52ee020856aa97305c490f54b78b8617442b554b5824220aaa59cf7108ae3e12a58c171024e3012a57c5c30ba215c23bfc77f105952b618d92e4a9571774a3bc60128ed52a62c6833091cb239420f475fa9521d7aa50c40b0a1528e60ba80f68ebf1d7c1bf839104ba17540b983870b8605d47968e651e623b4451c823109c2102401381a9051e3bcca50826b286b03dc740475f86fe0e4412e85d502e6170c0ba8f2d1cca52a476882311472137c2708409004e06a477986490c8227e40fb8f290ebe50d251cced1046205cc0ba8a39097212f47908f190812009c0d486411de610c42428e3903ea27e2a54ce651e5a0dfc1c8825d0baa05cc0b885c302ea069c90e802709c23c6425e8a3b13c202e44d954a7a5120242a52c3c707c528e60b98175147228ec01354a388a64a6aa50c17302ea28ac5148026a93f05140c543f38d5201f41f9549d85ca0722a4dc0c102fd526637f87090ca9525e33b86750ad152561f188c511a9524e3fd86d90bad52462ef9130a91f15042d2856a852b0bac14a548d84420a4aa45c409081a136aa44c7a70f5a1952a43c5ff122e490430a54858116041a48bc3cf122d496e92d84daa907177ca3791e30c2952062ef946f23c6185a8fbd1f70c3151fe30c810328fb2194497547b8d7a110c24a547981a6061aa3bc18f047747dc30a423784760db411b5475a2fe460c1ea944b031e1c9ca39c0e50a154d6630693590a154b7e2a0860d087a169496d85990f6a04f496f54718a564d7aa37c3a7017205faa36d13b2022114c8a44ff7889e11747fb546b8c72190c391877ca8d3153428142958cfa073a148c295070a0a42490c5db23de2482a33c70d09b5519676f828ea8c721142dc5179a2f2204aa30c6a703d5517e2ee88dca8bb08444b9545b8a9204728e9c1b106a21ad48e983f92171516603a81e8a8af4dd42825455a14a45dc197544d8e5e512e1ea86071029510e876880921e10b4e1d081b106a20b4aa20c4ad015950e60578232a86f19e40e55169823e45a22c5c6450b1550c62f08804a85f0c6c03c91f893131fa44c48812a40b039490242d186ea0b42a16c1c9285719f433c880e922f17fc48b5427842208e2a0cc6f90bc2201aa06c5e1124150162248504a8071b7c40752bb83c64aeaa00c83712191c0638587010ca949ce3019272a7df0f2440953ad8e5e20529d5c2b505e14e0e35a90ea90c7218c40153638f6a04f41994fb98c0e3ee29a0c6ed07c24cae8ce8804a63f214c25f53178d6a1faa0c8c3cd0c0a05343e0819106124c264628882a60b1a8c0f55301a2fe205296cc2bb0a8a047293ec1f521a949ce3dd8812a4ab095c914c6790399483e35a8756a39f0eac2f286df100946a62a08598a31f237460f516b888a19528b4c79705e1459e03a8026a2c72414308515da39e20528a7c3d5102645168c0818ea263049c0be5111a3162372872c2f521c30e2c12c50cd8e4e348c07284c8a13f0e1412c50818fd2262641f8988a0c30f64149454f8a9e175a822c7c91025405e0a483089f730f3c48bc7bd1025233e41f897a8e4b1c940b348b7922e2632429c8cf12fd213633e81c8905f25ec41f87ec8ecf25f448184c48e4b21d443546db84ae087c38d463b8ada15a4319c04f249918c602681c6899f0f540c88813079704f43da8330862f19cc0e44315817a03ac0c7925505d3218444242a58ce6010c0e542618cde161a126c073231d031634a81dc8187197c017884b1092484c8ca892b037a4f941d082110d12016c9f2824d03bd000e061800309fa0312126c2af079609c445888b6818b098480b824d219a00bc00180c3018a453c18a82e9062e222c93081bd044e0b0c152915d01fe4114888889504fe4204a029418854b453c18a8261202e0934866802f018a0c5c4459261044e000c06184cf05490c5e18b914e85d30ba48a74315862a0934866866b0cbe45148b3848722c50ba612690cd0006030c11f90e50d2a0ba41309017005e016c062927c8b0f1a5c3ae86c2862b000c18a91670eba0c548b3858722ba000c34b80c3047e439434a82e904c2405c12690cd005e03143628c990cae19c48a2929b0a324382267c0030ece) (q (ReplayFast.packedGroup 6 0x17542e5809b08fa1402a6bc5e507562012a6ac14d0f923b22a69d18507c5534622f8f5ca87701f4a1d54cf82e20652a66cef303fa3ca2a65c0710a0553263038fb923024942a63c457289d39067208e50a98b05c40cb54c38cda1b12a1ac0531cca50d474080fb1e4252e479254bb81d6347aa1ac06b1c7250d479254b58c7e190401354b187f60652a57c40b0a0152b60b98175081201140134b5b978a2d3c0608b78968f2d1c5b380c116b5528e0d38043004d51261c8838702ea03dc27e828e9c8b19b43ac8e44a593024442591e9259249a2a1fc5d50b964f24280419982e206628a7c607229d50be1c3838d246a4314198533d8a52065a95cc48d0ad13ad602685709d33465c0ee4e61805e00ac7304295809a0a52722c6970d8115ce2758e4108be11642b94e419c8a11447204e499c92117c2308f589c93392422d8e40933f03045b8477f9d320cac0af8eb48ae713ac7aa433580ba10e20e2c6d32515057678c8f21010b19dc4cf4053810a3ca47328f25066a014c0ae8f1d0d0e071471c804500863c647688451040207dca5c8f131de63c849c2928d295a3ce446f8eaf24ce019c2bb8438838b080c10281fd1da23c4c779804d1d2652b40e2415d80a60cd40428f290ae638e4101815d1da2013474945738ae63c920aec20503fa3c4c77991e70389014e0428f29066a014c792800507220dfc0ae92b91c72117c23084591e323c8478e8051009e134412b8e930efe190c3b7871ea573011478c845b29723c82195c1730b1e05520aec0851e520cd433280291e4a39942ea81710b8605740228043008252e478c8ed11d263c8426e928d096e239c41d81bd024e2fd20aec0851e520cd433280291e4a399471c815d065650d404846658cba197c78c80511da10cae425921323d200a49a88f1900a24cf4768415d82e6017402d80591e3a3bcc757858f02ba0cac18d8f390fc23c4a029c33500523c940428f291cca001432b86770cf219d478c8ed11e6a50bc95c8e3900a6117c9a888e7109e20ec20d8f13286a024402d80590cc950d60b880ff243e3c8295cc5c30ba24ae2a17ced10b8617441018e39257301042b84335866a3c92516c20504063c4c91b8ed0866b52e419a4a0782e605d432892b8890319dc240899f89a210c219ac0851e523994002839102e60dfc0ba8f21133e009c0d381a90c82193c12b8ed11de600d432f868903ee28b450383350d7624fc909933d837a157c2ae8e93059a3cd219ac46108aa38e478e855d066a3cd43ee8f38940f00140428f2902ea05cc4cf80270c82193c1bf8391034e095c0d48ef30d123b440fb8a2d0d663c8479481a71da206a477981f71cca281c71c80ff1329281e79481a71da206a477981f70912281a516cf211cca17542e18f1909ba116c99887470e3d267e79080851e5239942ea85c30812102c78c84dd08b612dc56b81bf81261262042ce650baa05cc2e18175010a267c013840908163c6478e81bf1e42137425b844f15ae3c942498e3901fe26ca4eac8090ad106fe0428c6f037e00124cfc08518de0014792888f1e4a0dfc1c881a704ae193c002866d1cca17542e1899f09ba1da438f499f834e3b441bf8171071a157c749855d1e6a0bd416689d5145a02e44cf50c38d8a1dac7904c6f82e605d48614085810a3c920dfc76b268d02160df8e39010a3c6473280050baa172c20f8f2101fe1174637847b1e3a017448386970a01241e33689070e8e1b0a637c005083e19b499e85d50b961a5c34d8500883f1daca2241bf800a3c9424981bf0ed61b220dfc005010a107c79284931e32010c768866b00820dfc1c882570cda39947909265096e06fc0d8943f1e3a113c33685c30ba235b42b887af25e222463218722883f107c79246659d5e50bc779443b8b861744a5d441f810a3c640148e6507220e1c20f86830d2e1a7434d828f1e3a10ec71c94b909263c8493284b7089e324a21dc6652945107e0428f1900520014732839106fe107c020804d1c72095c768843b1e622244472c88f1e41224607f845d289e4fec78e88e7218a213c757805901211d7e226847b091a3c74a278f20887719b42ea85c30eb21b4c3af871f091a137220fc0851e3200a40028e65083e1d7c226847b091a124c78e8f211c72017407f84b701225124425441f9d26021478c80051cca3cc421d80431c72223c790845d289e107c78e488f8cda1dac24686c088770214002866d00a6124c360876900090216002866d00a201140278ed11c720214792848708764cf23afc66d0eb21b0221dce931c721a0c34e869b1de63c7402d815f1d5e031c2ba92e505f24a5444e88ef087519960ba80f928690b8617e8c6e818f05cc0aa408583ea3bcc34e8f25090e1b1a002c75f010a3c6402880451da238e47928005040607d47948ef30ce2121c34e86c6800b0dfc1c8825d0ebe3cb473280851e323c940288ed10462013c74980451c7200a40dd888f1122215497a82e11e52199479084b901fe11840638005012119967948ed10376224497a8231033e38e40b884810cca1dfc78e840300ba11640488c03024202c441b477f91260712332cf291da206ec4459195046238e4341866508b23c7435486a51de63ce402d81df0f7a316a332ced104623152170c0511da23cb473281bb111646540278e93008a38e400880130cca) (ReplayFast.packedGroup 6 0x9540e542f785ee01b40b8929d128a014a17bc62f05ee010474c809b092211fca1f494587fa065217bcec105ee251424594b6928b3c0404b806b00e23c9433685d50b9625142854f018c5e3c247a58f011e853d2e005803f00a63cb634e93529e03010c77081f31e013c26005803f00a61db424986c89d8318bc76080431e123cb47a38ee503e63c12796cf2d040207ec7664f2d9daa07dc77b4f09801600fc02993791e5a3d2c7848f429e97002c01f805326f2010c1008f091dc13cb675e8ea302c23d1a784d4b929b13b063178e999d823d1c7948e991dca07cc9c78f049d8318bc7848ec11de607ec7894ec180de3b02784c62f1d323c2410081f7271e3bda784ced503f64e3c7664ee989aa4a7a760d26d00a53a6602182689d171db4336871e8c5f18bc01f800b299e0fdc0294e5582e605d4a5a462f8c5e39540494e7780d64f4a72ac5d50b962232712c17129612b4e2ea85cb00a6223603594ca8c5f026c049848f092201bc780862f04d23c92317cee103ee3e5a134c24b286d08f633e93708297465c9304005800a52fc7c640c387220dfc0b8817501b6037c0248258800b17542e5850d0c5e140c44680051cee012c061847325d5030e0028e77111a012c204862f1d16052c7748e251caa00bc07e80571e5a3a645698ea71e12030c04892cb04d23ec411e8fa69d4f05cc0ba81a900fa009a74cc62f0b961754286850295a718bc0a58ee90a1a17542e581f51e5a3c2403e8964911b14342e185d509b63d943178e8b02963ba40028e7707220dfc2e581d9253e089c12c800b007e395407e845d00ae22340fa8f0912cb46ac283488d8cd600f444692608c5f052c77480051cee14342ea85c302ea3cb40ec822712ca01dc31780f71eca136c131827f04f200f4335929f1f623c2401f868f1caa07d402d8e9924c12596796814b1dd2143431a806b1caa01d478481f51ef61434796863500d6395422b80731d8205c49cc92fb1e9518d62ea85cb02ea03dc13f85008c5f001473b804b0812143479681d902963ba40b9817500ee03dc0138c6f04fe09e414d8fb11e124c947d381f70e9a2872189c25903b317540b885c302ea037c06c804b09b5052e0028e77009205c40ba8f2d04920362061ce5508ba53947b28f9b1d82157c0af8ea6800b1434057814b1d16030c1898f0900ea10ec00240c38186076472a850d0baa170c05784df089a117485a8f648627076472a831303f23d2c796847187ee533a189c0c303b2395407f814b1d1614342ea85c3015e137c0b98175062648749f58f64862700ac02d80911092499c8ca807700e63dec7608695252a053421c40c383b2395401580ff0296389477483131f4e1184101865f08e23c2402d858301860242238c14b1d1602bc0ba807527e2001221dc27900ea46aca6d431382963a2c057843b1e120c4c03a805288773ba421d8f650c5e0e44057837f04be076472a81f508e118be338840903b2395428685d50b8602bc26f85cb071a174422684570c6a10c47bd8f9b12ca002c008869b246a1574925447183b2395402d802b01fe14342ea85c3015e137c0b880911092499c5ad8471245e3dea21dc1d91caa00ac07f814b1d1611749fd8f2d11ce0c4c4278f0900b607d404841d982963a2c28685d50b8602bc26f85cb00d6537c002827f04f23ec47848501081607647b2862f1dd22b4c7d382f7242e076421d4c5798ae2d1a569c68f0e9a116c0fb93308c5f05cc0ba94a28297052c72a80e50a1a17542e180af09be0e440b9837f0b9605d42818507081601c400281d91eca12dc910862f15a6009c021825ea44314342ea85c3015e137c0a58e550b96039428181d91eca12dc038800501f605c4226847f1f4e4a34471890b0a46183c9614ad38a1a17542e180af09be052c72a85cb01ca140c0ec8f65096e01c4002840b0a0e03ec0b981710ba205d4317802700822b4c7d389451f6f19bc2b84ad388b62d6a317c64115a6251422d8fa683b301c402294ad08e61904218414b81ca14342ea80af0b96052c0ec805300fa140a0ecc14b01ca14342ea85cb0a0e039428685d50b9609eca1d8502829700ac02b80fb013e14342ea85c3015e137c78481a10c5e3b040a581f929c207d47a58f2d1dd21e343398ea703b2042c419840308023dec7db8f6482973c2402b80fb013e02bc9108fb10c6a1614944814a8c6b14342ea85c309be115c230845d1ef63e9c7b28671287a002c002823d8ec20a0a0a5c09f01f6015c78492211f6218bc760802b0b0a212c42491e924ce052c9178f7b1e5a08f497786351f4d08f6131802b0a1a17542e180af09be0be417d83051e96000c31a8fa7251a3d947db8ee9047a1d1c3254fb78b86174485a80510cfe11bc349d371039a0b8c2b646358d421d8499286c31eca195c9a6462f9e1200ac02b863529ca1614425884923d2499c9178f7b0c5e46540ef82f9277d18be31786890d263e9c7db90a508e24d347b254e588ae11847bd8fa7218a3e6a9dfc84924ce05cc9178f7b00f6054a910c26b0d1e488231acf0901ca14342ea85cb29c207d47968ee90ce64efc28341d984d64efc7d8414b834246540ee81d90c6a052c415423d83ea1184344823c98af315c05c8bf4a9c7181c0c754e19e1207f47d354df82ea01ac07b54dd8cb207f435d54db8baa172ca1d8500a9b3))) (q (ReplayFast.packedGroup 6 0x38419580c70cca121c78c8031010a001401482471e3a057402e80890baa172c5038477012221248ca92670fae3bcc28180290112091c0028f1d02ba021423b875f1e621a34730475f82ea3a6223bcf211e3a01742ea85cb01fa3a04954850104c60a2423b8ef2818f021412385d50b96140404482471e3a0174002802902ba0cac0428f2101c2121c78c80310d1e031c79c86910cca4a6c07e8e8105124aa2063cf390d2205cc77989391d5e031c2ba843902a623c417c889f25291a3e79c868f01fa3a0403a80731de624e4757468fa65e3ce2332c0e10656121c78c80851e42001401482471e3a057402e8089286a39943af8f310d2e241a195c0851e42001401482471e3a057407080810112125c19580531cca513c798846d8d2e0e1e2ea85cb0b0a03d4281432b800a00a4332408581c202142468f24810b00140708029010a3c6401882471e3a057402e8089065612bc26a943525910cae00280e11e4a1dac3bf4085890602120aec44d08a6115c0ae42479e4a091c226832b00ee3a0420580291d4e3bcc02d80e1011200147228f310d1e09ac44c8859070e50d45df8e64870f1a6c9a18f1908ba2392123c32b00ee3a0420580291d4e3bcc02d80e101120014792847b1c8a3cc48648e651c7a4b2c123432b881600a475380e10d3600140b9817500a6009c9a18f1906563c947798387071a48d4862847b1e720cdc757830515250cae336844d08ba430a014c0e1000a002c029804b1e3200a4229845d1e3a3c84792869b111d00a607080051c6211b478e800b00520384044800506563bcc7908e511e624b2c7664e518d360e441c3858509fa0a32236c00b000a0384044805d1c623bcc23686970b0a098c23b446d9de63cc423689791d011dfe314853a88ef1a5490a446d87220e1c1478a3886571a6c336876b08ee1b02070c081000a11b4070844d12a20cac22c845f1c9253447aa8e8b0016011c3bf432b81c211b4002844d12a23d8422e8f891dd23e5c2298f770016011c751815f06563af2070c0e11e5120ee0d38049004d199626c929e848f3ba479040e181c220ec123866501c220ec0448391070e0a3c7798f211e623c9423a84ed1ca23182745cee900091996070883b048e0e441c38f2109da0a4ca1d424789d63c82070c46d10760384760804b1d26022478c86651d163a0402b82469d17022400281711d153a4e044800502e203f478c8e811d1713f479886850e9a4b8449f91e924263a4c74580de9d9b51247404ec188da0384760800502e205d406c8e8b23ba3a4a760d29f08d9038641d846d000a05c40ba8029006200bc76084d912a2038423782551dc13b063178ed8907720ec2364e99851203da41dc83b1e393a4e25784d509b23c8492e8f189d170224002822704aa24ac7684e3d82e205d471e483b80ba00140b881751c7a0224002817102ea3a2c06d8ee901b212bc26c8f21044e095478c925d1da2239c41d892a9d171a1c044817100923b44745804b1e32199434393189d17037c11392af125538f60148e3c9cc33c740d48075253605cc0ba80290062009c2048f189c7b00c40178f191da2136412a80e088db11b478e8f291c7a00ac7324e3d8d0e1164a1a80892535227632e92688b0b1b4c3ad874488db1614029807d1c7a01dc0058089000a13ac236889d1de511b62368084913b3cc4730805300aa50d4347889d25ea0244794845f1e311a3e34781dd1ca309ac7404e3d80a601dc03e8055011200142c284eb145a3cc478c8ef31d023ca4732845f219128b623682f68b0b0e1c0298077072201f4146807b003202240028ef31d023ca47328eaf1e421a24015846125961614798884b10924bd436986a123d246544a0928d25fa3c6479c893b1e6a196c35d87470e89107e8f7880485ef134485a4089800a022420f82f7299a38f4317805300fa107c17b8e3d0c5e014ca668075145938f679482031da128b617b85d50b9628b428542f785ee38e2516c41f299a1a8c21d91ff083e3abc79482031da219e43178053001628b40af8e9288773ca41028f12883f17542e5933b0d361a5c21d841f0a0110ee99d869d087619b431780530016073417b8e391c7a0b943c685d10b8615b271ecef303f23c4a317c0490c5d10ee17b843b1c631a7499d443b9de63b440fa8e3881130014044843a92cb20243b6c3f9104102262e593530d36022439385d50a023cb44b282f70eda38c431683f9104d2596336824b04d211c4024876d26a6190c38f92650a4e1b22044d3c901123e7a4a2c04d04d111c602882688877001423882f7011239347cb82051e85022617b85d50b8652e423889450cf209a4125804900a213740448e3508762592044c76d01123a2a71aced51ca238d40fd8e3c92cb1754a5c894504d2002c2e58964928b11c4a5c82f70baa172c718843b1d3238f476089451ca13a66a5c82f708e238c421d85d50b963a644a28f049d3352e417b84711c6210ec2ea85cb1d3225164a2847b0a0538c67668e311c6a07cc71e4ee59dca3d2c7284ed59e023d92766ced503fe07e47664ed59dee07d476a4f059e8e080c76a4e99840a3a62772cf7b1e0a07d47724f7b83fa080c7664f659e8e07f477b4f4b9c6a07dc7184f099eee114c7b04f01840a07e47824ec1840208147184e999ca207fc77249458eda1a74a61462f8cf2) (q (ReplayFast.packedGroup 6 0x3312a7dc1d1066553e646883e8a9ef05c4a7acfb1072d500e3da8ecc8393170ca0181c8a9bf1c9ca6f54f3a62205e2a78c6df047150163a1802726425012a77c67905e953b628c8dfea9d7088c9d1534da69a1662a74c43d092d539ea18883aa9cb202417954e1873a20eaa6fc0e528e153760758c66a9b710f428254d99f72337a739c383071639caa68d2dd1d990f2e76683cb031953360d69398a40b512c90294e2a99712f488a54c38e4e0394a5fc60d28e14b2630392c89087210c08254b981d6353a9b8c0d726e152de1c582f0a8730edc3f888ab116a41141568da905da17dc0d79439030d46de8db8884a96b1b7c40054b18bca2012a57c3d1031d52b68c58804a64303d499054a382e60adc8d1549d8bca0eaca4e817ca94304cca3c549fa09e5164867522181d60f44910549da3964662a4dc1c1254151be954800b254d514e09b82eca89f1084a4754498be646c27d8c3b504823ec2a1fc25f0ee2095aa1ec07903d91a0635f81c30d0147968f286fca86f04b40998026a86346d41f254198bde4a22a05d18507c9501e1e3835929a639129fdc79725570edc95553f1876a0e2c16c8256a7d7083c1cb437d87160df41c8932ea7cb1034a5053db85721e529dfc2ef05e22ca602681ca964f2c9c5948654a75b0ed409b85f3030e095417953a389561b729ccc2b7004d4dde1da91a323860ae432a51678bde10848b385689cef01bc73b53718bee061a9b3c62f05e94d6e91e816c9087210c46c53538bde136a9a6c5cd0a014d0e1479307052507662e185d503b2137a998c04b093d4cbe8e193db072d4c960249422a6330744105530780ea4c9a977c2b9072d4bae204840b09292bde2f08af6a59303ac0c74681884e1ec434052c38be6061a957c40d295d4a5e03781e8a35f086c1da8029235e095a944c42109b54a162d291a885ab0b541cb5281826e061a932c5430ad1411637c9044a497149c1f35245a332047c3cb856ea44318140c7521d878e063a90bc875107548562939252a4230eec06b825ca3ff035ca0e51ef86860f8a8eec39f281a25cc4c0837123b721141f2519f91a639928cbc049280d45de0a691698c0a06328b3c5cd09b545961da813701ae061a898c6ed286144b62f2946ea193246c2f291cb28dd430e1aa83e8a093096c12f821b0551411605e82389f6306041764fa78e6e1cec32a4f9f8c1a141a7cdc3b50536070c10d82589f1b02f4a42473d887a167239cc7390e7a195218ac3d10629160e230858292b31fcc4ac4ed98be63b62236c45508d925963b889649c931a24a6e45738ae639220f7c6a903dd3e2622a93069ef7116c9984f7787a64eb2740c4a51d0103c602e80f09ecb1814a4f4f61874644c27aac04726b53d2e03981549e8f016c9b347f5806a4fea368c7f50da114fe203853e8567069415948a7834a229a41ac1a5106922ce0d288b28433068c10c4ef3874e3bca766c6071d993af61e78ebc9d47182c75149458756251249cc5e91271161634f8584818b01a40624f438cfa527279ac06d256d3cc61d494189e5b1644908493780ce24da794c39f233d3c968b287dd0fc244b21b7c67906dd044e16e81129d4f102c7534f2180a2502a78ec48b27453c6603e91769e0b01449424f0187aa460c8bf86071d9a06343da813d0b353bde2ed85150c2d0b4616882329de7178ca4d4ee98bbe0e8c30a91e329213b86316853a9db318bc33c81cd1dab04d40c34ed1930221149114ecd87aa204a760c3ab0bca21d48c5817d22d2466275ec60320893abe30183c90f7645e47324ea3894a14a42834e9987360f7a749c607230645fc0c682ff102520ee2f1883a9d1717fc30a4e81a6ee137273bc06b052139ce15b8a069ce317f42ef86149ccb0d641f44e619ce639c42eb4e51a48a0632174c18f05d20412722c605028a063271ec6010fe6185c4ac89230e4e460c26480e5031d38c625290ad0e32476c12d867b00a21ebc0e64ad38c2a49044094a07851e0a4c051916692f30ed487082ee928b17940bf4939894a14a426f490782860622475c17f10fa260440244cb8996141a472c847031d223e295937e907702ec0bf44cba55201dc280436f809209540e7430d8cea0712185c30d06de0c2a089c11309951f5e02d93e48eff17bc252941e8ebf412482681f51f891a3e0b9817510751a362c687d48ccb202423bc627103d11b6034930683930014014824b0cf20dfc1c6894505e207221c3d28103b90cae29392d4818f01cc07b40899ee23d742278f8480533c94014808900e211f406340898052022406394b91ced031e0718052811300a4244848f0112002c01f805281130224002817102ea031c569408995a61134044424780d6140a044ced11e3200f4044415d80d225e2014c0291c7103862d2937a818f095406c408580364a5a014c0e1000a091c04283871e6200a4236805280530014063832b0052091c78e815d12a23c64044c089000a05c40ba80db01b212bc11382551da219ac23b4387800a0cac06380851e4200a41238f1d02ba0174044817102ea1a34a27929b2526399407e88eb12a2036474091e924263c6412a94531da10cae0158e3d1cc9031e0428f21000a00a41238f1d02ba0384044832b090e3c6401880c70d321a3c63740c7810a091c2ea85cb018e14041c3800488ef49a48ee9260818f) (ReplayFast.packedGroup 6 0x20640cb83fd2b265554a9b5297832e3f9494b8d212b270ad4ac8c7af2555563e2938f18ab1b220cac3d23d02d545ae2838505095645aa7f2c19b2b0e3f92ac5c3b72502065c09683b7056a50e2ac4d5850395561e15a8197076e04b4a92d4d925010f2e30383d5079553661db943983021076ac2841d05d93f967f28d511b7603aca6c4fe587fa065c096952507a23f9410889732af617dc25294392aaa36f2a1cc13707a205c4a1c87bd06923c5c879941f0fa950e610883a9259250e444043cba30645fc1e5558585da19f417855838f6a1682ac0c4ab0e4555fe4538636aafb460c7b24377910e0ddaa86c2ef0cf24efaa7ec3b72a19534644294d1116253f2abdce0b299236a2abcc5f50e1a203aabbd273131a221c72255758fee1dfaab9d17f1d9955c60e8832ea83b1b7c295941caadf0f241f2556d87fa41b2ab5c07302a555a61ad808b02dd559e02592c0aacb46748cc55638a3e041aab0c6b30ead55161ad816caa231a943e955038d4e1f4aa7ec1d104d95366aa58e209fcb3424a7e918129b13f8610090d4900f21f44034fd39fc23f4c1008fe4a8e7173c2e0856a9f8f03fc7e3527d91fe21842628103094251ca728c6051ca14286954800b2541074e0e990b124fa3fc20e9c1d303fa080c85054b98116082a4afc43d0b312196432895f0ead4e0ea208743004e079c14b4e3580d601bc1464c6f87160b6c12c412d825a066a279c0f91fcd04b61fd812c83a73f540fb8fde825b04b43fb81d3298a469ca4f81d307b20a6409683b5103231bc3fb84f3057206b4a51821b032e17e49c18e350d464c9c00d94b904b21c540e254b985720ed40e182db038a203a9c1c3b50382544271ac29904360f6426493430c8e4c82637c21b239a31bc71a94f72706387a71ac3b524e24f240e1825898df53dc1a38dbc89e7528c10d83b5072e00a4a1a86df0186096406a81a7038613cc63795611c7131be8e692711c6913ce279806f18de4c9a279c0290dbe170c0ba821b239a0a34279806b2916009a82ac3491909074e09681d318ce32d41e988192a2e32c20e9c3fd03a507ae351874483a704b43fb83b507e220640cb817103a60ad41cb81eb2a8a47b4ab0905529721ad41ad90ea83d70ad4a6e95032a99074ea9b8345252e074c0f590cea52f53246a941eba52e07aaab0c69d2ac1534630383d5056a0cbca6e87b5027a5342a98c6992a621f4aaafc0bb02f555461d5883aaa7f1c9ca25535ba6b6220aa96c7bb229d46861d591a0aa5310fc282412d825a066aa92cd53299234829d1c70127461952096c3f1025a066a96ec3d50c0e4b74a25412d87f604b414c95250352065caa281712a7e078c0f291a7103e3e6ca969528aa7f04b414c95252a8a5534a4f5529aa521fe43fd86549c7310ec71c552d9436022c1ad8e3eaa571144804549fa93e32d2a92c12d0532473439f881ea9ef0f54a9254dd856a0cb2a4fd4c919094146046816c825b066c1fd812ca09b14642625047815e54b2475c3ab0bca23aa403c981100d04b6826931b287655140f582b5025a1a74a4f81ed00ea557a80ccfc5203203fc828412da6364134aa2812d2a9a319a096d54503d60ad4096807906625534aa8412d832e0ed4aa281eb056a54ac0b8943b03da191c35386a30662411c82b94f7072e47b410e812d030e4fae2dd85bf0a15411e09e819702e20744a6e83d10312221445890471d064fac136504783da1a8ca1d896f2aa61834966876f196254d465a41eb83a207aca3081e928b21a7403c904718ce3484045834502863f32823d04701d654faab0d49f0d85557e36195438eea1d74282549f876a550a82acfc520aa413a82bce3b1e2e08147955047990a5374823949f05fe415aaaecfc51f8203ec7f6555b894a142aaacc3972aaf174c285554580de5512aa7c08b1fcd54fe7e2949f20ab081482a504da09a0ad41969503065e4c6c0cb95512a7e553c78b553f876a0ad4a9f55518f6a53748a78cb4aa9f3bd40fc8e3aa09b4c6c82695512a9e555607581430692413c4b89088aaa7495c954825caaa3319c690808b068a3f9aaa7cc852a9b022c1ad8fe6a09b4c6caa2806d00d641346338d21068a050c844504d81d6413c826835b19094136827904705f64132aa5c7bd229d552621e95478c1a1402aa2c3b526d249b404981c105da0e2c12b534d8c1a4d32aa1c1c30cde0bbaaa0c6a700ea07b2a9fd4f7250154f603580932a77003407b5537aa6e34828b9c94522e604020e9c1d32a6d54e630283d51d7a053496e55379b7236f4a9ac3d12a2d54ce1e99272aa6318f4361472587561c948d0552f8a3e0412a81c3b500da540c049552d90f62512a81c1c12a0554ae1da81c102660bb2a8fc0d12a3d54a68d394a302ea00a4a1a80270dbe03540614f139e26413c8f68396aa4f01cc92b552584360a348e680e50e4e5456a8a94e2aa471a74147552180de4c9aa8fc3b50302032c9cc82ecaa3b03ac827551b8f521952a8cd02d1fde03e4829541b807a506aa8bc72f259254568c0944aa2cb17dc8b25513a5ca4eda7cdc70b1f3554460688256aa1f050c184550d815e4a028edd1db1301514e15a9452a50317cc9405285887a4a12a85c60724a154262f084b91009541e03c9358aa0b48ec2cc51ef878647baa81c04105d954061cf8802a9ff22b444254fda592))))) (q (q (q (ReplayFast.packedGroup 6 0x2514a5880af2c150c1e0a2958d1c8909968c188c309c606241328306acab150478051c7a38e2012b29c14526b5594633691d0ac9f19f43d951eda3da0ca2b22d60d2c8a1952a9dc06b2a760252782cf05039e19e426d564d8be615aab25c31f06c15906192964086770f0c19d5649807e4a82b23c01d002e03dab22c085004203dab21c1ad004600640aa8336ac83045c3c882c0829b0f340a6563f8be215a29b8c3bb26e1561e0a19586ac7b17cc76ac3bb01a23b52b1dc07923f53b6676c8256ac73061c16b8256ac6f03ac17452c987a64b22ae9c3db2ba558d68c18e4484271bbcb0c40b3842602cc11c4f298dde3ca2b19c60d1e0158c60b8877ea487068492181daac5f0e641f2562d873e2012b15c04b254d58a62f9941eac4f574407152758d4a49d2b12c513020d543e44188c52a1d588e1e683d51b795886a858883118a1ef4a87561f84220e8445a561d8bc22372b0dc3a52c331e7c40056178e224842a87c2af067a543ab0ac3d52aed08a630682291f3d584e0688186aae3220444288b511620ab4ab8826cac230ef41cb491d8232175a19dc33b1239583e33c871aac1b007c00c80f6ac171b7c12d556d875655b2b04c04702751e4e3c98549058156fe14c83d9075e56fab03c11f059d570e1ea95c2a10716ec841558b8792562ab02c54b0f29580e3fc82bf072d580600e800f01b557fe00e80daabfb460c8bf9204abf70e64af755f9873a0f92afbc43d0939539e1ce94e6abeb0e9489855f390b6041a877c3fb21dd57c6057943eabaf575c46855ef87920d341f155eda30645fca71944b01ca57aaac7c4a504f6556cac78506abd71c9c14b55e98dbe1e5c40755e787f640a2af2c69b0ca952b62fa870d111d4626911918911a616b4a565587879a230c8c1830703120744072828ca83b561c43b4285815e5072054c2850151578e0928129107157861a793ff83624ffaaefc1e305195776190828cabb70124aecc6730399575e8c194e2abab080c87555d3a30645fc1e5838b240956fe10d91c9130e22049024725824e1c92ad3c6df0a1a4dfaa4ac6df07cd21fe43f88dca7ff3f9c9ff90aaa0b3179482c91ba923b525448e55918bca3d82983c69d260d55ce2a09572a3930eac2f2887523164722902c3d5240955ce3da859aaadb55448e59130a2ef0f348bb54098c721eca984c97511b947264a291c910090c260289408829b0534302830926120632ab2c66f0f655436ab283dea0b325fc43d8f60a0ab003c00b8092900f17941d5880712893f9612e82591e270124a144aa3803e004406d44f38092011c1764377aae62342096c12d03350b6e8198ff901f2416214ac39b046908be81484f3209d08a6285843d0a7504b61fd812c826701ac24c412d85b604b415a81328323417481d80f9201d04ceac88196825b0ff416d8fe507b20ee43fb94c5238604b482a8f15032e17e47898295101e5434156838b05720adc3d6818720520b6409980bd215608bc11483770e2606421bbcda91c160f341bb950a8f5b060431782f2852b04b416d905507fa065c78985f91fca0f641dc87f7298a470c3d387ad10120a540c094392ada0ab41c582b7154652840c8c1910526486c00d95a49547056cae88fe702a6569a14ac187052a4efa0c8c0e526422a8c0c895beaba3005400580dcab9f008400980d8ab9b181c1ea818cab970ee43d795c98be2203a749c3d51d25538e1ea94e2ab8f14bc35e843f093147c6216813923e157162f784e10b9a15c2ac4d58900860bb27dcd17f1f71570e1f195c1a30a542aadfcb110c1a46c2adec73f28e10b6e16d819aab7702f408355b98b5e15f2adbc221019a12a2ad8c0af2b610b6e1fe82daab6b19cc33782f2ab6710f4a82c60d2a090b6e0cd83fb05b556c608f8186ab5f1c9c0728290a8af515c14855ad8b4a1504ad5c42123e1567633a871cab17236c40a42db85b6066aaaec221288154960d581a9051d544e15a914485b7065cac582daa577078c95d807305214606990959c85b70b6c6dd83cd1c42181c3de950b2302204a16dc2db103d527e255941ea0ab0d6c82a53bfa1da42ac1189028a28b0edca924f1399be050caae951285b73f940cb82db0e7e3f941ec914507160a3ca4f934306b61a743538f12a28b0edc178813305de04b49df949f284618f431c835b0fa63c4e87890f30fba43aa16dcfe50e7e0b6a16ed44b07aa181c8a242db832e0edc09695ab1fca0f64789838b05ba0b6cad68293051e01d4a4f934306b61a7481490ab21d649b4abdc2031fcd3c4e0cb812d076e56ac7f283d902e2527c1ad8f17072e083c4b9957b294256240c08295205242ac11890ed0ede1da487390eb01f607dc78990ceab13562417655ad815e02f40c385f72af556ae66f94c91a1156a633c871caa273f9ca899088a6471fec99155a782be4222ad2c7410e861952ad1c5410b4a17bc2108568ab43190c38e559f87160a4aacec291291a078c0134301879e181c766830103194bbe3fc92eeab37011c02482f2a4370a4c14686a3264d0fae2f7921a815302a41f5555d8116316280cd55d203203e407e902aab331e644165597807e061aa50c5f7076e5282acad36924da061a7f2d3811fc9405e3e09016ab2715042b8856d0b4a2542aaac8b70af154de2a485d69fcb3f940cd529787360f927f2d2971fca) (q (ReplayFast.packedGroup 6 0x4052a08d6850ae14eb62e685bf0ad94c0629793e528e2141c28285cd0b7e12ac256847b088211bcb3c877d02725a0a8b1d1c32a3540868b1898c92f34c0449145b1a042142a267c6190b620fa200ec01d001e0372054c60f099e1d6c39f873b0e6e1d9405493ad279e25e40e1964505724aac0cb5343834e5aaa384c3b504b2526c12e454f8bf2203a054c709099e1cdc39d873f0ec61d6cae580a909f2183c41183ad07e24eb42a781d926a610ac9a153ad8f621ea4b2253a78fc63d029a1d2ef2c894bae24c840908461952384c4cf0eb6183cae5969085ab074c16a8f2b1c7607f477a44fb87922562267c0e5279e13ec384850d0a5614bc3bd84f10ede1dd427692eb01ea3e6ca1296af129e030c2f9813704361c3c1da860f10460f648e692ef275a0e3ca3985ab0c32248c8c1917f20ae133c9a186a7261a04f437f93a6899f47340f2967d144e180426753ad81a246c4b3b52eb89f61c243bd93cf0eea1dbc295850d0e1e0ed4aa9807521aa1bfc07286191246460ca719692a2db453cb494709a79e183c27d870f10461c2414f80f507b2065ca92821b051e3e6c1da8171026e4a04b1e92ef22da0954a8f82ed0c8e5afa8b6c77d04b21a74a0893a321bb102c85447098c1e065c30784fb0e1e208c1f8829f279e1c243b487110dbe583494093ad25521e5c3d4801b00e601dc03a94dd0e02435435587d5269a16948538619124624948bf918b24d6322448b8cba8e1313ec307870f10460a7c1da93cf0efa554c03b966d21521c248ff93ba8e13183c3878823053e0ed4aa98073003658342ac819707e20a7c1da817125021c2463794f4a15317242e985008e1304dcada928121524aac12082b927461af4218856f0ae21714b5c44fba79e13ec286852b0ede139cae5860f1046065cae583ad01ca05c42f992812a2602bc95384f3071e507ca3f957c8dff17742ed8ca48a9f5a8494093ba89f74f3c307952328de065cb59877d250213ec3d7870d2d4113ee94083b701e603d4b59877d0dbe00a441183f12a4a43748b684a50e121bfcb3f94a1094a108424c95c7081613eca4c96890ff2153a8b6c891254e5afc27950dda50217cc09b83b72cea43744a894730ad6507c20785c50a8a009ca50916ca1bb4bac86e546f8c1e548c0cb96b30efa04dc2f9928128de136495484a500ee132c24c85c50c1a16ac2b555238c1e5acc9e787692a4612942f7888f26a6522c051842d08424b0409b96bd01ea53348a256bd89964aa4306807311d25982abed57d0bba2f745da953917d5548e30787692b96208c1f883ad2d664f3cb5e94eb032e549409b92812b6a5a8495387a9002613cc32a838b2a455afe1c582b526855af6307946f2d77065c940c3b725015ace3b883fd2d655ae647486c7273e1a6c98650e181b6070487084f2ad6f0f54636567f8b5618343bf92af0a021fe4222967e856f151415b51878572461ab5ac45f2271437624f90dd08521fec36b93988e1f1c3cae556b3ab96208ab58c9b30a1e26b2b57c3b501e6086ca1282590092036ab56c39d02fd5a96b52914108a6453283fd00f2132057c83f56ab83560962b54d6a5200a5a9e228900aad4b116422f9134aadf0e7cab756a397ae143c5e656a1ab364a9a2dec3b7286e53342de569f8dbe00a2b4ec39b2add599e1ea9476a14f429cb338b64a1a33fb40fc90d0ad37521c5d656998cde19cc17756978792476ab4ad1e110055a4eb348c6c98df0ed4637569187f6208ab47c3b92912203ab36c5bb2cd92d865b7948716c12b4e2ff8ad2ad1b42bc86981f51fdd5a2e2fa84daad130edca6682f105de069ca1b56878bee136aabec60128ee18541ea83cd124655f46db5685a16a0bca9d3c601108e062a8b6c891089614048b685cd0b7e1c8c3d88570856f0adc9d35683ad061c8c01387b1026215c2b41c6410c9e1c8a448c639112108ee300823b0315532e1e383e4a1c742d487152398f620bba8c3c7a9247143962ee85db17a9438e2b582eb0ad1437624f8421084e1c8a62bc6710ad11566006800b01ed153e2ac854e97db315c05d80bd17d9432ea659124a173451c8a88459201d42a61da90e4a14713942a684470186014a7eec6010476063216fc3c7230d0b5616f82d49fa73f7485490a303ee080c7e950a99fba08140fd8fd2a1473f5c0fe90a29fbb3f7485481f303fe3f4a854d0dd03ea3ff27eed0b9215207e47ee50a78a3a143c5b34fe3a196429c0fb82031fc5429e7ed81fd214d432e865901503ea438ab40c6850d754356b4090cf21aa08147ef5681ad023fc40fd8fe6ad0307f40fc90eaa9f3460ca7c567f8caa5494b22567d84363e6ca9293a2a9bb01cc03a94dcacf311bc23d9678acf70e6c1cf8a48acf315c43be87b10e4559de06583b702e2470cb3882412a3d59d62e684a52c5615aab39c51d1bcd59c61db81712733470c9cc8396a21709ac885566f8e2214ac8ff566d8b7e14028edc39f23b65402b35d02d046242bab34c3d128ed34c628e85171a61599e28b8c928b7b061c01385bd023959962e6850aacc743a47f7816520dd59868458fef02be41bab2fc9050c315976046851d08c9210e42183e884cb0f4413255618a225582b2dc5070bae150cad256599de646d494b56578792236c939560b87a23912adcd5b911b94ace9388697256552c61d588752316) (ReplayFast.packedGroup 6 0x5d2e7a48f3d1d2e1d3c987574980624f0aa91c7fb0ff2102ca9152b78abe4adaba3c55f1f315d163a68f32ae871644ba0c7f90d4e1f42788cf030fae3c3cb9f87dd1e215cfe3fc9738ae7b172420481a70cfe17043fd85d3072a49d478887d70fba3c3aa88c7f92a215cee3eb8e5aae731a942c687d0ae6f1f7400157358cb63cdab27c45f1eb54bf63ee8fbc890301441c9838109014306344805b03be0be43fc8f1b0fae3cdc86087dd1e763c9c3e9868d25fa3c7a860c65d21811f5e3fc87f72c9d0cd619a96f30d12016c78f92fd0fae3cda97ec7f70cb61f7435d8f3b1e4e1d1c34f8f33103e3e243138f228faf15747934335ade6016c49e9267066a3ccc35093291e3d0cd67a38e83127a499c33f84090d12016c0ef82f90fae098c3fd85d3072a17242e081a712e23ac497e81491e760cd493a8f1ea6af212493393570d295cce3fc87f71f061f747c0964f85ca593a2abc3fb0fb112062ab848104b95cc622690a52dd15cbe8f496d8a54b1fe43e887d30aea0be4952572d82ca3a92b95c7f72e0e207c3168f86a54b4a9434a55e58ff61fe420595e4ae53012412492a6ab531dccad457278ff6174c1ca85c90b823db47ab9725881649d2b91c62b0fb15c863bd8476ae3f0594750571d805600b472f56fb8fc2000ab78c7dd2de25beab8dc02b01fe0242b8cc7f708ee5beab8bc4bd24d15c563b28f0cab531fec3fb95a8ae031a84b799700ae271fec3fb87470e92395cad4c24b2b513efe2758e588fb7102c3fd87f9034e195433e97111f7e1f6c2c697129f7f1f8c7df57138ff217242e787d30b355c460b18ebeae1f16343ed570d88b2117c7ab570b82c6394ab84cf9908b2393ab83c7f70c56207ab82ce4f1eea114c7af57038b321f524b1cf171d2a0584758489b92c6226ab80c4eb1eb55bfeb7f845508b63d5ab7fcf6f08a23d6ab75d6eb1e895bf679f80691df15bee3f08f44adf33c5c3f08f3aadef3ccc3a68f22adeb1a8479956f38ff61fe40d384090cfe1952b78c55d1ea15bbe3f08fbcaddb18b440f56eb8fc23e92b74cf791ec6114c72956e78cba196c7b556e58cf64632b71c5150dda107ab70c2e325ad0e1e3448386adbf3c64272941eabbb0e2caee4e738792177473956dd8e5e2562b6dc3a90dde107a19ec14324a20cf4ac65219894a4862b6cc0310cc64d42b6bc48f01c53c4e1728f12adab010492f56d385f24a52b68c2f9232a4a52b67c2491e414a46026856e8d2b1a5494851798792180c8bc956e91b7236c9f756cd8bce15a2920c6010c2e490476656cb83620d3c85556c98b9a16fc2b456c7827615bab62c60923515b0eb618bc90a1e2f4ab61c51d0a2e3792b60c5ef0ad12f1628d852117895af60a183cd1fb95ae62f68186a31b179c2d1918cad67179430891e123315256492887523162514a6b80af29294836a4b871b0ff64832aebd5d707d139ce1cf8e8b15a62494497918b108a54043ef83e285730ae4ad28e72ad5f0e7c377932b252d5aae3a9884112515a9ea2596a1a4821862b2bc399069a595a253c703094d5a4e38987ab101d5a261ea9272ad0b17f430a523180ea48c2a7ad4f50a095a0e1e98ad2aceb21141f45669830215c2aafc5e32abd19963b78664a9230e8ca48555d81e65572b02c2bf2c0953ae3a094eaac070e4401486df06fe097271ec3d51c79281ea928a0685a30e8416854698c1a51a2a3ac60728e9107e2ee841ea8ab01eca2a55c788520adc013441d873a1072adac1732c055566aac966914e555661ea89798bfe25e430a54af8b1e571a9e7d61515b94c46b5290b92217401422d9014a1a7414c88590d2a3ff0ea440147ad8bba177c4f842e783520b9a20ed31102fd02a6307819b07fa183c0cd93bb083a1cdc39d873f0ec61d743ad93cf0152183c40c87ad094a5284b4391ff026e157421593811f63072c17947ad87f60edc0b883f10f5a0ad4940813725564514ac287a926863ec432a8397081a102c980c5c90a051eb639387ad21ca4c023d6c727260a435437f87aca823157c9a953018c021854491918322fe512c9288bb68f5b180430a892322fe512c3d69692a56f1574178526b81d659a28bed1cb281945b61e38e44a2c701e495b50a390ea251405783b504ba0e2c7604c6f9d8225141c5917c96c303aca5747ad81d631b220ec60f03360fc440c8197076e53149e7938122c602a43d6852b0a5e1dbc2d592810be6150409b860d28224f943d887a9083a4d0c10f8c6f088a3ec4aac441d8a1a1864491917f0c1e16ac306841d2ba20e2c1c782b523f60a4c85181e9261a43543da86ff22da2d840758ecd18d91eb6307819b07e220640cb83b7298a4f3c9c09163015214143be967f0816470c94081370c5e1eb417687970cea1ea41c582b5052642fc86a926b2cea16aa935c6df081610fc2d2870129324c0437f85fb0c2a24948c5926b191232eca9c8caca2c74f3c054954308f61a6c20587750c1e4e04b3f93d9210616ac0cb819b298a3e7c3bf83b7026e0fc425595b522c65042b3fc5c90ba6141ab3ec9250c2d59e609b951f250159de3068598aceb18348b556658b8a5992ae3c07b089555f600a800b01b1548e3548654aa3f15b42b587b12a37012c21853cf8c1e065c09b96b3279e598aa7acf9f08954e8e8de8596843f195410f93a2a9375a94a37d0052d4e))) (q (ReplayFast.packedGroup 6 0x13408886a72e86021475f93f52e1504467a480ad1e0e0444a078e52822307e4952869f1f56057474481631d7e16440888f4a81e31e5cba84067a546514424080ad07120e3c0338f631f323d247d68faf05ae3a9401d86651f52198c9a888df24ce03c421c8f0703f21a5472985752eb510e60b2975681e3019c2408f991f5a1fdc33e94510cca3ea416b8f630ba60e042e08f2b232e39d42708187097a32945fa87e5119e4662033c0670cba19642de4067a54610e449f893d23d24654933921f00ce3d447b5975301e2396cb488ec7126a5ce2078c68701e1019e93392a328a202b40d3867d05ae019c7598f6d1e7a3a6c796848f02ca390a796d2670ff61fe450486550d4e48bc77d4eb3815a4d4400093288ed7174c2e485c10b9e56a43b54439a43e1a1c95180ad2eaa5084033c2d70d0e4a8ca2880ad2eb23d4c79e8e9700764d4446f92672dfa3cb4ba08eb30aea019c21c56fd8d0e10cc0568389071e5bf477c843903fa15d471f975b8faa5a441965759840a07ecbab940f1c6d5d5e16b93951cba38ac79681611c5d5d560568f5128425d4e10281fb1cb65ce69ca8f0ea8431aec3a38476a547508495157318ff21a9c18e87d2a843189c2ab52a3a8a210cc05687f90b92173c7af8fa50fae3e8ca108ea1246e18e43e892a30fa5508621987f90b9e17247ec94211e055146a2897310fae1204ba9973905c618c41b3829f1e555d4eb9887d72ea317042e78570ae731f743bd8f368ed73e748cb876aae635cc4b9c9450ae9f1f144b3573989021dec7955731a8a21f84b90c77b1e2d5c4e3fb83fb0c5a2092b34c7dd08ee59a2b86cf070f6a0e241c78f49065e07e417e8c86ae131fec13d81eaae0b395cad48e3aad23010c247925ea46f013491b56698fae3e8a90fd21f1f4551463fb96eca88b3d341028e56a72b010c2479394a7eb123c04c534587fa2092992d21f262b173c2e08568a57307e49a2521f85ae51ca3b5c4bd1cc112062e085cf0eea120495c86c889030b5ca229472815b1134056931509021dac85a9705243e1e34992845708a63d6a992ce4b089e390a90fd315089a1dac85a80ad09025c147238f5708ba3dbc3c6c6270f1909ce34b82728f1b1fdc99247798ba617043c6476b8ba617043b587790f1b137431784da8ef34c54056876b2e0a1de4240804d2bb20e3c3c682d72556487a992c775103d1dae3bc8481262a02b4226855f264a134c3b586c8a64b4fd47ba4779890211341c085c10fee0e3c2e786c90ed64c94aed82490ef25144b34856d05e218acb485669a62a02b42ae8f1f27eb393c22b8f868ef3120422686c90ed618bc2e985c10eea136a3b5c5d30b821de479084dd0ed613823bcc3930ba60e042e0871109be1de412e4481acd24c54056844d07020e3cb748e531ef23c8418490b508ae4594b848f8b090215742af93f505e159a605693152de2113485a95572cd25c343148e4eae1b11643148f74ade35c3472384511c8559a605693152aae0e041c796f11c8e114472796691c855bc605693152aae0e041c7845f08b23d5c7ba96699e420c2424091650aba157c0ce83f705e1555e93c8e4b08b23dba5dfcbbf216912062408f20945b1724aab49539ef23d8c2278f8a83bb3d7c7ba844f1f0d02b622680ad25da0772056c0ad10b211344a98f63216a3ad45168bbe9d6b21647954bbf8ba6170423896cf09bd28b64a988591f32254c42c80ad1ec619fc226894f145a3c841c9838104ba2bf63fb972092a702b423087f7113e3c8457e87e10fba5bc43eb8f9312a63e8a57ec5c90816069c2e087fb0ba60e5433f92751e421fdc7d28f9512a75c8424049438ef6207a44fc7f91ebe2264b9c8f6c91331f843ee8f3d0fae3daa37ec6cd0e921bf22decf5f2dce19947b341dd834e02b4721867f0b92102c2e087fb0ba60e5493a8e5d10b2394c727855d02b31f7472d40ad834e1fe43fd840b015a195435086830b9217042e9839524ea548c0ac845b08be1974200844d25da392c71b8e5d1cb213b4714826b00c238ec0d097132b52395c36687351296254c4b3889f0f02077472d81fb0fae38fa056c15908b6117c226805525da392a02ac67d0cf2197420084ed015a015403d807d00e238bc71b8e4f1cae396c714868909d63964366826b03c25cfc72e41e183421e041828637113e0782056c67d082217042e78eb50c72112c27584ed0cfa19e432e841108160e4c2e983810b82069c04c8e4f1cae396c7148e59295e16343a486850d9a38bc72e805f0f02250c05684e1113214c40cd81970b7a071c14f825c928719f423b85310b82173cb34819688ef1fdc23b48999c5210041c985d31c4e02b401b84bd013e009c57e81092801056642c81591ca611349764859834e19ccaf2415988ba10442268f8b1f325cc40ac88591d7e5cfc7d793751e0e0c141c9838909d613b47d582971d1209ac0478c5e90b35cfc1c98389071e0cdca1d894324050566b9f8faf0fae3eb43c086670802104403d88930b1e479c968868309da3c1c7d58e890342016c135815905f2078444b889912ce21643668fa90c5e39d407c8bbe82b317042e781590ae15cc6040844d07260e241c78f492e9a5cc403d88930b1e3ebc96886a928aa13b47d58f07052e3a240fc82fd04d6317ab87c7f90d4a5c3aa54d37529523c62ba6d7111e91) (q (ReplayFast.packedGroup 6 0x583a031c0670ef210cc3fd87f700c63d8c339826908723d9a134c0631ec6019c7ad84330ff6174c2e482690e8e1d2c7b48f1b0d2e10663a2827f0a0509a613484178866019c85442698dbe018c7b1867300ce3d6c3bc87fb07261fe41c081a70d2e195400981cb04d239ac12e84b90ec22c02134c0631ec619cc20c424b80ce03c621980e18ba64c02031c0671eb61de405680e11d0a018c476890b1e3604447b3874f02ba39ac8cb867d1ed61f8c0788f3c82bb12e407d852482231fec3fb867904961c8a078cf5f07f25c8a070c0b500ce10cc9fe8e4303fa3bec11f90a8816b019c3bc80ad01e23d6c05a8e9b05ae03847b186872dce0444735862f1ece1d3c35d893d24ce018c97f8e8480c7018c994411181e203847b180b51d3601340338f5b0ef210cc78d82691ece12e43a78ca30eca42a2070c0f100ce1de43fd87f70ce605747b384170e3502d603380f10ef21fec3fb80b51ece19e438d875b022102d608f806701e23d6c3bc80ad0ff61fe43fb81a70dbe05747b186870cb21d3c35d893d01c2282464d8c9319321be425c8c551cd609243be80b51e5a4a2c7b686671df502d62e085cf01690386078815d1ec61a1c05680671eb610cc24a849901c218e43e28f6d0f8e4a9477d47c7823e4e14ba1974b02c23ada3e2c0f102ba3d8c32c8687015a019c7ad874f0d7624f43bc84330ba617243fb866702223bec370c23f0a0503860ae80f11ec6038444c8f6c8ccf499c8ca840303424a5434a87c70f9220b465d86e5194d0386078815d1ec619640338f5b0ff61fe40d380e10caa1a9c34f8efb08da3da2070c43300ce057424a80f11ec63d6c3a786df0ef21fe45078a1f097239ac8cb80e10ef9057607880670ef202b43fd87f90fee069c3398667082e05747b686990caa288c50786ed143d199e21987fb0ff2282432a85bd8d2e42a20aec1a700ce03c43398f5b0ef210cc0ae84b91cd610668cb8f1a882f10cc3ae90a882bb1ed43fd87f90b921fdc2e78a0f083219542cb85a70b7903c60338779080602b43fd87f90fee069c078803b02ba198c20b86730cce12d46498ca5141e282c65392690caa237c34186970d321af4651874b0dc23ef43db882c8ccf105c339815d0cc603c401d811f00ce02b4333947326a21f5c46f8f4124ce059472580430926497c9cf8eb9126e3e52333c11f2ea1105e078811f0b82173c05a815d0cc603c401d80670ef2100c05687fb0ff21fdc0d384170cce3e2c25a8ca5141e282c653926919461b8432a88df0e961a0c8ca8fab105a4a2c34f8f071f5e1f1494a4667882e057403387790cce12d43a78ca28ccf1a1c0ae866301e200ec0338779080602b43fd87f90fee069c3f291970cce39bc3a484bd0b223e446528a0f1416329c46f86e10caa20b434f87b71f291f960338f22882f03c40568747082e1d1c0ae866301e200ec0338779086602b43fc81a71f1612d46498a0f24d212644718043128e072c113935d1f4e3eaa333c6630d0e1aec49f91e927861644737415d81e2019c3bc80ad0ff61fdc0ae8f8f0cf21c6c3a387691f16105e343930e82bb03c408f947301e2047c0338779015a17042e785710cfa05740d385c90ff2174c3fd80ad086619f420b85a50b4628246498c970caa145464c873b0a01105e3eb867d08661fec2e987f90b920e241c784170f6a199c50a8caf0f7a320c197928b0a01199e3da87fb0ff20e241c787bb0f82289c645832f09034a2c8544419994e1eec64f44178cfa1fec3fb84170e46092c79d93931e55105e7d49393000505763fd87f70d0e4c3c3a3871b1e5e056e1fe882081e3019c3bc80ad0b82173c07882d70ad212040ad8037096e324c5078ca7083216942d488df23d2327c6509195127e1eec20b866702ba1a1c7bd852116cd199e3fd87f90fee069c33986550d321af438d8002882f02b472f87e502bb3ebcba087d52da63c1a0adc48101e20b5c2e785c10ad2019c3bc8433015a1fe43fb815d0cce24d436f84b51926329c20b84990b4a16a48f48c9f127e1eec72f8e751f5e056c40f937b0ef9397e343874f25c124d649a923705c619e43188e7904923cba49ac2d7119e057449a862f1cd21f8c73a49359e9a1f8c7d448cf9f6a18bc73d46678cba199c7d6415d809a1f94339815d0c5e465c79747e58ce602b43fd87f90fee069c25a87e4890303c416b85cf0b8215a40338779015a069c2408f8b0ce619947c788cf097a39bc8cb8f22919f1fec3fc87f70fcb324c50785a90caa16f635e881e890303c416b80671f26173c2e085690ef202b42408f8f1e461f94737815b0b791f9625e8c930b521f643f183f91e81199633987fb0fee1da438d45bd80ce1de421980ad0fee465c12486730932326c64986f918a9056e124815a8b2300dcb8b4481809a09a479144398e361d64854415d9cf209a47334111886642a2078c0671d3e05743bc80ad0b82173c2b894730cfa04440788ea482bb12d425b8ea90c5e397a088cc93194e169464f93930f763ab2078c7fb0fee1a1c0788e5f1ef61d1c3a7871b1d5103c68cb8e9480cf4a8c03380f102221f8c7a241118fee019c078862725461f8cb90881e81e351442408faf1f324a8c3fc8389071e03c431c87d10fa6164475f832d02224e54729411182c63d22078d45109023ebc9518f491f32019c3fd87f901e2) (ReplayFast.packedGroup 6 0x3e0495c82e51e7d09ce3fd87f90d2e19543ae8b00816b00dc28687790cc9010e03180b510b2010a05ac063016a010e7238043012600dc28685d30b92091a05ac0370a1a1de405a82731cae044471d427384e64c9223ec40b006e14343bc87fb0ff2069c33c81112dea1952139c071008609ca23ccfa902223caa05ac055016911d68d5841784f259fa139c47d013102d605a840b0ff61fe40d38e531cb21a8432a867d02bb396c078c7dd1cba5cfc72740b5806e02b4366874b00aa394c72186590d0a12d471d80b51c4e3dec94688df11c6251c48586fb01e238a40ae8e3704f250ea0aece43080206840fd882d1c7e1e64b9d40f18e96057205ac0370e4e14343bc97292cfd015602193c4806f018c078803700aa02d47bc84791ca502d633988591c8e124413986fd1efd015601b80f100c6015405a8f7884971a0c34b86990d3a3dfc7c18efd0d9a1e040d0882c816b018c3c68f7480ab00dc0788859049601547a481f91e0e1aa405a405580aa03c43bd97128497015401b80f104961f5c57e9314849721647cc8859015a0e241c784752e9a32742c790a5192a51547d787c918fd02d67cc88932e99015642c8f2b006f018c02a80371eae5c047b4403780aa03c401b8063016a391ca078f74816b11e47df403780aa03c403180371efe02d420b87d704964c5220bc0631efe020435680ad1e7e081420b849b0ec6326220bcf7f04971d8c23b40b580c61d1c23b8f74806f01540788037015a02d43eb84eb1f76092c3a397128497092c78686671c91092e9ba831d25f902d602a80f1049613ac23a86ad015a0e241c78f4f040a02d444994a9065a3b1463f82ff0fb5092e02a80f109d63e8205ac6a52ddd015607880370cb21ab405686cd0d0a1d843e3824b00aa3c6c71d8f1720ae100420b81631d623c9c23a858f193a28148528c9512ce1f0c79d405581e2092c3e387610d0a00dc3a480ad00aa105c8f480b50ed611d43e282050ef632623b5c0370cb2018c05681a71e8a081435d893d232a1dac7b5867d2a465c9c95c8efa8ed702b4018889d1f4619f43b540b5816a2bf407847c5806e19640568381071e3cf40188591113a1f1473444178d0a1d243668659015a24fc4a586bb1c92081449a8ef880ab00dc32c80ad1c7e015449f86bb0fc61f8472d97591c9d015672180370cb202b48f485911c4e01548cb424b8f8e1d8434280370e921b3432c80ad0fca24fc49e91e9232a252420b87d7126a092c7218e5b0b224e6c71388551c5524d69b0943a84971f5c8f480370cb202b41258f471df63c3c2c8939b1cc63a4442ac2492dc1092e342824b03fa016c0ef82f923d200dc05688552a225b647b64417815a38ec20b8ef503fa43023f2c037015a1f9471d84171133392477a47e5881600dc05687fb0ba60e542e485c1034e21543f292752e7e5cc47818e4900aa227a42ac77b2cd11f9657e8fa48f8f1d8401b87490cb2018c0568f571e3e391c3e387e523d224fc7248efd2e625cca3f2c0ad0b2239b41248f1325ae3e04171939b1d391f1e01886850e9219640568381071e3cfc10292e1127e47a42c8889d1cda1f16257824901be50e496b476180c611e437e848f1ee91bf602187270ba617249be850a80ab393c23a80548ccf5cbc49f424b89da39fa01bc063006e3df4ad48f1e806f216401b8fa92b523caa01bc4eb006e56a457e8f9c806f0e4c1c4803704963bd40fe970508f311e49764037806e018c0d38f670cf210e644c9726806f00dc20580ad0ff6174c1ca85c90b82069c7998f2f0d0a19e497092750e8e3cecb349718806f02b449f91e91e5e18bc7338037113a12bc3b78268882f0e4c1c4824ba40650ea078c0631ede21647c5806700c63dbc42c8f8b08161fec2e983950b9217040d3867d24ea1f5c064cf950fc23d0205ac7972629019e7c987dd1f2a5cfc7c3406380ce1de405a806301e2092c7c58433082e3e4c21c80c92ea218c417193a68873044479140c9844e018c03380f104963e2c32e80ad1f1e03247c886cd0e9210e473784bd23ca164221cc0f100ce10e2064c0f100ce0324737843984923c8a064c0f100ce3e3c113806304963e2c32e80b5086602b41c985d3070217240578037097a164412e88e30dc2215477f81fd03f6392c7a093fd1d0e027c064817725f5105e32e80ad0ba6172433e8f230222465c7c78e6f097a164447189470872089c37e8f910dc23bfc0fe81fb082d10e633e81cb1e86010c7a082051c95105e725809d1e81092e0338433215203c403384330eba1fec34b85d30b921d14281827f1e4503c603180670ef210cc3fd85d30ff217240d3841701e219cc34b86550026508c125875d0e8a140c11f827f1e5e0e2425a94f71615092e3fd87f70eb21c6a078c06301e212d425b824b1f5218bc73a424b8872105c03180f1096a12dc3b280670ef210cc2e985c904d23ea473c87610f8903c620b806300ce1de43e3824b1e5609a47d48663015a5c2478380f12e52199c73a424b8f8e019c3bc8433015a1f946f284990086253412547e5882e1f1c21c970900ce1de413480b50866174c2e4874f1e1607f472b93fd0a0510e60338439082d1f1e20b87651e56105c3b287c580ce10e621985d30b92140c11f8ef5016a07f421c47618092092495385028ccf4ce42c84439a7fa38ea134c7fb0fee)))) (q (q (ReplayFast.packedGroup 6 0xc2016c031005600dc01680639efa11c478f402d80c61434018802d177e11bc139402d834e00c433f952300c65cf401896f30d425d1418480f1034e19fca9186ad02220cd42e484090b821fec2e9839524ea018c17280370d0602b402d802d01224bd44a097350d7503c6018830900c60b940158e471cb621640788e5280c7018c01581f91d6a3c7a0fcc06300563c7c018867f08121fec2e983950b9217040d392752df1018e0158037006219fc20487fb0ba60e542e485c1034e11c47be8f4d10b249d411e402b806e00c4b7980632d9e11c472b8e7900563d3416a8fb3298e51140fc8fa90d3a3c2a16acf4d0d2e1a7c11ed6fb1f5100ae01b80312d9e11c473c80ff005614345df96f30d0602b413984871f5208f47d986a31e1607f494d423d806211c401b850d177e09cc2438fa90cfe48dc7548051047a0b540fe815f1e163b0c1fb931c85ab017401b94c71f12196c4674063886614343fd803108121fe433f848100c509a6315855680c738ec19a80630e8e00dc0568f2f04d212bc77a87470fee49fc0acc60f103d018e01896f3015a018c0ac83351e563bd491788ed1216149479384af090e42d20acc4330a1a16f4729406380c638ec356843300625bcc3558037061202b402e811102b20b5419a809100560b8a19ac03701fe0b8e797862f1ccd0b5642496d126ad056601b8f0b1e1a18bca638e6280c7018c77a803106121ab4088805d2de61a7c2198037015a00b4797862f1cce03fca538334805b1ab4018867f005a056431780031d521f8491b8f4c82b300c433f802b2e3a48dc16a406380625bcc34f83091cba1f8471f82e502b100de01b80631c76143402a803100a2174c2e4894d0a05018e28680312de6018c42c85bc80c7018c0adc7f702b502d63fb881e80c700c418496cf0a1a4a045df8f21053e018c2d4819c80c700c4031850d177e014424e938f0a1a00c45df8063093a09cc02880b50b920e241c785cf276e0cb4b8140b58062018cb79867f08121fe40d38fa70d55018e018850d177e00dc23784731c9d00de36f850d00625bcc040803700c602d45df86bd05c50b5673a8e7d0fc239a205ac50d00625bcc05a88590d421df205ac0310a1a5bcc2de80310a1a19fc20487f9034e3e9c3be4063806e020436f850d00625bcc21c80b51d6a11d4031849d05a911d63a58f2b0d2e3cca05ac0370102143401896f3177e11d43a58479093a1a8405a44798d2e3e8223ac037006214341398bbf08725bcc33f8409034e11d442c80638d2e018a23ac0810ff6174c1ca85c90b821274a9192752e1a3eba21cc03701021b7c28680312de61ab43a782d505c710fc24e42d5806219fc05685d30b82173c85a8bbf1932137c82b8f13246e3772139c0310cfe01442e085cf0d25092e91b856c822302041c9839507120b5482b4037806e16a4018830907020e3c2ae855f0aae0bc205ac74f0e963eaa01bc03711d1018e28690a8806f00c401b8f210ba6170436f850d09be1574a08918d0087035c0cb40378b4a42d2018c0370a1a02d4018943b00fa11d405a88591e56069c05a80312a4619f49ba806310b2010c04080370a1a1de4056824b096a3cdc0889057063a49ea088cc930fba127cb9f8f3a806300c478d803700c602b402180b510b200c4795874f2e9247a449f88988063018c05a8859008600dc05681111ec63c1c0188663096a016c93488e311ce242c4278273012207e47a487f70a461494307874707f22092139c0b510b2010c01b850d0ef203f407f8e892e5239d2088c1110497227c05a4111806e018c3a780b5008602b4ba491e9127e392408882051e223be2088c0ad0086018c01b874f2e9247a449f8e49096a14343bc8ca325c21a14b8a4063816a21642058043006e14343bc80ad0ff61fe40d3824b00c63d9c7d48031096e39e402481111f661a8432a867d1f6a09cc78581fd00b63cbcb9482491d1a071c07e8091109647a49cd87e31d520b8c7a6427380c602d40888fb300fa46ac797411180c63cbc0318037016a0444785943b0e4e143420b411180c600dc1258f67096e39e405a88591f52010c018850d0ef202b40fe92cb1d1a5ca47974063849600dc28687790c5e044403184b71ccd018e0d380b50cf2216403184391ec5092e01b850d0ef2092c7b381111e35092e05a8859006e14343bc8479008600c404080b510b200dc2868273093e1de4056865d24ba237c8f49195127e092c65384eb04d211f43a3968089d7092c05a804309d63c2c344805b03be0be43de970f000513ae05a81a72a4619f4275424b816a010c01b850d0ef2092c10281111e9a1f5c275d73f2e6e3ed2139c0b510b2010c01b850d0ef202b42e98c93049604447d481fd1e1650ec354807d235609e4a7a424b816a216402181a71e563cbc0fe86792a463bd205ac0370a1a1de403180b51efa044478f40b580c63d5c05a8f790cba00dc2868043010212642008779015a174c2e487f7096a5d246f38ad11926237c10281fd1e7e3bf43eb86e11f023dfc36686852b3102d602180631eae00c401b850d0ef202b40d38673016a3df433184b524d2238c4a3824b044e13ac7bf82730e8e49c2275c74b26b9092e0318f57006e02d47be84b5008600c4056866324d2237c8ca867308021fec3fc81a7062e508c00986550d321a741258f831dfa) (q (ReplayFast.packedGroup 6 0xb8c205840d0c160224281872701ca2bbc1e39514807700ec574455795d2020c4ee452581d629ca291c52316021be452345238dda1bbc51d41f983f243f226fc6090b31120e1ec927688e3020c59742e38026113400d809508e2102420584832d4a1dd4204840b09060b8cb52448388e2120c3ba840b081251ba268c409081e58fa241c63f0c8e1134204840b2d521b0480a4475938a272c377899888e3102c2048471200a402c227900e88e3102c204847108ae117489a44718816102489c8453228d07762f4948a8113182c95740838076020c315840b0812077423a862d0111077620584090c5a077221cc58905c90b8e22686470c7e1b0216ac45f2a5504862f784dc810700ec226801b00260264090803b01061134323863f0816102417190032012114416a42e3889a191c31f840b05c6113c22d86c720190b8e22686470c7e102c204900108aa1b1c8034083824200ec22686470c7e102c20482e30106249430c845d08ae11843639136810700ec20488752316020c4a294d7015e1b7c1f3808f141d0b8e01d808f1435020e01d844d0c8e18fc205840905c6020c899845905ab1b1ca36412185aa04821ffc43923410bde8be8ef285ab143420482f70c32249443a918b234225148cc94d7023e02bc3cb82d485ef00ec226853b0a1a148c01d844d10ea0cd4054949105ed0cd600d801301290bde4d0955114f509ce0d181a51169091e14d9424828f179498f94d68077091c241803b024341642404051856a0d74760403b84e61864028803b048e1024492887523162514a6b80af0dbe492a028c2f700a22494041c8752316251425e94d680a309cc30c403b84e6186417b8247081224944938875231648f48d0894529ae00ec028847111be169457a8083136502c60728f6481074684090894513220ffc058882b0106051caa28a0e85ef09cc26f84d10a4a02bc139855709be134412385bd05ee030419a84eb23310cd613984df09a20bdc2b1855704e6137c26885e508161644957966d0bf60cd4b3e45918f3e09cc204855709be134412386510c3244e449285a50b224dec3ae913f0fba44ea17bc40b04e610242ab913309be134412380250ca2186417b8923124a431cb36917f231611c439391990b4a1e647a58af526f6425c48f913f02921f2a2dec40d24a516468c594d70dbe1ff44148a4715120ff41fd90a28aaf155c13984df09a2149629289448aaf09cc26f84d1048e155c29389b30ac614bc4e2456387561794b7191310dda16dc98f45578176091c293827309be13441238177081218644928471091e283c045835b275e3fd217bc2f7023e4684292c8750a47249430c42f785ee13aeb2f897e85ef102420782f72331137e31684091eb63d6423a44d189a217943fe863f0ca210244e08481025a23743d9897f0ade21ec08f91a089a31ff431f86510c562704240812d0f3e1ecc0bb802500261024093813b20f5122e093848085cb191c32887d084e7091c241848505ca143413944878c4618748d842e585ca12141d585a9090e25fc43d883b1381121e2f288dd0901121617285e5090e0b8c242448785ca17942438485924a1212243c2e50a1a1794205840910ea462c4a294d7015e1b7c1f384851246169419a917f15ea59b43938486891314844d94487923e2c2a242c5a508f1120e2d482e484e72bec2f7827288f311e430a43f387920f8a172c3f3081205dc3fe863f004a004c32882e5138204b43d996c68903270423ec12d150911d6310862523610fce204860108ea0fca23cc5ff0bfa2c921f9c5e50c290b8e1d58875231654244a2424785c60fcc57089ad08f2143428b824715ad11e61f98ae10c320b8c2048475924a11c643a918b248a468221cd1cb29ad0fce17182e58812103c2f382e50ad61e5c08f949c85cb102420796cc85c70eac1718ad705ca26b441d8875124a39c43158ae0866b10242078875231646848cc811f05ef1e5c2b842e585c62b5c17283ab0bca2b742d18ae105ee1852172c33515ba168c17243358c062bba17bc92510ea20ec4d642e385c60bdc300852915c10bde13985e905cb180457042e385ca143431482e315c10b962f2840904e617a457094950c290b8e20486192d6624943cb8875231646844a294d7023e02bc16ac6df2b8909ce20684092916137436f824b815e23aa123c40d0812103c2f7856926a613743cb86df015e201a11ec03f266107e688785772115044636986d7052503c631c86430e3d02b632f86ba813b0ea437785dd10090246a23819a80a3198c2c8403189a2158c2a9876f1012483430f853a805b01440158ea707e500ae016802b00623e1a02ac12d16d500c631680311e42027402a82d7005a00c418482e51e8a024485a409d87260e0426984d104ba1fdc4a14091890a5c7c7274055806200b402a867f246e17042e7856c80ab00b47a2803100aa120c0168063005a3e62031c7e31f45015601883810cfe3c841c982f7129e09743fb80378ef65bb2016c26900620c241c0838f256d00ae01880510ba61724286802b005a12244468098805b00c4b79802d0d4a143434f90a8805b00b4b75802b006219fc2e085cf013a092a016c02b006200b424580371f5211c4795402d8a1a00c4015805500a2174c2e48247013100ae01b8031005600b403188591d6a11c47d4406380c6) (ReplayFast.packedGroup 6 0x2240c28487037e09fc474828b05ce182c90385e903ba093c36f8f23005246c2145c9ed167e0f542ef895884ff06fc0448487167e1c9c205840d0516140c30596a705cd06fe044840d081609fc14581bf0a050a2e0c280890c9a18fc206840909fe238cb4386930e3909fe323864d0e8a02242438b3f030a1214145828904fe53da242c8e913da102c2068409218e140c26d860b0e320b9c59c848510a9121e0c286470c9a1d14044863f08161034243860b0bd2077428186df05160a2413f802923621fdc38e88e929ee187a243c487030a0224393840d08120b9c290855709a25a1c36f8573ad5618622abc5212d4d13ee1b8836904711346206840911c6239c30f44878e4e13440448185081a10244e8944b131a221c243968b0e32238c349860d2c2a26ea243c9d108161034243860d0a060394a71448793a2191c012801b0ca21f444dd81550f7605147648ecb090e207a0c2c4d10c560612277c02b04b1061640f8185037f182c306808909a2191c31f840b0036004c20485ab0d8606fa0cecb0b2c2a2bd20c2c6470c9a1d14044840d0816140c3fb827f0b7a251a044c4d10c5213bc2ab8089089a0cd429d81850fae0b9c286840b081a186449194750c3d061622686470c7e102c20485f523621b042b98f091c81022617384ef0a1a022430c876b124502262ab864d0c8e13bc3a287270a4e067429382e70a1a193431f8619124624948bf918b09f61c6c4128171076246c449a81850111209630f89670bfe20544f689e113e20da489844fba98a251a0cec2e709de14343938619124624a4497917f1082211427d8693033913ee17386d70a1a13ec41285ff102a55bc1b48ac72dc62ae2412cb3f16161bb43a9455789de191c326874509a21c9c3fb8825081610243c6855710c7113419a87c68aaf0b9c3fb88630a76242c2ab48638a1a149c3fb864d0c7e1c6c4a047c7ade25ba23b5c40b081a51d457746d790f61fdc3f244d192861dac17184d10dae149c4ee46d780760b9c2ef84d10ed6143401d82e705c61c9c293886315dd13464a1876b0a1a00ec17387270f8e227c4b389910c2e248c492917f10ea13440be811f0dad13461b483a3102a2a3c3d784d0932300ec30082e692cf020c3e3850d0c3e2c142ff89590c2e0da44e592171249227e4a1876b0e4e227c4fb49478be246c244fc03b05ce143444f461f8c3e2d124a1c76b02e213bca24803b05ce1dac27786930e4e0b8c32686470e8a242c31f871b0a1a250441244fb959613ec5a249418fca247c49a86010c2d24d6491892522fe462ca2585891689247e015839307020a6412c490b8d26143429387d715ca2ba45778381072600ac2ee85ff12b25b6c1e48a37156623b614c80d704ad1dae323863f081610243b586c309291dae393803b05ce0b8c300876b124645fca258aee8ed70b8c572803b05ce10342048ef715ae18542ec85df09ba27740c0876a91d3103420485f701ae1372241c2990905239e38c968a91c7193431f840d0812573c26e83e7119f17d438e489f8f8e218e1ea895889131224431489d878e57e244cc16520cd122628a848891270e7c898488da2da4614a52487b8bb21f1c0b891b090c72c0428b89c490b3298430083d111c9215642a89c50a3a2b9242ac5210a3626b2427d6c30a2a2f12424c40b08122124a3684511097116480148498816102489982d5229120ae0a28fdc9053444449247e58bba176c58247db8c26478ca4847d782e217dc8d847cb8812103c2f785708f93049c0b547c78bbe176c4f047c5924618623e1c3d12c6d1de640c819a8ac717d42b1475f82de48f446a83e28c3b45b40a2958c8903103420487110c390b9e0cd863f0026120416182e7148a073c4e0801b0026286c04981b101160d3c23ecfd708e30fdc7ea42e789020b0c3bc863f0026073414f82c308e227a44e083b1004a006c00980211436024c2f9847d0302095c10d925714ca0b9c075875e88fb1024207847d0ae11de640f8b350f8627a4349860d0ef11f0e23893b488fb18fc32888190f6511c623e8a8502ee11c432686470c7e0094009865114360fec0418b2f06a2206459386c30d6a04ec83a447d85861202238c11f08e217cc23e448ba33a529223ec19b023e103c2048571138204b431f86510f66047c204847d0c9a191c31f865110322c9c3598ae1166a523c3bc447d823e009400d801308fa122c04a89e909021dac24985a516224f5c1a98ac307f605540a2909288fb047c23889c1023e1dac23e808d0f862b8223ec47d06a61f149c08ffc8f8b047c323863f0ca2102420782c30be615c43d9819b10321b043e1c5a5166a1de6b0a8b108ed71024207964c88e327a4093847115091d861df81868df70e7ca0344718df611c233ec3ad0cf91bf689886ed12fa240c26146fb8812103c3d785f10ae10536157833f0f820532370c39f10c51b5e204840f0be215aa349c7f702e217e48d8467fa36a05f233ec2b506ba0bc2333c39f23dd199615a835d07ae0cb232ec3c915a518762fb80d709c114e628b861681130a648e0403b8c3a00ec29c80888ac710342049466811318742b1875d0111187e04189f68c3b191c2b1863f0d8516f600d8013253e014a2c8c29923b11626585940d149d158e2058409007614b424a403b85c6158c559819313ba206c01d45638c5a))) (q (ReplayFast.packedGroup 6 0x4e40c81bf00760b9c3008615124a462c1f38b4511ba2a3c01d82e70036004c23a43e7800600ec1738819037e180430a892322fe460c1f3821b07b20a7c9024475812602a21f3c0890c9a191c31f840b081a1944b2285050a1614bc30685ab05c613441ea927315b906fe001803b05ce1f9424087ac830b17fc29c40038076000c0cb402586ba4d2a001c3e7004a05c423a85f32362004c01080dd250200ec00181bf00760b9c3f285fb0006143430b8925231614bc30681850b560b8a0dfc2e70fca17ec28681bf0c1a185c49189252306462c23b8805074a0ea45174477968a2c7c172c3d51c8900961f3817108ea17cc8d883b10c9a18fc20580250036004c01088190e3e203c06e83fd030e18340aa856105ca07e4326863f0e3e2c5c57a8a430de244221f3c17108ea17cc8d88003007611dc30685ab05c60f9c57744778a4e000a226c5dd23fd10e61fe83fb21623fc40ff90ea87cf149c30693ce8243475409081f31fc10cd607594aa830b28dc56b940d15d102663cb8083856a0d7495540038112102c28280e5081a020caa4800300760b9c04c8819030a2c7c59281dd8bba599a0c2c145047616bc2ee92470f762d1204cc089081a020caa48b172c2a2cfa001c0890816103428080030e8e0264204840d0b76136c47181810c9a18fc38e88090f95020e001803b05ce020c04c80af030a26b442a81dd0076186417341dd92522184a428a08830b0614041803b05ce191c31f88550d8221220c2c0030106026400d80e28133103420484dd03ba0f9a041c0830006022420580130812008406c93328107000c23a87d70bf6103420496870dbe020c40c803b05ce061428e8335013106164cc861f139502663b48848810700ec1738003103210342048a3715de2ba42ff85dd0752020c4ee96870dbe16f204bc5dd0c29000e01d82e70006155c001840b0036004c20480990872452c89e80972026114c0c244398c9a18fc38f87690c9a18fc21c872310321c7a21cc0990006102c204914b227a4564228818595ae28dc009802101ba4af44d64099800610e404c88190a46061204cc4390006006c0098099104910e600186470c7e1b1a0c2ca3715ae1bc457240038c7e004c2b18003039601fa001c40908ee158c00980210006061489d844d147612f421c444d80260084118843981ba40f20c2c563011206141fe9104830b000c205840908ee12640c2856301121d24523823107fa40ac979850480071024326863f030a1c7c2b1847722b2102c002844d092a11d4331915b101646c41fd91250fc210e4001444d8812102c23b84950c9a18fc0c2871f0ac61134012801b037e452c89e866b0b4a4fa417288df02aa000c93389372135198e3f1912507f2440a23bc63f030a191c361418580760b9c2b1863f0816004c204881908ee12640e5807f030a1ddc7f681ff07f6439a0c2c1850bfe289a2b1c40b01121414072840d0a0217ec01d82e7091220643f285628b1300ec0cb4563a8ee18541ea8925168a462c2c444778036004c04944758112102c85487f70076207c297852b08ea0b8c3fb8ae9146e193431f872315ae1be43b544758ac61e3423b85630fee193431f84750a561c7223ac47508ee158c2e0840b081a10242708f2f10c612bc2048f1b08163cac78f86630056022400d86871da63ccc01e874923ae080cb6b8e3a88eb11dc34980e50ac614342e087f700760b9c205840d081211d443d877309c23df47b38fa9015e114441e47738c9a18fc3b9871c90f7158c293847688eb1a4c2b1847701ca14342e087f700760b9c20684090dbe1384057887b0a6a51fc23a487b866a103420484770b821b7c27080af0d26158c072850d00760b9c20587c7107b51fc4d644778d26158c3fb864d0c7e102c00984090e4611dc3b587750a5e4df43e3882595ae28dc37c8ae88ed71dec79746938b9202249f2461f8bba0ea42dec83d1009158e04490dc89df0e4c27744ff88aa118480043f787ee3f4a044c08905170b9c01dc62b0075048686781f721d5022604481210516176c30f8ab885170a2c044c56309fe17fc09080890e4e20643f285bc8517158c27f85ff0516185a30fc56309fe1c9c2ff83c92d4220522ded0212895158e39384ff0ac6022409089b30e7e26741e985db12f1158e27f85ff0242022439385170e7e29641e98815131a221c9644557ad62145c28e8ad68a470cd442444ff811213fc0908b0b0eba1d943ad840b0812155c57784990a460204204910321ee186425e892910c2041c4e8455788161024287910121ee114487d409981322122291c51713a10a2e0448727124645fc14544ff8ec60222268c52f15dd121e0d8901e824302242068409024213443ad96868243022409087630ac504862438727081a102430f85ff09a213fc2ef89590c2e0da4492887502fe02bc09044ff89a2187c2ff84870e4e103420489f10bba256430b8369124a462c40286df26a513462958088890f1034204850d26a6022438886df0a1a158c3938487168a27442ee873f0a4a5562243c0892a7e2634443848713964b2439f8a6a890f54fc4c68887130e462c04485dd100a0ea44cc92c90e7e28aa242d1c728950a2e40a83c907a61cfc529427f878e4a5a0eec64d0c7e233c38f41bf8a462ce452586f1160906164fd8a0f1242288a044c7270812) (q (ReplayFast.packedGroup 6 0x18e0318f2682b7159c17692be80c700d400081bd03b6056c3b8877b1e8a3e742e985c100c6159c7c38f5f09b606ea0edc035000200ac0de8381071e0bb463981db00c906f601581fb037a3b5a0fdc02b040207ec76741fd806a00041c4838f03fa0cb4b7585c90b9e5444b8141fd8b82173cb6a85890ad5076e3fc85c10fee173c3d9867b0ad5075695f856a837b08040fb8ef883433d141648fa280cf0e3c1c4832f1e8a3c0c0338fa482bb05740d08ccf0dda33520d0c6f90dde35ea0aecd7d19ae1bc46c7406783e60b8201ac03500ce1ddc0ad4067806a00043fc87f701360684ab2815d0f1a019a0ddc4b51925019e0158f171da6019c71d8f2303fe31cc22e84571e3610dc78f415d8fee1fe400081a12aca17042e78c5702b906861c0838f2d3205760ae95e50bf5057632486c6815b19b438d407f8682570a033c02b1e2e3b4c1648f3680cb00ac0328ed71dde0b2c74740659d560b241668e9680c300ac7698e6704623cba02ec62d032d00d6795800300563b9c0008f490ff60e4c3fc8389071e026c72981ff005e00d4783805b00ba01840328faf065e0bf494c8a011916225c909841b1f5a019c32a86a11f5601fc7c5877b2e1a1cbc62f84ed052d01fe22e8f990aba3d8a033c7f7191200ac773802f0cae19ec33a92611ec63ea422e86ef1f161dec64340659e924294b88405d8002026c01a8f0700563d247738e5303fe0e241c785571f5e01748528ebf065a50ca02ec0011e92026c01a8f0700563b9c72981ff0aae3ebc3fb80370ff6174c2e490a90eca1a7c20c40359ca65d3401a8f190b1e3e6201acf491ca6017401a40618fee00dc326405dae8e5cb47a440359ca63de402e802b1dce07fc7b187c70cd605947528035283639d201ac02b1dce07fc3fb8035006e3e2a01ac7f525065c6a003d379082d000600083fb0c5a1f62000c02b02ba000432f86590cb63b4c4b28eea8003000431f866300ce05740308007006a0be4015806500fe24fc49e921324ce0fec0d080ad1de1068601595110faa15d434a8edb015b00bc151407f8d121fdc35d874710420fe4b7b40658c7e019c0ae800100c2001c3de8c9c80c300ac0fe82031d9d001e000815d00ce18fc331802b0fee001c7998eed1e1a0fe4344805b03be4654410893d0e8e02b2003c00102ba019c01587f70d0a018402d81df000e4654769807f127a0fe43a68e4910421dc477540618c7e00d61348f02800f1a140ef9195127a1fdc05687470e9a1db4791400181360574033863f0cc600ac3f78e3b1c9638dc72c8e330d121d3432f81f7015a11b449f893d1c8e484c8ca894900c238a403b8035015e0e1c0008065037a24ac71790a51cba001c0dd81da800f0e8400381a103aa0c0c157840d2e9e1cca206c6cf0d9a47f21c3c02b1c6607dc34480ad127e484c01a80770cbe0e1c0ddc263255100d60158e330ff6174c2e087f71c4e00d40dd892b1cae089c3b8840d0e3901861358061070d05762b1815d0136394a0aec5631e563e2c31f86631f5600ac7738f0703ea019c01792cb07f20ce464695d71939019e2b1806704d23e62033c6d70136019c2ae815d08c2116c721415dac9e392a033d55702ba118403346d781361a4a331c6630fee0fe43b288208cb700ac32f865b1ddd1a4e72784611f0d1a1e03893868c7f18fc33187652e11198e1348f268c7f42a403e8f190b92173c8f392c70c7d1946b7f89528c9b555c7c58e5308ae3de220bc4172875191e7958f2308aa3c7a31fc2690b3516ee01583930702095c4a884ee8ac716ec34d85c10b9e09a42b1461f80563bd476981f51c7516ee3fb861f0eba16ea30fc5c90ba614043ba97128bf71b243ae8775215116ee1fd88208b13011492f4563886e4bc42b4455787120e3c3da832f24c514e6a18817e8a4b0d2c44645238a82168c2b444d1830e15ac2b6804b0cf6133421844cf8aca4e2a244d22309034614964447980060f6c10d82b5234e528c0ba960309e6009ca6e95de881f11149ac440d8e4219dc26e440b836208da204c35306b231c21f9c0030cf2071218ec0030d1e014a173c00f25c50a2e14582e7207612d481c42e7897212f489c428ba2a6410425b9142807b067c335803d2801067645984e281130e748f7403b856a0f2a001c0030515008629084ce8007183c001819a8037148430c4013873a0fca001c03b05ce4eec00d819d00262714001803b05ce103420485f701ae23a4270850d13a21c641ea89cb0bba38f4b6e899c803700ec173819d1366176c00984890006006c010808901ee38f44e8408980760b9c0ce89b30bb6004c24489c500060224264899d07a25b744e842e387aa47dc722419d8b12000c01d82e7081a102418e85d90bba176c205860d033a035c474852709c216ac38c82e315d1102e2ec817100060ebc01d82e70112102c00d840d0042142c8d886d701ee495c01588ec863b00ec17384790c02103c49191830639103e01d861505cd0c7601d82e70c02022400184c901ca06fc14c858902e20ebc205840f031e062ca7183cd027a2abc7b28b25144e18342d0835b23da0c7478b447980760b9c044864d0c8e18fc205840d0ca2591428585050c1a143423c89232306120429280eb2c2a2982240cf6510b100961eb802488ef0d7491244758bfe3dda1f3c3d32db906fe1ec82992399) (ReplayFast.packedGroup 6 0x234232bc6092ca9195617f8d99073e0f1c315835907c6501c4688db30a8218247808dc0862b5414282813d0e4e4b7217fc17103260fc41fe8db91766195c67083151a4637041ea86590c32248c8c195fd1c8a0e4c6d982ff0ca9196628b86591b55195e6e08bb3032636e4b0a86850cae36ca342c3d512f251dc39380e501d613246914659894a0f54300850d0a3a368432c818f1c8a03946d9860d087a4b5232cc887131a512c3938658862b18041e8831501d62d841088dab110a460c458892304e21864393850d0a3a36842528659aa92196233fc0d7275119ae2ef8e8a8ccf16b40c746638c022d8232dc39f26560f92181c3bf0bf204d4a3c4133894a149c92984212432150c2a28035004e0c0c21f84cb06561a5c09946599b8258546d946578bba36fc3fb85df185605c42ed86558efe36aa328c43d2ced0fce10d828d23820fcc12b44158436032c0799440882715dc23442ff8bfe176c5d985170c2e249447f892322fe460c257860f0fe62a9c55283d5031a538ca258ecd01ce03a417f813d027e039439387b50d1633849ac8229017a10f42508da111921304262841508261e1437494008c9b0e7433f801285ff538c96490cd2895094e39384c883bf56340c6414b9b8215d43ea87bb2139016e43a918b234246b4401402f805e07d402d814b03bd090e1218253072d0bee17f82fb21b10bf684682fd210d191e0088019012518fe91d92da8c4f028c02380028bf71ebcac995ca8b7b1b4c35080348b770e7ca65458d8c0e142a2c4c87312ea158a26ec42501a613722b1c94529ae02bc2abc6df1271142e1ea918322fe538c40a80e50e4e3a8a269d19d0ccd093630490ba8007000c12642b980060ae2236c0032b8d087e001821e88b3000cb47441b8006533220cc0032731105e0019670881b000ca1b43f98006596a1cac00323010e2600195a4870f000c9c1437d800645aa197c0031f4d0c3600193208607000ca0242e180064dda163c003265d0a8e001837c84d3000c503421d80061a3a0e2c003038907f6001830c83f7000c38041db80061ce20dec003293106ee001948882b7000c8fa40c980060872032c0032515018e001924e806b000c32a40278006009a003ca5114ba3abc5374001800e06ec1c783890002001c03180c902b6019401a81bd0136555c93c81fd2de1056e852832d0d1903260328001006a001c0dd815b013638ec23080c882b7000401a806502b6026c0ed87e11c7e11642768f3e83b700d404d80651cba11642768f8282b7001c0dd806500c6001c01a800107260e2414697072df2056c77a86ad0ff23a0c1358f330ec64dec2c6864682b71ed4000803500c606f4003802b07021fdc1c78c6d18d6076c0ad82ef18ba1e7c0fd41db800200d403181bd0fee31ac63687b500ca001c0ed87e303f707ec3158c6683f717742ff8ad30c2a0da4b4a41db9e7a117c04d8e3e80cb000401a8063037a001c0ed8001006a018c0de8c9d0fee326c1c4838f0bba01943da832f290e31fa032c001006a018c0de8c9d0bfe1fdc64d85dd0c2a248c8bf806507260e24b4188112bd63182032c001006a018c0de87f71936327403281fb192e39cc1fe8c8c83f718ac0034065800200d403181bd005632743fb8c9b000e0e4c1c0806504ae315403083a90dbe06840edc62b192d06862ee85ff0b7901960328001006a018c0de802b193a1fdc64d80070c5606040338c9717e652c42ee85ff12d9019e023941680cb00d40318001005603940de800707261fe41c087f7071e0bb463980650f6619d412c8c5500c202bc033850d0c4e325ca3f8b6480cf000401a8063005606f41c7838105da31cc03280070fee1fe43d986750aba174c2e084db1e4618ac8538c9680c7068401a86ad000207ec0338269287a1a8c09e81db20ae1fdc64d800700c6174c2e482a301ca14043138c970bba08ea151c00100ce09a4a1e86a3000e018c51642698002019c00380630ff6174c2e48389071e00c403a850b0a061d8c0f541fb80de06840008035000e07ec9b9896283f75d0cb7c41a18002001c3fb80630ba6172401b81a10eca14020edc001006a001c03187f703b6026c01b955683b7000401a80070ba617242e085cf04d201bc0fd81da84d3000401a800700c61ab482b955724f21f1c0fec5bb000e189c000802b07021fdc1c797070aba1dbc177855f00ca31e463d8c5318ee01842ff84d3124231d2033c001006a001c03186ad00560e4c1c08389071e06ecb83809b20ae07f4aab87c70c4e1d8c2ae829305de0394033855f00c9019e3fb806683fb000c0008035000e06ec356802b0136415c0d487fb0ff20e043fb838f193632743158c970bba17fca43861518fe24940f2918b0caa237491c8c7283f7189c071937323be065a0edc06f00c61ab44638650837718ac1fe87d8834318ac9a2406798f231ec0ee8c7680c70e3c1c486a9295e52a2018d3df066207a2003c031006a00047a280632dd6429475d81631c9e001c79340638ff217242e78fd92dd5001e3fb8037000d00c601a8001037a07f403186931e063d140338e4f00560e4c2e98395070217242e0838f0b9e117c7718fa31ebe19ec2b38031129e0bb47508f9d04be3984163823118a5019e727802b071e0e043cb82ef037a11647718f75005e068420d8067111642948ca93b31d75)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf6c0a986530c921f4c1ac83c107d2234446a9183247a1f6c3f2873d07d2235c47c88d122fe460ca2595d72a161c9c0728a9326b2147c359808d086611a23f2d61529922a6a39ec5a70e791f6e32986490fa62aac0a1917703122c84072905115d6169c296863f887a18fa32cc62b2605001e3d683dd055258343d6862d0c4218ac32c80068fb30d64aeb465981d6414a003d60d07ba193c324874514de001c1ac83e927b219623ebc39905251eb640d88170f8e0b7c56683c129921eb41ed8a908f970f241e28a6e8f8f206c0ca41fd835206ac0fe47b38356069c1d9825702751eb652889a5158a545c566478d8cc61dce07591b68edb03ac12a476b8286423a3b0c39d0bc605f21fbc1a9034e0fda3a4c7a10f3a18da321c5df073a492230fc8d30f2e21d432142758f2e187a0d6c1ad034e09d20fac0b903e91ce63dd917889170e7c1a6848b11b91cce8f096848e3b1f043f44709a9c656bca2546d38c1a4862323c601012d190e8d0861f823e46322e5c0b902f117261db96b88b8717748ed45c180021dfa29ac5f90ec113a61bb801285fb43c485582cd20d90bee27482fb05fa422217dc30505f6433a274d0f305f6423226ac3a90dde146c20f413b87e204ea177c535251104ee27480010b8204ec17785c90fee173c2e184d50bba1e7c54585ff2c2a185453f89230b4a3c022e1c2ef0c82194c27487f70f663cda2e0c4e902761fdc5a08b2b0002585496f8b1a82770bbc27480010c82194c3fb87b30b82173c2d4813b0ad90bbe27483810fee0fec17781a90c8e187a177ca21035a069c17782ed0f2e047c09b949d13a516c60d481a71e563b4c0fb8ef48b0f20543a5861689d30fd427441f58352069c8128fc103ea407a274c1ab035a13a41cb4563a166435c0fa8ff289e742ac7f381f5219d13a60088019003e05c406c805289b706ac0d683af26865a7c1cb44d595021e7c5954479955228c48ee8a96887713a42d8413b8022008c0c9813a883721d48c58562883305dc0ca43cf80024862178c001283d0bae1e7950f2a150b86ad5818124a50b7e0b887f7077e470a16cc8d10b5a4bda15cc08d02dd04ae433812a8527181c346426193fe1e7c510425585be0fa210ec379065907f61ed829680c30f6c10d829302e20eec1cb82bb057a0fcc06580d1004d017605e80bb181901565f287bd1761011e02a960300c20f64a51821b075a0e342798269008e0bc41768261043a38d417581a708f24ab479c8e392b0a0954956872702e2172c2e8805d03fa322c3e08cae84ab172c2e885970c5653120fed2ad0e4e172c2e892dd2b7e04f42d0825529aa07f46444255995a07f63d3838880bb2ff45f892dd2a7204f42d08bf680ab01841ec821b075a470c8d1805d00aa07f20b2c2551f9e423c0b2906484ab09547e4816320e109560b0815f1ff101561ec804700ba086c03080550c1e0954a51826901a24eea12ac25505e619d440486d30eb6010c38d41c585260714146405580ba011c02a82b904aa539215cd5cb00ab01741ec806123460eb48e1821b00aa07f68bd81c300920ae20e0c7012435015602e83d904360eb49778061008e528c12a82f30cea070406b80cf01aa136426a8707083209a41708e3505d6071434b8499024201540fe862b26210706023805d04aa0bcc33a81c107b201848d1871b0c861b4cb5f41c9ac2a370a0e0c05d015e0f6410d83ad25de01848e194a3103220747cd81db025a132413480d101aa566c3848be316aa1e5c36f880680bb01848d383d92346086c1d682570382017420d80f3243504e60968bc680bb0eb410d825707b20184a12867925de470c1c484c900ea06fa023c21b00c20eb41ec804727e2580c1cb404780c20f64a51821b008e09a409c917b0386161c1ec821b027245ec1d6806105b20e5c10e82eb030201740e442eb80ee01f414641c9843604e48bd83ad07b2018416c8397043a170c38e85d509b6157c71a82eb03924d0c23c8181093a10eca598e4c88770f6410d8e350b9607f486a843b00f238b48d493a48e3b0f6410d813922f60eb403082d9072e05d40c090e08273018436f8029234e0f640c0821b027218e438b92ff051a1c04993443988721c74100957a8e3b3f5410290aa83fb327464d95bf17e504e61ec80610dbe00a48d183ad2386011c15c4061875a0e3c01582ed07b20e4c0308257030213cc17784ef0cea047c3cb80010ff61fe43fb85610ace04c4134871d00ca207c316813903fa5274a7b8b4083fb53dc4f94139806a16f434b849480c30eb41c7802b05da047c17787970ff60e4c2e987f90fee0f640fe81930c5618b440e959d0e7204e42b3813126a61ccc0308749051630123a4d49d1a1e2e0c67d95fd10e6557a0fec3ad071e00ac17682ef0ff60e4c2e987f90b821fdc1ec96bb0302019c06f8293051a01940fe867b09b61d8c40f4739875a0e3c01592388e67019c134806505191c76015839309de095c3ad82688e03005400580da8dd3183421e832a8daf50748d046bba9a60632350c5e7084247ac2d485cd0ad51a5630085df0fb51a4e38c92108d1f0f14b2c468d878e502c5b044a78446129a17fc2ff0296066a32ac51d0c31052e3158dc10caa36cc0ab81450295195632a8dbf0bda1a346b081370bf64a02346c2ff1b320e64304862b0a821a16af786599e02) (q (ReplayFast.packedGroup 6 0x6a40d581ad04be0a7414d82930e7e0c144d28a33159a07dc252852b03fa039413e94e3229e57b444387b510e6263489689d70f962af475e87e5152107f60fe8f9f152254e455e41f7835a097c14e829b060a28cc50189a505260aa43278641035200440d3801f0e46037455a86f9017a408c813877703ee410a182c1ad04be1cfc1e3865305260e7c14d82a907ca2344469918310ea11e41828a4d225a27cc3e58b210c0a45dc0c78aab01ca07f23e5c25f0a5606b439f87ca88f30e7c1e383e511a206a40d589312bda0f6c7dc8478926329348ee8b068f9705c425295490b810c1612f852b094a0a4cab788d10ca606b439f829b035206acaf6858d07b609f47cf87cb2a720c1451f47cb9ce62a7a182d56f11a245fc76683c90c0e460c0c694e311b2241446b88a5073e1fc4749953906020c145868a1109c6177430b892b045603f4103465384be06b439f8293053606a40d589cd132e55bc46888d3231650344d784a50a5657b41ed827d13463e7ca9c89b687ef1bd4499429385522d040d6825f053a0aa456483c9053659ec52481a903564a5c46895ed00fe0f6c55442618c0224f212fc3fd055220820d6c6490c82004400c81ad04be024c36183f7132a27f451295351439097e1548821035b0a4c14f82a904be2b345378b410f96488c469918b0a12250c58385e123b6196c3cb86df126206040d688dd1515097e149829f04c2097c1dd8a0314a226940d581a701d64b244428861011657c4080425f853e0aa4564865313ae0eac2f289a50356069c55a8aa3107602ec43e88eb13021b7c12f83b511ba29d2329c29f0e22275c50182a9159226949e58ac1127202bc045917301ca1d9475142618552194c1308a2114d203ac1aa95d684c30aa4149829f0f96194c00880190a12250c04989490bc25a5c32d87970dbe24c40c081ad04c20d9c4a049498912295a4a3c5dd15ed250e06b8711126125060d481a7127f1ddc7e946538552271c3298e731379194e4cd89c7244623448bf91830c9e192432086530c1614c4b2295cd2896051439389b727b20fbe3158f0085270ff49e682a90526271c4cb89a5133626f491188d111a6462ca0689af0b1a2732149c2a70552004400f8765127e0a4c06e894114c604b41f749418ca6190432786492c8a3a8a49fca33149224fc5264293854e1dec3b8876505524c6c4a086530c82193c32496450bda18841498a5114d247749af8a568527250c5648b412cf60a4a4a1d45d128612244478b0692874d7c55a49418a1226945648a3314a2275c896887323064b24566493f891228a2485d17f2306181c485818c927b1484b6d4937827a560a49ac52d0a0d24c60d581a70776097a495c5dd0cb5242e9b18ecc91db1824ab942a9a636205c003899507fa26941ab80110032024c00389a5132a1fdc32486410352069c15582a90d860ef477291c307d20f6c46889a31f722732474c1a9034e13ca473cf212521238e2b2842f1ca9237e9ba93a2883f484436f841e864f0c9c19083969067017c04f8832919f0aeca2d48c78efe3c62459c5432431153e14d91c0861f0efc2a7425184a20904194411d86360c3c08e42d9878e4a5c16c96ae913f41cc0af8ffa838b0f6c1c582bd0389225e30793d6872b0f6c1ca42ef8bde0bba121c02b048513762fb84dc8bf717c42fd45258732149216ac45b05a90e0e1c195dc9117039480c45238eb25942126c5a3049911de1eb847689df179c29143858bea5a4a151c38505450bfe17f8c2a87030e0427743878c920e1a43dc3bb2c710e56a92839486fb18341be421f865e087a109c3a104250cee1cc833a90c70f34b10485584f2563a424c349202d1e561d4904485470e4c151438d88424e2a099c60f03361bfc1d988491032177c2ec969302662fe429086191246460c8bf866317de0e345fb961517f90e3600387f70a822ff4a7195cd28963b34072813d0e4e1ed43bf84a7081e0e340318795006904ce42486ff060605c41d985d92d26206400387f70efe2154210852727164ef406b80cd0e0604cc2e288630a42212437f84210bb2149c9de87030dbe4e2c05780070b5a18644918925230645fc455925110f632bc62d84fb1c8921eea71944b1d9a585407287270f6a320ca948063006a219e15e879490c732acb0a8cb890ab1bfc40c885510b314742908c9890ab183c2d5809b10aa32541718c9c90ab02341fe8fee90931bfc00385df0bb616b42ec860f17ea212485386191246460c8bf866318c6066c42a83d5194d21569288c81013605c43fb818f1c8a06340728c9f027a1834a0f84ad194e512c76687270f6a471498681e32dbe0fec0ad81649093176c4248c9f2c2a329a424c5db25be329a41ec541104b1694328480b8fee58c2403c3bf215a1c6406b937105ae412237fc5dd19761bfcb0a8cac8dff17742ef8bfb02e21bfc65d87f5a5be17023f7c21b2c2d1f960d496428fb70b1427147d781ae14223d9c7f72c21136e05d88ea85bf192432086c28333136c09d402392625132003c0070fee0b7c1de8023238606641fe84da80470fc401143ef95022b043eb8b3085bf004400f87b301b20b7c01183ef02751f1e054812c8f67008c00387b307de0b7c0cb47ad8a82257a0a5c3a31075008e0cd8007902e1eb43e382df000e0f6c011814b29922cea011c0230032) (ReplayFast.packedGroup 6 0xcac751843f0e821084a0c801f0e2649941864579929214b43f985a9116e15e44dc495f86b2004a4a7c8e91371252630387f3071a16a4296881b102e22dc4a08579157e0d6412a49418c0e0f5407280eb11d2297c55f8b1506b253247328a9d11a2235c8c1917f114a063440a8ecd027a1c9c3da91c5142623b60e886b5297123a63f985788b73101c20285b9111206321c6c38d16861fcc4748579163923a6316838d168616a445bc60707aa1eb645b80e5031e453c44387b5131a54fc296843d0e7b4d3caa446fd8c0a45b4441891311d10e362d4838d0b5a181c3028b230a5a1cf44fa861f0dfa2c2421095a30f2e167a30fc3ab103a2b3c1e383592a1a187c4ad473d83262b3c1ac895b11a6462ca8088dd0f2e2a34350c13723190e361c68193129e1a844fa4579880615e44a346a18b522504b0a813d13ca18243d6438d8d42065439e83c7073e258c0c0862d0fe2252432085e1027a05141ac895b11a245fc2d485ed071a23b24a4c8d30b751cf64a789d9159e1fc439e918b0c82178409b8ab714ee0e944a49615157d252621084ef0f2e060440086df25a51cf61ea873c8d43253c3f88407080a1a8456783d5129222e439ec98711023b340c68e450f6a04f439e8abe929327642f685a90bc22adc4af944f12ea58d455f46a18d4216a44b28949032925961e387f1080e101446488b911a222044ad8965031925262f085ed078e1a842d48949110e0634722813d12ca256c468917f11da513c2858b2292cb1004201816320fa41e42398fca929323642dd46a1929e1fc42d4811f0d4225244a98881231619042f0895f073e0f1c4b1c3590d75257e4ec8963156e14cc21095ab01ae15bc2e68a350f2e50641d494b492931a844a7819313ea25063f895cd25ba585444087270c8225042f0838913bd1a864a785a902be05844a483fb0b52057c0b08145027a047c350895f159e2afc304918d0a824c0c3cb8f010f6a25a43f4495f8fe216a42038405073e5294468917f119217642f088ed0802100ca2784212b56279489a90050a8a0334069807100211a860b08145027a047c3f885a912be19042f08963073e529446885a922fe1a84476cb0915e623b49f749638d422ada4afc161028a04f44c388d312b62b3c55f88ed1d99256e1cf94a4929f1fc42d48407080a17941d588c9117221cc4688975110246847b0880324a2047c3cb894f12a605140b094a5231a2afa4a9d5cd031a0f1c567494f823e253cae68a8d0cfa2ab24a7c15f02c20fec4a4c4010806447c88b84731ff5251e20384050c0a22e448888e88dfb0eac2008b3d139e146405d86fc9287101c20285b9111221f40c780fb02fd250621e89e492771bb4a6b41478dda051a45bc43d062915e62bc88b72d1124c60c989e491d3101c20181450af5208e045834f02dd1f961d6928e84834a0409b83b7228a090417647d78f2e1fb23e5c61928fa52123b9d5cb0f5e4d9a329c21b06f60aec12c854f00920042327c5f3006a15c2324d6731c1110261ad8408894f02ec3b98b60860712941df8385060605c42f887f70bae22cc0d584a70a8a00640cc95b72ab6112400841858bc20612320c405080e22e2313c50b11a116f6294919a8af316bc2d687bb0af116c61cc812729e5167e2f7949d2332047c4bf90472721161e3aa895b289514e603b916e88f317ac407446d9082229443086b5011652141ad920f04620832116c371045a14e222cc5db0309103614c83fb008d04e609c8d7087f30134aec43ed91b22414468917f079217fc2ee8587125507f637681fc8713182c294935480d301a42cf437d8a425202197c6750daa0062003c0070c4d0c3600385bc80c3001c0304003800e000a16fc0072bc9087e003846c83f7001c10f41f5800e11620edc00725d506f6003840c8377001c1fc41ad800e5c920d5c007071106a6003837c834f001c1974199800e0c320adc00703f504ee00381da81b3001c0de4063800e06ea01ac00702b5009e003893a803f001c0314019800e00d2008c027000f001c0d381a9035a004400c809303a60b7c1f6881701b2001c09d81a7035206b400880190126074c1b386490c821b1c99d82df03ea007c23c81810331007e324800701b2069c0d481ad0022006404981d3267606ac09d836722f6142400f447981b204ec940836687db036409d819a83eb036409d862b10450366003835b0022006400381ad012623a200fc011003e036400381ad146626940fa89d68333069c0d681ab22f6004400f928108f2037209dc007035a192409d83af03324d0c99d85b0833306b41f6819888f30bbc2e695aa860b06c416842a987760652149c3d3232507de2e28570800f07dc003899483ef0c14510829314060f1c0d681ab034e07dc4ca847913f20aa41dd85e104ae1f5c5064479878e0e7c1f288d123ba28342c68a2483ef28841498a03142e0f1c300839f035a06a41f288d1230645fc0c780e5132a1a344fe81f705210c16149850914050a4e51081ad0356069c09d8293075e02bc12c86df060a23ac4e94305835a04ec0d58a25052602bc0c980d7142e265450689470a2e06143c6892313fa0f64afe42a9873e06b40d3865b07ca1b7c469934329620eec4e94293835a06ac0d3936d027509f6928918522e1097e0858033106507f62f0865a83ef1c9ca258a24835b))) (q (ReplayFast.packedGroup 6 0x1084a0c81e31012193a202c1470ef10bc6231818b097e0bc40b89575065626c4200840325be167c56a432b8fe6176c2dd42f1897e118c0c5817105e21fd458142f188c6062c2ff87f3080e10142ed88c91246184c28b89c88317118c25f801b028e2c3c178835303150bc61958147137e04b454182f110c62a82178c1470c820f5430387f3080e101426082f1119216e4479813d02be183450c8465250a2b7a232c40108061ae423342f1828e17cc4df854102e20bc4a47857115be17042a0814708ca2be459685130fee2594306941f095623cc00f91830f9e1114ae6813d0b410bc60a385f30762061c2a0817100960bc42b6867b099a11942188b2d0fee507c25592db0f9e007a266d44f0b810bc62f98171028e16942ae861f165a119426682f08983051c32085f3137e05c42008403111213042328b2d0fee187c3d287ab283e12ac00c87cf088a4d3c2ae90768c83051c0b8811f116e26fc260c7f30c0e190444094e3080a101c464886902de23f40a38401111203e407e84c115f122de0a3811f0c0e04dc541833d154217cc0b88401080622242328b2d0fee1834a0f84ad006a054422391a90abe0fec8894889828e55d440f88318efe129429587f900020bbc06c85a5084251ea405d0bd0b41118e0a3846316651cce2d292da8c3f14d42fc9593061d17ee09b85fb0a69118e39985db1612187c25f846310162d0a399c61f139e100420186010b76185449488f92cba2bb421e85a51ee51bf62d2856c8c3f006c591446388c6051c59945bb880e10143008908897f006c4f2814713ce100420184bf0bb617744ef89ef0fee264c47d85a513b6167e28e965d0c3223dc49344bf828e279c4fa85ff0fe6101c202890888c718042314465828e17742f08af888c7101420387f10bba22e449280968037051400d43738bba1ccc46e432b828e066a00dc32b0806101c2fe857b1226249c48c8889031a0dcc30f85dd2b9a254c5a18819139e006c59e432b828e5854599418b9506051c09689be828f118c0a3832b080e100c5918aed139e18140a2857b122a246447c888912ca062c91085130a3e03945388b09167a182cade4463828e16ec203840308c62afc30183d5028a20c4722446387aa167c23181471261118e47481470b762afc1958adb0fe6181c1ea89b9011a118c40d8b1c88c710042038403080a17941d588b9128623d423241478b46051c2dd8991156e16ec1958ab108c6144c4d344638b76269c2dd832b156202344a4414783261bf44a08463065612fc0a38901116e206c57349019036272245bc5e30802101405d8901098112fe4a084630656276c4c9894f116e100420285e1097e240648088f712c92506231832b12c62504289881d15c52506231832b12c620744e1446388c61bf637e87f3103a206c59b832b15c6064c31689c313d6181c1ea808d0bca0eac4a1894088c7118c4c8c32b000223ea231c19310360cac200840315aa2c0c4ef86b304ea26c447a851f08c5259e3da8658929f1bb445bc81b13dd1bf640e8b3c8c3f101c20188b684eb462c43a91a104ea46622ddc32b0002187c2dd8ad50bd20f7437e896715b523ee4cc877e8cb3182432c45bb878e187c30588fb129e2bfc4ca881716122c0c2cf8af30a823c0446885ba929f0f742f4832b0002253c4b3c4a5299e507a4a7c94f078e0f740ca966f12ce4a5c468858d1321253e1958001129d26660b981750802100c7b88f5d088e10b4008494f894a17a447d860b07ba06540b886fd0bae150458a49478b1a162247dc62b0c3e0cac47d894f136123ee2e388fb0dfa264c195800102e2251a47dc6b30802100c28f88fa932b187c2d18994932f1ebc85649958dfa2bca418c8310af5253e046851f129318b44a0c401080625024a3c77f137125068079147273a44e232bc43109dd187e32b861f1282205c59e49418c3e250432b84af06560f244a3859f162a15044a495cb150e1824342c3990d09252640484ef0c6646324a3c8170c3f179c4a08657095e0cac4cb894916861fc42f0839f06b2251ca528b2311a6150430f918b13ea2374b3c8a8c92930cac3f9894f12922b9a4a7c9410c1626544a785411e0223cc4e4851312c9265e59e8b37132b1fcc4a4c60706b225224a0c9410b46264637e8b2292cf1bf452049658802100c0468464929f1bf458e49418c0e1fcc2d186fd06b225244a08b1c9293101c20285e128c6256a4a0c6fd0cae205c58a46578656195c2d1840108061bf456d85111321195e4b287470cae0cac4b18401080626ac4a786090a821acc4a4465787ba0d6473295d711a2195c4a0496592ca259c200840313231acc47dc35908c659d447d496d8dbe1e5c187496786562bb24b2c32b12c7144428c89aa828f100420281469293118c78088f2922310a4a47459f880e100c30187bb2aaa49ca125c4210b3e1e5c8b396c90dbe092c92948b78c8224442bd45798f2e201436f9166871b21d4aa8432b871a15e4195881b159d0cae2bc85a906561bf4591843d0dfa2c8c30583c706b20fa44689183031204f48d4432b8af20e342d48817167a273c305852d0802100c072832b13ea0d6437e83e91646235c21e86e90c7e21042818505161212ac393869f0a3244cc3a980270dbe0c3a195c579139e03ac53880e5071a16a42f5860b078e14b4a738b09094a) (q (ReplayFast.packedGroup 6 0x2ef409e898b11620f548b28bcf22620db413781d10cca1702092c01b075617948d0817f2262042c0198850821f06e40878bdd102e2f640928bbd043259bc5e785db04662e7c1cc92488467043c5ee870f037108660878bdd102e0822092c285021f006c0dc8bdf01422e3c30383d50fe626d40928bbd2ade3b441cf88d111a6460c8bf95cd29c6204c40a80ef0d16099c3988301116a043c3c3821916a659bc5e785e12c5a5404330863711ba229a10cc01b2332535c13486612afd04960dc8bdf024a2d4cb378193179e2f642f086070c2a167c4929111173d04960508b8f17be181c1ea83ab0432460c8bf94e3102a099c0928301175d08660dc829f075e2f7c3038873124625d44a291a10b864664a6b80af023e2e7c3cb86df0c8252dc12e4125824a190434941b997be02845c7860707aa2df410c8bbd252e23448c1917f29c62054a2680e50e4e2f6c17b8bdd0372205c5ec41b997be02845c78b7d042208645de839b07aa1fcc94b88d109c60c0446988ab2306573408794e301de03b4303917f102a204c34587870e6251345ed80e50e4e0bdc5ee81b9052a17e413583bf069a22f40b88233179e176c92442338fee1294295870d2af252b49de850505de1e5c05785670aba231c16882c520d506e600d89b5056620d441b88cd037208d411986f7015e52b45e742f7a52e234c8c5940d179e3a8c7398bd8852b4a5c46c890516a61a3c5e78ea30cd62f6210cc0a1171e2df41088bdf07aa08645ed944d0e5e261c4c592dd116204f413781d10b822e3c5ef8b7d0fe60f5c3328b9f2c3e0ab41fd832c84330864142c81917b908665be80a1171e2f7c10c8bdb0dde51344c3918b29ae02742dd8b52843308645cf8bdf16fa0a1414a8b5284332f7c17b821886030f543f9918322fe0c0427142f797be19045be828516a6064c5ec85dd0c0e0ad41eb83cb12461852142c3a901422e3c1088bdf0c0e0f543f982f7179e14ac142918322fe138cae688130602538c40a82ad027a1ed45d780e50e4e0f5c282943b066d0a164398975128a0a14a6b4693875a0ad476085b88c4f0324a2045c3ab222d4cb378193179e2f642f086148b83050c5d743ed8326207a14ac19317b2177414a41c7838e2134473422d84360f6c8d394f725de0e040f2815a84134eec5ec4125a0b22e7a050cbdf0c0e0f541168b9f024a05c42e08bbd07320f9446888d311ae460c8bf88ab117a2294ae694e31026205409e80e50f6a1c9c1f68bdd0bf20efc2e18bd9069a1ef45d791c516d2074410480a116f9170e2e093cc841306c410487dd05a656c416843ed936a098c5cf8bbd07da2f641ea839907ca2344469918b0b1a58745e743ed8036181c1ea839907ca23448bf881510261a2c2e1892b07da1e743d0904a8b8304941168bdf0b8220645ed86931036189c5ec469387fa2e7c5be8b69069e1ad41fd8317ad960c5c875462787b2181c10d82990d2657f45e789231ded170609285bb045a2f742e08bde8c3704bcad545c18bba2e7c14ac8dd2316170212fc3d9043604a6afe9308824b006c1168b9f04c62f7c1ea89b516a60e8c9dd8bd904be2ef41f288d111a6460c43a95cd29c616345e785e30ec25ab40928129106509a600d83a307ca234c43a85e523b6196c4a291a10d9a027caf1874884bf4eec5ec8b53045a2e7c82c881b17b908b65ef860707aa08b40b883b704be2f642f6826917ba1fdca648baf07b60ad48d39323072e2df4107822103262ef473283590736234446995d72b161aec8bf88ab01ca1c9c09e88130f6a47140f281e303ea018c0de86df05ea06bc14a42698c0e0f540c98bbd2ade0e7c03f88d111a62ebc8c1917f23160f6c15a95cd1026205409e87b50e4e0cdc0f19281056e03345e7940d22622df45ed821b053658f4134425f845a2f7c307819b0dfa1904a649513175d08b65ef860707aa2d4c12f8b7d27762f641168bdd10362ef4b2c92970c4e2f3a116c25f16fa0b0c30389b505ee2f3c1168bbd103a2f6c48d850b12e908b600d85e5074e181c1ea87f3252e196c8ed88d10dea1b9c116918322fe138cae68813102a043c18087830d1655fa2cfc3d5290e3f74569859f175d097e00d826307aa26d437e8bbd073a0f9446888d3230621d4ae694e30e7a097c5ec858d179e1d8405f810b1065097e00d825f0c351cf64a296ad17ba178c4cb8bce8dfb0a64023864186ba0862050c81717b61fdc0504219a9922eba050c023171e086c30387f3078e089caeb827d07d22ebc46891a707b6460c8bf8b9f072e573440a8399055a050439484e3014208622e0cb9f20b22d4c46989252bf6191c5de85bb83262f622dcc881130e3b34ae6859f8f6a04f401241478a4e092a00dc01b02ee051c0cb42198432215a266c5412c6513062529214897f151c9ed4467878a539a232c43d094a149caa340a7814e0042231c4d10bad101e2939418800f150437484a52b56001c9294405887a205440987270f6a1cf2201c69905e3062c36140cd819a034c008418b8cde19b4187401b88c6062c178801a880317cc2a086fc8657150439942f18fe617742dd401b88c6062c25f801b05e22c741958af3137217fc2008403094a101458a85212a6a186452f892312520c0c8c1917f11f21714ae694e324a23b34a25965d027a039454e87b50e4e2b6c8e295b70a4e) (ReplayFast.packedGroup 6 0x2840b3821308b24b24a9a8881071a380222cc0a102ce107e70d956d1c09084e6a4956d1a79059e012881d188a009420f80a11892163443488a112ea12c460383a90dde20043cb94c908b2084c61481d1184219f43328bf7023e04f4045835b02cd12c6a9a8c1507b21634450829929ee074422ccbf701160d6c35a820a883f31140508c3f0dda116420f8c4888b330fc0508c070e42037c05e843587fa40ba20fd535182a0f6437685190532086cafe8955241e2fda170c2110f290a4e0469624850b00f40ca424b811a558a11bc5330b52092a116d17512890856296849e807b00940c9803c821b023428f86b310ca041a084d1b729c500f60128821007a042429b860b2b7a129408684dd033216a42a282e0821b182cade873f01ea129429b85ed02e200042eb854507ee0334216920682130094410803d1a5659bc674821101420ea4252860b01d614dc2f68ddb0c0e163414989750e4e132c44792810dbe58646b3403d90420094084801b014214c46ed86071ba217843f8860b0e7e0434674940d0df202f44ba897d230645fc45689032b9a538ca258ecd027e050407280e70d16141c25084c7119208dc4b98785042a00f2086cddb1ba217840b883bb0536086c142897511ba53246b3822d1b2d042601288211ba214c400d80a11a56517467480eb0bc22aec3f88ddb0c0e4b248a78881110e1edc3dc918b131a2374a258d670e4e1cc420f85131b8e11643ff86f30962233448688b911de10d429f963d250204dc084813f021a032c00884410a0a25bc83144598c161e5c2d49281026e4eb4265441f81de323a1fbd3d90a8a066211ec23d01ba4a9c97443f39bae028469595351bb50db614d87ee869b035c2604345a25a554467b4335a0b2360a196c4210b564eb2028cc4500a236ca180d48719050bde29085171c010096012819a85a3086c14d95fc852b15e44014285a30657f4a8583db1b2d09ae00d83a9124624948bf918b04d6512a137c01b07520f542ee861712b2248c492917f231609ae76691ff100a1e0434586610dce24ca104ccc30d1a33a2087c35d0d2500960128e17004a53140cb80a10412043c70e86010bba0f641d88e1b0a4224f430b8d05124624a410d8299230621849288db7195e022c082810701ca02bc26491c104ae0fcc15e82428413065c012810f1c3a08240504269811606c47ea42098c0232bc04582091b6e050c928834526b508262ee829d0c8e24948c588dd1b0e0d7415a8047228906169fd91fe821f00940878d4d0bba49ac050410f804a3872077c0eb07a2022c1744025832e0ec4050810f004a38540968d81074a03bc70983f107fa54d46a3821b2bfa25d48988dff2c7a035c92a921081df04b46c0829f01de351c10d83d90fde37fc2f0812881df04b46c092c91102462c46e85e12cde37fa012c10f032e028401280ef0532086c1ec82092bfa248c0c2420984363864afe81b98a421f12077c17f07fa0614491918304d206144919183259224948c585dd07ae03bc1ae8208830b17742ff81850c2e1434290851d1c0219fc6f640ef8bfe248c49291830796462c964838b056a352468a8521074a107c8988d3c804b043c0cb80a1053e009410d83d9037257f407741b9853e1fbc1ec821b1c0657f44918458804b043c0cb80a103720094134918301dd09a6964950b1a3d00962ee8647124624948c1917f23164b24ae68ecd11ba04f43da80251a2906e60508d4b2592460c49184592cde380a087c0a1021e04b41fe81b88467360467f8ca9011657820dccd8119fe32a4045834f07f64ffa087c10f103d05fe6a595351c31043e1fe817f021e0ce41ea819d0bba08cc133864715a624943ef81b88467574c077419d86b632b2087c0a107aa043c11982690bba53240ce423386720f5c11983a904d6191c1a9892300763452135c3d50fe64b240758211229e1ed4ab8410f821e330a119c3d50672340c6a5835304224b2407594d11b090676a5d947682ff006c0cb817f04c61d1c1ea819d02ae099c13485dd075248040a18a9912f22b4c0d087b70f721b9c1fb419d87aa0f6413187470fe60be4119826b0bba0ea43238fdd12f22b4c0d08923124a04fc3db87b90dce57f48c58735041e23740ce894a84d70ec40508cad01161cfc1fd95d31fce21a482a85f32ad20e5408f95968467340c119864706ba574c4914269a99236d2133d4c919b908ce6818cd104331774414864682ff05fc6a594c907aa17743238fdd15a6347c492813d0f6a462c012820991ba34520dcd18b089905fe050817f02ae0fec84492c90286460c0778db482ff02841e9810f04220fec96480eb110a453c82788b10f6a25bca7d826c821f0cd468140ef9246191a076c15b0ca502865ef860701422e3c0dc810f17b651344c6898f120a21140768bdd01de04945e78ef717b2064c7328bbc824b17e438c90ad094a035c9b8856709c103be5ef80a1171e043c5ed944d131e21141ea8b5301de57e45de40ef81da2f7440d820881db02845c78bdf021e2f6ca26898d110e538c07680ef131e21144c3918b10ea1cbc96e81b9044e0f544da9223177a04945a9817f173e0e9489885f3179e035c0c98bd90bba2564ad3880482ff26d40dc8227021e2f6c5ef80a1171e1cbc96e944d130e21d48c5898d110e538c07780ed024a2d4c4c788452446)))) (q (q (ReplayFast.packedGroup 6 0x17aca64810d1b2e371c29685070a0a54a425684ab088211646b3835305560d9c8734459877e0ad40de806303ea4d9c29a42e99bae374428c82e9186202ec6ed810901ca086c22c83db191e1ad41ad808b0b0e041c393885f052e228c98c42e9882a05c41de8ddb0c0e0f5410d8dd10a321fdc22c83db072e323c15d86b50116161c174872701ca0a5c0f1963d0021142e49a8dc688b3376c6cb87d50f7a0d243168365224d10d6255801e883f0d643b642b9857234ca1bbd2511b6d0d5610d8fe4836f557400840d181a200420dac1b5036e07ba1a2ce052a6a34f21a1c6b5241e57a43f3433f8a8a186a11cc0bd0de208e216cc08b069e05b2159c7150e0a006214ac6af0dd61d5a044c37701110a4e70d87bd1b6509f664187bd195d09ee6ae8e931b0d08de1a18976845b4b3c4ae41ef83c20e320d9c87518dd06766db833f1b0d05fe28e948082f71ad41a887ec82cf1804423866282031484a76407f89da126a004c00902023764012807f1c3a181c28588d107d20d546564101804a207400480a1004a01fc0b38e191c3a181c294850b12aa04040728ea30e4e32b425286b50eaa1d4428f817e8203181c28588a110b6538c443898d28961c9c0ce8cad01161ad4080820b03a2064c0df8c470172340a0b3c1670012352c050817b07ba01fc0ca8e1d0c0e1a34b37839b1a05059e0048167014105fe36f94191bdd05ee0048dd900120094050881d02cf05fc70e407f801201fc6ec83c70142380c58c802529ce311c0b881671c3a1fcc303827d1b6a0f6c0bd8d03073602f494b88d111ae460c8bf8861114a538cae6944b1d9a0a4c07280e901ce04f409f87270f6a37bc8e2852d03a232b4b3f808b06aa081c0d881b31b0a07841db82b5072e1edc10782b309c505ee00480a10c0e09f46da83db004a0f1ca738c4702e20eec10d8cad01160d541f495d711a2235c07295fd2bda2184452829b03a209ec0f18e190416146435b81071bde02bc29696b90a0a59fc9b481ef1ff1059e6a580eb0fb23872095c53f29c101fe004802500fe207470c407f8012380c05080251c3a01fc0c98c470bc602ec3a385190256340c06f87210de210d2095c10901ca0f6410d8299099257f4393885b10e64b74083815f02f501fe40e817e80bf181c1e381fd0bc20e7c32d91db07ca1bcc37288d122fe4fbca25868b0f020b62028c0bb04590026050803d004a08dc004805f078e4a5c4698875225a234414a80250c1600f402882370012017c1e3929711a6462c4689183025601fcade873f01ca059c36f86672c59059e1c48171094a14a42f489392832034c00083f7217904ae1ee8747104101fe2c68e1a80bf3414ab7841f11a1002611b803d0142153cab788d310ea0d14050803d046e0094028854f00fe0f24131839f07ca234446b88d5230645fc452923d02ce1d1c39f845923ba2bc4a718ecd2b9a039402f80e70f6a04f409f91c5193e07440458355040e06c40d995690256002222cc3c9073e0f94468917f19ee28f42f0944b1d9a196c8ed86cd0d161e0437982d98e6a238422c416787920e7c05083e511ae2294469918b11a245fc8c1807f07ba1c840b3913119ee1bbc16c94e328963b3409e80e50e4e1ed48e282ab193e07440458355041618b43a6910280ff0e7c2ab91dd00fe369a2abc07f19b9153e70291dd1a0914fe43a919e852b16346244237804a00f40288237052a142229bc423277913863fc9226852b035c0b885e90c1614a414a8e810356131e3fc88b2852b4dc420a8ea301ea00d2138c04d039908de01e802500a20f74263819501420a6c1e3821b073e0f9446882371c0a01fcafe83db1b4d08de39f8531078e0e7c1f288d710c223448c183bb0536086c2f0865b23b61b7c2a78381015e034414982372bfa538c1ed80e528ad08de3cb860b0bda05c46f883f70b5206049d685d6841323b464f4051807a009402884e1041209c41e3839f046e0f92138d22311a2107c10880a12446234445784a50c160f1429b829509961c9c0758270852b0f142f4839f111e1b7c32d85ad0d1908262708051007a00941048cc304fe08de468858d1a99082629480a10412028491188d1115e460c25285290c160f1c680821101d62d8413885ad0e4e196c26585568413488c469918b073e0f7411b853f052a082229fcced06b203ac046851f10851386028803d09c20f74b378194852b16b42d4829489c300f4263c3dd1041006e00d88328963006c921400980360022244c01b1071116600d88ca871b006c4864285803620b20f0c01b106d014601e801b01420e7c0288d3d0bc20d64a5288d111a6235c8c1917f23162294b1695010dca1bcc6328d4d0116538cae6944b1d9a03a434587dd03c2082a028c0a100a20284244922311ae2184469918b073e03ac142808b195d0a160829509020108de377839f01d646220b3ce0123ba3402028c4891c0900f601e805105090576436815480a3009440e802502ba059c0288236866b1acc3f54051871a0cd470d83ad299236cc02885b8871b02848648589071a103420fc58d1a090e362c4858d20b2361a11bc02502ce0574050841b0b12217411b82678b1a353470d8df101d60234a97415d804a20740ae42138dda41320aec0a102ce084c20f95bf068a532482c887510fa2604a6b815d0b72099c8648db28427) (q (ReplayFast.packedGroup 6 0xc068c1917f29c6537ca254045808a493217ecb8b179a0f9c5e4420982e654da067c209019e004217dc3c72c5d0b46168937085ef1dec3ba90d485e701cc8fc42e98c022392168c1710bee035c25284ce858f0d641a482c6859305440a78010858f0d4c6ad42c1869231f215cc64505810a56a4792bf08010a4e15a833684f71c5c38380188413082400840858f9e1f340424267abb20c2424d4255a8da0b5442591328473147428b8de884670c24a148568841710acb604209819212a2020c0410a6907de159830e83c35994b3b41d186da201a068c0cb01a1072e1ed82d0838b0aec3d941a38e4e4d620cec5a5080905be10d829b04ad04463078110822700e4004881b0223065c080c0090202206401c41018346002408985350072064c1d980a107f6044408080d701a605bc096823282df040429082091956022c1ad90e91fce49b40378493070a072c090411180720fec00481a3022614d405781930142044470b812d1952078413395d3011657ca088c00902220c3c01c83fb0346044c29a83b3014205bc0ce81c503a218620e2c009022614d430080af0142186449189292306218408392510116320a0cec04706a905be05787cb02dd04460508113001214d401c88090c320fec31782f307e2068c05783b3033a04440e281d19246574c70d82e91a09071605781710fee1c541228619072e24a48dc81c48223044c0d1800900720fec40485350c5e0bcc05080af033a0fc42fc81d10c32248c494918322fe218408180e50222082c26c81f70605082e31780092ba203c438f932703160b220e8c24504f506763c68d1504160bf2089c03903a20f640c08193001217e41d987f701420ff41fd819d101208e414a92810f561e940898233023e0952089c2d702e2055c08987d5072e0b1c110803503ce0bec6418cdd1aba0d3c9df419d80720fec1fe81d10302047c0c9800901420c3c15582b9033a08cc149825485d3248c49495d308da32ba12ac6191246249cae9923d2ad232ba0cec1810326099c1498135025e0ff41fd830f055618c40c0819304ce0c3c1fd83fd07b21864491918322fe09542d5819909820444078871f03160b24a90822f087206740998300859304843848cae8573060494042ab83020ecc10d80471db10a56286937f02010a4e08084c1041109ee30086191246460cafe837684cf385c6c088631b61095687490af221a0b2413d42398532086c43d41d18302047c01c8193014207440f092810982082430c8923124e460c91e866304160ae2104c5210a3a37b20e8c0390326028408081e10c32248c8c181d101ca0604050803903264a040f08101023e0ff41fd82090c32248c8c18663045e082e1a98d1484131804040816f0f86352469e8d151dee48fc4114207825e189c01a41e19c2e384ca9a8d4683a3198ca718d4c83470ff401c416f995632bca9a8c648203040417b8e12807300240cd8817007104aeab393bc821b16344688e64816f14cc21085a9092d00e60ca80b7033600e400484a50a52182c0508e6511a2235c430830304ce10842d49253283220240c0856e816f02dc0ca4109894a1fdc856871924b502de01c819b001202846ed8dd72a6a34ac305830280d347140f282c68073042405080691c3638041e482ab00d200240cd810d021202841ac8e1b07d223448bf8ecd05260d6470d95d701ca0fa4468917f1d9a1ed48c195cd027a512c3938cab238a07940f181d10f721edc46a923d11ae229407380e907921fcc589860b0bd604fc045820b040e1ae43588ded02de14b401c850703c212b4255838d08b21b3c6c183990fb501a6004819b021a04240508069016e30fc1ce8e0507920f9446b88a511a245fc8c183590c0e542c35d94e31d9a512c6d3813d01ca082205bc0a10012066c084810d00d204ac1e494e713c602da095c12b189101a603481a30c0e53241ac8e6504aa369c46888d701ca460c8bf88a52b9a512c766813d04131c9c3da82092389068e03487f3078e146411c82950b520ba41ac83e911a202dc0d181a514fa0e6427142e9ab961ebc94081371cca1b7c057856f11a6104447f84c2852b2b6405b423986b20fa446b886111f2210412540698bd6381428c835907d2234c46b88d511fe218447c8841107e092c6f8852d047216a414a80691a0a02f437884c3020e1d5c20880810d5a127a034c3db05f237c41df817104c61fdc10d84152c7a0e5c15d80110882078c6578367223a436c1a1869100d10a566db815706c21daa11cc35907d2234c4558519077e05c43fb829507b6469c15a8d05072e0e6c1078238852b36dc0ab81430c564262125c5190d665584046824b097a11aa086c1090142043414a8d488557539c622429586b20fa42408e1a821b04341a280a0821b0284084810d078e539c624953518290436084819b01420f1c086953514b602de303851906b23994aeb88d111ae03a4073918322fe218442095cd102a3b3414a813f0e5a1ca43db838d03c2021c05b8106821b3534050800901d605c428c87f706b2210c0468df10a5a18ac87f9389224104261f980a11bae374428c819b00120ba467480bd0de2042461885e31de6261443c80e51206210426284a10c161d4cab087270a150426004819b07e6376c1ea8dd11bae02841748ce90de2181c28c915d0e4e02f408480e50c16) (ReplayFast.packedGroup 6 0xd0e3fd949e864f10f4306864129b648ec9e9853285eb062c36042e997d214545eb41e1a9b617e43fb843d0c1a1234201843b03c107760ee86c283533f4c0d442d78cea0bd215ec3d709c10aae91f905081db078c076831d072d018614c848303c60182102c1e50cfd07c614c821b075e0d0a0eac029286a068e36f80c280634f3401881338c1e0a641fd8047298a0f6410d83af032e10540d181d5103e1ecc2a085a5107a4b6c192813283ab10f430683d90532086c1d7852f0e7e59b4aa484c9037e12a42e680f5072e03b48fd81d50f22202a0d1c41505320fec023860d07b2086c1d78001072e068c40f873f099206fc07a80ed097a58a4b1e84f7033256d40ea40ed857a079407641a3875e0f6410d8001072e105430685f90a8258a4b1e84ab034603d485e819909f200d4ada81bf03aa0c9c46741d5a3f6540c2d041a3853213243a1801f061e0aac30f41338c1a101425e87912c821f4c2228598808715040ea92da8063183c01880430a5e207c09993cd07f60ff42a085a5107a4b6c0f881972c7a100c9db90d4826700c409984e7008614bc286860f298a065cb9596288267010c018843d0a1a04cc30c8923230645fc0b38c6d24825734a2587b5027a068a0eec4430d3216720edd0d5287612720b2c719215a0b5c12d403180864f341d7860f07fa076c102816500d649b49f380310726095a0b2c16503b6010c21e95430b4a0772168d6bd1b5d059610281db279a010c3078165103e1fdc018c06b07e20fec1fe83af298a49b416893e704a2124c12b8121071600c2102c1db2a7a0812168c06b07e20ff421e94c504a249b49f383770b3a161412d420583b64f341fe8043087a1834374850524761c9c0b288190eb61bfc10285a10c021ed430a892322fe142c4088517194d081694e9413276d0776ad985950c7d05960b2804283b74f341f883fd008610f430781dd03b60b443e382e90eba55242ea84a9040a4f32174c3fb07fa1264184843883b74f341fe8043087a183430782d110321f1c1748517099e1c4423283810e6e1d7439d849903b60c242a3825b298a135a267cca518ea318c653945f0bfe0f4c4ba82f7a2fe0672174c60f0f8e20640d442d183ba4f341f883fd0086183c40f93cd0fee183ca62820584a220f20eec043087a0594aa185a50939059621e85a50b85010e9e680430136039426780010c1e18340b2850d09ce077440c86c90a7638c42fa80a301aa0824008807507f6435410241dd8086059428693cd0136133c1d7860f07f6207c3e3876f2aa606a403a82f682cb18349e6809b099e00040ee88190d9205944278859094a1c6485685f5277a48cc7128e3882cb010c9e681dd1032133c1fd83f102c9081609982e882cb4f3404d860d040a167c00083af0c1e53140b282518ab20ebc4b8952700e61f94aa992a924a9059636480010c32248c8bf8251011a0594807855b0ac2203ca0f90ad0c6613dc12a42519932318423a8c9c83bb09443078043103e145c072860f0cd619240ee823884a3183c9e680430136207c3e3860d099e0fec0d4859f040b50ec11f8075259907a6a1d95412619019631e86ca8087026c26793cd0c1e0fec02188190f8e019428687750ec606a417b843928764facb328619124e48f4184860f032e58f4a148571023e55a20d4c6ff0c02185c492918b0352517c0b38c6a8353059c62e40658c1e010c3e393cd1032133c0009019015e019428b851d035207a43ae95430d36576ca5f943b0d8e19246b6866f0f3e158a0f4c3fb0c1a38e486a8439287607a491d863704a216820d4c60d0002429c37f8c611936327416894bf07a6194c2ff872727b9019602193cd07f6133c87380650b3e0814a1d9543220101962679019008601943ae95430d36420c7cf93d9086e1b1c7aa8fb680cb4f3402188190dfe133c1fd90e70c1e440430086170fc2248c87f917f0a161c9c28281970b1e153a021c4cf0c1e207c0328ee1008638c2032c6c9279a0fec30684cf0b12133c3649101279a0fec87382050c1e40641d794c5032e0604307881f0bf21b2400090ff0c3251a449185fb0c3e12ac8c188090f4a15747f287ab003e06a403284450d3e3b7c3258255027a573464e4589909e21642c492d4840b08147f6467f8f9e0cca33cd60503f519aeb378196812b1504a5e865b0129199e9268567101d196e0368071235118de0a886368c37151c30d4653a31621d44a2918e8c971834282923b0c961682320c43d218d18de0cb862781a206040a7c14f119d170e30685050a064d3c25585c28c371f3443345c38d3e1d120eac1d50ad9166e97287010b3517062ce8547130516ee28b851d0472521c6cd43438b220d0c12c459fa1a2439a2cdd5ff02a516569db859527191626a1d90d48b0f18e49e842e982ce5adc17445798db6096a0f4d0bf28b24c140f494612a0d155e83790e902c2422a2a7d0190302059229fc58f088e038c0b24533a9261d12285c6011022059c63644cf87fa4f3212ec25d0cf2095a261c4e104f5101625e860d25b610140008396897b173c3c983968953174caa48000890317742ed8d4288b3148428b8d40864f053c0648326880b1e4c2cb859b088e47ea1f9c51507cd0e36104819886ef10f49a6420b8f62082a1aac5410b2e01ec9814345894a14ac280434380924a8219bc4290929))) (q (ReplayFast.packedGroup 6 0x4da4ac443f39b8624846714225924a462c49488610bb608946878f8d19750e4e01d8923053a0f64afe8221072645fc8c18709076218041fd85f307aa45fc0b884cd0b32067422396df006a14fc0c3432f9246460c30092510623206401d829d124a462c491803108760f9c17ec3fb2ba509aeb03853484971f5c18740ed805603b2112d40d11ba33620f5c6010bb618520b3c35d008d030637c8e22807700ec0608b8d02ce124c2408d4508ca4b7c2cc8d310f89059e01d80c11a8a00ec0608b8d02ce11646a08031198217fc49e94811a86304c0d0c4650b39059e01d80c11a8a17fc3a3803b006203046608b8d14aa520c30a8c13124609ac2cc84651a8503060b3803b018206847078bd70a4216b48fb8b60834307ac9649183124606820f5cbd308ea263448281a1a5be213c30c40c1a79a00ec0b380c10bba0122060d3cd02ce06849e6803b02ce177496491831246186428e88190181068640c90e482cf00ec0d0926b0bfe4f3401d93bb02ce2f5430a81a98b1e248a0b3c167034349ac5eb41678342020c2ff8166810717fc30a969b124a462c226945f0f2e020c5ce41a18bfe12f40b3c6151246460c5b040c1a5be379a024c8191c2100ee024803b0a2e03042ed81a1172a059ca0641a18092089c01d85170182176c0d083e702cf25fc48281668343012401d85170a1e143406085db034207ac5e541678c021852024c03b0a2e143c28685db00622dc45bc81eb170900ee060803b02ce06a402480bd044a35543788d550bb6183c30c947f124a15cc07288ff0e4e13142508228844b176c20240498352059c0608049172906a60b3803b006203046638cc90dda18644948841241e3142024c4eb281900ee0b38031018200ec275824a807703040188167035217fc9e685db0c2e248c492918b007652048bf89171242349460d944b1d9a1c9c3da8049099900ee8bf8917199232fca2f83d7197a0d7401d41a987e62e520b3c1a90bb6059c30c89252316248c01880c1099a0f9a0d4c5db02ce0bf2024d3cd07ae0ec40b8860d006215042f985a5068600042ad84ad044a153c27083970576012440584ad02e217cc1a1854126b2103c22384e500320044217864f065e55941fe877c80930aec2f98541279a0ec4018815106420c440088035030e589c024804b0c9e55940d442fda7761864492918b279a00c406082fd07cd10ee21d940d16e90f9e5f5940d17090bf61d88619124617cc2d280010ab612b42cc844709ca00d40c383fb0a7d092e6ac940d1995078621e859881834f3440c81e1109e18644948861006203041258dfb17d21454686424b8182078442786191252210447c8861049624a442080310bb6165417e8b850de25582125cd3b04962e5a060c1e1109e1864491860f0a764f34060858f07fa0f9a2c7c4650b31145604695ba87cf186449288750062037c2c7920b205503060f0884f0c1e14ec01885db279a0f9c28a83fd018114562cf84658fee156c25685f102e20d0c2228447003e1192060c0df018240aa0f0d3cd103207820cec52f03390f4e1a987c883c3176c0f085b10a1a145428b8b9303d70f4c0f545b18bb610f42ce81e08b3345fc8c1860d28ea57342cc8ecc8b3f176c2cec5ff0c2e248c8c1860d28ea4904ae685998b9a24da2c7cb571de62e020f0c58f03c116562ed81668b1f145c17441e1806210f430685db0c32163c5cb8d5719961bc405e81e10ae5163e2ed83d1099e3f7227dc6f1017a13ea0f0c72703c1030606080bb017a2ffa060c99f1695017602e8b5901822e122c5c5f1122116262ee92df1c2116160278666847308e4b5140078b4a001a109c5e10425158e1a585b087730ee43b9443987f610e2268c5cd09a104ce2c581328ac31c2c340455b82e258a201ec7fd007909061c582408a9f0f5c3f24321864258ea299c0310221011e14c804688730ff421c450b878e1aea268c5bf09a10e1e0cc838689f30d2438e4327a9b60c9c34f863e899f04f441e44bd80622dea0d0c3a90df2068217bc3d505ed122624488f083d751dc4bc80e503d5124e2ef85db1825119601a861e87e72dc45c683f3172d1016490940d0df216dc3b343f38bfe24820d9c3b503650866aa1833683c3249493e8928839f34343768d0e8347383c04e8e10809b073c02680490a69010601f804082674ad418640ed843603b2018d3cd026600c2054c0290346580a018c0310a824f340f0829f075e1834054809b0b4a20f4297843d25b6196c966875b0eba1cec39b86812aa6125400c8641004e1f348fc856c8367462c0d94031806207849e6881904324eecb3790e4843300c40f093cd103208641f986010c2a248c8bf944b0e4e0f547ee9477027a03948bf8ecd0f6a4d641ea83fb2876242a10ccbeb04322e9a1f9d3cd03c220640188405087617741f9443b97d653245da43f38c02185412889252d06462c3de8b9928be2ed2128d6bd176d07ae39394da83d33c948af41e1a79a183c0f08541298a0fc41fe881f0fee17c43bf834303d607a441e85a5237a4b6a0f4c60d2876531429d850504a207a20d9d1cf0365078630794c5279a0fec1fe80310c1a207c3fb877f07e6078486a8121013610ec9f341e1a98a207c3fb83f107fa1b24959883d04a207840cb43f396da2d745b38b6f0bb60fca21dc5a50cb510165c494c9172d) (q (ReplayFast.packedGroup 6 0x13142ee96bd1032183c0128d26898b20643078d59004b585401244bf80424eec25f91650c021394a6484c507ae0ad41ae83cb1246191c30c8b950a423552272cb971996355c49e8d58812f051404b44cd82e211d2262cd25197e020c69144bf8c1e065c0b2c4bf26e2035c1fe8164897f52841d687af070a04dc1fd8fb0897b1914a0444a3894a101a196c5cd06590d1e1a39316865b17bc196857089271f045db4025804a11d63bf8001000f149c003883c834f14ac25281a705de51c41a285390ef9069e39d84a5098e069c06c842b26a50bfe23a82ff1d7a3112240d66f004100fe01f92c088db1dfc01c44598f3e1fa44b4896b121e462cadc444d811e3f5a0f6d43b03da01d4282441da216403a1bdc04f08610a1638a87ab061d09ce14289610f4508761bd821c83bb226c3d1418b831649c20c7c7a7097d042e1ac861c809b0efc2fc942b0099006e3dd90812a65004e1ce83c90fe6004c4698273003502fe0ee86c88037181c1ce85e30792004c20e850b0c9a234405f810b2306006c0c7443b809e000a10bc4a30e561b8c10b86d0885f21fc96442f78c0e1fcc17b8f00881f179c2b6405b8756016a202c5a309990b8696494ff05c10e2eae095fa857b086c1d981c5057a07940f180d1056616421a0c5070a0a12b422081bc85d314b42d394e885af119412640898f7a0222168c7f7086a48ca135c36706220d920e2c21b07b60712128c57907160b5a11dc7970d4108e6b1e803525b200420d1c13d0cb105f62028f60812f10ec2d796bc80930074ae881548043094411c826b1c1e01246ea80971b5e0d04010409784a209ac01d8e050092025c0be8c4305d209ac12880491baa08e47078d7f069600860108bd682fb0944135803b1c0a01246ea8e71125e21148618ca6812f37542fe8e11085e025a024c03b04a209ac70280491b5e05246d7803b1c0a0b442d7843a809300ec128826b0472068c70280491886383c5eb85210c32092c65340498bbe39c4415892506d221d47b0817d009235fa0d1c03b04a209ac70282391c221774b4289252316068c67e83af0bba5a14492918b1246460c0a28e45034208ec1b48d4501ca201414c86df23920e040308c428473094413593bb04721774708803b1c0a16bc0a2843b081e36ba21dc3cd0f823942207ce0505d235fc29288191ba909ae9dd803b2c2a040211cc03b04a208e47029685125e21141358e651ba909ae40c82510076103c1358e052d0a10be491918322d909ae2078251007609ac7398e02881f094411c8dd51c2209442078d7f277600ec1288e052d0a24948c582d110560ad41ae836927f6200a207c03b04a20dcc702423984724eea202c12706a650721f9c1bd030d0c2e1a0830a87cf0d749f043b981165512174c2b5026e0ee4940422184420c42135c7bb0cb909469e6826b07e6176c01d93bb020217f417485170c26249c91e8251080a176c2fe85170c2624944558cb907ce316a1f9c03b2776040417482511032145c2ed85fd0c26249c91e84051976248462d43e789f620aa174c251170a00ec9dd81010bfa176c1f382e917d21844378892910820fca1f3c25100764eec08085fd0bb61854492918b10320f9a1bac81917d509469dd85db06ea094422c803b089a0402128c3752776094428b85db007604042fe861512522184a7e948486eb00ec9dd810104a2176c2fe8615085e103c22c87f70202176c2fe8615085e17f430a892323060dd421d440f8bb6103a22cd6bd191511360b3843b834231b2217c927247a1012207c5fd0c2a249c91e840518f60dcc65d437586ea3d92202c08b06b60bf60a2816c84a3176c01d93bb0202094417e8beb0fee101217ec5db06e60bf2202c5fd0c2a248c8c181a11eca2e5c1bac0e500c10bf65d382510342059c5cb426ba776176c11cc03b03d6040211ac3a1069e06c42058235015e0dd413541eb87aa20aa0d0c3d1105500ee307803b033502668c5809c8077026401d81a11c1e07ac2908619125200c40d08cfd08da329a0f5c1a117ad026601d93bb03d600ec30786191246163c40f40838c8e478404e4049823e1ebc33e403b8106012401d850d04721cfca6d80e5034220642c484cf0475020e40c8099277601240d0860f010610142ee82fc880b4b7c2dd4083834212f487280828133206402481a10c1e02642ee90e505fb162432440998bfe0bf430a4049806206842028cfd17ae01242ee860105a21864a4089251886462c04c4405834220642ff86191246460c01887470076098c17e925108090bf6491803b053a0bf2202cdad152a09bc66d4099a8be47fc04c8d7e8107020c5ea42f78a7a2322114c39b07322dca112c3fd2bcd07ae96f884e834307ac0d08225277600c417b892502b2145c494884110c223fc2ed860f080a103c05e86f1098a040c3a984a101ca1c9c114440f98b6092e493883f1252210490786b506b61b7c12544058a2e24a44308d0d1f1a32e217bc9230b1e05620d0c22512460bdc0d093ba85ef180428682e905ee213a0d0c1591252210401885db03422fa45c286f107e7483c5b74225844a07aa1c9c5350b160372197c35d2a250896307822503350c461ed928e844b248c8c1860124a2089428b8310844b206419793bb076200ec14e89232306180492880310c1e0e4c1f983fb044a0ad439f87c72576) (ReplayFast.packedGroup 6 0x3c14687829d072a005c260926d04d232ea073c02102e21864493923d01ce20c408040e7903205141dc8cba8163029401085f7004a02c428685210a3a388c2528dfb0fee137419c81010042049468684a5028a494ca0c80af0dbe32e41dc840b115a21ba058c15901ce1864493923d0162051416c8cb881631864493883f247a24a447c89251156248c8c185fd004205147b2818d05b20dc41b480b106a60cd417e8c9d01f203a2058c619124e48f40a282d9004a008404e8c5a814b02941ba8bc2814b029428680210bee00945e18beb17d21fdc28d84a5179a13740588339014102c60128111004202740268b85094a2fa42609419015e1b7c5b791d308160bc434b88a92a52460c05840a581da2fac5f48533170a18644928927115622f441f8b6f014a08d2076cbc317d62fa408880250aea008406b8b85028a186449191831c8a249c41f923d124a22ac307835302d6047c18185350b8a02bc0768bcd0b561acc3eb8ddc81db0da41b880e9a9e2128a06bc3bb04364dc406b829904ae097413840a592da05ea04ec0d703a21c642c84087877605c420a873f0536086c1ed84e10a7e0794076815b04b100eea9c8ba880631834a5f80f5068a14ac2fb84a50952082422285d7019a151c0d4401b86a6006a012d3bb010e05c4018803b2c2a00941b98d58806305c401d80310222021c04e8663110e2634b4486632306248c08880a50c8e364a052c6632306248c32a8883122648f444288b101d60f4430081a1028a16bc2ee857b05b2343c04b821103bd0276043858906e658545f54031890200c201dc03b0201021e196803182220084018809d010e029453396150a66352466380e91aaa09bc28e80071a6d03a630087f71a921294003858f1a6e05fc60c40a58c1e065c05280e783ce0082052c0310a420b8c043c09d006200843008d57010e14cc6a68ccb06fa133460e4087813a00c46ab852114da009430080a50b5e051430c89231252249c8c1890f11f248f441f83531eca15f42bd833505fa05ac07480e70f7e4a4c04381230911029604e80311aae14843008617124e48f4012814505b231b204ec03100420274a9a814d0bbe17740dc80a50012133462540a5837200840188663110e263404e9535029a177c075914f0f6a512c393918312461fdc30c850d0a3a12942c78c451872169405241b98062198c443898d2a6602720a6d26b00610296306847527f20d5451c409d8062198c8c18923110222ac010809d1b2249ac2ef8c4d0caa37ec1a684a30982343436f80af0742509a04ec0310cc6460c0dc4031804200c45c9809d01422e5c012847525be05c45c58b4b0a361a5204ed615172d00c6010860f0062531423a80a0806358540108601174e2fa40528beb0ae214cc5c2809d09aa00c2052cbe9014a028425287f70c02156c7748b58814b1fdc1e8960b105614944409183110e16cc9dd8bc3124626340b883bf024a1864272851b029a587c5e683d7055a128c26083970e060292209c21b05320ebc2c8960309850cd604690510d66104c19a458f8ab604022c5d05916ad16265d285718bba0682155c2ab0ae115e696b8631030d15ceabe80e28ae317f428e8612829b05345db456780da055229fc29b239914f618785398ace14d2293c5f10ada16142b445178f16581228ac39f2681143e1ed9464857b05c415e44a78a32129a0e2c173038913ee0128d1684df181c13742958be60a52021c5a5008513ae306880a840f58f410344e5ad122e12262c6b906a220ba25fd66b22110c161a8830487971da4afb43858dde38420dbc0cd036d00c60188bcc865f4f64099923a80bb01745eb42a385461b720e7c1cf19f908869a786a32a8d07260ba82208223183c0cd81c90586103408841c983920082196c60f0ef10bbe1ed81e305250ade0f28292839307249e641e7899a04020e4d3bb065e07242ee86010c2a24948c5892323064eec2fb8171070a0b0c088829d0c1e4a0409b84750202055c4158f65056e0da407280cd100a200c36f8797065a0bbc2d5856d0ade150c215813b03cd07261c293bb065e05c440c81c9071b11d408043858042183c0cb819b075a0fec40f94a1026e1ebc1c28fb086730a4437443378f76322a148c60d094a0e320f3d0610522079c15142ff88ae4532136c337129904c60988010830b15048f8416591323f42088c111279a009401083ad034217742ef816507ae0d740c293ab0f5e09b4b0a8c4e84db45941974165834217740b288190393025c0e4416587a239148c189230c3206842ee802104da05941e88e45110e26340d085df0aea0bfc04b8c2c84db025c6df8521176908b61fe920083bf4b141364185823e0f442fe8575034205142d781df1ca20ce43da934b22c64892088c185022106a606c888e830b06149dd409d842208b404e403b88ea00ea0c2c4cd0075020e1fe90e6806302bc2604025804a00c40418d14806300940c280210062206468d86471246460c2ee8d1d07aa25e4a6194e2806300940188d15004a020eb0a8d1c8063009468c85750062346c0418533197900c60128d1d1a3218040188b87197a1484a4186190352303a0c2c0251a223474b0a8d15004a190c60781710fea0082012d3cd0042183c0cb84bf2cde05c42628647124a462c491802507ae0ad41ae83cb0bba0614665402582e2))))) (q (q (q (ReplayFast.packedGroup 6 0x421485b81631fb517fe88a911d08a63fe22ddc5a3049a59048d4458b8776584a27fc1eb0f3e0bf225bc0bb017a0dfa1dac1812aba06f2128c3b504b6094412b40138046004a22cc3c729f2391217fc45520290b5623082fe85830d64160425588b2095416a84fe823304640aa43378f820cda240d11b224a12dc81b44798cf611e222cc25508b21174227900c88b3401c22b9136865b383c19694c91b550cb619684811ba616ec706858b1c1e043c22c45bb865a120440d8dd28b1712046e981b9065a206c706819320b23102240c4811c023abc70744819c1e150419685a30c123c0446890c3194511660c98c4087df0e74a03439186b21eec1e488da86af0d5c1f780a1072214945e0438586a60e121f7c3ef17820e461ab839117ce16ec0c9858a87df16ec304845880d30f6c03443918b760e44050860907de2f0422cc3570a82168c3428be887230fbc5e0852506af0d5c5d994c917d10d5e0dc8be906ae2f042dd839107df206c2dd439197ce043c1c8435797d2181c2dd83ef16ae0e745b6835709d2142c3da87bb027a196405043ef88b206e424085bb17d25854050860906b2256c468854107dd11662dd81b917d2585422c44818f5e2f9a22cc6a101410e460c98b56870b180c3dd845886ff0dfc60641a98b4e06a21bfc37f0902585460385a707090dfe240862b0a1230041bf8c0b18061acc5a4808d01360e3e3649014870b0f5424081a98a5a06a21bfc81d09010c7601284fa82671294294860b0b7a04cc283412b8a5217a40958938839f55f496885bc82cb18e4ad040c382ca4242060c1cf01821bc41c240c18182383a029c17307fa066401486df02e2002c0298313267a030a189c053063a0e441bf80290dbe0c4a176c38f00560bb22fec0250a660d3c2fe8041129a0bac2ff804d04d20fec98d96ca8bff120c1fe83fb2a3a09ba2fec08b0a660d3c1fe85f787f63f9a175c041271d01562ed85710556015417545f585a209a4a2e82ca80370aac2b885cb06fa1e7c00d45ef8426214cafa43ff8dda0ffa2efc4fb0a4a0cd215bc3db0f9e0ada0e8c27511a506e60dc8139974607446c84017802e04e202ac01700a9177600b96228bb7005c5d845cb802e2e422e2c017198916fe00b8d508b77005c5f045b7802e2f422d8c0171a4116be00b8d5e8b57005c6d4459f802e367a2cec0171b75166600b8dbc8b2b005c6f54589802e37222bec01719a515ee00b8d788ae3005c5d04547802e362a299c0171b19148600b8b7e8a3b005c66f451b802e33e2272c0171a0d137600b8c7689ab005c63344c3802e3162249c0171909122600b8cb28903005c604441d802e30da1f6c01719690e9e00b8ca0872b005c658438d802e2daa1c5c017192d0df600b8be286eb005c69f4373802e305a1b8c0171a8d0ce600b8d4e866b005c696432d802e381a18cc0171b710bf600b8df485c7005c6ef42d9802e387a168c0171c150b2e00b8e208557005c5f2426f802e354a134c0171a11098600b8df284b3005c6fb424b802e378a108c017178d07ae00b8d7083d3005c69a41df802e33ba0e8c0171b12077c108888110ea07ac00b81e918463624aa881d08423005c6c485e7023e182c17295cd2a16360c09e815f1ac2168c2a08659231a20f42b587cf012a4afc72682d083bf07a4611821110e6460c0ef4235874e172a0efc1e918460b940ef8d828423005c6c491a103d7206c6c741e9802e36240c981b883bf005c6c48d911036005c6c78d8903470f543038275130e22040c6cecd031a1ed40d141d1928e35ea0dccd911ad20d6400b86071ad20f1c6c483e911a2460c8bf818d27de5a2409e87b50cb2360a0d4c6070f5906862d4856e82ff3cac1018e3a82f758545e1416b87da208200ac015095a238a0b4c66d0631056e3fc87fb003105661bc930a829b13dc2a6412d88422754a0c412383d21e5c4968f2522c1044600b8d711b3e0e2c6fb40ed883a03b48a8845d228103b623096b4808717cc02140e99fce439c07f902881cf0eec06480d104ad02c688387e321d1026614d80870e7e14c407a9456812f182c2eb4025802e04b2010c7bb0925005e9dd860f27ae009401080b1012e026404b80b1002e044401081710c1e066c40c883101af58546c24097802e04446b58025004202c404b8017022202c440c8d930bba180430a8927247a039c0a283b918f502662ee80988163183c9eb80b101ae1774010817101d1035e07680b1002e044401080251ad6364413080d719b103b605885dd002e04440108171174e03a60f5838c816303a40108171016103a60738017022236446c985210c32092c63d40e7802e04440108171174e02c6b0a838c814b12949894017912e005a04cc1eb012f0404018c1710e7e00c200bc02102e211d40809615002d00f60b88830802f005c04b802102e20264418803c81330dcc00b4097a79a005c01081710132025c1d285dd0222008401285fd2d0a035c4928927231648f440188050dbe02c449e8145094602946fd40b1ad0a249c91e8021028a128c67a80a5811a0aac1658168813300840b88be9012e17740888021004a5a1406b892501322e1204bc4750079005e0108025014a02c49e6881901ce143428e8dfd094a1cfcaa48101002e025c6e140178042206407384a50a3a37f428680250e7e04442fb836d09ba) (q (ReplayFast.packedGroup 6 0x9acafd8bb92a6a372c40b961d1b9909ae12988d104d62ee48618b6484d7181c075914f0f6a1eec01c86090b460d5420f8d6319ca065431392808467044412988d1046634a48618c608467044416b825311a221cc000823304d60bec6b18ce5299e469a17dc00121865384639803702e2469c62a426b85f22de45cd8395177108ce088825311a208ccafd8bb88467044416b825311a257ec67281110bce094c439814b006e05c400096150072150430485d70b462344afd82c304363234b1e83bb06a209ac04d808b0c5a08cc7fc84d10a320604a1f8dca84a7181c1ea918322fe57344099689039704f43da86590071044616b860703be005c10882c304a6162441382fb0732044434688d1039607a2129c211002e181c1a9830705fa178446e8975230645fca718b612896039412981e8860f08442578819040a14ec1f142d7895e0b5c4698307002e0844afd80bd0b120ff418285f10766005c1618211044e0e2ca1681b106a2121c85595d124da022c2384305842202f400b82c307de13fc4bd897d117e22b4182838a860f0b5c44095cd027a261c30383d52d12204c3da86590012206c01c42d7895e21d47798037231650341b4918311a20eac11382d7002e084416195fb009a16241a983070a6a589c1c581b1011611f2183c3d510ea3bcc01b918b281a0da48c188d107560b5c00b8863066a0d4c443898d023e0c1c2ca81350fee163c232860d095a0b24a01930c85af0da48c188d110ea3bcc01b918b281a0eac443898d0c0e0f54b44881302021ed416b43ab87aa0bf40c992971b990da61d583c1231650346fc94e301ca21d477980370be612bc30383ef17962d8469c81930e7e14c46e693d9080a35d494081372a3e168c1b4440585f6595c46884051bdd0fbe17e80170df2586a1e0c8751de600dc2f988bd11560efc1e08017042202f41c5840b2bd20c121e0d5cd027a0b9408086090b4611948d443ab90ea3bcc01b918b281a0f044c788452d3a12bc1f783ab032637321d5c0012b9a04f4b0a950b066a0eac1df85f302e2040430485410b461f3c2eb84350a4d0fbe3a384af0b12005c10883e78a760d4c1f1c51901050f06ae6813d29c603941ea944b1d9a49cc39387b507560bf42ca846526b10eae32c810084eb37b413a8df8872b0cd400091a702e2171c01b439184ea49cc01c41ef87ba07ba1b4c3dd021607be1ea9577007105060c98036821737c4085803702820fbc6e74141821600dc6f88259028235dc0938353028a1b5c40d8dfc82832f3408580371be209640a28c9d01360d6c04583b910d221ac8c1887522d245dc7b283c106d20cd4072883b056a0d746f48fcd28aa16f2085c2590216064c6e7410b9be2042c37d8dfc821737c412c83c706b2042c8b6811f230623445e68e9919ea205c9b88dfb013f0bdc6f44033873e0f241f188d122fe512c3039183243a142c469918b10ea4684a6b9199128a19843cc803309d2050409f809f0f721b340f74371896e530217bc74707ba20841e3874707ba209c1ac83e911a2460c17b95cd027a391401c860722fe259c9f742f787ba0f1c3a394e7006e209c1ac83e911a2460c722803911ae21843a386c9013632740458609077e17e428c8107015e14d42c2862d0c56400c80884bb09661ad417b8c9c806f00dc61a9615187900de01b8c3b083a206c61e841d185e399420288d0806f30f401b9615186900de3fe8b4f06e230e41c8837f0dde0e5461980df0e4212dc28c902f006e40fa1cac37118720e441bf86ef0002142461783fd00521dfa1c8c509185e107461e8371169e30e4a9a8c1107b2000414c94f7072214a425294c9066a078c189861087232d3ca9a8c110a1230bc1ec8299043657f44ba8001186602a4afa8c1f0a9e0dcea64833486e31074284881d185d0ce63018390866b0cd46ca859f0672206c6d14339866a36542cf83390326309a19cc3ab066a36545d5859f0672366c41d887d130224ec40e8da0867336944a3859e866b369419a833907d223448bf92731b3a10142cf433987ba49ba18dd6e50861088618d8079264e4f5435486a704410cd61e183c91b490c76049809b00e2125218bc339062e09bc3fe85cb0602207a18bc17105860cd42ef8371091617841b94301863a20642df83a505860c5cb0a817106e218341ca897503c20c040f483750bc2131426a439591ba1784418837486e711d41ba4339a0b20dca18cc3fb21d50c5e27d8373103241642df408387f6020a175c38d0ae20c5c29042d9875a0f9a165c6b507190986130819a857b53242994261840a206416594c90b39083e1e684e3041e561a102c2d9040a532418c42058336207c1ab863d037218fc3fb82d906a6585408985f1032e0ff41308339072a022c10287b5229e039403084e5009a5b2a102c3fd076619041998205057a0bac178804d087119060a895951fcd09862a092c901d6220c8a7923d0f6a183423285970b42169409e905104c118fe1fd88268c7b00941ab42ff853647ca16ad0b905aa0bfc8054637897a4cb2318c35306b61372262c79f098a200a30fc2cb103a388a04bc5e9094a025a30ed26d2a9d12de11384b716b602e461946198d3651aa309c6130cad185e2d196768c2b379c3788cf28c2713bc027918c896f12dc5ad46118bce507a307c357065a37e4a2e8cf08c03) (ReplayFast.packedGroup 6 0x344a044c81d1bf254d46fe405b80b60d741eb80330bce00f400b8037000202248d08945021e047c057810b05b2053c30485a30a82438c0c2862d07fa2f3404a9435225a40642a78cf529ba0322044c033103637f4b0a8def0b4604346f3818501110436019881b022237f2044c033103637f440e8df92c2a37bc2a085a30c1200042f3862d04162f2ca9a8d39008e0a449af80a523a2076202dc03d0066005c01b833500b6047c8d0881b0219016e02d810b066a00cc40d95390011016e19a83cd0066179c01e8017006e46342d185410f5e04342f2894500b602bc4408143031200cc2d185e70c120cd404a80890c5a0ff4445410da99237f2044d4c9179900f6019881b006604342f3803d021618242d183fb07fa2f3404a954d193900f601e8873230621d40198017006e0b940d180891add04366fe803d10ea02246ba4103802e00dc6f7814507a500f6081887d130221e4456887322fe460c0198017006e206c8dd8df91bfa538ca25944d01ca1c9c69c84c90b1a0dc401e8cf30816326a081c81d0065027eb009608811353240814033832e005e01981930066005c04f83fd0111027e1fd8032811308441c5809b01160d3c7f340338066373c0448001094a58542c74089813e00cc6e78089013f064c0198589021a07a41ec83fd0496005c04f85e10272077c10d812904b104e63fe8304813f00cc2c4809f02720812086c09f040a0434125413990320bf2086c0330b12084400b881905fa17842178258813f027c0a0809f03d6084404f824b006616243a383e6813f064c04f41038b720cd204fc033013e34a408195351b9d040e0198bb8813f00cc04f8bb881f31504906409f82e2027c0868033020600042f6860b0c5618b409c814b01f2358c8d383350286072c39392dd1b9d072e0198505088e0024a9c8dce81f300cc6e28dcd0bc20e94afa897d120603e40198727090a373a07cc5190e8e141c9ec850509424834038821320be03e4809414b827218b408680331b8a373408183bb0296358c0e582072d71072e30580010bda02bc06885ef0942082494392d10a0d052e08687470206105410d80010bda0ed42c59191082d04e608680331b8a37343a38103082a182c1dd80010bda039407a80352d7202bc06881391ac64644a514139abea17bc4ba84a1230608247b28008820700cc6e285191b9a339405e83a9281a255c4be872710c2240c305810304260394250862d0a0d0436019810c813f00cc04f810d903602246e7409f832600cc6e286ed1b99022601982331b8900f630a86ed0dde33aa019c033021a34ec1e293d7021615d401e8001013e37f491181fd11a637a420d84a50111027e0198bcd007a027c08693d70bd600040198d3b078a042c2ba8529094a04e49bf80af0b1e00dc2b195cb1aed04e636f8033021a042c01e874707ba1c64153802908e902262c78036807b00cc9eb8dfb007a00dc40b8033021a34ec08593d71bfa0744911403d811200cc6fd803d021502260448139006e00cc0e7810b078e0d6401993d7039637a40a593d70bc208ec37041cf806637ea0e5c3c7021a00cc9eb8d3b1aee58bc468918316c216b4245814b902e37f209cc0890272043401984671a7504e60198de8821b00cc09c810d1bf6027c5e6410d806604340e78dfc827300cc0868dfd27ae042c30483dd06060652086c3dd032a043401981391bd247745e64139806604e46fd8031021504e6000817127ae00cc0858609078e04340fe8f291bd235dc1f583b7026e168c268410d806633d404483dd032a4f5c019810b0c1200040b885ed0776168c2a085d7094a12b4268809f006a02646fd4089979a00ce08693d707ba0f2401991b307ca017e12988d08067072c019810d00be35d43038139006e46943468d3901120e5209cc05f021a072c6ba800102e204e469c91a706e504e6303841f0065017e0f7803700be45940f7803700be0e7c0e58033029635cc1b686070d1a344a02fc39f039600cc09c8a791ada181c346805e827307bc01b8739027107be1e493d707ba257c46888d322fe0e420e5c39903964f5a019c10d27ae2f2c1cf803303970f24b1788d122fe0d2c1ee86070a4a3b340e5850a80672e6c0868bcb135207bc2ba813906b200cc01b41ef821a2f2c1cf83dd03dd09ae40b8356821b052c1ee810d039e08cc6f241ef867200e20e7c81727ad043608693d6831b14a4095937f039e3a8a0a5c14b07924f5c86188d1230645fc303818d03dd052e5b2814b05ee324a0a5c74727ae0f742c688d1113a09fcab7803718aa201c64d4141804a084209cc2c3002e17b41db817100020f7401c8609026e168c2a08462822304e4119881b022104e61198111027205045e541398466044440e8138828309ac0d1814082730444303813916c2221c4c6968904ea168c00441398466044416b813919e633c4ab68140827308cc257814b1a6e37e41ec821b0532178409480a900020dcc8d38138829708cc08885e706e609ac30485410b463c044398955060e0bec0a58140860f0ebc257816706ba438c9f08d39026e554401b42fb8a3235d4376920f18e509d63038111046612bc1b9826b0c121504780881b12ea58542f38b612a6a22046fc860f04ea178446e81b9075e00dc1ae90e328a509aeb0a881b001108ce1b9811105ae094c4ba88d10466))) (q (ReplayFast.packedGroup 6 0x1fdca648bad056a58540508607076e05c48c1917f2b9a538c9f7944b027a03943da8727031e094c0e4831105de088c15b8069037a018ca77814a84a72f5c00d835904622f545c6802304d508c61ee8303003508a61148bbb003609bc5eb42298036064c5a8905910362f520d1cb8503462ddc1ac801b04520c0c5c1422983462ddc1ac829d0142006c12988d1294a08a42fd823084df017cafd41a3803609bc14e80a1170a006c0c981a306fd0a76b0a8b8484df206c5c14105879a241a077c53103362064298801b0a5614bc14e819b01de1434180826e81df0a74298805b020a03bc0a041058a621de2077c531003603ac1e8852f0136016c046850d060a14cc1f6834f01de0414302886111ae0d2c183829f05c50d2e00d808d1c763f140cb84e70b1d0c16298801b0a56016c2868607259203bc44083a709ba0c142444301869617d2137c30104dd0a761b6852f013614c402d8631053a14c400d852f011a17da1b6c53103350da6b468b5c86ab050c24943518ace07e218ed0f9220e0c7412084ed21fd027e814809f20d901fe076807f0a7507ae78c81ea84d340a487380fb209d06c613483ed036214ca12ac24b04aa0cb21a5c607011a1f0a18fc31f21ed0cf61bc909e867318a47f74235a272403c11a9146863f3fb411a90fa862f0cb412a835685cb0b9467342fb89fa0322162c2091f2d09d67c282111f2d096612c8275048609047fe4259a22a3fe412c912284eb3fd41089118811f023c13a901085870d64161427d8c124dd446f84de830b0cdc13e4103890206140814231873a0e6c1bf422ba1f243fc1218fee83d71994852847682bf4b6c18f865080ab1de40cd801f86720bec187805b07fa057c02a85332c2a044ca75801e80ab53ac02d804d061e057c02a831707da5854089801f8f561e9400f81ab03ca1f3c1fd850e80ab08143cb85f900b61fdc0b8857d04d20d4c1ea80550986044c35a860d0632100c364922d0d3616940f5415f840a016c026817100360fec15e85dd067a0e8417683531e2a43b49df86f1046208ac44a906d058a138c45a885b130e2204722811302be11d4168415fa89657343a5815f020d0cf628e94c904d10af615e85ae8673016c17d804d033613ec2e283fd062e135217dc19b0fee0bec1379615299202142d842fb861e086c02d83fd05f50cd6316810a865f05cc48e41d9ad3e076218ed10721f208cc87e431783620bb2183d62f07be0e7c2a34305a31658720d3c0d9034d0c0e02f895a85ff060406141c181be086c0e042fd82de0de417f42fb877a20247f24141828213ea17bc07124d90bb617590ae813f060404f42eb8c56016c31892e721550b9667e8e650a360f7402f42e186b61b24105808f1ff90b6e848911f0aee44ba16cc19300350b5e18e80ec85ab5854004415d85ce55f40ae42d389860fb41708488859f1bc40ce82090ead0b2e085855d01910b0e1cd888c858319c49cb42b3a762103c34f8026855b08241ab42ab877a0acc82442a78bc2145200bc469002d09fe235801684eb1adc00b425988be005a12ac513002d092e28f80168487117400b424188b6005a11dc457002d08e622a8016846b114c00b423388a2005a109c44f002d0846230801684171ae400b42098d66005a0fac635062507462f881d082d31d640b4414b829607d20dac04f086215541e7419f833e06d2093c127028605f42d6833c840f168c08541df8ce62ca20b0c21b075e0f641cb408d811a005a061c1df02c2030a0a6c14d089503f616d80fd1f8e406a0fec359177507be0a28fcc821b005c2048367013604320f5c541269e175a0f4c111234e10220efc89f018507463d29264839f1aa434e80c883974d9419940ed81da127c00b419d8a22005a0b1c32f03564f620b0c16102c63f2a0c2c4b9219505e692684790861052e2f5805a82830c5c2df4139878e1d7a094c021014104461ad82c081fb03f407d8fc2821b17fc7fb8ff508ae444a047c08f002d042e24e82d5002d040e2409031096a40ca064c49904aa005a05ad49b002d016e012801b8336065c00d805b06ba090400d805b06ba065c1db81710a9e04dc176409189a6224a044c5810b6a15fa02dc2ab2992176a00dc01b0335015630187bb1311006e02a8089040a065c2b8817110320df400d810100b623742f088310b6d016e1c680550b9625d48bf82ab032e02241028819003604042b8837d074a181c1e8817108ea06742db80170bc2131202ac089040a01540cb805b010e148202dc2270ae20224102881906fa1e7c1558055032e0d4c14e83b12c2a04041c681b107f6574c45d897505a63cc408f85f30b6e56b42bc805a81131d1c05a819700aa0aac40f83d5011255dc042c2852c7a17cc0b881010b1e150423283430c1a12b416485a1010a08e2044c57106a60ff416583fb05d5016e00b809b089900f61db83f2806f00d4048403387e20fd41cb40178066005c0ca40338066206c02d803d0066005c01b80c9074656447b0812706a616cc2f181791bce02bc085823519e60ebc0448d3907b20a6410d8591286a095c0d78243055a0b3c45d88c1041e21c419a81030826182490485ba8113042c01e8017006e0324ac880890065042e01e8017006e0324ac88bca8193016c5cd8017006e00f402d8d75128a00cc05c8ccd103a35cc6bb95352b7e) (q (ReplayFast.packedGroup 6 0x2d6b62801a813f00e40ab87d505b5021600d8817010a54c4126408580360214085852d013d00be00d8073003e0d8440b8227016a02dc141846f084e0c247e9846506c20b1c01c81570faa061401791290d12437a05bc01b016a01cc00f8361058e089c05b86830c721a6c35284430072055c2d4802f818609c48948fd30c020cdc32f90951ffe437c0a4802e816f006c40b82f1016d00860108145212902de00d80b7042a02d205bc01b0b5202d600d8073003e0d84163809d102e027c05a82f504b218a489482ad011a3fea05ac01b013e0d84163869b0c5a096204fc01b077658f40bc40838c52006a03dc7430d5501ce00d809f038a0f6c0b8821b0f66205c1dd85ed010602d4b5c858b01a24edc03d807307060a5c127818b061e18b416540b5813e007c0e2817104360f6c1dd84e12c7a0a140e6801b102e086c97c80b48107006c2f68ed50036027c40b801f077607140b8821b07b6138414281cd010602d61c382aa8107020c00d809f003e0d9c19981c502e2086c1ed83bb09c25ae406880b5129a0a5c310862b0cb64dea05ac01b07765ae431582fe813f0f6c04f816a816718ac00d40b196c614945af40ab84aa043c011409f8e7e14fa042c49b0169020e00f92f88103481c00d407f803618ac02a4059843649548e04055866a006a026c0b70035007e0c9801b803e006a021c145211500de17684f303e607fc7ef402586120fe4076401f832e0154012819b00b203bc01b81b10c62013400f83fd2c2a00241fd8fe71e2e026c21e858f008620f42d28315095a04d40014037804a066c02a83fd006d0186a1d92310a0901560cd83fb00a9016e2d2854102bd015602c819b00aa00943188197003e021c0a0804d07fa03ac7f3953d209d01560cd80590e8e098401282bd032e59bc02d82af074a013402a814300c221a40b6406182861ff43f8802503360ff4132814107b2083a02dc19b00b21d1c1308025057a0ff42d585990bc223744ba91832592097c2d84059832e066c00f881e80ab0d4c1a485ae809b064c026805b0116007c004814509ba12241c283ec809b01342d2808c809b023402c80550326020400f83fd004a01fc21e80832c8e15640308267009a05440734083810e207a03fc01f0326022c244802509ba023402c805500fe03941d880f501e60fb4a7188812316021401a814f01060662042c5d911b9020e0c380d32c56523a03fc193011a022c00f84d5000e0b4c1d340758102598a030c3d7076205c40c08541107a4b6ca9383250f9e09740ad839680b302041fe83fb00b20604b3140598102546202ac08107fa015402c81812a3101660c9808d004a007c021405583260234012801f00aa0134ab58549052a4b6a026c3fd0099015604682f3107901360409660806f0ec417685f30af1007e2fc87f702e2206c02d806107fa007c13183d900aa2024026871502c2086c07a80f3006e0dbc06881c5057e046c08b81f703560a3ca81869d27da13ac21c81132c2a0fb201bc5f9006d013640d805b0c620184026806b0082024a026c81b003e098c02a880907fa0fec878805b009a0bb436f83d900c2039440c82050fee05c47f3807505120a048778033064208b402c81b1011604fc8a787292bfa1cb426184dd0f6e22a41d080b3033d01d61768669219e13cc0d884dd05ba552c394879b0e5a12c200fc3fd10362064102805b00ea202400f807f009a0bb4a9a81b080ff206c40c820500c2049402d807f0a320ec41fe80751012554c03987f70c62020c11684e7028a163a03ac5f9076201d4407407f85a254d41ba40759036016c40c8205010a0184b238631013e01fc0558075017a01cc1fd871507fa206c02d88190fee05c405886c9017e00cc246824501d102f62ac80bc81571fdc07b80ab0ab502f69148439017901fe042809f1036016c40c82050c620fec38a8061024a591c1fe85f90fee0ec40b88f4b00fe061c954836f048a01d401980b103a602f61f6953509a902c617881cb057101feb238f4b02261fdc0b8818101d213c427384ed0aca154403f936505b5027ea9e8060810b0184b2383fd1036016c3fb83fb010a01ac07b80ab0ab6163c7a58631028a4222042c3fb00c2591c2ac83fd1036206402d85f90fee05c404292a701e218c429a80e909e2139c276855b0b1e175c2a88f4b0a861f4416d408587fa05c423a814a80c3206c40c8061003e03ac40d805b07fa0fec318904e80c3018440d85fd07d9018640d805b1032081404f8631024a1b7c3fb953507fa021404580b100c20dd4b0a86b50a32044c18c87570d9207844aa40b187fa02c41b184c909063f9c3a19520810b206c04280b109921c9c1aa92dc816353242d840858fee5854042409f9036016c02686df10320ff4176818f099a18c405e83fb28860b3404f80af04d208bc770848f092202c205ec81b07fa016c2be857b017a0fec11295d10c3a13720c7c3fd0297206c02d804d05da044cb0a81b0821f067418b406982e60042031c4bf05160b9202fc2751c99008e5eb805f17aa008ca648bac804708a45ce802317760b640878b5080bf008c5dd881b0035008e1ee81fd17ae008c5a8839d07ba006c02f94a4804708a45ce801b02e20d645eb94c9175a08c45ea87f700c62344a52839b16f6205c8d3835700462e32031c229173a0d645eb823117aa) (ReplayFast.packedGroup 6 0x13405684370842000402680ad0d0e043404280d70166017c04b8475085a1514968801102860fdc05193c10ee24dfa06bc0b3021a013405686870193072488340ad809a0434042938b05ee02b40868164815b01fc9a4804d82f2013403f93c901590136059816b27e604340bc810b0eba19c434b804d0d89030e0198194815b05ac086808527164fb4064402d821a02b403e80c3062602b435480db005a01160ad8423000100b6056804500fa036c76e842501ae00b404b810d018602b4a1d807d032a06dc08a81ca808b231c056402d815a01f406d8edd008a00b421c40d7815a01f406d8edd008a00b4061943b094a021423780d70a9a068206dc0ad010a043403e8045271602cc93680ec81af05fc175402d815a00b40de406b80d60bb40ff82011fe1030e056943b00fa04340698855235609e49fc406b80d60bb2056c16b047e05e2035d5d51fcd014e1ac8458807f035c6c940338146007c01f964901b6012c0b2803f003e592408b90a101be043c05180db009607c4056806b037e014c10d92ff0cda0b7c1fd80b300660c8406140ad81a64dac05680c880d705a417d403f803e046c095819900d600fc9548743039d066609584fd023613640b0c0b30283125c0a0412b8236129406981790996045c0958161268e046c26c8179003e034c25284cb025600fc0b2c0b301d90586087816482570f6403b8245049e48240e7411b894a007c069807f0256012c08d84cb003e04ac03f804b02364aa403584fd0166042c25182c08237014c48f819902c2046c04b41cf87b20ebc06a925704f656d40cc41cda7ee0d4400441cbacc20884b3141c99fde084487f41c581ca05aa0dec07f0c5e02020d0cf1902d60a240bc419fa2ae18dc8aa413184b64efc09840d9a1fe40b407d9052814b0364052419daa5a37520bacbed168d053608781948297150c3c4819e80570ebc14c821b04ae00ac2c886df07b246bc02340e381c60c7a098c10305c9038e071821304863faa071cfe9047643d203fc085021a4ef2022c69b021a129499d843726a500a61b3829306c9003e30d8018801b01dc0a6400b801601fc3b486c88017034c07880b701661b7c0008175001a2024098800b00e2011422592d10b0e1dc425e802901c60c749ec400b82623c6400688090cea05d406980f1016e02cc000805f01da42d492689510aa648cc005920d217a13d43b8800f20320bf4869836882630034404867502ea03c405b80b3012a017c0768633249a03e41a181170e4603de2c58194812b034c07880b30129038e2eb94bd034212b4098400d82ea02dc059800d0c7219dc07680710296112a007c8910e461b54a7a400d801e1dc43ad811d02ea03c405b80b3001a01c407b941501c503de0ce8f1881c702cc05b80f102ea003c08e875b0ee20034022819d016e02cc038811d01e2112c30c80e327b215a2071d53b01c606f2006c0ed216a49344a8863b033a003400593d91e32112c30c80f7037b05bc1bc853e801f05d406980b70166026c0768633249a06749d6800f00164b4428380ab1e9641fa0bac69b267d01fe05b80b3035a011403f4141846a050480282132015050611a823b048644d209dc5c12ced029600c813b0545018e12d806280d305040ba8069014905d60428175237d03e60a080f8837715040d041b1a242445c1218ffa81f303c407c41ad835a44e489a8239228106b60d69147046645420d6c2130482453200dc26f003506ae19c801a83530acc00d41a1a762006a0c6c18d0035067e207801a833b184c00d419ba50e006a0cbc6110035025e04b801a825704ac00d41938352006a099c1330035063e0d0801a83170ba400d4187928e006a0c2c41b003505e61c4801a82d716f400d415f8b92006a0a7c58d0035052e277801a82873a8c00d41418c12006a09fc5a9003504962d3801a823b205c00d4117903a006a087c81b00350436294801a81e3189400d40e78c46006a069c621003502fe2f6801a813b17ac00d40858bd2006a03cc01b094a182c2f4842b037501be00d860b035606b428b403b80762f0a02cc01b0a5217a43898536805f006c2f6817104360eec00f802f00b201bcaca80792d724dc42c580d1010a0f6c15d83970b9e0474204801b0c563d12042c01b264e0d7c0ab863905fe18a40e785a9086101e60378415006901be00d806f003e00bc0f182c706be01f402c809f0abe16a4042406f803600bc0378079003e078c1af83bb2d7218ac04c4059803600bc00f83bb0bda0164b5c93710b164e3c04e80bf03c601e41af80990b4e18a418d810c817f006c04e80d10c4e1524993827d0d3a18a4103409da6ea01f43134059803600bc02c807d00f2150430b4059825e00bc00f83bb02e2034402c8277003602fc04e83210cb101661dd813500b1027610d87b3013a0e5a05fc21b0d4e4c9c1ed832906461ecc04ec02b02de208204cd2f9018501ce296801a805f01cc00f83610166027410d802f053602fcb31801b00e602648fc40bf8776030c05b802525f250fa017c01f005e208205bc62d0035027600d802f003e0eec2f6959501322082017c02f00e602dc04e40bd8b46006a05bc01b0c12010404d80930b4e196a04ec01b0082007c1b082c70136024c03885a9013d00be00d862b005d0216314810c805f00bc039801f06c20b1c04e8085013d)))) (q (q (ReplayFast.packedGroup 6 0x2cc08b800d0e7e004414d800b1cee4f9c93682a902dd002e008801901de005401083cb0015008600a800d00220a6c08b802501a603bc39f94eb20d20084aa1850102824d34079934f032a4cdc21d80270801008608b800d05360064054873f01de12a40f48025086e10f436381b11f360d9a00ac015002200843b48117001a021c017836502ae02641234021801a0a6c08b873f01de00a49f1877d01da002c2208195010e10540178157043d004608b802501a60034077803700520084076803d2b7a129407980f5032a533c018844b084a108c0088079014900f60778037004203b40148025001a1cfc069803d01be08f4ae8804b02e200040cb844a807b0034aae8021006e00a408b8043087a111c026803d032901360778367081244a47fd82112241010e006955d01de00dc01080ed1e42045c08e804301ea065401e8409009900f605f803c809b00e40778367033e44a47fd90b7206a080c07f80b0808703bc01b802101da3c8408b811d001a1cfc0ca928106ce102482d80ef06ce067c8948ffb216e44ac81a865f0406015c2c14021806e00a4077800d0e7e026c239807126d2008407280da8043026c01b802908e601c49368117087a00e482a856700421dc40214021810203bc145819d1d5e0082014c00d0e7e03bc0144037822e034c077800d0e7e1da43bb804d2a8659b41a2803701e603d40ca805b028258ac074405b81de4fb478e803d06ce1024098404da6de10dc3bb80ef04561da421b807f0eee045c21e811b01de018ca1181df05ce5982012c639001a1cfc06980ef022e00943b486bd0eee1a6c04d83450282038ca8d80e903290096006873f01de0094352802982161414136809a804b045c006873f01a603bc012807b0a0207949a783650222027a012c11701a603bc006873f0d5210fc222844901360004076805f004a13dc0309233024601341b2402581a603bc02f863901da06d408e935f27b2420ca8d81950ada4a0425e40219baa0b0c67e401d8166403a006c01d001a0066b378015822e0652006c1170166003407780930eba042c27a943b003a1d943ad838101da02a408e8015032e00240538018802b0034077809301a61d7408584f5287600743b2875b070202a402d811d2bee1104004801903b60d9c91581950bae1e3c00a81190051005619e81591e26070c33c80d0801b04740498015022e02cc0648009003200341b281110faa055c0f7808b00410036049801d002a045c077805b03da02cc069811d0192002400c8195001a01dc220922b01b24f641a0856d0ac21ea40fd400d877603bc1b3800d01ce009496140e78492576c86a400d81de24fc00640d9803a06541dd80ef0126495c4b792a9287e036409b802480ef03bc282810b0ab21afc3bb807703f604dc0a591868193034c077843d06ee536c966815112e10066b0a8cbb0df6324200ac0b301de005402d801d01a61b1c99b8777001619cc337825b2d92132a00ac09301de0064059943b022e007408e809301a603bc02f80ed216a0004071867b019203c40ca83bb01ce4be409b8555025e00541b38409217a004407e8fd3088e02c400440e781a64eb426592c2819303bc0278559210603da02dc01d012603bc31c873b0192016c08b80b301da038e078843106f603da064c09301de1af421f801880b71a6c28285592742058200ec11d012603bc00e873b022e0a8402d88910c321df428286bd0ab24e84071405b803a045c150873b0126034c07783450d3610fc064401d822e047404982a101ce03c40598195022a03a4ae8801d25f2046cb3096630a82054c02d951f06cd03a605980ef25020d9c0e38409277e03a40d1411baba2007497c81552cc1045607780d301660654a67800b0ed21d6cafb810b01da08f422086772502056cac083670aca01842ab40e78542034c07781d908ea131c0d340d9a586057c1b3821c812702cc08b80930d0e026c220926d26d203bc23f82d72a7a03640ca922b0b16057c150840906ce09a206cc09b01261a1c220926d010203bc9b4953d01b2036e84193d90ad5036601180ef0eb60a2a049d53d01de026c04980d7023a002482a819b0a0a48ecaa186d924b2125408b8765032a036406d813701620d9c184812081b706a40fc40d981de14143b281172476035c08e81cd01b24dec97c814a8127415404d80ef00da159c049843d024a086206bc1252b65029e85a8fe28097174c2ea85cd09ae007402580a6815b573465c40a3817a02341048095071d01f61ea819280f31fe42a5809680d702cc845406182aa03c41974037854a3c840a0402daca63d9200cc0b30215003603580370d3a01e4030801900fa4dd41ed802d01ce11ec91a90c5285e0004198800d2b3d00b603c803700d6018400c937507b602b421b807d022e1da40168195010e028a056c0f32919028e05f80a308120ad4a6c803c814706c4098843d01ba0b9c17f4019806e01ac03c80610ed253ac08b869d0a0a03d49838287050207d40598141032a19c400c84e10306598a03cc03700d608fc39f943b2a8501de1b395d9006d01361ed8028808b043402680ad0d0e10dc05180770882050c06b8079008a032605980c880f319dc1864045815a01340518449008a01dc0a184370d0e00b4086808526fe5b3c7728fd300f24ee206bc10d01a6131c059805e8147) (q (ReplayFast.packedGroup 6 0x174039802b017240fc05e807f00c5005e009802b1c22024c67e400b802e01dc00e8419001600ae03e82d4801700cc03b800b005641646a28d7f01160f441fd83fd036622047228189099e0022019c02b20b205dcadf840d00c900ae03b800b02ee00ac02182d51c2100ae0098d43012e3842005c07300ee05dc044800b005600cc0048125087a00f4054807f21420ff481540338c0a5854031809f1ab100ae00585e300e601dc0bb829907b2010c004814502fa00fc015804706ba00cc0e04043853202941ec821b075e01cc21e804300b60a340708321072d010e14c821b075e07c401980b104ba018201ec07d00dd002e03b8099013a21cc43b9183247a00f4005800903c201342678042809b05dc03a80ad020a00ac072859b00b5010e0b3803b009a0d4c02c872480170514060800a807b45fc8c1803d0012582cb448068807b460c039812503c210f405480e500d20f440c4813d0169007600b8419015601dc046801d013602ec14c8025010608241058013008600f40458050817702ec00e40838106405205dc09b011a06aa00ec08d0156026c00e407782ee053200bc419008a031402680bb00ee061447a810d02ee023405f8209002e09fc219841102d6030c04040bb818a01140878cba8063129408684c1080e030c06a8031017503160c39615022601f40028045021e00f2056c03b024e01d2032cd7f184a027401d4055895a12ac9728055084e006c03d85fb005e019406e853c81471fdc00d407b92e201ea005c00b01590016002800b014501e600580788157002c05540c187720012028c051000902fe1258004811b023400240bd89b6001205dc00b026502e600580c080f7002c03d40b181a64daa054c00b0b85029e07e8004814b075400240a18322001204fc4a700090276ab68004813355440024097aa6a0012049d0c90009024605c8004811703ac002408981760012043c0fb000901fe28c800480eb002c6e0407180163782037c00b1c4501a60058d5680cf041c002406580161c7a030c00b0e350176005872080b3022c002405781fe0012025c00b009500ee00581b88047002c68540218016343200cc00b1899004e005832c801f05c40094005801e5854050807d001600141ab80ab041202cc3648010801f002c002802306ae003c0878beb0dda007c1fd83fd01662d64475893b20b20ffc057805d12f62e9c08f88a304a22dbc0d786b506b601d4106400f801e2f0a009d1a7005d003e059800f00a60282007c0d30032150400784450b2e1f3c5db80130041003e007802187ba006e0058820801f0f740ca80d307ba006c3fb854101e205c41df85d7001e10d4ae4400f8016150436a8057266a003a00dc019176e004e005800500320d641ee802306ae004c00d8b4d0bf62e6200cc3dd003200e4010803b05f20d64284800b0a8202f41ab85fb06c200bc043882512e201ea01dc00b03460d5c002802307860d6474c88d710820b3c1ee80190072008417c85090bf60d84069800b0fee02742a081710bae0efc002802300e60184256832b104a0194972871f01ba572429c81028043002c002835700460244a648bea8033008400583c306ae00ec02c87c1000a052419d835900462124185836b034a0ac40eb823711a2235410b883f09f200643f54059801600141ac8357054e008a01dc00b000a05243e083c306b20d5c011833b054e002c0a487c107860d641ab803b07c2234446a88c3121e20fc424830b011213e41a387eb0562031435781dc80770f0c1b588490043231446a917080331abc139400d8016148c9588070800b002c059800d07ba0d5c4108019000a1c4c010400581a61fdc08684a5010a01fc0028197021248cc187818c800b002c7c280050e9e1b247cb4021801600341ee88210fee0084a6780968043002c069800d07ba02cc41087191012203400c87f7021a12942e8854302c600842b28951278d008604080670add0066005810d094a130402c84a308420064010880903a215bc03381628063034c086935f0e861d042528503010a11040678313006201bc13d842300fd00360068069007605ec050403b801a01a45e1807d001a01a4000803a80d3024c050961500d1024e059800b00d20d5c005807d0d920b1423a408780160824049406980d2043c5f540698016007c5ac8069010e41645d3809506ba0b845b740698142007c5ac810f17d6416403b8ba703d60eb415a835d1d8222040e28f64801b00340348bb70692002c04383570412002c1fd80b301271b248944087821e007c5f58b5900ef04fc0a34069801a2f0a01dd4cf0efd003600694cf001a01a4000846d001a00ea034c00d00fa00ec050400d801a01a403b8179016604ea03bc00d021a10f422380010a821b4c1fe831280d34b9403b843d088e164c000806880ef4b940bc816b12e255ac03b8549006200044c1873280ab002c05e925f0d920152006c12900190086078802080f701cc1934079817a03e2034c08500d101de042829080e312540d64063821e187a030c0f10685017e09f833e80b701cc06b405781e2525a026c00b1971012e0808c448087002c634403d801632da01bc00b17f100c60b98078805302f40dd4027817e162a012c00b0d91008609f812c80331c642034015816e41fa008c0b722a10036089814507fa055c3ea908c8017) (ReplayFast.packedGroup 4 0x1e0ca83fd0166310c03f90fe800b002c0008005029a01f40ca8073189e001c62183fd00fe1bb4052807922050016002800a802302fc10480b30021002e000800b0026006403e808d006e026c01280450416020c05590108027012cb0a80188017007c0b8800b0072004c1ac801500e610f409280a3000e0cac0cb883d095a000c0148429002d000e97c8137026a00d4001964b00da029a00bc2c900a9005600f808d00260d6400a8139073200ec09b8016802b02340098359078e002c01c8171023e005c01d962f11aa48f40b6813d08ea02cc05580950029005e0af80af011a004c1ac800b007205c41f488d710c2019c23a80aa8027002c01c817100e201f40468475016e02cc0558095201d002eb0a805300e100060058177002e06540098177003a000410480bf021a0234012903d0ae64042000c1770026043c00e8085000200240c696150dbe23ac03740018002129408683fd03b2065a00ec0130122007405f8020803b00740098091004300840c3810f0045007600980af01021044104801d011a09fa00ec09111e623d40a78185021e343a009c17701be02ac046801d0112004c1048175004a026c041808e803b02ac05980b72075005e00580770832005c2529215002e05dc003800902ba0ff40a2806a802f005c044817701be))) (q (ReplayFast.packedGroup 3 0x4fc0a2857500e600441dd92c3019600240ab800f018e3754697807f01164172004c14500110046004801f009214d400d400d803e02cc97c9099010e4072004c01f0166375403f90988007040403e81e7003e006c006800900060d4c2fd8d6a8013007c004801a801b007c00d8359000600260048041004e013c0c54009803e006c05181250ab620f42fd84ad005e0b2403d4003803e028c039855b107a0cac25680030725001e03984a300be130409f80cd088200340bc40058012002a000c00b000200140038009804a0042003c073029a00ac0048145000e004c0ca83fd0061004e0398007032a0ff4035815d0981) (q (ReplayFast.packedGroup 1 0xe00180532c2a05142ba8073027e007c0048137025e4be40079099001a407403f80571aca0d4c016400fa5f23cd47a580a100fe3752004c01f0146) (ReplayFast.packedGroup 0 0x2c000800500060d3425184c10842001c4048181031d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40423 : (runProg 6 (evenMask 217) (s40423,get4 s40423 0) p40423).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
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
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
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
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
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
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4291 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4429 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4477 := (m.poolC true [26, 37] [16] 0 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4489 := (m.poolC true [26, 42] [16] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4685 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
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
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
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
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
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
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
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
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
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
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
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
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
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
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h15 h24 h44 h60 h64 h72 h76 h79 h80 h84 h103 h106 h124 h127 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have good : Claims4 f s40423 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3180 u64 64),Z6839,(R u1 Z3 1)⟩,⟨Z1004,(R Z4266 u84 84),Z1004,Z1004⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5091,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u45 (R u15 Z2386 15) 45),Z5803,(R u45 (R u15 Z2386 15) 45),(R u45 (R u15 Z2386 15) 45)⟩⟩,⟨⟨Z141,Z3462,Z7285,Z141⟩,⟨Z1186,Z4450,Z1186,Z1186⟩,⟨Z1855,(R Z5354 u84 84),Z1855,Z1855⟩,⟨Z2574,(R Z6122 u24 24),Z2574,Z2574⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3674,(R Z7661 u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1376,Z4608,Z1376,Z1376⟩,⟨(R u103 Z2024 103),Z5495,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨Z2764,(R Z6422 u44 44),Z2764,Z2764⟩⟩,⟨⟨(R u80 Z708 80),Z3879,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u93 Z1488 93),(R Z4809 u72 72),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R Z2214 u44 44),Z5638,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u49 Z2895 49),Z6592,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u128 (R (R Z3312 u124 124) u127 127) 128),Z6951,(R u65 Z30 65)⟩,⟨(R u93 Z1082 93),(R Z4306 u84 84),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u106 Z1749 106),Z5121,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u128 (R u80 Z2471 80) 128),(R Z5868 u127 127),(R u128 (R u80 Z2471 80) 128),(R u128 (R u80 Z2471 80) 128)⟩⟩,⟨⟨(R u1 Z206 1),Z3508,(R Z7489 u24 24),(R u1 Z206 1)⟩,⟨(R (R Z1248 u72 72) u84 84),Z4495,(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨Z1871,(R Z5385 u84 84),Z1871,Z1871⟩,⟨(R u113 Z2613 113),(R Z6208 u44 44),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u12 Z460 12),Z3756,(R Z7705 u44 44),(R u12 Z460 12)⟩,⟨Z1400,(R Z4690 u127 127),Z1400,Z1400⟩,⟨Z2050,Z5527,Z2050,Z2050⟩,⟨Z2784,(R Z6462 u24 24),Z2784,Z2784⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4000 u72 72),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1505 29),(R Z4833 u72 72),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2241,Z5668,Z2241,Z2241⟩,⟨Z2964,(R Z6640 u44 44),Z2964,Z2964⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3335,(R Z7017 u44 44),(R u65 Z63 65)⟩,⟨Z1127,Z4347,Z1127,Z1127⟩,⟨(R u103 Z1798 103),Z5161,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2510 113),Z5990,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z267,Z3569,Z7540,Z267⟩,⟨Z1304,Z4534,Z1304,Z1304⟩,⟨Z1946,Z5422,Z1946,Z1946⟩,⟨(R Z2675 u124 124),Z6274,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R u15 (R u12 Z517 12) 15),Z3799,(R Z7748 u44 44),(R u15 (R u12 Z517 12) 15)⟩,⟨(R u12 Z1419 12),(R Z4730 u127 127),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u109 (R u106 Z2110 106) 109),Z5555,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨(R u103 Z2829 103),Z6504,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z926,(R Z4032 u72 72),Z926,Z926⟩,⟨Z1553,(R Z4855 u72 72),Z1553,Z1553⟩,⟨(R u109 Z2316 109),(R Z5704 u127 127),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u60 Z3009 60),(R Z6719 u24 24),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3395,Z7165,(R u1 Z100 1)⟩,⟨Z1147,Z4400,Z1147,Z1147⟩,⟨Z1837,(R Z5330 u84 84),Z1837,Z1837⟩,⟨(R u49 Z2527 49),Z6046,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z298,Z3633,Z7597,Z298⟩,⟨Z1345,Z4572,Z1345,Z1345⟩,⟨Z1975,Z5450,Z1975,Z1975⟩,⟨Z2736,(R Z6374 u44 44),Z2736,Z2736⟩⟩,⟨⟨(R u12 Z568 12),Z3842,(R Z7821 u44 44),(R u12 Z568 12)⟩,⟨(R (R Z1462 u76 76) u124 124),(R (R Z4787 u72 72) u84 84),(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R u106 Z2178 106),Z5594,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨Z2873,Z6546,Z2873,Z2873⟩⟩,⟨⟨Z962,Z4156,Z962,Z962⟩,⟨(R (R Z1628 u24 24) u64 64),(R Z4894 u72 72),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u45 Z2337 45),(R Z5749 u127 127),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u60 Z3061 60),Z6807,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u128 Z3195 128),Z6848,(R u1 Z18 1)⟩,⟨(R Z1011 u24 24),(R Z4276 u84 84),(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5097,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u109 Z2409 109),Z5809,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R u12 Z155 12),Z3467,(R Z7332 u24 24),(R u12 Z155 12)⟩,⟨Z1193,Z4456,Z1193,Z1193⟩,⟨Z1859,(R Z5361 u84 84),Z1859,Z1859⟩,⟨(R u49 Z2579 49),Z6148,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z406,Z3690,(R (R Z7668 u24 24) u44 44),Z406⟩,⟨Z1383,(R Z4619 u127 127),Z1383,Z1383⟩,⟨(R u103 Z2028 103),(R Z5502 u127 127),(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨Z2772,Z6430,Z2772,Z2772⟩⟩,⟨⟨(R (R u15 (R Z745 u13 13) 15) u16 16),Z3883,(R (R u15 (R Z745 u13 13) 15) u16 16),(R (R u15 (R Z745 u13 13) 15) u16 16)⟩,⟨(R u93 Z1492 93),(R Z4814 u72 72),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2221,Z5643,Z2221,Z2221⟩,⟨(R u113 Z2921 113),Z6606,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨Z35,(R u128 (R Z3316 u124 124) 128),(R Z6971 u24 24),Z35⟩,⟨Z1101,Z4314,Z1101,Z1101⟩,⟨(R u106 Z1753 106),Z5132,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u80 Z2479 80),Z5960,(R u80 Z2479 80),(R u80 Z2479 80)⟩⟩,⟨⟨(R u65 Z232 65),Z3527,Z7495,(R u65 Z232 65)⟩,⟨(R (R Z1252 u72 72) u84 84),Z4506,(R (R Z1252 u72 72) u84 84),(R (R Z1252 u72 72) u84 84)⟩,⟨(R u109 Z1906 109),(R Z5403 u84 84),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2617 113),Z6216,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z476,Z3761,(R Z7712 u44 44),Z476⟩,⟨Z1404,Z4696,Z1404,Z1404⟩,⟨(R u103 Z2058 103),Z5532,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨Z2789,(R Z6470 u24 24),Z2789,Z2789⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4009 u72 72),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1509 29),(R Z4838 u72 72),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u106 Z2279 106),Z5675,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨(R u106 Z2982 106),Z6656,(R u106 Z2982 106),(R u106 Z2982 106)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3351,(R Z7083 u24 24),(R u65 Z67 65)⟩,⟨Z1133,Z4362,Z1133,Z1133⟩,⟨(R u103 Z1810 103),(R Z5182 u127 127),(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u113 Z2514 113),Z5998,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z272,Z3591,Z7544,Z272⟩,⟨Z1322,Z4546,Z1322,Z1322⟩,⟨Z1950,Z5429,Z1950,Z1950⟩,⟨(R (R Z2679 u84 84) u124 124),Z6286,(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩⟩,⟨⟨(R u12 Z522 12),Z3818,Z7770,(R u12 Z522 12)⟩,⟨(R u60 (R u12 Z1423 12) 60),(R Z4753 u72 72),(R u60 (R u12 Z1423 12) 60),(R u60 (R u12 Z1423 12) 60)⟩,⟨(R u109 Z2122 109),Z5573,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2841,Z6512,Z2841,Z2841⟩⟩,⟨⟨(R Z931 u84 84),(R Z4043 u72 72),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u29 Z1557 29),(R Z4864 u72 72),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2320 109),Z5712,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3018,Z6756,Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3432,Z7207,(R u1 Z104 1)⟩,⟨Z1165,Z4414,Z1165,Z1165⟩,⟨(R Z1843 u44 44),(R Z5336 u84 84),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u49 Z2531 49),Z6060,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u15 Z305 15),Z3642,(R (R Z7636 u24 24) u44 44),(R u15 Z305 15)⟩,⟨Z1350,Z4584,Z1350,Z1350⟩,⟨(R u103 Z2008 103),Z5458,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨Z2744,Z6382,Z2744,Z2744⟩⟩,⟨⟨(R (R (R u12 Z587 12) u16 16) u44 44),Z3858,Z7844,(R (R (R u12 Z587 12) u16 16) u44 44)⟩,⟨(R u29 Z1468 29),(R (R Z4793 u72 72) u84 84),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u106 Z2183 106),Z5604,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u128 Z2877 128),Z6556,(R u128 Z2877 128),(R u128 Z2877 128)⟩⟩,⟨⟨(R Z983 u84 84),Z4172,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R Z4900 u72 72) u127 127),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u109 Z2357 109),(R Z5760 u127 127),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R (R u60 (R Z3075 u44 44) 60) u64 64),(R Z6819 u24 24),(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3232 u64 64),Z6857,(R u65 Z22 65)⟩,⟨(R u29 Z1044 29),(R Z4290 u84 84),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1712,Z5105,Z1712,Z1712⟩,⟨(R (R Z2456 u44 44) u64 64),(R Z5816 u127 127),(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩⟩,⟨⟨Z164,Z3495,(R Z7346 u44 44),Z164⟩,⟨Z1197,Z4470,Z1197,Z1197⟩,⟨Z1863,(R (R Z5372 u84 84) u127 127),Z1863,Z1863⟩,⟨(R u49 Z2589 49),Z6184,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3718,(R Z7680 u24 24),(R u65 Z434 65)⟩,⟨Z1389,Z4676,Z1389,Z1389⟩,⟨Z2042,Z5510,Z2042,Z2042⟩,⟨Z2776,Z6444,Z2776,Z2776⟩⟩,⟨⟨(R u15 (R Z750 u13 13) 15),Z3938,(R u15 (R Z750 u13 13) 15),(R u15 (R Z750 u13 13) 15)⟩,⟨(R u93 Z1496 93),(R Z4821 u72 72),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2225,(R Z5649 u127 127),Z2225,Z2225⟩,⟨(R u113 Z2934 113),Z6616,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3320,Z6982,(R u1 Z39 1)⟩,⟨Z1114,Z4322,Z1114,Z1114⟩,⟨Z1761,Z5142,Z1761,Z1761⟩,⟨(R u49 Z2491 49),Z5974,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z249,Z3540,(R Z7506 u24 24),Z249⟩,⟨(R u29 Z1267 29),Z4515,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z1927,(R Z5408 u84 84),Z1927,Z1927⟩,⟨(R u60 Z2643 60),(R Z6248 u24 24),(R u60 Z2643 60),(R u60 Z2643 60)⟩⟩,⟨⟨(R u106 Z495 106),Z3765,Z7725,(R u106 Z495 106)⟩,⟨Z1409,(R Z4706 u127 127),Z1409,Z1409⟩,⟨(R u103 Z2064 103),Z5542,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨Z2802,(R Z6478 u24 24),Z2802,Z2802⟩⟩,⟨⟨Z894,(R Z4015 u72 72),Z894,Z894⟩,⟨(R u93 Z1529 93),(R Z4844 u72 72),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2299 45),Z5693,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u106 Z2992 106),Z6674,(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3372,(R Z7110 u24 24),(R u65 Z71 65)⟩,⟨Z1138,Z4378,Z1138,Z1138⟩,⟨Z1821,(R Z5313 u84 84),Z1821,Z1821⟩,⟨(R u113 Z2518 113),Z6006,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z290,Z3614,(R Z7570 u24 24),Z290⟩,⟨Z1329,Z4553,Z1329,Z1329⟩,⟨Z1962,Z5437,Z1962,Z1962⟩,⟨Z2705,(R Z6354 u24 24),Z2705,Z2705⟩⟩,⟨⟨Z558,Z3824,(R Z7797 u44 44),Z558⟩,⟨(R u60 Z1428 60),(R Z4759 u72 72),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u106 Z2166 106),Z5579,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R (R Z2862 u24 24) u64 64),Z6524,(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨Z936,(R (R Z4048 u72 72) u127 127),Z936,Z936⟩,⟨(R u29 (R u15 Z1567 15) 29),(R Z4871 u72 72),(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨(R u109 Z2324 109),Z5719,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R (R Z3046 u124 124) u127 127),(R Z6772 u44 44),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3437,Z7240,(R u65 Z118 65)⟩,⟨(R Z1172 u24 24),(R Z4419 u127 127),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1847,(R Z5341 u84 84),Z1847,Z1847⟩,⟨(R u113 Z2551 113),(R Z6074 u44 44),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z323 u39 39),Z3651,(R Z7640 u24 24),(R Z323 u39 39)⟩,⟨Z1356,Z4597,Z1356,Z1356⟩,⟨(R u103 Z2012 103),Z5469,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨Z2750,Z6396,Z2750,Z2750⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z3866,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1474 29),(R Z4799 u72 72),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u106 Z2187 106),Z5612,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u128 Z2881 128),(R Z6574 u44 44),(R u128 Z2881 128),(R u128 Z2881 128)⟩⟩,⟨⟨Z988,Z4184,Z988,Z988⟩,⟨(R u128 (R u80 Z1642 80) 128),(R Z5076 u84 84),(R u128 (R u80 Z1642 80) 128),(R u128 (R u80 Z1642 80) 128)⟩,⟨(R u109 (R u106 Z2361 106) 109),(R Z5778 u127 127),(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z6823 u24 24),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u128 Z3305 128),(R Z6889 u24 24),(R u65 Z26 65)⟩,⟨Z1065,(R Z4295 u84 84),Z1065,Z1065⟩,⟨(R Z1734 u42 42),Z5111,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),Z5858,(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3501,(R Z7370 u44 44),(R (R Z191 u76 76) u84 84)⟩,⟨Z1229,Z4489,Z1229,Z1229⟩,⟨Z1867,(R Z5378 u84 84),Z1867,Z1867⟩,⟨(R u113 Z2603 113),Z6194,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3724,Z7691,(R u65 Z447 65)⟩,⟨Z1393,Z4685,Z1393,Z1393⟩,⟨Z2046,Z5517,Z2046,Z2046⟩,⟨Z2780,(R Z6454 u24 24),Z2780,Z2780⟩⟩,⟨⟨(R u80 (R (R Z826 u76 76) u79 79) 80),(R Z3992 u72 72),(R u80 (R (R Z826 u76 76) u79 79) 80),(R u80 (R (R Z826 u76 76) u79 79) 80)⟩,⟨(R u29 Z1501 29),(R Z4826 u72 72),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2237,Z5659,Z2237,Z2237⟩,⟨(R u60 Z2947 60),(R Z6632 u44 44),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3327,(R Z6994 u44 44),(R u1 Z43 1)⟩,⟨(R Z1119 u24 24),Z4334,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1789,Z5153,Z1789,Z1789⟩,⟨(R u113 Z2506 113),(R Z5982 u24 24),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z261,Z3561,Z7516,Z261⟩,⟨(R u93 Z1287 93),Z4520,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1940,(R (R Z5414 u84 84) u127 127),Z1940,Z1940⟩,⟨(R u60 Z2648 60),Z6264,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R u106 Z505 106),Z3773,(R Z7741 u44 44),(R u106 Z505 106)⟩,⟨Z1413,Z4716,Z1413,Z1413⟩,⟨Z2073,Z5549,Z2073,Z2073⟩,⟨Z2817,(R Z6486 u24 24),Z2817,Z2817⟩⟩,⟨⟨Z902,(R Z4027 u72 72),Z902,Z902⟩,⟨(R u93 Z1533 93),(R Z4849 u72 72),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 (R Z2312 u13 13) 45),Z5698,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨(R u60 Z3004 60),Z6684,(R u60 Z3004 60),(R u60 Z3004 60)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3385,Z7120,(R u1 Z90 1)⟩,⟨Z1143,Z4388,Z1143,Z1143⟩,⟨Z1828,(R Z5322 u84 84),Z1828,Z1828⟩,⟨(R u49 Z2523 49),Z6016,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R Z294 u72 72),Z3618,(R Z7576 u24 24),(R Z294 u72 72)⟩,⟨Z1341,Z4565,Z1341,Z1341⟩,⟨Z1969,(R Z5442 u127 127),Z1969,Z1969⟩,⟨(R u113 Z2719 113),Z6362,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z562 u76 76),Z3828,Z7803,(R Z562 u76 76)⟩,⟨(R u60 (R u12 Z1432 12) 60),(R (R Z4767 u72 72) u127 127),(R u60 (R u12 Z1432 12) 60),(R u60 (R u12 Z1432 12) 60)⟩,⟨(R u106 Z2174 106),(R Z5586 u127 127),(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨Z2867,Z6538,Z2867,Z2867⟩⟩,⟨⟨Z957,Z4147,Z957,Z957⟩,⟨(R u93 Z1581 93),(R Z4889 u72 72),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2329,Z5741,Z2329,Z2329⟩,⟨(R (R Z3050 u124 124) u127 127),Z6798,(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3455,(R Z7250 u44 44),(R u65 Z128 65)⟩,⟨Z1180,Z4429,Z1180,Z1180⟩,⟨Z1851,(R Z5350 u84 84),Z1851,Z1851⟩,⟨(R u113 Z2555 113),Z6084,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z354,Z3656,(R (R Z7645 u24 24) u44 44),Z354⟩,⟨Z1360,Z4603,Z1360,Z1360⟩,⟨(R u103 Z2019 103),Z5476,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2754,Z6408,Z2754,Z2754⟩⟩,⟨⟨(R (R Z692 u13 13) u16 16),Z3875,(R (R Z692 u13 13) u16 16),(R (R Z692 u13 13) u16 16)⟩,⟨(R u93 Z1484 93),(R Z4803 u72 72),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R Z2210 u44 44),Z5620,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z2885,Z6580,Z2885,Z2885⟩⟩,⟨⟨Z997,(R Z4254 u84 84),Z997,Z997⟩,⟨(R u128 Z1650 128),(R Z5084 u84 84),(R u128 Z1650 128),(R u128 Z1650 128)⟩,⟨(R u109 Z2365 109),Z5784,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6831,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z3181 u64 64),Z6840,(R u1 Z4 1)⟩,⟨Z1005,(R Z4270 u84 84),Z1005,Z1005⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5092,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u45 Z2394 45),Z5805,(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨(R u12 Z146 12),Z3463,Z7312,(R u12 Z146 12)⟩,⟨Z1187,Z4451,Z1187,Z1187⟩,⟨Z1856,(R Z5357 u84 84),Z1856,Z1856⟩,⟨Z2575,(R Z6124 u24 24),Z2575,Z2575⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z3675,(R Z7662 u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1378,Z4615,Z1378,Z1378⟩,⟨(R u103 Z2025 103),Z5497,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨Z2768,(R Z6424 u44 44),Z2768,Z2768⟩⟩,⟨⟨(R u80 Z709 80),Z3880,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u93 Z1489 93),(R Z4811 u72 72),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2217,Z5639,Z2217,Z2217⟩,⟨(R u49 Z2902 49),Z6596,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u128 (R (R Z3313 u124 124) u127 127) 128),Z6954,(R u65 Z31 65)⟩,⟨(R u93 Z1083 93),(R Z4308 u84 84),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1750,Z5123,Z1750,Z1750⟩,⟨(R u128 Z2473 128),(R Z5871 u127 127),(R u128 Z2473 128),(R u128 Z2473 128)⟩⟩,⟨⟨(R u65 Z221 65),Z3510,Z7490,(R u65 Z221 65)⟩,⟨(R Z1249 u84 84),Z4496,(R Z1249 u84 84),(R Z1249 u84 84)⟩,⟨(R u45 Z1879 45),(R Z5386 u84 84),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u113 Z2614 113),Z6210,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u12 Z462 12),Z3758,Z7706,(R u12 Z462 12)⟩,⟨Z1401,(R Z4691 u127 127),Z1401,Z1401⟩,⟨(R Z2052 u39 39),Z5528,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨Z2785,(R Z6464 u24 24),Z2785,Z2785⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4002 u72 72),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1506 29),(R Z4834 u72 72),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u106 Z2269 106),Z5670,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R Z2971 u42 42),(R Z6644 u44 44),(R Z2971 u42 42),(R Z2971 u42 42)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3337,Z7022,(R u65 Z64 65)⟩,⟨Z1128,Z4348,Z1128,Z1128⟩,⟨Z1799,(R Z5164 u127 127),Z1799,Z1799⟩,⟨(R u113 Z2511 113),Z5992,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z268,Z3572,Z7541,Z268⟩,⟨Z1307,Z4536,Z1307,Z1307⟩,⟨Z1947,Z5425,Z1947,Z1947⟩,⟨(R (R Z2676 u84 84) u124 124),Z6276,(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩⟩,⟨⟨(R u15 (R u12 Z518 12) 15),Z3800,(R Z7749 u44 44),(R u15 (R u12 Z518 12) 15)⟩,⟨(R u60 Z1420 60),(R Z4731 u127 127),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u109 (R u106 Z2115 106) 109),Z5557,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨(R u103 Z2832 103),(R Z6506 u44 44),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z927,(R Z4035 u72 72),Z927,Z927⟩,⟨(R u29 Z1554 29),(R (R Z4858 u72 72) u127 127),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2317 109),(R Z5707 u127 127),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3011,Z6720,Z3011,Z3011⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3397,Z7179,(R u1 Z101 1)⟩,⟨Z1148,Z4402,Z1148,Z1148⟩,⟨(R Z1839 u44 44),(R Z5331 u84 84),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u49 Z2528 49),Z6052,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z299 u72 72),Z3635,(R Z7612 u44 44),(R Z299 u72 72)⟩,⟨Z1347,Z4575,Z1347,Z1347⟩,⟨Z1976,(R Z5453 u127 127),Z1976,Z1976⟩,⟨Z2737,(R Z6376 u44 44),Z2737,Z2737⟩⟩,⟨⟨(R u12 Z573 12),Z3847,(R Z7825 u44 44),(R u12 Z573 12)⟩,⟨(R (R (R Z1463 u76 76) u84 84) u124 124),(R (R Z4788 u72 72) u84 84),(R (R (R Z1463 u76 76) u84 84) u124 124),(R (R (R Z1463 u76 76) u84 84) u124 124)⟩,⟨(R u106 Z2179 106),Z5598,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u128 Z2874 128),Z6548,(R u128 Z2874 128),(R u128 Z2874 128)⟩⟩,⟨⟨Z979,Z4165,Z979,Z979⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z4896 u72 72),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u45 Z2338 45),Z5756,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u60 Z3067 60),(R Z6811 u44 44),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u128 Z3196 128),(R Z6849 u44 44),(R u65 Z19 65)⟩,⟨(R Z1014 u24 24),(R Z4277 u84 84),(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5098,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z5810 u127 127),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨(R u12 Z158 12),Z3488,(R (R Z7336 u24 24) u44 44),(R u12 Z158 12)⟩,⟨Z1194,(R Z4466 u127 127),Z1194,Z1194⟩,⟨Z1860,(R (R Z5362 u84 84) u127 127),Z1860,Z1860⟩,⟨(R u49 Z2586 49),Z6150,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3691,(R (R Z7669 u24 24) u44 44),(R u1 Z408 1)⟩,⟨Z1384,(R Z4620 u127 127),Z1384,Z1384⟩,⟨(R u103 Z2029 103),Z5504,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2773,Z6432,Z2773,Z2773⟩⟩,⟨⟨(R (R u15 (R Z746 u13 13) 15) u16 16),Z3884,(R (R u15 (R Z746 u13 13) 15) u16 16),(R (R u15 (R Z746 u13 13) 15) u16 16)⟩,⟨(R u93 Z1493 93),(R Z4816 u72 72),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2222,Z5645,Z2222,Z2222⟩,⟨(R u113 Z2927 113),Z6608,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3317,(R Z6974 u24 24),(R u1 Z36 1)⟩,⟨Z1102,Z4316,Z1102,Z1102⟩,⟨(R u106 Z1755 106),Z5134,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u128 (R u80 Z2480 80) 128),Z5964,(R u128 (R u80 Z2480 80) 128),(R u128 (R u80 Z2480 80) 128)⟩⟩,⟨⟨(R u65 Z233 65),Z3528,(R Z7501 u24 24),(R u65 Z233 65)⟩,⟨(R (R Z1253 u72 72) u84 84),(R Z4510 u127 127),(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z5404 u84 84),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2626,Z6224,Z2626,Z2626⟩⟩,⟨⟨(R Z484 u42 42),Z3762,(R Z7714 u44 44),(R Z484 u42 42)⟩,⟨Z1406,Z4702,Z1406,Z1406⟩,⟨(R u103 Z2059 103),Z5536,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨Z2791,(R Z6472 u24 24),Z2791,Z2791⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4011 u72 72),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1510 29),(R Z4839 u72 72),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R (R Z2293 u76 76) u124 124),Z5676,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨(R u106 Z2989 106),Z6660,(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3352,Z7087,(R u65 Z68 65)⟩,⟨Z1134,Z4364,Z1134,Z1134⟩,⟨Z1815,Z5188,Z1815,Z1815⟩,⟨(R u113 Z2515 113),Z6000,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z281,Z3594,(R Z7546 u44 44),Z281⟩,⟨Z1323,Z4548,Z1323,Z1323⟩,⟨Z1951,(R Z5430 u127 127),Z1951,Z1951⟩,⟨(R (R Z2680 u84 84) u124 124),Z6288,(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩⟩,⟨⟨(R u15 Z524 15),Z3820,Z7771,(R u15 Z524 15)⟩,⟨(R u12 Z1425 12),(R Z4754 u72 72),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u109 Z2128 109),Z5575,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2843,Z6514,Z2843,Z2843⟩⟩,⟨⟨(R Z932 u84 84),(R Z4044 u72 72),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u29 Z1564 29),(R Z4866 u72 72),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2321 109),Z5713,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3025,(R Z6757 u44 44),Z3025,Z3025⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3433,(R Z7220 u44 44),(R u65 Z115 65)⟩,⟨Z1167,Z4416,Z1167,Z1167⟩,⟨(R Z1844 u44 44),(R Z5338 u84 84),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u49 Z2532 49),Z6064,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u15 Z308 15),Z3644,(R Z7637 u24 24),(R u15 Z308 15)⟩,⟨Z1353,(R Z4586 u127 127),Z1353,Z1353⟩,⟨(R u103 Z2009 103),Z5464,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z2746,Z6384,Z2746,Z2746⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u44 44),Z3859,Z7846,(R (R (R u12 Z588 12) u16 16) u44 44)⟩,⟨(R u29 Z1469 29),(R (R Z4794 u72 72) u84 84),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u106 Z2184 106),(R Z5607 u127 127),(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨Z2878,Z6560,Z2878,Z2878⟩⟩,⟨⟨(R Z984 u84 84),Z4175,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1637,(R (R Z4903 u72 72) u127 127),Z1637,Z1637⟩,⟨(R u109 Z2358 109),Z5774,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R (R u60 (R Z3077 u44 44) 60) u64 64),(R Z6820 u24 24),(R (R u60 (R Z3077 u44 44) 60) u64 64),(R (R u60 (R Z3077 u44 44) 60) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3234 u64 64),Z6858,(R u65 Z23 65)⟩,⟨(R u29 Z1050 29),(R Z4291 u84 84),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1724,Z5106,Z1724,Z1724⟩,⟨(R (R Z2457 u16 16) u44 44),Z5853,(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩⟩,⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z3496,Z7347,(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1198,Z4474,Z1198,Z1198⟩,⟨Z1864,(R Z5373 u84 84),Z1864,Z1864⟩,⟨(R u49 Z2590 49),(R Z6186 u24 24),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3719,Z7688,(R u65 Z440 65)⟩,⟨Z1390,Z4677,Z1390,Z1390⟩,⟨Z2043,Z5511,Z2043,Z2043⟩,⟨Z2777,(R Z6450 u24 24),Z2777,Z2777⟩⟩,⟨⟨(R u80 Z819 80),(R Z3979 u72 72),(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u93 Z1497 93),(R Z4822 u72 72),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2230,(R Z5652 u127 127),Z2230,Z2230⟩,⟨(R u113 Z2939 113),Z6620,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3321,Z6984,(R u1 Z40 1)⟩,⟨(R Z1116 u24 24),Z4326,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1765,Z5148,Z1765,Z1765⟩,⟨(R u49 Z2494 49),Z5976,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z250,Z3555,(R Z7509 u24 24),Z250⟩,⟨Z1278,Z4516,Z1278,Z1278⟩,⟨Z1931,(R Z5410 u84 84),Z1931,Z1931⟩,⟨(R u60 Z2645 60),Z6252,(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨Z502,Z3767,Z7733,Z502⟩,⟨Z1410,(R Z4707 u127 127),Z1410,Z1410⟩,⟨Z2067,Z5545,Z2067,Z2067⟩,⟨Z2809,(R Z6480 u24 24),Z2809,Z2809⟩⟩,⟨⟨Z895,(R Z4016 u72 72),Z895,Z895⟩,⟨(R u93 Z1530 93),(R Z4845 u72 72),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2300 45),Z5694,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R Z2994 u124 124),Z6676,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩⟩,⟨⟨⟨Z87,Z3373,(R (R Z7111 u24 24) u44 44),Z87⟩,⟨Z1139,Z4380,Z1139,Z1139⟩,⟨Z1822,(R Z5314 u84 84),Z1822,Z1822⟩,⟨(R u113 Z2519 113),Z6008,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z291,Z3615,(R (R Z7571 u24 24) u44 44),Z291⟩,⟨Z1333,Z4554,Z1333,Z1333⟩,⟨Z1963,Z5438,Z1963,Z1963⟩,⟨(R u113 Z2708 113),(R Z6356 u24 24),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R (R Z559 u76 76) u79 79),Z3825,(R Z7798 u44 44),(R (R Z559 u76 76) u79 79)⟩,⟨(R u60 (R u12 Z1429 12) 60),(R Z4762 u72 72),(R u60 (R u12 Z1429 12) 60),(R u60 (R u12 Z1429 12) 60)⟩,⟨(R u106 Z2170 106),(R Z5580 u127 127),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R (R Z2864 u24 24) u64 64),Z6528,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨Z941,(R Z4126 u84 84),Z941,Z941⟩,⟨(R u29 Z1568 29),(R Z4872 u72 72),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2325 109),Z5721,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R (R Z3047 u124 124) u127 127),Z6793,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3451,(R Z7241 u44 44),(R u65 Z125 65)⟩,⟨Z1175,(R Z4420 u127 127),Z1175,Z1175⟩,⟨Z1848,(R Z5342 u84 84),Z1848,Z1848⟩,⟨(R u113 Z2552 113),(R Z6076 u44 44),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u103 Z342 103),Z3652,(R Z7641 u24 24),(R u103 Z342 103)⟩,⟨Z1357,Z4599,Z1357,Z1357⟩,⟨(R u103 Z2013 103),Z5471,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2751,(R Z6402 u24 24),Z2751,Z2751⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z3868,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1476 29),(R Z4800 u72 72),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u106 Z2188 106),Z5613,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨Z2882,(R Z6575 u44 44),Z2882,Z2882⟩⟩,⟨⟨Z991,(R Z4186 u127 127),Z991,Z991⟩,⟨(R u80 Z1646 80),(R Z5078 u84 84),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u109 (R u106 Z2362 106) 109),Z5779,(R u109 (R u106 Z2362 106) 109),(R u109 (R u106 Z2362 106) 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z6826 u24 24),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u128 Z3306 128),Z6890,(R u65 Z27 65)⟩,⟨(R u93 Z1070 93),(R Z4296 u84 84),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1735,Z5113,Z1735,Z1735⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),(R Z5859 u127 127),(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩⟩,⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),Z3503,Z7372,(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨Z1231,Z4490,Z1231,Z1231⟩,⟨Z1868,(R Z5380 u84 84),Z1868,Z1868⟩,⟨(R u113 Z2604 113),Z6196,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z452 65),Z3733,Z7692,(R u65 Z452 65)⟩,⟨Z1394,Z4686,Z1394,Z1394⟩,⟨Z2047,Z5519,Z2047,Z2047⟩,⟨Z2781,(R Z6456 u24 24),Z2781,Z2781⟩⟩,⟨⟨(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80),(R Z3994 u72 72),(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80)⟩,⟨(R u29 Z1502 29),(R Z4828 u72 72),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2238,Z5663,Z2238,Z2238⟩,⟨(R u60 Z2950 60),(R Z6634 u44 44),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3328,(R Z7009 u44 44),(R u1 Z44 1)⟩,⟨(R Z1121 u24 24),Z4336,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R Z1791 u39 39),Z5155,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2507 113),(R Z5984 u24 24),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z262,Z3563,Z7523,Z262⟩,⟨(R u93 Z1292 93),Z4529,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1942,(R (R Z5417 u84 84) u127 127),Z1942,Z1942⟩,⟨Z2651,(R Z6268 u44 44),Z2651,Z2651⟩⟩,⟨⟨(R Z506 u76 76),Z3774,Z7742,(R Z506 u76 76)⟩,⟨Z1414,(R Z4718 u127 127),Z1414,Z1414⟩,⟨(R Z2082 u72 72),(R Z5550 u127 127),(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨(R u103 Z2819 103),(R Z6488 u24 24),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z906,(R Z4028 u72 72),Z906,Z906⟩,⟨(R u93 Z1534 93),(R Z4850 u72 72),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2313 109),Z5700,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u60 Z3005 60),Z6692,(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3392,(R Z7121 u44 44),(R u1 Z91 1)⟩,⟨Z1144,Z4397,Z1144,Z1144⟩,⟨Z1830,(R (R Z5326 u84 84) u127 127),Z1830,Z1830⟩,⟨(R u49 Z2524 49),Z6020,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R Z295 u72 72),Z3619,Z7580,(R Z295 u72 72)⟩,⟨Z1342,Z4567,Z1342,Z1342⟩,⟨Z1971,Z5445,Z1971,Z1971⟩,⟨(R u113 Z2720 113),Z6368,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R (R Z563 u76 76) u79 79),Z3829,Z7809,(R (R Z563 u76 76) u79 79)⟩,⟨(R u60 (R u12 Z1433 12) 60),(R (R Z4784 u72 72) u84 84),(R u60 (R u12 Z1433 12) 60),(R u60 (R u12 Z1433 12) 60)⟩,⟨(R u106 Z2175 106),Z5587,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u128 Z2868 128),Z6540,(R u128 Z2868 128),(R u128 Z2868 128)⟩⟩,⟨⟨Z958,Z4151,Z958,Z958⟩,⟨(R u93 Z1590 93),(R Z4890 u72 72),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2331 45),(R Z5742 u127 127),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z3051 u127 127),(R Z6799 u44 44),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3456,Z7254,(R u65 Z129 65)⟩,⟨Z1181,Z4436,Z1181,Z1181⟩,⟨Z1852,(R (R Z5351 u84 84) u127 127),Z1852,Z1852⟩,⟨(R u113 Z2556 113),Z6092,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z357,Z3660,(R Z7652 u24 24),Z357⟩,⟨Z1368,Z4604,Z1368,Z1368⟩,⟨(R u103 Z2021 103),Z5479,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2755,Z6412,Z2755,Z2755⟩⟩,⟨⟨(R (R Z693 u13 13) u16 16),Z3876,(R (R Z693 u13 13) u16 16),(R (R Z693 u13 13) u16 16)⟩,⟨(R u93 Z1485 93),(R Z4804 u72 72),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R Z2211 u44 44),Z5621,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u128 Z2886 128),Z6582,(R u128 Z2886 128),(R u128 Z2886 128)⟩⟩,⟨⟨Z998,(R Z4256 u84 84),Z998,Z998⟩,⟨(R u128 (R u80 Z1651 80) 128),(R Z5086 u84 84),(R u128 (R u80 Z1651 80) 128),(R u128 (R u80 Z1651 80) 128)⟩,⟨Z2382,(R Z5785 u127 127),Z2382,Z2382⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6832 u44 44),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z3182 u64 64),(R Z6841 u44 44),(R u1 Z8 1)⟩,⟨Z1009,(R Z4273 u84 84),Z1009,Z1009⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5093,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u45 (R u15 Z2395 15) 45),(R Z5806 u127 127),(R u45 (R u15 Z2395 15) 45),(R u45 (R u15 Z2395 15) 45)⟩⟩,⟨⟨(R u12 Z149 12),Z3464,(R Z7313 u44 44),(R u12 Z149 12)⟩,⟨Z1190,Z4452,Z1190,Z1190⟩,⟨Z1857,(R Z5358 u84 84),Z1857,Z1857⟩,⟨(R u49 Z2576 49),Z6132,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z3677,(R Z7663 u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1380,Z4616,Z1380,Z1380⟩,⟨(R u103 Z2026 103),(R Z5498 u127 127),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨Z2769,Z6426,Z2769,Z2769⟩⟩,⟨⟨(R u80 Z712 80),Z3881,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u93 Z1490 93),(R (R Z4812 u72 72) u127 127),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2219,Z5641,Z2219,Z2219⟩,⟨(R u49 Z2907 49),(R Z6602 u44 44),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u128 (R Z3314 u127 127) 128),(R Z6959 u24 24),(R u65 Z32 65)⟩,⟨Z1091,(R (R Z4310 u84 84) u127 127),Z1091,Z1091⟩,⟨Z1751,(R Z5126 u127 127),Z1751,Z1751⟩,⟨(R u128 (R u80 Z2477 80) 128),Z5935,(R u128 (R u80 Z2477 80) 128),(R u128 (R u80 Z2477 80) 128)⟩⟩,⟨⟨(R u65 Z226 65),Z3512,Z7493,(R u65 Z226 65)⟩,⟨(R (R Z1250 u72 72) u84 84),Z4497,(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z5388 u84 84),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u113 Z2615 113),Z6212,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z465,Z3759,Z7707,Z465⟩,⟨Z1402,(R Z4692 u127 127),Z1402,Z1402⟩,⟨(R Z2053 u39 39),Z5530,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨Z2786,(R (R Z6466 u24 24) u44 44),Z2786,Z2786⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4006 u72 72),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1507 29),(R Z4836 u72 72),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u106 Z2270 106),(R Z5671 u127 127),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R u106 Z2978 106),(R Z6648 u44 44),(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3339,Z7029,(R u65 Z65 65)⟩,⟨Z1131,Z4352,Z1131,Z1131⟩,⟨(R u103 Z1808 103),Z5179,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2512 113),Z5994,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z269,Z3575,Z7542,Z269⟩,⟨Z1315,Z4538,Z1315,Z1315⟩,⟨Z1948,Z5426,Z1948,Z1948⟩,⟨(R Z2677 u84 84),Z6280,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨(R u15 (R u12 Z519 12) 15),Z3801,Z7761,(R u15 (R u12 Z519 12) 15)⟩,⟨(R u12 Z1421 12),(R Z4732 u127 127),(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨(R u109 (R u106 Z2116 106) 109),(R Z5558 u127 127),(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨(R Z2835 u127 127),(R Z6508 u44 44),(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨Z929,(R Z4036 u72 72),Z929,Z929⟩,⟨(R u29 Z1555 29),(R Z4859 u72 72),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2318 109),Z5708,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3012,(R Z6736 u24 24),Z3012,Z3012⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3399,Z7180,(R u1 Z102 1)⟩,⟨Z1160,Z4404,Z1160,Z1160⟩,⟨(R Z1840 u44 44),(R Z5334 u84 84),(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u49 Z2529 49),(R Z6054 u24 24),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z300,Z3639,Z7625,Z300⟩,⟨Z1348,Z4576,Z1348,Z1348⟩,⟨(R u103 Z2004 103),Z5454,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨Z2742,Z6378,Z2742,Z2742⟩⟩,⟨⟨(R u12 Z579 12),Z3854,(R Z7830 u44 44),(R u12 Z579 12)⟩,⟨(R (R (R Z1464 u76 76) u84 84) u124 124),(R (R Z4789 u72 72) u84 84),(R (R (R Z1464 u76 76) u84 84) u124 124),(R (R (R Z1464 u76 76) u84 84) u124 124)⟩,⟨(R u106 Z2180 106),Z5599,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u128 Z2875 128),Z6550,(R u128 Z2875 128),(R u128 Z2875 128)⟩⟩,⟨⟨Z980,Z4167,Z980,Z980⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R Z4897 u72 72) u127 127),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u45 Z2339 45),Z5757,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R (R u60 (R Z3073 u44 44) 60) u64 64),Z6812,(R (R u60 (R Z3073 u44 44) 60) u64 64),(R (R u60 (R Z3073 u44 44) 60) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u128 Z3199 128),Z6850,(R u65 Z20 65)⟩,⟨(R Z1015 u24 24),(R Z4278 u84 84),(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5101 u127 127),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z5812,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨(R u12 Z159 12),Z3489,(R Z7341 u24 24),(R u12 Z159 12)⟩,⟨Z1195,(R Z4467 u127 127),Z1195,Z1195⟩,⟨Z1861,(R Z5363 u84 84),Z1861,Z1861⟩,⟨(R u49 Z2587 49),Z6152,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u1 Z415 1),Z3703,(R (R Z7670 u24 24) u44 44),(R u1 Z415 1)⟩,⟨Z1385,Z4674,Z1385,Z1385⟩,⟨Z2030,(R Z5505 u127 127),Z2030,Z2030⟩,⟨Z2774,Z6436,Z2774,Z2774⟩⟩,⟨⟨(R (R u15 (R Z747 u13 13) 15) u16 16),Z3885,(R (R u15 (R Z747 u13 13) 15) u16 16),(R (R u15 (R Z747 u13 13) 15) u16 16)⟩,⟨(R u93 Z1494 93),(R Z4817 u72 72),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2223,(R Z5646 u127 127),Z2223,Z2223⟩,⟨(R u113 Z2928 113),Z6610,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3318,(R (R Z6975 u24 24) u44 44),(R u1 Z37 1)⟩,⟨Z1105,Z4318,Z1105,Z1105⟩,⟨(R u106 Z1756 106),(R Z5137 u127 127),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u128 (R u80 Z2481 80) 128),Z5966,(R u128 (R u80 Z2481 80) 128),(R u128 (R u80 Z2481 80) 128)⟩⟩,⟨⟨Z244,Z3531,(R Z7504 u24 24),Z244⟩,⟨Z1254,(R Z4511 u127 127),Z1254,Z1254⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z5406 u84 84),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2628,Z6228,Z2628,Z2628⟩⟩,⟨⟨Z491,Z3763,(R Z7715 u44 44),Z491⟩,⟨Z1407,Z4703,Z1407,Z1407⟩,⟨(R u103 Z2061 103),Z5537,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨Z2792,(R Z6474 u24 24),Z2792,Z2792⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4012 u72 72),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1527 93),(R Z4840 u72 72),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2297 45),Z5678,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2990,Z6664,Z2990,Z2990⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3357,(R Z7095 u24 24),(R u65 Z69 65)⟩,⟨Z1135,(R Z4366 u127 127),Z1135,Z1135⟩,⟨Z1818,(R Z5189 u127 127),Z1818,Z1818⟩,⟨(R u113 Z2516 113),(R Z6002 u44 44),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z282,Z3595,Z7559,Z282⟩,⟨Z1327,(R Z4550 u127 127),Z1327,Z1327⟩,⟨Z1957,Z5433,Z1957,Z1957⟩,⟨(R u49 Z2682 49),Z6350,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u15 Z531 15),Z3821,(R Z7776 u44 44),(R u15 Z531 15)⟩,⟨(R u60 Z1426 60),(R Z4756 u72 72),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u106 Z2164 106),(R Z5576 u127 127),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z2846,Z6516,Z2846,Z2846⟩⟩,⟨⟨(R Z933 u84 84),(R (R Z4046 u72 72) u127 127),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u29 (R u15 Z1565 15) 29),(R (R Z4867 u72 72) u127 127),(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨(R u109 Z2322 109),Z5715,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3041,Z6768,Z3041,Z3041⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3434,(R Z7227 u24 24),(R u65 Z116 65)⟩,⟨(R Z1169 u24 24),(R Z4417 u127 127),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1845,(R (R Z5339 u84 84) u127 127),Z1845,Z1845⟩,⟨(R u113 Z2549 113),Z6068,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u15 Z314 15),Z3645,(R Z7638 u24 24),(R u15 Z314 15)⟩,⟨Z1354,(R Z4587 u127 127),Z1354,Z1354⟩,⟨(R u103 Z2010 103),Z5467,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2748,Z6388,Z2748,Z2748⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u44 44),Z3860,(R (R (R u12 Z590 12) u16 16) u44 44),(R (R (R u12 Z590 12) u16 16) u44 44)⟩,⟨(R u29 Z1470 29),(R (R Z4795 u72 72) u84 84),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u106 Z2185 106),Z5608,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨Z2879,Z6564,Z2879,Z2879⟩⟩,⟨⟨(R Z985 u84 84),Z4176,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u128 Z1639 128),(R Z5073 u84 84),(R u128 Z1639 128),(R u128 Z1639 128)⟩,⟨(R u109 Z2359 109),Z5775,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R (R u60 (R Z3078 u44 44) 60) u64 64),(R Z6821 u24 24),(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z3235 u64 64),(R Z6863 u44 44),(R u65 Z24 65)⟩,⟨(R u29 Z1051 29),(R Z4292 u84 84),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1725,Z5109,Z1725,Z1725⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),Z5855,(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3498,Z7351,(R (R Z189 u72 72) u76 76)⟩,⟨Z1199,Z4477,Z1199,Z1199⟩,⟨Z1865,(R Z5376 u84 84),Z1865,Z1865⟩,⟨(R u49 Z2591 49),(R Z6188 u24 24),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u65 Z441 65),Z3721,Z7689,(R u65 Z441 65)⟩,⟨Z1391,Z4679,Z1391,Z1391⟩,⟨Z2044,Z5515,Z2044,Z2044⟩,⟨Z2778,(R Z6451 u24 24),Z2778,Z2778⟩⟩,⟨⟨(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80),(R (R Z3986 u72 72) u84 84),(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80)⟩,⟨(R u93 Z1498 93),(R Z4824 u72 72),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨Z2235,Z5653,Z2235,Z2235⟩,⟨Z2942,Z6624,Z2942,Z2942⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3323,(R Z6985 u44 44),(R u1 Z41 1)⟩,⟨(R Z1117 u24 24),Z4327,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R Z1786 u39 39),Z5151,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u49 Z2497 49),Z5978,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z255,Z3559,Z7514,Z255⟩,⟨(R u93 Z1281 93),Z4518,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1936,(R (R Z5411 u84 84) u127 127),Z1936,Z1936⟩,⟨(R u60 Z2646 60),Z6254,(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨(R u106 Z503 106),Z3769,(R Z7734 u44 44),(R u106 Z503 106)⟩,⟨Z1411,(R Z4708 u127 127),Z1411,Z1411⟩,⟨Z2068,Z5546,Z2068,Z2068⟩,⟨(R Z2810 u39 39),(R Z6482 u24 24),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z900,(R Z4025 u72 72),Z900,Z900⟩,⟨(R u93 Z1531 93),(R Z4847 u72 72),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2302 45),Z5696,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z2999,Z6680,Z2999,Z2999⟩⟩⟩,⟨⟨⟨Z88,Z3375,(R Z7112 u24 24),Z88⟩,⟨Z1140,Z4385,Z1140,Z1140⟩,⟨Z1824,(R Z5317 u84 84),Z1824,Z1824⟩,⟨(R u113 Z2521 113),Z6010,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z292,Z3616,(R Z7572 u24 24),Z292⟩,⟨Z1335,Z4555,Z1335,Z1335⟩,⟨Z1966,Z5439,Z1966,Z1966⟩,⟨(R u113 Z2713 113),Z6358,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R (R Z560 u76 76) u79 79),Z3826,(R Z7800 u44 44),(R (R Z560 u76 76) u79 79)⟩,⟨(R u12 Z1430 12),(R Z4763 u72 72),(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨(R u106 Z2171 106),Z5582,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R (R Z2865 u24 24) u64 64),Z6534,(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨Z953,Z4138,Z953,Z953⟩,⟨(R u29 (R u15 Z1569 15) 29),(R Z4874 u72 72),(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨(R u109 Z2326 109),(R Z5724 u127 127),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R (R Z3048 u124 124) u127 127),(R Z6794 u24 24),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3452,Z7242,(R u65 Z126 65)⟩,⟨Z1177,Z4426,Z1177,Z1177⟩,⟨Z1849,(R Z5343 u84 84),Z1849,Z1849⟩,⟨(R u113 Z2553 113),Z6080,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u103 Z345 103),Z3653,(R Z7643 u24 24),(R u103 Z345 103)⟩,⟨Z1358,Z4600,Z1358,Z1358⟩,⟨(R u103 Z2015 103),(R Z5472 u127 127),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2752,(R Z6404 u24 24),Z2752,Z2752⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z3873,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1477 29),(R Z4801 u72 72),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2189,Z5615,Z2189,Z2189⟩,⟨(R u128 Z2883 128),(R Z6576 u44 44),(R u128 Z2883 128),(R u128 Z2883 128)⟩⟩,⟨⟨Z992,(R Z4187 u127 127),Z992,Z992⟩,⟨(R u128 (R u80 Z1648 80) 128),(R Z5079 u84 84),(R u128 (R u80 Z1648 80) 128),(R u128 (R u80 Z1648 80) 128)⟩,⟨(R u109 Z2363 109),Z5781,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z6829,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u128 Z3310 128),(R Z6925 u44 44),(R u65 Z28 65)⟩,⟨(R u93 Z1076 93),(R Z4298 u84 84),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1736 u42 42),(R Z5114 u127 127),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u128 Z2467 128),(R Z5862 u127 127),(R u128 Z2467 128),(R u128 Z2467 128)⟩⟩,⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),Z3505,(R Z7381 u44 44),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨Z1236,Z4491,Z1236,Z1236⟩,⟨Z1869,(R (R Z5381 u84 84) u127 127),Z1869,Z1869⟩,⟨(R u113 Z2605 113),Z6200,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z455,Z3735,Z7697,Z455⟩,⟨Z1395,Z4687,Z1395,Z1395⟩,⟨Z2048,(R Z5520 u127 127),Z2048,Z2048⟩,⟨Z2782,(R Z6458 u24 24),Z2782,Z2782⟩⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),(R Z3996 u72 72),(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R u29 Z1503 29),(R Z4829 u72 72),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2239,Z5666,Z2239,Z2239⟩,⟨Z2953,(R Z6636 u44 44),Z2953,Z2953⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3331,Z7010,(R u1 Z45 1)⟩,⟨Z1122,Z4345,Z1122,Z1122⟩,⟨(R u103 Z1796 103),(R Z5156 u127 127),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2508 113),Z5986,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z263,Z3564,Z7531,Z263⟩,⟨(R u93 Z1293 93),Z4530,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1943,Z5418,Z1943,Z1943⟩,⟨Z2660,Z6270,Z2660,Z2660⟩⟩,⟨⟨Z512,Z3793,Z7743,Z512⟩,⟨(R u12 Z1416 12),(R Z4719 u127 127),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨Z2083,Z5553,Z2083,Z2083⟩,⟨Z2820,Z6496,Z2820,Z2820⟩⟩,⟨⟨Z907,(R Z4030 u72 72),Z907,Z907⟩,⟨(R u93 Z1535 93),(R Z4853 u72 72),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2314 109),(R Z5701 u127 127),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u60 Z3006 60),Z6696,(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3393,(R Z7145 u44 44),(R u1 Z92 1)⟩,⟨Z1145,Z4398,Z1145,Z1145⟩,⟨Z1831,(R Z5327 u84 84),Z1831,Z1831⟩,⟨(R u49 Z2525 49),Z6024,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R Z296 u72 72),Z3620,Z7582,(R Z296 u72 72)⟩,⟨Z1343,Z4568,Z1343,Z1343⟩,⟨Z1972,Z5448,Z1972,Z1972⟩,⟨Z2731,Z6370,Z2731,Z2731⟩⟩,⟨⟨(R Z564 u79 79),Z3830,Z7810,(R Z564 u79 79)⟩,⟨Z1440,(R (R Z4785 u72 72) u84 84),Z1440,Z1440⟩,⟨(R u106 Z2176 106),Z5592,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u128 Z2871 128),(R Z6542 u44 44),(R u128 Z2871 128),(R u128 Z2871 128)⟩⟩,⟨⟨Z959,Z4152,Z959,Z959⟩,⟨Z1606,(R Z4892 u72 72),Z1606,Z1606⟩,⟨(R u45 Z2332 45),Z5743,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u60 Z3054 60),Z6800,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3458,(R Z7258 u44 44),(R u65 Z130 65)⟩,⟨Z1182,Z4445,Z1182,Z1182⟩,⟨Z1853,(R Z5352 u84 84),Z1853,Z1853⟩,⟨(R u113 Z2557 113),Z6096,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z360,Z3671,(R (R Z7653 u24 24) u44 44),Z360⟩,⟨Z1369,Z4605,Z1369,Z1369⟩,⟨(R u103 Z2022 103),(R Z5480 u127 127),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2757,Z6416,Z2757,Z2757⟩⟩,⟨⟨(R (R Z694 u13 13) u16 16),Z3877,(R (R Z694 u13 13) u16 16),(R (R Z694 u13 13) u16 16)⟩,⟨(R u93 Z1486 93),(R Z4807 u72 72),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R Z2212 u44 44),Z5623,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z2889,Z6584,Z2889,Z2889⟩⟩,⟨⟨Z999,(R Z4258 u84 84),Z999,Z999⟩,⟨(R u128 (R u80 Z1652 80) 128),(R (R Z5087 u84 84) u127 127),(R u128 (R u80 Z1652 80) 128),(R u128 (R u80 Z1652 80) 128)⟩,⟨(R u45 Z2383 45),(R Z5788 u127 127),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3158,Z6833,Z3158,Z3158⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3183,Z6842,(R u1 Z11 1)⟩,⟨(R Z1010 u24 24),(R Z4274 u84 84),(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5096,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u45 (R u15 Z2398 15) 45),Z5807,(R u45 (R u15 Z2398 15) 45),(R u45 (R u15 Z2398 15) 45)⟩⟩,⟨⟨(R u12 Z152 12),Z3465,(R Z7320 u24 24),(R u12 Z152 12)⟩,⟨Z1191,Z4455,Z1191,Z1191⟩,⟨Z1858,(R Z5359 u84 84),Z1858,Z1858⟩,⟨(R u49 Z2578 49),Z6140,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z3689,(R (R Z7667 u24 24) u44 44),(R (R Z379 u16 16) u24 24)⟩,⟨Z1381,(R Z4618 u127 127),Z1381,Z1381⟩,⟨(R u103 Z2027 103),Z5499,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2770,Z6428,Z2770,Z2770⟩⟩,⟨⟨Z722,Z3882,Z722,Z722⟩,⟨(R u93 Z1491 93),(R Z4813 u72 72),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2220,(R Z5642 u127 127),Z2220,Z2220⟩,⟨(R u49 Z2908 49),(R Z6604 u44 44),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u128 (R (R Z3315 u124 124) u127 127) 128),Z6966,(R u65 Z34 65)⟩,⟨Z1095,(R (R Z4312 u84 84) u127 127),Z1095,Z1095⟩,⟨(R u106 Z1752 106),Z5128,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u128 Z2478 128),Z5956,(R u128 Z2478 128),(R u128 Z2478 128)⟩⟩,⟨⟨(R u65 Z227 65),Z3519,(R Z7494 u44 44),(R u65 Z227 65)⟩,⟨(R Z1251 u72 72),Z4499,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u109 Z1905 109),(R (R Z5389 u84 84) u127 127),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2616 113),Z6214,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u12 Z471 12),Z3760,Z7710,(R u12 Z471 12)⟩,⟨Z1403,Z4694,Z1403,Z1403⟩,⟨(R u103 Z2057 103),(R Z5531 u127 127),(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨Z2787,(R (R Z6468 u24 24) u44 44),Z2787,Z2787⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4007 u72 72),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1508 29),(R (R Z4837 u72 72) u127 127),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2273,Z5674,Z2273,Z2273⟩,⟨Z2979,Z6654,Z2979,Z2979⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3341,(R Z7056 u24 24),(R u65 Z66 65)⟩,⟨Z1132,Z4356,Z1132,Z1132⟩,⟨(R u103 Z1809 103),Z5181,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2513 113),Z5996,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z270,Z3589,Z7543,Z270⟩,⟨Z1321,Z4540,Z1321,Z1321⟩,⟨Z1949,Z5427,Z1949,Z1949⟩,⟨(R (R Z2678 u84 84) u124 124),Z6284,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨(R u12 Z521 12),Z3813,(R Z7769 u44 44),(R u12 Z521 12)⟩,⟨(R u60 Z1422 60),(R (R Z4752 u72 72) u84 84),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u109 Z2121 109),Z5572,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2840,Z6510,Z2840,Z2840⟩⟩,⟨⟨(R Z930 u84 84),(R Z4042 u72 72),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u29 (R u15 Z1556 15) 29),(R Z4863 u72 72),(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,⟨(R u109 Z2319 109),Z5711,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3015,Z6737,Z3015,Z3015⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3417,(R Z7181 u44 44),(R u1 Z103 1)⟩,⟨Z1164,Z4405,Z1164,Z1164⟩,⟨(R Z1842 u44 44),(R Z5335 u84 84),(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨(R u49 Z2530 49),(R Z6056 u24 24),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u15 Z302 15),Z3641,(R Z7635 u24 24),(R u15 Z302 15)⟩,⟨Z1349,Z4583,Z1349,Z1349⟩,⟨(R u103 Z2007 103),Z5455,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2743,Z6380,Z2743,Z2743⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z3856,Z7835,(R (R u12 Z586 12) u16 16)⟩,⟨(R (R (R Z1465 u76 76) u84 84) u124 124),(R (R Z4790 u72 72) u84 84),(R (R (R Z1465 u76 76) u84 84) u124 124),(R (R (R Z1465 u76 76) u84 84) u124 124)⟩,⟨(R u106 Z2182 106),Z5602,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z2876,Z6552,Z2876,Z2876⟩⟩,⟨⟨Z981,Z4171,Z981,Z981⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R Z4899 u72 72),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u109 (R u106 Z2356 106) 109),Z5759,(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,⟨(R (R u60 Z3074 60) u64 64),(R Z6818 u24 24),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3209,(R Z6856 u44 44),(R u65 Z21 65)⟩,⟨Z1042,(R Z4280 u84 84),Z1042,Z1042⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5102,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2435,(R Z5813 u127 127),Z2435,Z2435⟩⟩,⟨⟨(R u12 Z161 12),Z3491,Z7345,(R u12 Z161 12)⟩,⟨Z1196,(R Z4468 u127 127),Z1196,Z1196⟩,⟨Z1862,(R Z5367 u84 84),Z1862,Z1862⟩,⟨(R u49 Z2588 49),Z6180,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u1 Z420 1),Z3716,(R (R Z7671 u24 24) u44 44),(R u1 Z420 1)⟩,⟨Z1388,Z4675,Z1388,Z1388⟩,⟨Z2041,(R Z5508 u127 127),Z2041,Z2041⟩,⟨Z2775,Z6440,Z2775,Z2775⟩⟩,⟨⟨(R (R u15 (R Z748 u13 13) 15) u16 16),Z3886,(R (R u15 (R Z748 u13 13) 15) u16 16),(R (R u15 (R Z748 u13 13) 15) u16 16)⟩,⟨(R u93 Z1495 93),(R Z4820 u72 72),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2224,Z5648,Z2224,Z2224⟩,⟨(R u113 Z2933 113),Z6612,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3319,(R Z6977 u24 24),(R u1 Z38 1)⟩,⟨Z1112,Z4320,Z1112,Z1112⟩,⟨(R u106 Z1758 106),Z5138,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u49 Z2490 49),Z5968,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z247,Z3536,(R (R Z7505 u24 24) u44 44),Z247⟩,⟨(R u29 Z1255 29),(R Z4512 u127 127),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1924,(R (R Z5407 u84 84) u127 127),Z1924,Z1924⟩,⟨(R u60 Z2639 60),(R Z6246 u24 24),(R u60 Z2639 60),(R u60 Z2639 60)⟩⟩,⟨⟨(R u106 Z492 106),Z3764,(R Z7716 u44 44),(R u106 Z492 106)⟩,⟨Z1408,Z4704,Z1408,Z1408⟩,⟨(R u103 Z2062 103),(R Z5541 u127 127),(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨Z2796,(R Z6476 u24 24),Z2796,Z2796⟩⟩,⟨⟨Z883,(R Z4014 u72 72),Z883,Z883⟩,⟨(R u93 Z1528 93),(R Z4843 u72 72),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2298 45),(R Z5679 u127 127),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u106 Z2991 106),Z6668,(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3359,(R Z7107 u24 24),(R u65 Z70 65)⟩,⟨Z1137,(R Z4368 u127 127),Z1137,Z1137⟩,⟨Z1819,(R Z5192 u127 127),Z1819,Z1819⟩,⟨(R u113 Z2517 113),(R Z6004 u44 44),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z283,Z3613,(R Z7567 u24 24),Z283⟩,⟨Z1328,(R Z4551 u127 127),Z1328,Z1328⟩,⟨Z1961,Z5434,Z1961,Z1961⟩,⟨(R u49 Z2694 49),Z6352,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z554,Z3823,Z7789,Z554⟩,⟨(R u12 Z1427 12),(R Z4758 u72 72),(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨(R u106 Z2165 106),Z5577,(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨Z2852,Z6520,Z2852,Z2852⟩⟩,⟨⟨Z934,(R (R Z4047 u72 72) u127 127),Z934,Z934⟩,⟨(R u29 Z1566 29),(R Z4870 u72 72),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2323 109),(R Z5716 u127 127),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3045,Z6771,Z3045,Z3045⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3436,(R (R Z7231 u24 24) u44 44),(R u65 Z117 65)⟩,⟨(R Z1170 u24 24),(R Z4418 u127 127),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1846,(R Z5340 u84 84),Z1846,Z1846⟩,⟨(R u113 Z2550 113),Z6072,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u15 Z317 15),Z3649,(R Z7639 u24 24),(R u15 Z317 15)⟩,⟨Z1355,(R Z4588 u127 127),Z1355,Z1355⟩,⟨(R u103 Z2011 103),Z5468,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨Z2749,Z6392,Z2749,Z2749⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u44 44),Z3861,(R (R (R u12 Z591 12) u16 16) u44 44),(R (R (R u12 Z591 12) u16 16) u44 44)⟩,⟨(R u29 Z1473 29),(R (R (R Z4798 u72 72) u84 84) u127 127),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u106 Z2186 106),Z5611,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u128 Z2880 128),Z6572,(R u128 Z2880 128),(R u128 Z2880 128)⟩⟩,⟨⟨(R Z986 u84 84),Z4183,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u80 Z1640 80),(R Z5074 u84 84),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u109 (R u106 Z2360 106) 109),Z5777,(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,⟨Z3105,(R (R Z6822 u24 24) u44 44),Z3105,Z3105⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u128 Z3304 128),Z6876,(R u65 Z25 65)⟩,⟨(R u29 Z1057 29),(R Z4294 u84 84),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R Z1733 u42 42),Z5110,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z5856 u127 127),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z3500,Z7354,(R (R Z190 u72 72) u84 84)⟩,⟨Z1200,Z4478,Z1200,Z1200⟩,⟨Z1866,(R Z5377 u84 84),Z1866,Z1866⟩,⟨(R u113 Z2602 113),Z6192,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3722,(R Z7690 u44 44),(R u65 Z446 65)⟩,⟨Z1392,Z4680,Z1392,Z1392⟩,⟨Z2045,Z5516,Z2045,Z2045⟩,⟨Z2779,(R Z6452 u24 24),Z2779,Z2779⟩⟩,⟨⟨(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80),(R Z3990 u72 72),(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80)⟩,⟨(R u93 Z1499 93),(R (R Z4825 u72 72) u127 127),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2236,Z5657,Z2236,Z2236⟩,⟨Z2946,(R Z6630 u44 44),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3325,Z6987,(R u1 Z42 1)⟩,⟨(R Z1118 u24 24),Z4332,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R Z1788 u39 39),Z5152,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2505 49),Z5980,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z260,Z3560,(R Z7515 u44 44),Z260⟩,⟨(R u93 Z1286 93),Z4519,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1937,(R Z5413 u84 84),Z1937,Z1937⟩,⟨Z2647,Z6256,Z2647,Z2647⟩⟩,⟨⟨(R u106 Z504 106),Z3771,Z7735,(R u106 Z504 106)⟩,⟨Z1412,Z4715,Z1412,Z1412⟩,⟨Z2070,Z5547,Z2070,Z2070⟩,⟨(R u103 Z2816 103),(R Z6484 u24 24),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z901,(R Z4026 u72 72),Z901,Z901⟩,⟨(R u93 Z1532 93),(R (R Z4848 u72 72) u127 127),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2303 45),(R Z5697 u127 127),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u60 Z3000 60),Z6682,(R u60 Z3000 60),(R u60 Z3000 60)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3384,(R Z7116 u24 24),(R u1 Z89 1)⟩,⟨Z1142,Z4386,Z1142,Z1142⟩,⟨Z1825,(R Z5318 u84 84),Z1825,Z1825⟩,⟨Z2522,Z6012,Z2522,Z2522⟩⟩,⟨⟨Z293,Z3617,(R Z7575 u24 24),Z293⟩,⟨Z1336,Z4556,Z1336,Z1336⟩,⟨Z1968,Z5441,Z1968,Z1968⟩,⟨(R u113 Z2714 113),Z6360,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R (R Z561 u76 76) u79 79),Z3827,(R Z7801 u44 44),(R (R Z561 u76 76) u79 79)⟩,⟨(R u60 Z1431 60),(R Z4764 u72 72),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u106 Z2173 106),(R Z5583 u127 127),(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R (R Z2866 u24 24) u64 64),Z6536,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨Z954,Z4146,Z954,Z954⟩,⟨(R u93 Z1580 93),(R (R Z4875 u72 72) u127 127),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2328 109),Z5739,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3049 u124 124),Z6795,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3454,Z7248,(R u65 Z127 65)⟩,⟨Z1179,Z4427,Z1179,Z1179⟩,⟨Z1850,(R Z5347 u84 84),Z1850,Z1850⟩,⟨(R u113 Z2554 113),Z6082,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),Z3654,(R Z7644 u24 24),(R (R Z347 u72 72) u79 79)⟩,⟨Z1359,Z4602,Z1359,Z1359⟩,⟨(R u103 Z2016 103),Z5475,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2753,Z6406,Z2753,Z2753⟩⟩,⟨⟨Z671,Z3874,Z671,Z671⟩,⟨(R u29 (R Z1483 u13 13) 29),(R Z4802 u72 72),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨Z2209,(R Z5616 u127 127),Z2209,Z2209⟩,⟨(R u128 Z2884 128),Z6578,(R u128 Z2884 128),(R u128 Z2884 128)⟩⟩,⟨⟨Z993,(R Z4188 u127 127),Z993,Z993⟩,⟨(R u80 Z1649 80),(R Z5082 u84 84),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u109 Z2364 109),(R Z5782 u127 127),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6830,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R u128 (R (R Z3311 u124 124) u127 127) 128),(R Z6947 u24 24),(R u65 Z29 65)⟩,⟨(R u93 Z1077 93),(R Z4300 u84 84),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1737 u42 42),Z5117,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u128 Z2469 128),(R Z5865 u127 127),(R u128 Z2469 128),(R u128 Z2469 128)⟩⟩,⟨⟨(R u1 Z195 1),Z3506,Z7390,(R u1 Z195 1)⟩,⟨Z1242,Z4494,Z1242,Z1242⟩,⟨Z1870,(R Z5384 u84 84),Z1870,Z1870⟩,⟨(R u113 Z2612 113),Z6204,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z459,Z3741,(R Z7698 u44 44),Z459⟩,⟨Z1396,Z4688,Z1396,Z1396⟩,⟨Z2049,Z5526,Z2049,Z2049⟩,⟨Z2783,(R Z6460 u24 24),Z2783,Z2783⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z3998 u72 72),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1504 29),(R Z4832 u72 72),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2240,Z5667,Z2240,Z2240⟩,⟨(R u60 Z2959 60),(R Z6638 u44 44),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3333,Z7011,(R u65 Z62 65)⟩,⟨Z1124,Z4346,Z1124,Z1124⟩,⟨(R u103 Z1797 103),Z5159,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2509 113),Z5988,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z265,Z3566,(R Z7539 u44 44),Z265⟩,⟨(R u93 Z1299 93),Z4531,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z1945,Z5419,Z1945,Z1945⟩,⟨Z2666,Z6272,Z2666,Z2666⟩⟩,⟨⟨(R u15 (R u12 Z513 12) 15),Z3794,Z7746,(R u15 (R u12 Z513 12) 15)⟩,⟨(R u60 Z1417 60),(R Z4720 u127 127),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R Z2107 u42 42),Z5554,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u103 Z2823 103),Z6500,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z908,(R Z4031 u72 72),Z908,Z908⟩,⟨(R u93 Z1536 93),(R Z4854 u72 72),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2315 109),Z5703,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u60 Z3007 60),Z6704,(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3394,Z7147,(R u1 Z99 1)⟩,⟨Z1146,Z4399,Z1146,Z1146⟩,⟨Z1834,(R Z5328 u84 84),Z1834,Z1834⟩,⟨(R u49 Z2526 49),Z6036,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R Z297 u72 72),Z3632,Z7586,(R Z297 u72 72)⟩,⟨Z1344,Z4571,Z1344,Z1344⟩,⟨Z1974,Z5449,Z1974,Z1974⟩,⟨Z2734,Z6372,Z2734,Z2734⟩⟩,⟨⟨(R u12 Z567 12),Z3832,(R Z7820 u44 44),(R u12 Z567 12)⟩,⟨(R (R Z1460 u76 76) u84 84),(R (R Z4786 u72 72) u84 84),(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨(R u106 Z2177 106),Z5593,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z2872,(R Z6544 u44 44),Z2872,Z2872⟩⟩,⟨⟨Z960,Z4155,Z960,Z960⟩,⟨(R (R Z1627 u16 16) u24 24),(R (R Z4893 u72 72) u127 127),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u45 Z2333 45),(R Z5746 u127 127),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u60 Z3056 60),(R Z6806 u24 24),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩⟩,⟨⟨⟨Z139,Z3460,(R Z7265 u44 44),Z139⟩,⟨Z1184,Z4446,Z1184,Z1184⟩,⟨Z1854,(R Z5353 u84 84),Z1854,Z1854⟩,⟨(R u113 Z2558 113),Z6120,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z366,Z3672,(R (R Z7660 u24 24) u44 44),Z366⟩,⟨Z1370,Z4607,Z1370,Z1370⟩,⟨(R u103 Z2023 103),Z5494,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2763,Z6420,Z2763,Z2763⟩⟩,⟨⟨(R (R Z695 u13 13) u16 16),Z3878,(R (R Z695 u13 13) u16 16),(R (R Z695 u13 13) u16 16)⟩,⟨(R u93 Z1487 93),(R Z4808 u72 72),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R Z2213 u44 44),(R Z5624 u127 127),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z2893,Z6588,Z2893,Z2893⟩⟩,⟨⟨Z1003,(R Z4262 u84 84),Z1003,Z1003⟩,⟨Z1659,Z5088,Z1659,Z1659⟩,⟨(R u45 Z2385 45),Z5802,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R Z3179 u64 64),Z6837,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40423 ok40423)
