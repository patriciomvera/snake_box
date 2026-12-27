import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s31884 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408193) (lf 8560118002699601379364) (lf 57349)) (node (lf 972861642219094152) (lf 7822239221555506102288) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1466539) (lf 11677532206) (lf 1466539) (lf 1466539)) (node (lf 141302345490649) (lf 140754334285892) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 22541666230281) (lf 3506557) (lf 1153051260267364422) (lf 22541666230281)) (node (lf 1035927981531652258) (lf 7822131141761518780444) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 15369543813) (lf 138552693194836) (lf 15369543813) (lf 15369543813)) (node (lf 16577781959) (lf 107761266884616) (lf 16577781959) (lf 16577781959))) (node (node (lf 96216999387275) (lf 810742501865848876) (lf 96216999387275) (lf 96216999387275)) (node (lf 8781505959233624260750) (lf 6420241643651337650206) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 6510223433) (lf 936833944174329870) (lf 6510223433) (lf 6510223433)) (node (lf 68727329169461) (lf 7674584201973245181964) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 117108257235077) (lf 14362001475) (lf 117108257235077) (lf 117108257235077)) (node (lf 101717107957927) (lf 12885426216) (lf 101717107957927) (lf 101717107957927)) (node (lf 123709622493337) (lf 15973179502) (lf 123709622493337) (lf 123709622493337)) (node (lf 3416479) (lf 129753378816036) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1597587) (lf 3375433) (lf 9076870032243798425638) (lf 1597587)) (node (lf 103914386137229) (lf 123154966773776) (lf 103914386137229) (lf 103914386137229)) (node (lf 8389107741) (lf 963869282075738164) (lf 8389107741) (lf 8389107741)) (node (lf 1925349) (lf 138003206504528) (lf 1925349) (lf 1925349))) (node (node (lf 83572548509830) (lf 1134986279256612880) (lf 1062977069904658536) (lf 83572548509830)) (node (lf 7046766629) (lf 6641602571436743295004) (lf 7046766629) (lf 7046766629)) (node (lf 57729259986953) (lf 891797947497889800) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040960235) (lf 7674593206973476683784) (lf 16040960235) (lf 16040960235))) (node (node (lf 1140973577) (lf 107214061289518) (lf 1140973577) (lf 1140973577)) (node (lf 368657) (lf 819741998432305182) (lf 368657) (lf 368657)) (node (lf 12544200348022960848916) (lf 936833944576983060) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 7986667575) (lf 7674674275065304383502) (lf 7986667575) (lf 7986667575))) (node (node (lf 47830836387863) (lf 6346382602065745772560) (lf 47830836387863) (lf 47830836387863)) (node (lf 9076653868811560468630) (lf 7822203208151649861676) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2056413) (lf 1062939682415673380) (lf 2056413) (lf 2056413)) (node (lf 3178773) (lf 135252279214136) (lf 3178773) (lf 3178773)))) (node (node (node (lf 13221568645) (lf 3359067) (lf 8781541999571487998020) (lf 13221568645)) (node (lf 8191210140077751713934) (lf 10200875032) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4228309023) (lf 12214452278) (lf 4228309023) (lf 4228309023)) (node (lf 7047258181) (lf 138005085618292) (lf 7047258181) (lf 7047258181))) (node (node (lf 9887652990688889487364) (lf 107212853280796) (lf 1153056760107286632) (lf 9887652990688889487364)) (node (lf 1417261) (lf 98966515908636) (lf 1417261) (lf 1417261)) (node (lf 15906463941) (lf 698140415009931276) (lf 15906463941) (lf 15906463941)) (node (lf 7449960527) (lf 972886380290555912) (lf 7449960527) (lf 7449960527))) (node (node (lf 114358941221000) (lf 963870381587324982) (lf 114358941221000) (lf 114358941221000)) (node (lf 64325255864341) (lf 138549069316126) (lf 64325255864341) (lf 64325255864341)) (node (lf 8117540287063797563540) (lf 891797948437413910) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 206715971502136) (lf 140751985082388) (lf 206715971502136) (lf 206715971502136))) (node (node (lf 118209782161559) (lf 9297870661063897497616) (lf 118209782161559) (lf 118209782161559)) (node (lf 3825639465) (lf 7822284272944942678060) (lf 3825639465) (lf 3825639465)) (node (lf 8389369941) (lf 1071947981182058534) (lf 8389369941) (lf 8389369941)) (node (lf 3408159) (lf 135253218738246) (lf 3408159) (lf 3408159)))) (node (node (node (lf 2617434119) (lf 3457393) (lf 972891882009526342) (lf 2617434119)) (node (lf 810742502000967812) (lf 100065759117336) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 140750441922744) (lf 138551351017536) (lf 140750441922744) (lf 140750441922744)) (node (lf 15369543845) (lf 1108016358472204398) (lf 15369543845) (lf 15369543845))) (node (node (lf 11611119757) (lf 1134993975838007326) (lf 11611119757) (lf 11611119757)) (node (lf 1433647) (lf 954848888547295260) (lf 1433647) (lf 1433647)) (node (lf 1062970472298741900) (lf 1130534357749841932) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 860241) (lf 9003056017858387312648) (lf 860241) (lf 860241))) (node (node (lf 46731190542357) (lf 138551552344136) (lf 46731190542357) (lf 46731190542357)) (node (lf 134702322458773) (lf 1135002771930857512) (lf 134702322458773) (lf 134702322458773)) (node (lf 119311441649815) (lf 13154345028) (lf 119311441649815) (lf 119311441649815)) (node (lf 9335178535360133824700) (lf 8560181045397803286550) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 31337759301653) (lf 9297933711458680799248) (lf 31337759301653) (lf 31337759301653)) (node (lf 499739) (lf 123156845821996) (lf 499739) (lf 499739)) (node (lf 6510338079) (lf 1130538758749208632) (lf 6510338079) (lf 6510338079)) (node (lf 3375413) (lf 130857453863016) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3547567) (lf 9003056033251550101540) (lf 77978150488493595035746308)) (node (lf 237595) (lf 7822284257551779889168) (lf 237595) (lf 237595)) (node (lf 2056363) (lf 9298113871936450363438) (lf 2056363) (lf 2056363)) (node (lf 141302345474257) (lf 138003206422598) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 79790579942186610048679940) (lf 711647910458277904) (lf 1108004269548552272) (lf 79790579942186610048679940)) (node (lf 2751782949) (lf 774704900767809564) (lf 2751782949) (lf 2751782949)) (node (lf 98531217785703672605851654) (lf 698134917183275016) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1908841) (lf 127552476479496) (lf 1908841) (lf 1908841))) (node (node (lf 96217938911371) (lf 94562832375852) (lf 96217938911371) (lf 96217938911371)) (node (lf 385069) (lf 8264916051025648255006) (lf 385069) (lf 385069)) (node (lf 15101206673) (lf 1044920335231418382) (lf 15101206673) (lf 15101206673)) (node (lf 139104664461525) (lf 1153049057351761932) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 117110136348821) (lf 15033983072) (lf 117110136348821) (lf 117110136348821)) (node (lf 101717107859607) (lf 138546787188776) (lf 101717107859607) (lf 101717107859607)) (node (lf 119311374647448) (lf 16509747227) (lf 119311374647448) (lf 119311374647448)) (node (lf 3547567) (lf 114360350015526) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1409359877) (lf 3457359) (lf 9076734934150581715000) (lf 1409359877)) (node (lf 990895282651873420) (lf 6420178589958019465240) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 16980123837) (lf 9298113875234985246772) (lf 16980123837) (lf 16980123837)) (node (lf 1925351) (lf 1071971070926241872) (lf 1925351) (lf 1925351))) (node (node (lf 9597722763) (lf 711652308504789016) (lf 140753059381352) (lf 9597722763)) (node (lf 3825541129) (lf 7822194192156302082076) (lf 3825541129) (lf 3825541129)) (node (lf 57729796874249) (lf 138003205914632) (lf 57729796874249) (lf 57729796874249)) (node (lf 1941613) (lf 1153012773199069192) (lf 1941613) (lf 1941613))) (node (node (lf 44531361882121) (lf 864790088998453300) (lf 44531361882121) (lf 44531361882121)) (node (lf 532497) (lf 864777994706092062) (lf 532497) (lf 532497)) (node (lf 12544308438262509764628) (lf 1130531059751780372) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 135805928259798) (lf 1153049057485979662) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 47832446984211) (lf 9297861653864642740240) (lf 47832446984211) (lf 47832446984211)) (node (lf 31339772813337) (lf 7084360466799689891884) (lf 31339772813337) (lf 31339772813337)) (node (lf 2056415) (lf 882796796832153638) (lf 2056415) (lf 2056415)) (node (lf 3293463) (lf 14497120324) (lf 3293463) (lf 3293463)))) (node (node (node (lf 11074183301) (lf 3318163) (lf 8560226106682844512324) (lf 11074183301)) (node (lf 417827) (lf 8264916047727113371672) (lf 417827) (lf 417827)) (node (lf 12953575583) (lf 138550679928886) (lf 12953575583) (lf 12953575583)) (node (lf 7852564549) (lf 1130533264412213352) (lf 7852564549) (lf 7852564549))) (node (node (lf 95118293049483) (lf 1134992876326379548) (lf 95118293049483) (lf 95118293049483)) (node (lf 4094009381) (lf 7822239228152575868956) (lf 4094009381) (lf 4094009381)) (node (lf 15906513093) (lf 1130494775330652172) (lf 15906513093) (lf 15906513093)) (node (lf 131407344877742) (lf 972891877848776712) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 12013707411) (lf 105558351282211) (lf 12013707411) (lf 12013707411)) (node (lf 93091568025198314593222676) (lf 864785690750451752) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 9003002018649834291348) (lf 138003206029334) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 2056427) (lf 91269531746326) (lf 2056427) (lf 2056427))) (node (node (lf 100615985488007) (lf 819734300642836496) (lf 100615985488007) (lf 100615985488007)) (node (lf 4362543129) (lf 105564659515436) (lf 4362543129) (lf 4362543129)) (node (lf 1843421) (lf 140754334040102) (lf 1843421) (lf 1843421)) (node (lf 3178789) (lf 129756331606096) (lf 3178789) (lf 3178789)))) (node (node (node (lf 10134560903) (lf 3408249) (lf 9076734941847163109446) (lf 10134560903)) (node (lf 8412526040113556504708) (lf 954846689523990552) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 614467) (lf 14227767368) (lf 614467) (lf 614467)) (node (lf 7449927751) (lf 140754334695542) (lf 7449927751) (lf 7449927751))) (node (node (lf 17043571204103) (lf 94568939094056) (lf 17043571204103) (lf 17043571204103)) (node (lf 7449468943) (lf 9298122869240100470812) (lf 7449468943) (lf 7449468943)) (node (lf 61028197523471) (lf 698140415144149006) (lf 61028197523471) (lf 61028197523471)) (node (lf 16443662547) (lf 9076870015751124008968) (lf 16443662547) (lf 16443662547))) (node (node (lf 46732801187861) (lf 117653516173379) (lf 46732801187861) (lf 46732801187861)) (node (lf 9002839869819446395028) (lf 954862082686615592) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 135804116164759) (lf 13288562758) (lf 135804116164759) (lf 135804116164759)) (node (lf 141304157438144) (lf 1153035863883120662) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 1261038683667202056) (lf 783705504831881232) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 1007679) (lf 7084369475098456277038) (lf 1007679) (lf 1007679)) (node (lf 15101321431) (lf 936856485035114564) (lf 15101321431) (lf 15101321431)) (node (lf 3522869) (lf 135255768875116) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 1597573) (lf 3260741) (lf 8560226090190170095654) (lf 1597573)) (node (lf 1269907) (lf 79170072281104) (lf 1269907) (lf 1269907)) (node (lf 4362575917) (lf 138550143057966) (lf 4362575917) (lf 4362575917)) (node (lf 1153045214564942040) (lf 1130533262130511942) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 79791760605869320014209030) (lf 819734300642795536) (lf 9003056057440805912656) (lf 79791760605869320014209030)) (node (lf 3825541159) (lf 864776894657396764) (lf 3825541159) (lf 3825541159)) (node (lf 126457193447558) (lf 10402988040) (lf 126457193447558) (lf 126457193447558)) (node (lf 7047028777) (lf 135249057988616) (lf 7047028777) (lf 7047028777))) (node (node (lf 783705509597364358) (lf 1135001672419213347) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 4362461201) (lf 7084333437505344225310) (lf 4362461201) (lf 4362461201)) (node (lf 16309199059) (lf 1130534357884059662) (lf 16309199059) (lf 16309199059)) (node (lf 1135041812513980628) (lf 127552879132686) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 7822230220957885309074) (lf 6346364587667236257808) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 135801968418967) (lf 14227767336) (lf 135801968418967) (lf 135801968418967)) (node (lf 761939) (lf 2097307) (lf 761939) (lf 761939)) (node (lf 3293449) (lf 135251071254566) (lf 3293449) (lf 3293449)))) (node (node (node (lf 2483134469) (lf 3473749) (lf 140751985377336) (lf 2483134469)) (node (lf 10551960982613777399830) (lf 783709901133512728) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12684992669) (lf 123157382692916) (lf 12684992669) (lf 12684992669)) (node (lf 1990891) (lf 1107999867945271376) (lf 1990891) (lf 1990891))) (node (node (lf 13624500363) (lf 954846689523949592) (lf 140753864687732) (lf 13624500363)) (node (lf 1400875) (lf 6715398554930970476572) (lf 1400875) (lf 1400875)) (node (lf 12101532530700077006856) (lf 1130534357481406472) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 139104127639725) (lf 7305793433487435923464) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 114908697059469) (lf 1008913530995081268) (lf 114908697059469) (lf 114908697059469)) (node (lf 12148170899) (lf 954849988058873886) (lf 12148170899) (lf 12148170899)) (node (lf 117112149942421) (lf 140754333892628) (lf 117112149942421) (lf 117112149942421)) (node (lf 135805122822326) (lf 130851816718356) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 87421443301523) (lf 6420178585559972954128) (lf 87421443301523) (lf 87421443301523)) (node (lf 4362543159) (lf 9297969755648862617644) (lf 4362543159) (lf 4362543159)) (node (lf 1728667) (lf 936839992360697894) (lf 1728667) (lf 1728667)) (node (lf 3490073) (lf 135253084520516) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1105927) (lf 3473761) (lf 1153035866970128452) (lf 1105927)) (node (lf 1466531) (lf 783709903281045528) (lf 1466531) (lf 1466531)) (node (lf 1581121) (lf 954868679756595264) (lf 1581121) (lf 1581121)) (node (lf 16443580645) (lf 1108013062084804712) (lf 16443580645) (lf 16443580645))) (node (node (lf 95117487743109) (lf 86865915215902) (lf 95117487743109) (lf 95117487743109)) (node (lf 59926403915789) (lf 864776895597117468) (lf 59926403915789) (lf 59926403915789)) (node (lf 15906611397) (lf 1130512367516958732) (lf 15906611397) (lf 15906611397)) (node (lf 131407344877742) (lf 9076734907762302648328) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 14161436819) (lf 12885426211) (lf 14161436819) (lf 14161436819)) (node (lf 134702322573477) (lf 1008900880973791272) (lf 134702322573477) (lf 134702322573477)) (node (lf 12617996332616565440534) (lf 1130534358420930582) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 14020088513050675216444) (lf 127553416003606) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 6715326495144419672198) (lf 954842291477217296) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 106115288719513) (lf 1008900880974069804) (lf 106115288719513) (lf 106115288719513)) (node (lf 16980353237) (lf 936849887965347896) (lf 16980353237) (lf 16980353237)) (node (lf 3309861) (lf 17181573200) (lf 3309861) (lf 3309861)))) (node (node (node (lf 11208351879) (lf 3539321) (lf 1098997069622706246) (lf 11208351879)) (node (lf 88859811084653856798556166) (lf 8265096191712208519192) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1663171) (lf 1135023662652096590) (lf 1663171) (lf 1663171)) (node (lf 6912794663) (lf 81372987424776) (lf 6912794663) (lf 6912794663))) (node (node (lf 25840603750411) (lf 13086818344) (lf 25840603750411) (lf 25840603750411)) (node (lf 131403384971407) (lf 774706000279437342) (lf 131403384971407) (lf 131403384971407)) (node (lf 100949364644899552838074382) (lf 738675560569667598) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16309182643) (lf 90169349013516) (lf 16309182643) (lf 16309182643))) (node (node (lf 117108257235091) (lf 639043) (lf 117108257235091) (lf 117108257235091)) (node (lf 31339772698647) (lf 864791188308672552) (lf 31339772698647) (lf 31339772698647)) (node (lf 8191327264458147414166) (lf 1769499) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3162371) (lf 1153049058022850582) (lf 3162371) (lf 3162371))) (node (node (lf 101715094462601) (lf 95667175669776) (lf 101715094462601) (lf 101715094462601)) (node (lf 1548467) (lf 100067235512366) (lf 1548467) (lf 1548467)) (node (lf 1843297) (lf 1044942876092203076) (lf 1843297) (lf 1843297)) (node (lf 3522871) (lf 135256305746036) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1597575) (lf 3211591) (lf 140751985229862) (lf 1597575)) (node (lf 10478164980977407000588) (lf 9298113855443775946768) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 4094074909) (lf 8265006135112823734324) (lf 4094074909) (lf 4094074909)) (node (lf 843843) (lf 1107994368239648838) (lf 843843) (lf 843843))) (node (node (lf 684626317392527492) (lf 79170072240144) (lf 9003074071839315427408) (lf 684626317392527492)) (node (lf 57728185999399) (lf 1008892084880736284) (lf 57728185999399) (lf 57728185999399)) (node (lf 57729259987013) (lf 828747552714588168) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638249700) (lf 972867688592605192) (lf 15638249700) (lf 15638249700))) (node (node (lf 1187857) (lf 11543273516) (lf 1187857) (lf 1187857)) (node (lf 3020234769) (lf 95668115193886) (lf 3020234769) (lf 3020234769)) (node (lf 8929188018558074372242) (lf 10403086356) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1135041811574325428) (lf 17181032462) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 1237015) (lf 684626313432203280) (lf 1237015) (lf 1237015)) (node (lf 9076653869361651925158) (lf 16912449576) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 104576584825608356753915930) (lf 882795697320525860) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3244301) (lf 114361557975096) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4630814725) (lf 3424599) (lf 7674737355146901635140) (lf 4630814725)) (node (lf 855771350710796430) (lf 83567715876888) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 4362592311) (lf 9298023804341949300790) (lf 4362592311) (lf 4362592311)) (node (lf 8929278100447367282850) (lf 138004280311912) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 24740957921293) (lf 13087473688) (lf 9076870068527682142312) (lf 24740957921293)) (node (lf 15772000427) (lf 9297942725255005323292) (lf 15772000427) (lf 15772000427)) (node (lf 1663115) (lf 140754333794312) (lf 1663115) (lf 1663115)) (node (lf 15906676909) (lf 8707745983091911983112) (lf 15906676909) (lf 15906676909))) (node (node (lf 936828446616682632) (lf 13087703092) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 16308920467) (lf 10603839518) (lf 16308920467) (lf 16308920467)) (node (lf 119311307415701) (lf 1130494776001740822) (lf 119311307415701) (lf 119311307415701)) (node (lf 7852597305) (lf 8560117993903508357140) (lf 7852597305) (lf 7852597305))) (node (node (lf 100615985504407) (lf 711647910793822224) (lf 100615985504407) (lf 100615985504407)) (node (lf 35737953542185) (lf 8264961094718503436332) (lf 35737953542185) (lf 35737953542185)) (node (lf 1810525) (lf 1044926383417786406) (lf 1810525) (lf 1810525)) (node (lf 3440925) (lf 127556637229126) (lf 3440925) (lf 3440925)))) (node (node (node (lf 4764803079) (lf 3309923) (lf 8707908145663846449220) (lf 4764803079)) (node (lf 88255274414891845003001860) (lf 810731500642664472) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 106115624304824) (lf 116561118134336) (lf 106115624304824) (lf 106115624304824)) (node (lf 15906676933) (lf 1130534364192292972) (lf 15906676933) (lf 15906676933))) (node (node (lf 11611021453) (lf 86866250981406) (lf 11611021453) (lf 11611021453)) (node (lf 1062952877763674276) (lf 105563585773596) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 990906280788394124) (lf 1044920335097200652) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 909417) (lf 1108004264716713992) (lf 909417) (lf 909417))) (node (node (lf 29138736029715) (lf 13086867528) (lf 29138736029715) (lf 29138736029715)) (node (lf 101716973625493) (lf 864786790262095912) (lf 101716973625493) (lf 101716973625493)) (node (lf 122610110881991) (lf 16845684774) (lf 122610110881991) (lf 122610110881991)) (node (lf 141304224719037) (lf 17181098006) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 7896026205551489900678) (lf 6715389541134645952528) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 101717040857240) (lf 116559775957036) (lf 101717040857240) (lf 101717040857240)) (node (lf 16980353181) (lf 1130531062167699512) (lf 16980353181) (lf 16980353181)) (node (lf 3227943) (lf 16376332404) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13356032135) (lf 3391869) (lf 8781695123058330501190) (lf 13356032135)) (node (lf 127005875364007) (lf 138548666662936) (lf 127005875364007) (lf 127005875364007)) (node (lf 97926681115941660810297348) (lf 16912449614) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638257831) (lf 82472499068936) (lf 15638257831) (lf 15638257831))) (node (node (lf 43433863667727) (lf 1597480) (lf 43433863667727) (lf 43433863667727)) (node (lf 1071961176664260774) (lf 86866250760222) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 44535523123217) (lf 1130504671069667342) (lf 44535523123217) (lf 44535523123217)) (node (lf 8389566549) (lf 129751768203276) (lf 8389566549) (lf 8389566549))) (node (node (lf 86321931657349) (lf 1135023662652096579) (lf 86321931657349) (lf 86321931657349)) (node (lf 34638307581975) (lf 12214255656) (lf 34638307581975) (lf 34638307581975)) (node (lf 9076798001593970114710) (lf 15570526312) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3260675) (lf 101166076067876) (lf 3260675) (lf 3260675))) (node (node (lf 119307280490633) (lf 9297969740255699828752) (lf 119307280490633) (lf 119307280490633)) (node (lf 1564851) (lf 9298023799943902789678) (lf 1564851) (lf 1564851)) (node (lf 1585320401457348688) (lf 1071964473856475204) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3506491) (lf 972868789983297572) (lf 3506491) (lf 3506491)))))) (node (node (node (node (node (lf 548871) (lf 3440961) (lf 9002839860469435924516) (lf 548871)) (node (lf 972878684850667668) (lf 8264961079325340647440) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1466523) (lf 954858784151945262) (lf 1466523) (lf 1466523)) (node (lf 141302345490641) (lf 936857584546742342) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 40133852274697) (lf 3539325) (lf 9076897071433748742214) (lf 40133852274697)) (node (lf 1035923583015338118) (lf 8264852999531353325596) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1026937276495052932) (lf 123159664394326) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16577781927) (lf 108860778528776) (lf 16577781927) (lf 16577781927))) (node (node (lf 87420906365063) (lf 810742495423397932) (lf 87420906365063) (lf 87420906365063)) (node (lf 3154485289) (lf 7084324430306089467934) (lf 3154485289) (lf 3154485289)) (node (lf 53331750363153) (lf 1130517865209397262) (lf 53331750363153) (lf 53331750363153)) (node (lf 139104664576213) (lf 140751985016844) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 117110136316053) (lf 14362894422) (lf 117110136316053) (lf 117110136316053)) (node (lf 101717107957911) (lf 5235081256) (lf 101717107957911) (lf 101717107957911)) (node (lf 123159866687700) (lf 16846274670) (lf 123159866687700) (lf 123159866687700)) (node (lf 3449251) (lf 135250937036836) (lf 3449251) (lf 3449251)))) (node (node (node (lf 7158066364012550996100) (lf 3408201) (lf 1153052357631524902) (lf 7158066364012550996100)) (node (lf 846763051944411276) (lf 138548129792016) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12953559221) (lf 12080185396) (lf 12953559221) (lf 12953559221)) (node (lf 1990885) (lf 1044949473161969744) (lf 1990885) (lf 1990885))) (node (node (lf 83572548509828) (lf 9664225296) (lf 1071984269159415912) (lf 83572548509828)) (node (lf 31338833158153) (lf 6715389547731715719196) (lf 31338833158153) (lf 31338833158153)) (node (lf 57729796874309) (lf 1130512367248523272) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906726091) (lf 972868788104249352) (lf 15906726091) (lf 15906726091))) (node (node (lf 44531361898505) (lf 11677319203) (lf 44531361898505) (lf 44531361898505)) (node (lf 4362412049) (lf 7896026205547059920926) (lf 4362412049) (lf 4362412049)) (node (lf 12544308438262509879316) (lf 1130517865612050452) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 13798700558169410289718) (lf 1071975468100337678) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 47832447000599) (lf 6420169578360718196752) (lf 47832447000599) (lf 47832447000599)) (node (lf 1515577) (lf 7895990184446622285868) (lf 1515577) (lf 1515577)) (node (lf 1810587) (lf 1071946881670430756) (lf 1810587) (lf 1810587)) (node (lf 3277077) (lf 17181376568) (lf 3277077) (lf 3277077)))) (node (node (node (lf 10000375941) (lf 3391835) (lf 9002902928456405270596) (lf 10000375941)) (node (lf 303139) (lf 6420241640352802766872) (lf 303139) (lf 303139)) (node (lf 4228243487) (lf 116560447045686) (lf 4228243487) (lf 4228243487)) (node (lf 7047258149) (lf 138005219836022) (lf 7047258149) (lf 7047258149))) (node (node (lf 86321394720907) (lf 85767142006812) (lf 1153052362329145452) (lf 86321394720907)) (node (lf 3020251173) (lf 7084369465202851627036) (lf 3020251173) (lf 3020251173)) (node (lf 13624713357) (lf 10403020812) (lf 13624713357) (lf 13624713357)) (node (lf 7449927759) (lf 8560181037701221892104) (lf 7449927759) (lf 7449927759))) (node (node (lf 1204243) (lf 1135007169977540662) (lf 1204243) (lf 1204243)) (node (lf 64324987297813) (lf 783720896249823272) (lf 64324987297813) (lf 64324987297813)) (node (lf 9003002018649834406036) (lf 1130512368188047382) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1024123) (lf 8707908119275567382548) (lf 1024123) (lf 1024123))) (node (node (lf 100615985488019) (lf 86871082516496) (lf 100615985488019) (lf 100615985488019)) (node (lf 3825639449) (lf 7896071249239915102252) (lf 3825639449) (lf 3825639449)) (node (lf 6241820701) (lf 1130534359494672422) (lf 6241820701) (lf 6241820701)) (node (lf 3440927) (lf 17181491270) (lf 3440927) (lf 3440927)))) (node (node (node (lf 4764917767) (lf 3482023) (lf 8560226107782356140102) (lf 4764917767)) (node (lf 1026919682631049378) (lf 864774696573861912) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 140750441906360) (lf 123151745400904) (lf 140750441906360) (lf 140750441906360)) (node (lf 1892455) (lf 1130538762373087342) (lf 1892455) (lf 1892455))) (node (node (lf 6346382602072256233604) (lf 10603749406) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 3154468903) (lf 10469621788) (lf 3154468903) (lf 3154468903)) (node (lf 61028331806791) (lf 1107970729880502284) (lf 61028331806791) (lf 61028331806791)) (node (lf 1657385143260479568) (lf 9076842994153359736840) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 46732801155093) (lf 589891) (lf 46732801155093) (lf 46732801155093)) (node (lf 6936804533563976614036) (lf 11677319208) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 135804250415255) (lf 16845930564) (lf 135804250415255) (lf 135804250415255)) (node (lf 141304224555201) (lf 972891878788300822) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 1261038683667218452) (lf 94567664025616) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 1007677) (lf 138550008840236) (lf 1007677) (lf 1007677)) (node (lf 6376054863) (lf 140754334187576) (lf 6376054863) (lf 6376054863)) (node (lf 3391797) (lf 134155988795496) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1106053) (lf 3178821) (lf 1153049058962374692) (lf 1106053)) (node (lf 253979) (lf 8265006115321614434320) (lf 253979) (lf 253979)) (node (lf 2056347) (lf 116559910174766) (lf 2056347) (lf 2056347)) (node (lf 141302345441489) (lf 1044943975603830854) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 79791760533807327459983364) (lf 774698303698001936) (lf 140751985573968) (lf 79791760533807327459983364)) (node (lf 31338833174565) (lf 783712100156768284) (lf 31338833174565) (lf 31338833174565)) (node (lf 98531217821732469624815622) (lf 698136016694919176) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 860233) (lf 129751499767816) (lf 860233) (lf 860233))) (node (node (lf 96217938911367) (lf 107213927022636) (lf 96217938911367) (lf 96217938911367)) (node (lf 4362461225) (lf 9297933719155262193694) (lf 4362461225) (lf 4362461225)) (node (lf 15034097808) (lf 1130531059349127182) (lf 15034097808) (lf 15034097808)) (node (lf 139104664461493) (lf 91268994875406) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 117110136283269) (lf 16912449603) (lf 117110136283269) (lf 117110136283269)) (node (lf 135802102669479) (lf 589864) (lf 135802102669479) (lf 135802102669479)) (node (lf 123159866687640) (lf 16510050422) (lf 123159866687640) (lf 123159866687640)) (node (lf 3383707) (lf 14496874534) (lf 3383707) (lf 3383707)))) (node (node (node (lf 2483101701) (lf 3375445) (lf 1044953873154637880) (lf 2483101701)) (node (lf 8117414155484147122316) (lf 7084261376612771282968) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12685058221) (lf 116560312827956) (lf 12685058221) (lf 12685058221)) (node (lf 1990887) (lf 1130534362313244752) (lf 1990887) (lf 1990887))) (node (node (lf 13624254603) (lf 83567716098072) (lf 1108016364713328750) (lf 13624254603)) (node (lf 7046897705) (lf 7895981168451274506268) (lf 7046897705) (lf 7046897705)) (node (lf 12101532530700077023300) (lf 1044920334828765192) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 7315742765) (lf 7674674271766769500168) (lf 7315742765) (lf 7315742765))) (node (node (lf 5435957261) (lf 98961281540148) (lf 5435957261) (lf 5435957261)) (node (lf 1466419) (lf 7822284265248361283614) (lf 1466419) (lf 1466419)) (node (lf 119311307530437) (lf 1130533258775068692) (lf 119311307530437) (lf 119311307530437)) (node (lf 135805928259766) (lf 1153052356020912142) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 30238650327047) (lf 85771570872336) (lf 30238650327047) (lf 30238650327047)) (node (lf 3825655861) (lf 810742495758942252) (lf 3825655861) (lf 3825655861)) (node (lf 1826971) (lf 1130511269750145062) (lf 1826971) (lf 1826971)) (node (lf 3375385) (lf 127556503011396) (lf 3375385) (lf 3375385)))) (node (node (node (lf 13221666949) (lf 3375457) (lf 8707800059272789360708) (lf 13221666949)) (node (lf 1351843) (lf 94568200896536) (lf 1351843) (lf 1351843)) (node (lf 12819292335) (lf 105558351347776) (lf 12819292335) (lf 12819292335)) (node (lf 7852564517) (lf 1071984265065775208) (lf 7852564517) (lf 7852564517))) (node (node (lf 10537246859) (lf 1135014318951071772) (lf 10537246859) (lf 10537246859)) (node (lf 3020201997) (lf 9297978754052024352796) (lf 3020201997) (lf 3020201997)) (node (lf 14027366541) (lf 1130504670935449612) (lf 14027366541) (lf 14027366541)) (node (lf 131407344877742) (lf 8560226073697495678984) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 14161191059) (lf 963875879145439267) (lf 14161191059) (lf 14161191059)) (node (lf 101716973740197) (lf 94562832187432) (lf 101716973740197) (lf 101716973740197)) (node (lf 1761367) (lf 1044920335768289302) (lf 1761367) (lf 1761367)) (node (lf 2072701) (lf 108861718052886) (lf 2072701) (lf 2072701))) (node (node (lf 118208171532423) (lf 864770297587630096) (lf 118208171532423) (lf 118208171532423)) (node (lf 3825541145) (lf 963864884029227052) (lf 3825541145) (lf 3825541145)) (node (lf 16980386013) (lf 882806692436803640) (lf 16980386013) (lf 16980386013)) (node (lf 3195173) (lf 130855843250256) (lf 3195173) (lf 3195173)))) (node (node (node (lf 11208302727) (lf 3424633) (lf 1153035867104346182) (lf 11208302727)) (node (lf 1368103) (lf 1134990677303164952) (lf 1368103) (lf 1368103)) (node (lf 680003) (lf 14362001480) (lf 680003) (lf 680003)) (node (lf 7449927719) (lf 76974940848136) (lf 7449927719) (lf 7449927719))) (node (node (lf 25840603766799) (lf 95668450738216) (lf 25840603766799) (lf 25840603766799)) (node (lf 61026049777679) (lf 117658213859356) (lf 61026049777679) (lf 61026049777679)) (node (lf 100949364644900102929465414) (lf 1130485979371716622) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16443662515) (lf 1153055654153191432) (lf 16443662515) (lf 16443662515))) (node (node (lf 83418980840614172431630340) (lf 123151745400899) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 9002857884217955877012) (lf 1008905279020367912) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 135804653068487) (lf 16845946950) (lf 135804653068487) (lf 135804653068487)) (node (lf 141304157438144) (lf 1108004265656238102) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 84122774184073) (lf 783705505234534416) (lf 84122774184073) (lf 84122774184073)) (node (lf 1007667) (lf 819750794525327406) (lf 1007667) (lf 1007667)) (node (lf 15101321375) (lf 1130517868833275972) (lf 15101321375) (lf 15101321375)) (node (lf 3359031) (lf 17181802604) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1138823) (lf 3293509) (lf 9076734924254977064998) (lf 1138823)) (node (lf 1269899) (lf 9664266256) (lf 1269899) (lf 1269899)) (node (lf 4362575901) (lf 8264961099116549947444) (lf 4362575901) (lf 4362575901)) (node (lf 1153045214564942032) (lf 1071965573368102982) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 79791760605869320014209028) (lf 864770297587589136) (lf 9076843033735778336848) (lf 79791760605869320014209028)) (node (lf 2751782921) (lf 85766739132444) (lf 2751782921) (lf 2751782921)) (node (lf 1035945575395639430) (lf 16845438984) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15638249700) (lf 17180983304) (lf 15638249700) (lf 15638249700))) (node (node (lf 783713206245908618) (lf 1135001672419401772) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 532527) (lf 783713201413275678) (lf 532527) (lf 532527)) (node (lf 14295916691) (lf 1107970730014720014) (lf 14295916691) (lf 14295916691)) (node (lf 1135041812513980596) (lf 130851414065166) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 7822230218758660702340) (lf 6641512492847125954576) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 135802505322663) (lf 14362001448) (lf 135802505322663) (lf 135802505322663)) (node (lf 761931) (lf 2097403) (lf 761931) (lf 761931)) (node (lf 3457291) (lf 17181229094) (lf 3457291) (lf 3457291)))) (node (node (node (lf 4630618117) (lf 3539285) (lf 9003056044246666379320) (lf 4630618117)) (node (lf 10551960982613777399822) (lf 810731499300388888) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 16980091053) (lf 138550545711156) (lf 16980091053) (lf 16980091053)) (node (lf 1925315) (lf 1130538760359821392) (lf 1925315) (lf 1925315))) (node (node (lf 7453250302387237781643) (lf 1134990677303123992) (lf 140753998905462) (lf 7453250302387237781643)) (node (lf 3154485291) (lf 7084333436405832597532) (lf 3154485291) (lf 3154485291)) (node (lf 1663051) (lf 1130537656016338952) (lf 1663051) (lf 1663051)) (node (lf 15906726061) (lf 7674728314962298044424) (lf 15906726061) (lf 15906726061))) (node (node (lf 114908697059465) (lf 1135006070465912884) (lf 114908697059465) (lf 114908697059465)) (node (lf 16308936883) (lf 963857187447832606) (lf 16308936883) (lf 16308936883)) (node (lf 134705007239381) (lf 10403102742) (lf 134705007239381) (lf 134705007239381)) (node (lf 7986913385) (lf 135249863294996) (lf 7986913385) (lf 7986913385))) (node (node (lf 100615582834835) (lf 6641539514444890226704) (lf 100615582834835) (lf 100615582834835)) (node (lf 31339772715033) (lf 98967589650476) (lf 31339772715033) (lf 31339772715033)) (node (lf 2056395) (lf 1130517866820010022) (lf 2056395) (lf 2056395)) (node (lf 3522841) (lf 17181474884) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1006706695) (lf 3490145) (lf 1044953873959944260) (lf 1006706695)) (node (lf 1351717) (lf 7822203197156533583896) (lf 1351717) (lf 1351717)) (node (lf 1441187619047702584) (lf 1135012667535769664) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15638241477) (lf 1130538761970434152) (lf 15638241477) (lf 15638241477))) (node (node (lf 9731940485) (lf 774706001822973982) (lf 9731940485) (lf 9731940485)) (node (lf 130303739125925) (lf 7822284264148849655836) (lf 130303739125925) (lf 130303739125925)) (node (lf 14832672909) (lf 936833944040112140) (lf 14832672909) (lf 14832672909)) (node (lf 7449976937) (lf 1153035862943596552) (lf 7449976937) (lf 7449976937))) (node (node (lf 7748434236364146507923) (lf 12885450816) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 134702322573461) (lf 1135001672419213352) (lf 134702322573461) (lf 134702322573461)) (node (lf 12618104422856248672278) (lf 11007123492) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 14020088513050138345532) (lf 129752439291926) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 7895918115861830975622) (lf 1134986279256391696) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 106115288703129) (lf 11543363628) (lf 106115288703129) (lf 106115288703129)) (node (lf 14832803997) (lf 1130517868027969592) (lf 14832803997) (lf 14832803997)) (node (lf 3326245) (lf 15571026024) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13355835527) (lf 3187075) (lf 1108004268877463622) (lf 13355835527)) (node (lf 88859811120682653817520134) (lf 116558433779736) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1728707) (lf 14227767374) (lf 1728707) (lf 1728707)) (node (lf 16040927463) (lf 7305577260705321746440) (lf 16040927463) (lf 16040927463))) (node (node (lf 43432789794827) (lf 123158389325864) (lf 43432789794827) (lf 43432789794827)) (node (lf 131404458746023) (lf 783713199668396062) (lf 131404458746023) (lf 131404458746023)) (node (lf 1712209) (lf 747682759824424974) (lf 1712209) (lf 1712209)) (node (lf 9224480056519836713138) (lf 114358605185036) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 99516339626131) (lf 1597518) (lf 99516339626131) (lf 99516339626131)) (node (lf 65424767508519) (lf 100060793061416) (lf 65424767508519) (lf 65424767508519)) (node (lf 9076798002144061571222) (lf 1769627) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3195139) (lf 1153052356557783062) (lf 3195139) (lf 3195139))) (node (node (lf 119307280507017) (lf 810727102596153360) (lf 119307280507017) (lf 119307280507017)) (node (lf 1548459) (lf 864786791201767470) (lf 1548459) (lf 1548459)) (node (lf 1585320401457348688) (lf 1130531062973005892) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3359035) (lf 17181868148) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1204363) (lf 3227975) (lf 8707908129171172032550) (lf 1204363)) (node (lf 10478164998020038606868) (lf 116557896908816) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 8389107765) (lf 9298023803242437673012) (lf 8389107765) (lf 8389107765)) (node (lf 942147) (lf 1130538759688732742) (lf 942147) (lf 942147))) (node (node (lf 684626317392527492) (lf 107212048023568) (lf 9076897076931306881104) (lf 684626317392527492)) (node (lf 57727112241161) (lf 1134992876326158364) (lf 57727112241161) (lf 57727112241161)) (node (lf 40136939708425) (lf 1130504670667014152) (lf 40136939708425) (lf 40136939708425)) (node (lf 1908966) (lf 8560027915313891016712) (lf 1908966) (lf 1908966))) (node (node (lf 9346855575561) (lf 13087637548) (lf 9346855575561) (lf 9346855575561)) (node (lf 368681) (lf 8264952079822667284510) (lf 368681) (lf 368681)) (node (lf 1744981) (lf 1130494775867523092) (lf 1744981) (lf 1744981)) (node (lf 2023543) (lf 8781388847497343172622) (lf 2023543) (lf 2023543))) (node (node (lf 17044108140563) (lf 83572547584016) (lf 17044108140563) (lf 17044108140563)) (node (lf 9076653869361651925142) (lf 6715398563727063498796) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1827037) (lf 891802896575283236) (lf 1827037) (lf 1827037)) (node (lf 3162383) (lf 14497022008) (lf 3162383) (lf 3162383)))) (node (node (node (lf 9463472261) (lf 3473751) (lf 972886384317087812) (lf 9463472261)) (node (lf 999886538786652302) (lf 954846689523728408) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 4362592303) (lf 105565330604086) (lf 4362592303) (lf 4362592303)) (node (lf 1876069) (lf 138004548747372) (lf 1876069) (lf 1876069))) (node (node (lf 24740957888517) (lf 107212853018652) (lf 1153052362060709992) (lf 24740957888517)) (node (lf 11745452171) (lf 95667980976156) (lf 11745452171) (lf 11745452171)) (node (lf 14027415749) (lf 698136016963354636) (lf 14027415749) (lf 14027415749)) (node (lf 16980484269) (lf 8781532959386884407304) (lf 16980484269) (lf 16980484269))) (node (node (lf 936828446616682632) (lf 864791188308672547) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 8929043885775664726162) (lf 116558836432926) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 134704738771093) (lf 1130504671606538262) (lf 134704738771093) (lf 134704738771093)) (node (lf 206716105818216) (lf 9002947938064399990804) (lf 206716105818216) (lf 206716105818216))) (node (node (lf 118208171548823) (lf 711647911196475408) (lf 118208171548823) (lf 118208171548823)) (node (lf 35737953542169) (lf 9297978762848117375020) (lf 35737953542169) (lf 35737953542169)) (node (lf 6510321749) (lf 1130531060959739942) (lf 6510321749) (lf 6510321749)) (node (lf 3490077) (lf 129755660517446) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1543626759) (lf 3342691) (lf 8781695121958818873412) (lf 1543626759)) (node (lf 99517413499013) (lf 8264952076524132401176) (lf 99517413499013) (lf 99517413499013)) (node (lf 1153027620231151800) (lf 117660629778496) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15906676901) (lf 1130537662727225452) (lf 15906676901) (lf 15906676901))) (node (node (lf 95118293049477) (lf 107212987547678) (lf 95118293049477) (lf 95118293049477)) (node (lf 1062944631225090188) (lf 954848888547246108) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1062963874826322060) (lf 1130531059214909452) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 909393) (lf 140751984984072) (lf 909393) (lf 909393))) (node (node (lf 29139004465171) (lf 116553870278723) (lf 29139004465171) (lf 29139004465171)) (node (lf 134702591025317) (lf 95662343831592) (lf 134702591025317) (lf 134702591025317)) (node (lf 135804653084887) (lf 12349300792) (lf 135804653084887) (lf 135804653084887)) (node (lf 9445872513900345131228) (lf 7305793441184017317910) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 7896026205551422750854) (lf 7084324422609508073488) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 105565532897432) (lf 8265105209906579554348) (lf 105565532897432) (lf 105565532897432)) (node (lf 1826911) (lf 1130533261190987832) (lf 1826911) (lf 1826911)) (node (lf 3260711) (lf 16510550134) (lf 3260711) (lf 3260711)))) (node (node (node (lf 7305658333200028598407) (lf 3416479) (lf 9003056051943247773766) (lf 7305658333200028598407)) (node (lf 127005338427527) (lf 6346391615862070296604) (lf 127005338427527) (lf 127005338427527)) (node (lf 11953940565910645915652) (lf 117661971955796) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16577847527) (lf 90169080578056) (lf 16577847527) (lf 16577847527))) (node (node (lf 81604190059559036492267526) (lf 783720896249823267) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 1071952929991475342) (lf 954849988058611742) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 6510223439) (lf 882790748645785614) (lf 6510223439) (lf 6510223439)) (node (lf 8389566517) (lf 134149814779916) (lf 8389566517) (lf 8389566517))) (node (node (lf 99516339658901) (lf 14227767331) (lf 99516339658901) (lf 99516339658901)) (node (lf 65424633159703) (lf 954868679756480552) (lf 65424633159703) (lf 65424633159703)) (node (lf 123709622509781) (lf 15570264168) (lf 123709622509781) (lf 123709622509781)) (node (lf 3293443) (lf 114360215797796) (lf 3293443) (lf 3293443))) (node (node (lf 119309428007061) (lf 98965710602256) (lf 119309428007061) (lf 119309428007061)) (node (lf 1564843) (lf 105564793733166) (lf 1564843) (lf 1564843)) (node (lf 193520556818512) (lf 1130537660042870852) (lf 193520556818512) (lf 193520556818512)) (node (lf 3522875) (lf 8560036937906308562980) (lf 3522875) (lf 3522875)))))) (node (node (node (node (node (lf 155659) (lf 3506497) (lf 140751985213476) (lf 155659)) (node (lf 972878684850667656) (lf 9297978747454954586128) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 2056371) (lf 963865983540903982) (lf 2056371) (lf 2056371)) (node (lf 123709890961617) (lf 1130517868967493702) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 40134926016521) (lf 3383707) (lf 1044953874765250640) (lf 40134926016521)) (node (lf 1035927981061849222) (lf 9297870667660967264284) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1630279) (lf 138552827412566) (lf 1630279) (lf 1630279)) (node (lf 15503777959) (lf 114358336749576) (lf 15503777959) (lf 15503777959))) (node (node (lf 96216999387271) (lf 864785690750451747) (lf 96216999387271) (lf 96216999387271)) (node (lf 4362461229) (lf 774706002561171486) (lf 4362461229) (lf 4362461229)) (node (lf 5436416017) (lf 118757658837006) (lf 5436416017) (lf 5436416017)) (node (lf 139104664576181) (lf 8707908114877520871436) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 99516339626117) (lf 1135030259721961539) (lf 99516339626117) (lf 99516339626117)) (node (lf 135802102669491) (lf 117653516124200) (lf 135802102669491) (lf 135802102669491)) (node (lf 1008925627905638552) (lf 16375832692) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3482023) (lf 17181212708) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1089541) (lf 3457353) (lf 972891881070002232) (lf 1089541)) (node (lf 990878240020267148) (lf 702645109585575960) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12953559213) (lf 12080234548) (lf 12953559213) (lf 12953559213)) (node (lf 1876163) (lf 1130531063778312272) (lf 1876163) (lf 1876163))) (node (node (lf 1006739467) (lf 13087408144) (lf 1099005866923688040) (lf 1006739467)) (node (lf 57728185999397) (lf 7084324429206577840156) (lf 57728185999397) (lf 57728185999397)) (node (lf 44535120437257) (lf 936833943771676680) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040943787) (lf 8560036922513145774088) (lf 16040943787) (lf 16040943787))) (node (node (lf 5435957263) (lf 11677491246) (lf 5435957263) (lf 5435957263)) (node (lf 532521) (lf 9297978755151535980574) (lf 532521) (lf 532521)) (node (lf 12544308434414017740820) (lf 138003206012948) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 135805995245751) (lf 140751985033230) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 30238650327059) (lf 7084252365015470014480) (lf 30238650327059) (lf 30238650327059)) (node (lf 35737953558581) (lf 8264925065921484406828) (lf 35737953558581) (lf 35737953558581)) (node (lf 1827027) (lf 1107975676541976612) (lf 1827027) (lf 1827027)) (node (lf 3211543) (lf 108864805060676) (lf 3211543) (lf 3211543)))) (node (node (node (lf 11074117765) (lf 3440987) (lf 9076689904751377694788) (lf 11074117765)) (node (lf 319523) (lf 7084324427007554584600) (lf 319523) (lf 319523)) (node (lf 12953575607) (lf 117659958689846) (lf 12953575607) (lf 12953575607)) (node (lf 7315693637) (lf 17181638811) (lf 7315693637) (lf 7315693637))) (node (node (lf 95117487743115) (lf 954848888547205148) (lf 1153056760509939822) (lf 95117487743115)) (node (lf 24741897609229) (lf 819740898920677404) (lf 24741897609229) (lf 24741897609229)) (node (lf 15906463885) (lf 738675560435449868) (lf 15906463885) (lf 15906463885)) (node (lf 7449731119) (lf 8707754990291166740488) (lf 7449731119) (lf 7449731119))) (node (node (lf 1543675923) (lf 12214362166) (lf 1543675923) (lf 1543675923)) (node (lf 93091568025198314593337380) (lf 810742494416699432) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 9002984002601856041108) (lf 936833944711200790) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2072827) (lf 1153049057888632852) (lf 2072827) (lf 2072827))) (node (node (lf 118208171532435) (lf 774698303698042896) (lf 118208171532435) (lf 118208171532435)) (node (lf 35737953443865) (lf 8265006130714777223212) (lf 35737953443865) (lf 35737953443865)) (node (lf 8389369885) (lf 1107976778201088038) (lf 8389369885) (lf 8389369885)) (node (lf 3473695) (lf 14497218640) (lf 3473695) (lf 3473695)))) (node (node (node (lf 4765048839) (lf 3252619) (lf 8707800060372300988486) (lf 4765048839)) (node (lf 1026915284114751620) (lf 9298023787849274884120) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 565315) (lf 138546787237960) (lf 565315) (lf 565315)) (node (lf 7047274567) (lf 140754334629998) (lf 7047274567) (lf 7047274567))) (node (node (lf 1171471) (lf 13087522846) (lf 1171471) (lf 1171471)) (node (lf 3154436111) (lf 9298113862040845713436) (lf 3154436111) (lf 3154436111)) (node (lf 44535523106831) (lf 1130538755796418572) (lf 44535523106831) (lf 44535523106831)) (node (lf 7986913395) (lf 1153049057083326472) (lf 7986913395) (lf 7986913395))) (node (node (lf 29139004465157) (lf 1597512) (lf 29139004465157) (lf 29139004465157)) (node (lf 9002857885867424759972) (lf 864790088797028392) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 135804116164807) (lf 13288128539) (lf 135804116164807) (lf 135804116164807)) (node (lf 17249042656) (lf 8560226081394077073430) (lf 17249042656) (lf 17249042656))) (node (node (lf 10330428896601853558792) (lf 6715398548333900709904) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 516147) (lf 7896017207143898185774) (lf 516147) (lf 516147)) (node (lf 6376054815) (lf 891820488761327684) (lf 6376054815) (lf 6376054815)) (node (lf 3424565) (lf 135255500439656) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1138821) (lf 3195205) (lf 8560118003799113007142) (lf 1138821)) (node (lf 1286299) (lf 9298023783451228373008) (lf 1286299) (lf 1286299)) (node (lf 9224227824150015983770) (lf 117659421818926) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 9445746397716005191888) (lf 1130531063107223622) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 79791760605864921497911300) (lf 774698305241579536) (lf 8707908152260916215888) (lf 79791760605864921497911300)) (node (lf 22542605918217) (lf 810733698323644444) (lf 22542605918217) (lf 22542605918217)) (node (lf 126458200121538) (lf 1130481580922486792) (lf 126458200121538) (lf 126458200121538)) (node (lf 860201) (lf 130851011411976) (lf 860201) (lf 860201))) (node (node (lf 6420178585566483398790) (lf 1008900885470511148) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 3154452497) (lf 94568603549726) (lf 3154452497) (lf 3154452497)) (node (lf 5839167571) (lf 1062934733740933134) (lf 5839167571) (lf 5839167571)) (node (lf 139104664330421) (lf 114358739402766) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 6641530511650192507012) (lf 16913031292) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 135802102669463) (lf 639016) (lf 135802102669463) (lf 135802102669463)) (node (lf 123159866671256) (lf 16509788278) (lf 123159866671256) (lf 123159866671256)) (node (lf 3178761) (lf 127554489745446) (lf 3178761) (lf 3178761)))) (node (node (node (lf 4630585349) (lf 3391829) (lf 1098997068683182136) (lf 4630585349)) (node (lf 1302559) (lf 86871619387416) (lf 1302559) (lf 1302559)) (node (lf 12685058205) (lf 117659824472116) (lf 12685058205) (lf 12685058205)) (node (lf 1892547) (lf 1098992668690514000) (lf 1892547) (lf 1892547))) (node (node (lf 11476787339) (lf 107212584845336) (lf 140753462034542) (lf 11476787339)) (node (lf 7046766601) (lf 9297933718055750565916) (lf 7046766601) (lf 7046766601)) (node (lf 12101424440460528091144) (lf 1130531058946473992) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 8389500973) (lf 8560117987306438590472) (lf 8389500973) (lf 8389500973))) (node (node (lf 5435957257) (lf 963869282075697204) (lf 5435957257) (lf 5435957257)) (node (lf 3691421747) (lf 9298023791147809767454) (lf 3691421747) (lf 3691421747)) (node (lf 134704738771155) (lf 1098963531162615828) (lf 134704738771155) (lf 134704738771155)) (node (lf 135805928128694) (lf 107762072190996) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 47832447049751) (lf 711647908646338576) (lf 47832447049751) (lf 47832447049751)) (node (lf 35737953558569) (lf 810742496161595436) (lf 35737953558569) (lf 35737953558569)) (node (lf 1728715) (lf 891803996086911014) (lf 1728715) (lf 1728715)) (node (lf 3408153) (lf 129755526299716) (lf 3408153) (lf 3408153)))) (node (node (node (lf 13221798021) (lf 3408225) (lf 8781587035567761784900) (lf 13221798021)) (node (lf 1368227) (lf 7084333434206809341976) (lf 1368227) (lf 1368227)) (node (lf 12819292319) (lf 1135012667535720512) (lf 12819292319) (lf 12819292319)) (node (lf 6778560549) (lf 1130534363923857512) (lf 6778560549) (lf 6778560549))) (node (node (lf 11610988683) (lf 10469531676) (lf 11610988683) (lf 11610988683)) (node (lf 7315234853) (lf 100066027552796) (lf 7315234853) (lf 7315234853)) (node (lf 14832771213) (lf 882790748511567884) (lf 14832771213) (lf 14832771213)) (node (lf 16040935598) (lf 8707800026287440527368) (lf 16040935598) (lf 16040935598))) (node (node (lf 12013723795) (lf 963875879145463872) (lf 12013723795) (lf 12013723795)) (node (lf 101716973740181) (lf 94563234840616) (lf 101716973740181) (lf 101716973740181)) (node (lf 65426780905495) (lf 1130531059885998102) (lf 65426780905495) (lf 65426780905495)) (node (lf 14020088513050675347548) (lf 114359276273686) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 118209782210711) (lf 79169669365776) (lf 118209782210711) (lf 118209782210711)) (node (lf 106115288719541) (lf 1135001672419442732) (lf 106115288719541) (lf 106115288719541)) (node (lf 15101304989) (lf 1130511270958104632) (lf 15101304989) (lf 15101304989)) (node (lf 3227941) (lf 134154378182736) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13355786375) (lf 3449251) (lf 1044953874094161990) (lf 13355786375)) (node (lf 30239724216359) (lf 10201137176) (lf 30239724216359) (lf 30239724216359)) (node (lf 1614019) (lf 15033172040) (lf 1614019) (lf 1614019)) (node (lf 7986798663) (lf 78074452492296) (lf 7986798663) (lf 7986798663))) (node (node (lf 43432789811215) (lf 4832165923) (lf 43432789811215) (lf 43432789811215)) (node (lf 96218744414351) (lf 123155772080156) (lf 96218744414351) (lf 96218744414351)) (node (lf 100948774286038799349235726) (lf 10403037198) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16577880275) (lf 1153056753664835592) (lf 16577880275) (lf 16577880275))) (node (node (lf 86321931657363) (lf 123158389325902) (lf 86321931657363) (lf 86321931657363)) (node (lf 9002857885867424645268) (lf 1135006070465789992) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 135804116066455) (lf 13959913552) (lf 135804116066455) (lf 135804116066455)) (node (lf 17248813248) (lf 140751985098774) (lf 17248813248) (lf 17248813248))) (node (node (lf 101715094462613) (lf 7822203192758487072784) (lf 101715094462613) (lf 101715094462613)) (node (lf 94905178124558540946620442) (lf 819750794927980590) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 14967038111) (lf 118760410406980) (lf 14967038111) (lf 14967038111)) (node (lf 3408183) (lf 135255903092846) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1204359) (lf 3342661) (lf 1071975469710950438) (lf 1204359)) (node (lf 1286173) (lf 9664315408) (lf 1286173) (lf 1286173)) (node (lf 8389140541) (lf 100067638165556) (lf 8389140541) (lf 8389140541)) (node (lf 1153045214564909264) (lf 1130534361642156102) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 84122371432583) (lf 79169669586960) (lf 1153049061915164752) (lf 84122371432583)) (node (lf 7046766631) (lf 85767141785628) (lf 7046766631) (lf 7046766631)) (node (lf 1035945575395639430) (lf 738675560167014408) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15638249700) (lf 6125057697579801018376) (lf 15638249700) (lf 15638249700))) (node (node (lf 783713206245908614) (lf 1135014320024813612) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 385041) (lf 783713201815928862) (lf 385041) (lf 385041)) (node (lf 16309215443) (lf 1130538755930636302) (lf 16309215443) (lf 16309215443)) (node (lf 1135041812513849524) (lf 134149948997646) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 7822230220957683957892) (lf 6715299469142098378768) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 135801968320663) (lf 1135030259721961512) (lf 135801968320663) (lf 135801968320663)) (node (lf 778323) (lf 747687708499165220) (lf 778323) (lf 778323)) (node (lf 3178765) (lf 107764488110136) (lf 3178765) (lf 3178765)))) (node (node (node (lf 2483200005) (lf 3359063) (lf 1153049060304551992) (lf 2483200005)) (node (lf 86441664369572064459407374) (lf 819738698689347608) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 16980091037) (lf 864791189248278582) (lf 16980091037) (lf 16980091037)) (node (lf 1925283) (lf 140751448268880) (lf 1925283) (lf 1925283))) (node (node (lf 1155085) (lf 10200834072) (lf 8781713156148537688168) (lf 1155085)) (node (lf 11745468587) (lf 783712102304301084) (lf 11745468587) (lf 11745468587)) (node (lf 5302214667) (lf 1130538755527983112) (lf 5302214667) (lf 5302214667)) (node (lf 16980484325) (lf 972885280778911752) (lf 16980484325) (lf 16980484325))) (node (node (lf 114908697043081) (lf 12080021539) (lf 114908697043081) (lf 114908697043081)) (node (lf 12282388627) (lf 1134993975838048286) (lf 12282388627) (lf 12282388627)) (node (lf 121510599237781) (lf 16845553686) (lf 121510599237781) (lf 121510599237781)) (node (lf 7986913337) (lf 17181081620) (lf 7986913337) (lf 7986913337))) (node (node (lf 118207768879251) (lf 6715326490739862650896) (lf 118207768879251) (lf 118207768879251)) (node (lf 3825655849) (lf 7084369473998944649260) (lf 3825655849) (lf 3825655849)) (node (lf 1663131) (lf 118758397141030) (lf 1663131) (lf 1663131)) (node (lf 3375389) (lf 114362497499206) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1543577607) (lf 3514795) (lf 1062968272469459012) (lf 1543577607)) (node (lf 29140078370853) (lf 9297942723055982067736) (lf 29140078370853) (lf 29140078370853)) (node (lf 141300197744825) (lf 12885540928) (lf 141300197744825) (lf 141300197744825)) (node (lf 15638241445) (lf 140753058881640) (lf 15638241445) (lf 15638241445))) (node (node (lf 95118293082253) (lf 810734798842003486) (lf 95118293082253) (lf 95118293082253)) (node (lf 130303739076749) (lf 7896071240443822080028) (lf 130303739076749) (lf 130303739076749)) (node (lf 15906414733) (lf 118757658820620) (lf 15906414733) (lf 15906414733)) (node (lf 909421) (lf 1044953869933412360) (lf 909421) (lf 909421))) (node (node (lf 1220629) (lf 10939383880) (lf 1220629) (lf 1220629)) (node (lf 103916265447589) (lf 11543085096) (lf 103916265447589) (lf 103916265447589)) (node (lf 119311441748167) (lf 11141341222) (lf 119311441748167) (lf 119311441748167)) (node (lf 114852565098911132447113276) (lf 130851950936086) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 7896026205551489900690) (lf 9664004112) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 864792845495992472) (lf 8265096202707324796972) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 2072797) (lf 138003206307896) (lf 2072797) (lf 2072797)) (node (lf 3162407) (lf 15839461484) (lf 3162407) (lf 3162407)))) (node (node (node (lf 11208417415) (lf 3219847) (lf 140751985492038) (lf 11208417415)) (node (lf 88859811120685952352403462) (lf 117657945423896) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1613893) (lf 14362001486) (lf 1613893) (lf 1613893)) (node (lf 16577798375) (lf 7674512142180183867400) (lf 16577798375) (lf 16577798375))) (node (node (lf 25840603750407) (lf 138551552344104) (lf 25840603750407) (lf 25840603750407)) (node (lf 131403384938639) (lf 819741997224230942) (lf 131403384938639) (lf 131403384938639)) (node (lf 53331750412361) (lf 1130494775464869902) (lf 53331750412361) (lf 53331750412361)) (node (lf 2007157) (lf 14496661516) (lf 2007157) (lf 2007157))) (node (node (lf 117108525670547) (lf 1008922871206674499) (lf 117108525670547) (lf 117108525670547)) (node (lf 65424767508503) (lf 963870381587218472) (lf 65424767508503) (lf 65424767508503)) (node (lf 9076770979996205891734) (lf 1769595) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3219847) (lf 1153056754604359702) (lf 3219847) (lf 3219847))) (node (node (lf 119309428007063) (lf 810727102998806544) (lf 119309428007063) (lf 119309428007063)) (node (lf 1548443) (lf 7822284274044454305838) (lf 1548443) (lf 1548443)) (node (lf 1585320401457348688) (lf 1062957274601717828) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3391803) (lf 17181884534) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1335435) (lf 3293511) (lf 9003056034351061729318) (lf 1335435)) (node (lf 10478164998020038606860) (lf 117657408552976) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 4094009373) (lf 105565196386356) (lf 4094009373) (lf 4094009373)) (node (lf 106994141370981130044981282) (lf 140754334302278) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 79174032212100) (lf 954842291477438480) (lf 1153055658985029712) (lf 79174032212100)) (node (lf 3825541157) (lf 10469310492) (lf 3825541157) (lf 3825541157)) (node (lf 57729796874311) (lf 882790748243132424) (lf 57729796874311) (lf 57729796874311)) (node (lf 1908964) (lf 9002749773083725561864) (lf 1908964) (lf 1908964))) (node (node (lf 1140973581) (lf 95668450951214) (lf 1140973581) (lf 1140973581)) (node (lf 4362444817) (lf 98966650126366) (lf 4362444817) (lf 4362444817)) (node (lf 64327135043605) (lf 1130504671472320532) (lf 64327135043605) (lf 64327135043605)) (node (lf 7986798679) (lf 972868788506902542) (lf 7986798679) (lf 7986798679))) (node (node (lf 17044108140551) (lf 5829873768000938803216) (lf 17044108140551) (lf 17044108140551)) (node (lf 9076626847213796245654) (lf 7084333445201925619756) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1810643) (lf 1130512369127571492) (lf 1810643) (lf 1810643)) (node (lf 3211535) (lf 127555697705016) (lf 3211535) (lf 3211535)))) (node (node (node (lf 10000343173) (lf 3490135) (lf 8560181070686570725444) (lf 10000343173)) (node (lf 999903581552459926) (lf 1008889885857480728) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4362592287) (lf 963870381587365942) (lf 4362592287) (lf 4362592287)) (node (lf 7315726437) (lf 130856380489838) (lf 7315726437) (lf 7315726437))) (node (node (lf 80999653353768227677749252) (lf 774704902311346204) (lf 9076897090125446414440) (lf 80999653353768227677749252)) (node (lf 15772016811) (lf 810733699665920028) (lf 15772016811) (lf 15772016811)) (node (lf 15906513099) (lf 698139315498287116) (lf 15906513099) (lf 15906513099)) (node (lf 1135037413930598572) (lf 1153029265873731592) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 114358941237388) (lf 100060793061411) (lf 114358941237388) (lf 114358941237388)) (node (lf 1482805) (lf 117658348077086) (lf 1482805) (lf 1482805)) (node (lf 134704470204565) (lf 882790749182656534) (lf 134704470204565) (lf 134704470204565)) (node (lf 206716105818168) (lf 1153035863748902932) (lf 206716105818168) (lf 206716105818168))) (node (node (lf 100615582834823) (lf 7822131135164449013776) (lf 100615582834823) (lf 100615582834823)) (node (lf 4362543157) (lf 100067101294636) (lf 4362543157) (lf 4362543157)) (node (lf 8389402717) (lf 1062940781927301158) (lf 8389402717) (lf 8389402717)) (node (lf 3522845) (lf 130855172161606) (lf 3522845) (lf 3522845)))) (node (node (node (lf 2617368583) (lf 3285391) (lf 9076843027138708570180) (lf 2617368583)) (node (lf 125906229502117) (lf 98966247473176) (lf 125906229502117) (lf 125906229502117)) (node (lf 1153027620231151800) (lf 9298167925027583557696) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16443547845) (lf 1130537662861443182) (lf 16443547845) (lf 16443547845))) (node (node (lf 10537246853) (lf 954849988058832926) (lf 10537246853) (lf 10537246853)) (node (lf 1062952877763674252) (lf 963856087936204828) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1062970472298791052) (lf 1062934733606715404) (lf 1062970472298791052) (lf 1062970472298791052)) (node (lf 893033) (lf 8707908112678497615880) (lf 893033) (lf 893033))) (node (node (lf 46731190509587) (lf 116561319460936) (lf 46731190509587) (lf 46731190509587)) (node (lf 134702591025301) (lf 95662746484776) (lf 134702591025301) (lf 134702591025301)) (node (lf 122610110881943) (lf 13153894427) (lf 122610110881943) (lf 122610110881943)) (node (lf 9445872513900345000124) (lf 8560172038198548529174) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1253401) (lf 774698305577123856) (lf 1253401) (lf 1253401)) (node (lf 105565532881048) (lf 117659287601196) (lf 105565532881048) (lf 105565532881048)) (node (lf 6510338135) (lf 1130534360702631992) (lf 6510338135) (lf 6510338135)) (node (lf 3309863) (lf 2097368) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1122313) (lf 3441021) (lf 9076843028238220197958) (lf 1122313)) (node (lf 127005875298439) (lf 7084261378811794538524) (lf 127005875298439) (lf 127005875298439)) (node (lf 15369674949) (lf 9298167936022699835476) (lf 15369674949) (lf 15369674949)) (node (lf 16040911047) (lf 91268592222216) (lf 16040911047) (lf 16040911047))) (node (node (lf 81605370723237347941498886) (lf 783720904101576748) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 1071961176664260750) (lf 1134993975837786142) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 53331750412305) (lf 891797947900542990) (lf 53331750412305) (lf 53331750412305)) (node (lf 7852564533) (lf 135249326424076) (lf 7852564533) (lf 7852564533))) (node (node (lf 117108525703317) (lf 14227767363) (lf 117108525703317) (lf 117108525703317)) (node (lf 93696104730989123407855654) (lf 1008911876090232872) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 119311441764505) (lf 16846225512) (lf 119311441764505) (lf 119311441764505)) (node (lf 3326211) (lf 14496858148) (lf 3326211) (lf 3326211))) (node (node (lf 119309428007049) (lf 7084369458605781860368) (lf 119309428007049) (lf 119309428007049)) (node (lf 1564827) (lf 95662746697774) (lf 1564827) (lf 1564827)) (node (lf 193520556802128) (lf 1107993270875504708) (lf 193520556802128) (lf 193520556802128)) (node (lf 3350935) (lf 8781397866791225835556) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 548883) (lf 3522881) (lf 8707908128071660404772) (lf 548883)) (node (lf 972878684850651272) (lf 100065222246416) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1400987) (lf 11677581358) (lf 1400987) (lf 1400987)) (node (lf 141302345474265) (lf 118760544624710) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 40134926082057) (lf 702640711203520528) (lf 1071975472529522768) (lf 40134926082057)) (node (lf 8486322024707295297670) (lf 86871887822876) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 47834058006599) (lf 138553498501216) (lf 47834058006599) (lf 47834058006599)) (node (lf 9076870068535266164902) (lf 14496628744) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 96217938927759) (lf 94568939323436) (lf 96217938927759) (lf 96217938927759)) (node (lf 3154485265) (lf 7822194193255813709854) (lf 3154485265) (lf 3154485265)) (node (lf 6510223377) (lf 138003205963790) (lf 6510223377) (lf 6510223377)) (node (lf 134706483601589) (lf 9076842996352382992396) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 117108525670533) (lf 15033172035) (lf 117108525670533) (lf 117108525670533)) (node (lf 135802505339063) (lf 123151745351720) (lf 135802505339063) (lf 135802505339063)) (node (lf 1008925627905638552) (lf 16846323828) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3514795) (lf 101166210285606) (lf 3514795) (lf 3514795)))) (node (node (node (lf 872488965) (lf 3359055) (lf 8560226100085774745656) (lf 872488965)) (node (lf 990895282651873428) (lf 85772107743256) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12953559197) (lf 8265096207105371308084) (lf 12953559197) (lf 12953559197)) (node (lf 1876131) (lf 1130533262801600592) (lf 1876131) (lf 1876131))) (node (node (lf 80396297311661228071944203) (lf 702645109250031640) (lf 1108013066178445416) (lf 80396297311661228071944203)) (node (lf 57727112224777) (lf 774704903049543708) (lf 57727112224777) (lf 57727112224777)) (node (lf 57729259970569) (lf 1130517864806744072) (lf 57729259970569) (lf 57729259970569)) (node (lf 9224444023324234301610) (lf 9002758780282980319240) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1140957193) (lf 13087653934) (lf 1140957193) (lf 1140957193)) (node (lf 335889) (lf 100066161770526) (lf 335889) (lf 335889)) (node (lf 102762974726246480931749908) (lf 1044920335634071572) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 135805189939383) (lf 8707908115977032499214) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 47830836371475) (lf 7822122127965194256400) (lf 47830836371475) (lf 47830836371475)) (node (lf 31339772813353) (lf 95669054717996) (lf 31339772813353) (lf 31339772813353)) (node (lf 1827019) (lf 1130504672680280102) (lf 1827019) (lf 1827019)) (node (lf 3277079) (lf 114362363281476) (lf 3277079) (lf 3277079)))) (node (node (node (lf 13221601413) (lf 3473755) (lf 972891881875308612) (lf 13221601413)) (node (lf 352291) (lf 774702703623634968) (lf 352291) (lf 352291)) (node (lf 12953575599) (lf 123157516910646) (lf 12953575599) (lf 12953575599)) (node (lf 7315693605) (lf 1062977065811017832) (lf 7315693605) (lf 7315693605))) (node (node (lf 9731940491) (lf 954870333855924252) (lf 1153056760912593012) (lf 9731940491)) (node (lf 59926403964941) (lf 819740899323330588) (lf 59926403964941) (lf 59926403964941)) (node (lf 14832771269) (lf 747682759690207244) (lf 14832771269) (lf 14832771269)) (node (lf 16040935654) (lf 8781541966586139164680) (lf 16040935654) (lf 16040935654))) (node (node (lf 10134659219) (lf 13087719478) (lf 10134659219) (lf 10134659219)) (node (lf 93091568025198314593337364) (lf 819749693805658152) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9003002017000365523092) (lf 1130517865746268182) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2056435) (lf 1153055654958497812) (lf 2056435) (lf 2056435))) (node (node (lf 118209782145171) (lf 783705503087001616) (lf 118209782145171) (lf 118209782145171)) (node (lf 4362543145) (lf 9298023798844391161900) (lf 4362543145) (lf 4362543145)) (node (lf 15101305045) (lf 1130538757541249062) (lf 15101305045) (lf 15101305045)) (node (lf 3522847) (lf 127557308317776) (lf 3522847) (lf 3522847)))) (node (node (node (lf 9597689991) (lf 3309943) (lf 8781587036667273412678) (lf 9597689991)) (node (lf 1026919682161262724) (lf 105563317338136) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 581699) (lf 639048) (lf 581699) (lf 581699)) (node (lf 7047274535) (lf 140754334679156) (lf 7047274535) (lf 7047274535))) (node (node (lf 17043571204107) (lf 94560953106467) (lf 17043571204107) (lf 17043571204107)) (node (lf 7449468967) (lf 116558702215196) (lf 7449468967) (lf 7449468967)) (node (lf 61028331806735) (lf 698139315632504846) (lf 61028331806735) (lf 61028331806735)) (node (lf 16577896691) (lf 1153051256106614792) (lf 16577896691) (lf 16577896691))) (node (node (lf 46731190509573) (lf 116553870327875) (lf 46731190509573) (lf 46731190509573)) (node (lf 9002857885867424759956) (lf 98960878764072) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 118211661586583) (lf 13288824902) (lf 118211661586583) (lf 118211661586583)) (node (lf 17249042624) (lf 9076734915458884042774) (lf 17249042624) (lf 17249042624))) (node (node (lf 1261038683667218440) (lf 7084333429808762830864) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 516123) (lf 98967723868206) (lf 516123) (lf 516123)) (node (lf 6375989279) (lf 1130512371275055172) (lf 6375989279) (lf 6375989279)) (node (lf 3506485) (lf 17181769832) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 1204357) (lf 3227973) (lf 1153022670817132582) (lf 1204357)) (node (lf 1302683) (lf 105562780467216) (lf 1302683) (lf 1302683)) (node (lf 4362575925) (lf 123156980039726) (lf 4362575925) (lf 4362575925)) (node (lf 1013431976714764496) (lf 1062958374113345606) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 79791760605869319544422404) (lf 810727102260609040) (lf 8781695128555888640080) (lf 79791760605869319544422404)) (node (lf 57727112241189) (lf 819740897712603164) (lf 57727112241189) (lf 57727112241189)) (node (lf 117661100425350) (lf 1130485978969063432) (lf 117661100425350) (lf 117661100425350)) (node (lf 7047028777) (lf 134149546344456) (lf 7047028777) (lf 7047028777))) (node (node (lf 711647915559436422) (lf 1008913530458210348) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 385065) (lf 6715398556030482104350) (lf 385065) (lf 385065)) (node (lf 14430150867) (lf 1071941932995690510) (lf 14430150867) (lf 14430150867)) (node (lf 134705544077493) (lf 14496677902) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 7822122132367603810436) (lf 684626310882066448) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 135801968418983) (lf 1135023662652096552) (lf 135801968418983) (lf 135801968418983)) (node (lf 778333) (lf 16846340214) (lf 778333) (lf 778333)) (node (lf 3211529) (lf 130853024677926) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1409392645) (lf 3424597) (lf 1108004267937939512) (lf 1409392645)) (node (lf 10551960965571011592206) (lf 774702701744554008) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 16980091061) (lf 9298167918430513791028) (lf 16980091061) (lf 16980091061)) (node (lf 1892515) (lf 1130537660848177232) (lf 1892515) (lf 1892515))) (node (node (lf 13624270987) (lf 83568118751256) (lf 1108019663248212084) (lf 13624270987)) (node (lf 57728185999369) (lf 94568469331996) (lf 57728185999369) (lf 57728185999369)) (node (lf 12101532530700077023240) (lf 1130533257969762312) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 16980484331) (lf 1153022668803866632) (lf 16980484331) (lf 16980484331))) (node (node (lf 79724190736521) (lf 1008905279020490804) (lf 79724190736521) (lf 79724190736521)) (node (lf 12282405043) (lf 105563719991326) (lf 12282405043) (lf 12282405043)) (node (lf 119311307530389) (lf 1130537656821645332) (lf 119311307530389) (lf 119311307530389)) (node (lf 1112522164304265398) (lf 127553281785876) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 84023517546404981246148614) (lf 6346391609265000529936) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 35737953558553) (lf 8264952087519248678956) (lf 35737953558553) (lf 35737953558553)) (node (lf 2056403) (lf 1130512369261789222) (lf 2056403) (lf 2056403)) (node (lf 3424537) (lf 134153572876356) (lf 3424537) (lf 3424537)))) (node (node (node (lf 7231862348606289805445) (lf 3440993) (lf 9076734940747651481668) (lf 7231862348606289805445)) (node (lf 1400995) (lf 783709902878392344) (lf 1400995) (lf 1400995)) (node (lf 12819226783) (lf 12885491776) (lf 12819226783) (lf 12819226783)) (node (lf 15906709733) (lf 1099005862830047336) (lf 15906709733) (lf 15906709733))) (node (node (lf 86321394720901) (lf 13087506460) (lf 86321394720901) (lf 86321394720901)) (node (lf 7315234829) (lf 864776895194464284) (lf 7315234829) (lf 7315234829)) (node (lf 15906513037) (lf 891797947766325260) (lf 15906513037) (lf 15906513037)) (node (lf 16040902830) (lf 8781587002582412951560) (lf 16040902830) (lf 16040902830))) (node (node (lf 14161207443) (lf 1135012667535679552) (lf 14161207443) (lf 14161207443)) (node (lf 134702591025331) (lf 954857684640038952) (lf 134702591025331) (lf 134702591025331)) (node (lf 12618104422856248672326) (lf 1071941933532561430) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 14020088513050675347516) (lf 14496743446) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 118209782145159) (lf 79170072018960) (lf 118209782145159) (lf 118209782145159)) (node (lf 101717107974297) (lf 11543314476) (lf 101717107974297) (lf 101717107974297)) (node (lf 1810645) (lf 1130512370469748792) (lf 1810645) (lf 1810645)) (node (lf 3260709) (lf 135253889826896) (lf 3260709) (lf 3260709)))) (node (node (node (lf 10134610055) (lf 3506553) (lf 1071975471858434118) (lf 10134610055)) (node (lf 88858040197222780681601030) (lf 10201186328) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1630403) (lf 16912449608) (lf 1630403) (lf 1630403)) (node (lf 7986798631) (lf 6789041405042750504968) (lf 7986798631) (lf 7986798631))) (node (node (lf 43433863553039) (lf 10939334696) (lf 43433863553039) (lf 43433863553039)) (node (lf 131403384971431) (lf 138548935098396) (lf 131403384971431) (lf 131403384971431)) (node (lf 100949364644900102929465358) (lf 16845488142) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16577880243) (lf 78074720927756) (lf 16577880243) (lf 16577880243))) (node (node (lf 99516071190675) (lf 138546787237955) (lf 99516071190675) (lf 99516071190675)) (node (lf 1499191) (lf 12080021544) (lf 1499191) (lf 1499191)) (node (lf 9076798002144061571270) (lf 16846028880) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 141304157438144) (lf 8707908120375079010326) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 119307280507029) (lf 7895990169053459496976) (lf 119307280507029) (lf 119307280507029)) (node (lf 1564861) (lf 7896026214343152943150) (lf 1564861) (lf 1564861)) (node (lf 123160269340830) (lf 138003206406212) (lf 123160269340830) (lf 123160269340830)) (node (lf 3424567) (lf 17181818990) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1335431) (lf 3162439) (lf 1098997067475222566) (lf 1335431)) (node (lf 10478020865789331144716) (lf 8265096187314162008080) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 4094074925) (lf 7822284277342989189172) (lf 4094074925) (lf 4094074925)) (node (lf 1153045214430691536) (lf 1107994370387132486) (lf 1153045214430691536) (lf 1153045214430691536))) (node (node (lf 84122371432581) (lf 107212047974416) (lf 8781713142954398154832) (lf 84122371432581)) (node (lf 31338833174537) (lf 954848888546983964) (lf 31338833174537) (lf 31338833174537)) (node (lf 44535120453701) (lf 1130494775062216712) (lf 44535120453701) (lf 44535120453701)) (node (lf 15638249700) (lf 6789140484234552836104) (lf 15638249700) (lf 15638249700))) (node (node (lf 783713206178758790) (lf 11543085091) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 4362444841) (lf 7895990176750040891422) (lf 4362444841) (lf 4362444841)) (node (lf 14430134419) (lf 9932333076) (lf 14430134419) (lf 14430134419)) (node (lf 1103514964915290292) (lf 135249460641806) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 7822230220957885309060) (lf 684626313029550096) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 7010591510958326464662) (lf 15033172008) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 680011) (lf 828752501791981604) (lf 680011) (lf 680011)) (node (lf 3195149) (lf 108863999754296) (lf 3195149) (lf 3195149)))) (node (node (node (lf 4630683653) (lf 3408215) (lf 1153056756886061112) (lf 4630683653)) (node (lf 122606218043535) (lf 864774695634141208) (lf 122606218043535) (lf 122606218043535)) (node (lf 1564735) (lf 7822284278442500816950) (lf 1564735) (lf 1564735)) (node (lf 1990851) (lf 127557845606504) (lf 1990851) (lf 1990851))) (node (node (lf 24740957888523) (lf 10201096216) (lf 1153051262549065832) (lf 24740957888523)) (node (lf 11611234443) (lf 7822203199355556839452) (lf 11611234443) (lf 11611234443)) (node (lf 1925323) (lf 140747891343368) (lf 1925323) (lf 1925323)) (node (lf 139104127590573) (lf 8560172030501967134728) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 79724123619464) (lf 12080144436) (lf 79724123619464) (lf 79724123619464)) (node (lf 16308953267) (lf 10603790366) (lf 16308953267) (lf 16308953267)) (node (lf 134704738771141) (lf 747682760361295894) (lf 134704738771141) (lf 134704738771141)) (node (lf 7986815033) (lf 6789140490831622602772) (lf 7986815033) (lf 7986815033))) (node (node (lf 87421443301511) (lf 7084261372214724771856) (lf 87421443301511) (lf 87421443301511)) (node (lf 3825655833) (lf 819749695416352812) (lf 3825655833) (lf 3825655833)) (node (lf 9224371956932425629850) (lf 138003206160422) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3391773) (lf 14497136710) (lf 3391773) (lf 3391773)))) (node (node (node (lf 2617319431) (lf 3539297) (lf 140751985475652) (lf 2617319431)) (node (lf 88255274378863047984037892) (lf 95667712540696) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 141300197728441) (lf 9298113881832055013440) (lf 141300197728441) (lf 141300197728441)) (node (lf 16443613413) (lf 140754334580840) (lf 16443613413) (lf 16443613413))) (node (node (lf 10537279629) (lf 864777994370547742) (lf 10537279629) (lf 10537279629)) (node (lf 846771849111306380) (lf 9298023790048298139676) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1062970472298791108) (lf 138003205947404) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 7449944145) (lf 1062968268442927112) (lf 7449944145) (lf 7449944145))) (node (node (lf 15944596496403) (lf 5235081283) (lf 15944596496403) (lf 15944596496403)) (node (lf 103916265447573) (lf 819750793317302312) (lf 103916265447573) (lf 103916265447573)) (node (lf 119311441748119) (lf 11141079078) (lf 119311441748119) (lf 119311441748119)) (node (lf 141304224719085) (lf 135249997512726) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 7896026202252887867526) (lf 6420241635954756255760) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 105565532897460) (lf 9298113870836938735660) (lf 105565532897460) (lf 105565532897460)) (node (lf 1810589) (lf 1044936279022436408) (lf 1810589) (lf 1810589)) (node (lf 3211559) (lf 15973679214) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13355901063) (lf 3375485) (lf 8707908146763358076998) (lf 13355901063)) (node (lf 100617059360903) (lf 123155503644696) (lf 100617059360903) (lf 100617059360903)) (node (lf 11953940559313576148996) (lf 15033172046) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15638257863) (lf 8559955857719852957704) (lf 15638257863) (lf 15638257863))) (node (node (lf 43432789794823) (lf 1335336) (lf 43432789794823) (lf 43432789794823)) (node (lf 855780147877691534) (lf 864777994169024542) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 5436465225) (lf 828747553117241358) (lf 5436465225) (lf 5436465225)) (node (lf 7852679221) (lf 127552744914956) (lf 7852679221) (lf 7852679221))) (node (node (lf 117110136283283) (lf 1008922877850550356) (lf 117110136283283) (lf 117110136283283)) (node (lf 30239992635415) (lf 1135007169977434152) (lf 30239992635415) (lf 30239992635415)) (node (lf 9076798002144061472918) (lf 2056408) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3227907) (lf 91270471270436) (lf 3227907) (lf 3227907))) (node (node (lf 101715094446217) (lf 7822230214356251344912) (lf 101715094446217) (lf 101715094446217)) (node (lf 2056381) (lf 8265006131814288850990) (lf 2056381) (lf 2056381)) (node (lf 193520556818524) (lf 1130533261996294212) (lf 193520556818524) (lf 193520556818524)) (node (lf 3473723) (lf 6789149506826970382372) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 1597579) (lf 3342663) (lf 1153049059096592422) (lf 1597579)) (node (lf 85837127663780156267462668) (lf 9298167898639304491024) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 8389107757) (lf 954862082686779444) (lf 8389107757) (lf 8389107757)) (node (lf 1892581) (lf 118761215713360) (lf 1892581) (lf 1892581))) (node (node (lf 83572078723204) (lf 1008913528579162128) (lf 1153056758496673872) (lf 83572078723204)) (node (lf 2751766537) (lf 6420241642551826022428) (lf 2751766537) (lf 2751766537)) (node (lf 44535120453641) (lf 1130511267736879112) (lf 44535120453641) (lf 44535120453641)) (node (lf 7449976939) (lf 6789149491433807593480) (lf 7449976939) (lf 7449976939))) (node (node (lf 44531361898509) (lf 95668451000366) (lf 44531361898509) (lf 44531361898509)) (node (lf 532525) (lf 7084369466302363254814) (lf 532525) (lf 532525)) (node (lf 12544308438262509879364) (lf 891797948303196180) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 7986798647) (lf 1153012773601722382) (lf 7986798647) (lf 7986798647))) (node (node (lf 30238650343447) (lf 702640709391581200) (lf 30238650343447) (lf 30238650343447)) (node (lf 9076653869361651826838) (lf 783720898397323308) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1810635) (lf 1044925283906158628) (lf 1810635) (lf 1810635)) (node (lf 3244303) (lf 134152767569976) (lf 3244303) (lf 3244303)))) (node (node (node (lf 11074084997) (lf 3539287) (lf 8707755023276515573828) (lf 11074084997)) (node (lf 999903581552459918) (lf 1134990677302902808) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 4228309039) (lf 12214403126) (lf 4228309039) (lf 4228309039)) (node (lf 7852597349) (lf 138004682965102) (lf 7852597349) (lf 7852597349))) (node (node (lf 9887580933094851559428) (lf 85766739353628) (lf 1153055660595642472) (lf 9887580933094851559428)) (node (lf 8633859947400709554314) (lf 9297969746852769595420) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14027415693) (lf 1130484879725854732) (lf 14027415693) (lf 14027415693)) (node (lf 1957999) (lf 7674737322161552801800) (lf 1957999) (lf 1957999))) (node (node (lf 114358941237384) (lf 954863182198366262) (lf 114358941237384) (lf 114358941237384)) (node (lf 31339638464533) (lf 123155906297886) (lf 31339638464533) (lf 31339638464533)) (node (lf 9003002018649834406084) (lf 1130511268676403222) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 206716105719864) (lf 1098997066267262996) (lf 206716105719864) (lf 206716105719864))) (node (node (lf 118207768879239) (lf 8264852992934283558928) (lf 118207768879239) (lf 118207768879239)) (node (lf 31339638497305) (lf 864785691690139692) (lf 31339638497305) (lf 31339638497305)) (node (lf 6510321693) (lf 1130533259983028262) (lf 6510321693) (lf 6510321693)) (node (lf 3359007) (lf 134153707094086) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4764852231) (lf 3408241) (lf 1153049061109858372) (lf 4764852231)) (node (lf 125906229436549) (lf 7084369463003828371480) (lf 125906229436549) (lf 125906229436549)) (node (lf 140750441922748) (lf 123158187999296) (lf 140750441922748) (lf 140750441922748)) (node (lf 16443547813) (lf 1108016360619688046) (lf 16443547813) (lf 16443547813))) (node (node (lf 11610988677) (lf 1008893184392585246) (lf 11610988677) (lf 11610988677)) (node (lf 1062952877763625100) (lf 10469572636) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1062970471896088716) (lf 1071941932861472780) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 893009) (lf 8781695088973470040072) (lf 893009) (lf 893009))) (node (node (lf 29139004497941) (lf 138546787188803) (lf 29139004497941) (lf 29139004497941)) (node (lf 134702859460757) (lf 1008901980485435432) (lf 134702859460757) (lf 134702859460757)) (node (lf 135804250415303) (lf 13154607172) (lf 135804250415303) (lf 135804250415303)) (node (lf 9445872513899808129212) (lf 9002893895968383074326) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 13745439023113) (lf 7822194185559232315408) (lf 13745439023113) (lf 13745439023113)) (node (lf 516157) (lf 9298167914032467279916) (lf 516157) (lf 516157)) (node (lf 6510338127) (lf 1130537659237564472) (lf 6510338127) (lf 6510338127)) (node (lf 3326247) (lf 129757942218856) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13745036271621) (lf 3473789) (lf 1153049061244076102) (lf 13745036271621)) (node (lf 819750800901554310) (lf 711654507863588892) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14295801989) (lf 123159530176596) (lf 14295801989) (lf 14295801989)) (node (lf 16040911015) (lf 101164197019656) (lf 16040911015) (lf 16040911015))) (node (node (lf 87420906365067) (lf 810742494416699427) (lf 87420906365067) (lf 87420906365067)) (node (lf 1071961176664227982) (lf 10603528222) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 5436465169) (lf 1130512367651176462) (lf 5436465169) (lf 5436465169)) (node (lf 7852433461) (lf 17181016076) (lf 7852433461) (lf 7852433461))) (node (node (lf 99516071190661) (lf 14228676692) (lf 99516071190661) (lf 99516071190661)) (node (lf 93696104730989123407855638) (lf 1135012667535654952) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 123709622509721) (lf 15838961772) (lf 123709622509721) (lf 123709622509721)) (node (lf 3350935) (lf 127554355527716) (lf 3350935) (lf 3350935))) (node (node (lf 828746454143238280) (lf 819734302253563920) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 2056383) (lf 963865983540854830) (lf 2056383) (lf 2056383)) (node (lf 123710025179345) (lf 1130538759554515012) (lf 123710025179345) (lf 123710025179345)) (node (lf 3375425) (lf 9002758795676143108132) (lf 3375425) (lf 3375425)))))))
set_option maxRecDepth 524288 in
private def p31884 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x315a925c7670c2949263308268a48f1a8436452458152038a921c6e70e254906373865d0e2508fe1fa83ef0bd608fa91fc44b072d48f60a381d284af090c01882d104ad48ee0a381928e631d143b4472d8e5a18ac39852398d761d9243cc3ed10f221da88bc20f222e16da91ac1752469185e22391908c2b185c2cd86148ff70fb440487fa8fdf21b43f752378e42298291ac5d3219948ce30f86c8a4631cac39483950ae10e361c6857084530834114522f8bd6183a916c5110de548ae054810ea453093c15b8022a4130164904437386e609ca913c44708b1489600b8638a44704a47e650af8ce212262338488a05f42bc39c902ea44319f4363521f88ce0194245521d865e103290dc1f503a540ae39a902aa433093433f8638a42f1b343c65215829e155c28c47d5893e1f52909c13d0141484633f806b0505483e33f86c6a41b0b8408a49f7a41a27e437c89f6a41b1bec37f8a18a41714ac8fc47cb811a1f2c903c8750f1d1f563ea9207011948262338489011a205e40b920790e61e32902c0150036043a901c4a9093a328a900c2b505ed47fe27d8507139d47f628f91fb90fa20be436882ea3f311b48fbc04109051bb631c87470dda16da3eac467048a1f5440b82730e42122a54aca9509f62a6243cc8850fe51e0643c878123eb21342fb51f38826114a435c87d0e7a1e0e3c1886aa3e31c8483451ef8b7a1d3223bc46508ed47b64398816a3d747ac7c682891efd47ae15082951eed47a62d185b509b1479e12182568e9f1d0c3a751e580d2026a8f1c2f70d951d363a1874ca3c31d0c20d874ea3bf19cc34951dd849a19fc31c80190509476e2328641094611da8ecc2b50819475e19f8643006a09628ead1d50256047478651d59dde049477951d38e1a1d728e8c147031d43be22690eea39f082c220819f04614736105844301f208ca8e5c7090e0618e28e4c85310aa201211ec20f04791dd62a9875f90721f0a231c5d50ebd065e3a2875d0ebe1b9c32b863883230644007819688c3092c01f865f06b6099a051c46307de1182050c0a3001602823b9c0090eea1dca24ac07709291ebe43687ae892b11bc2b686810929471e32a8696a38b09341c48284a387190c12b516f88de45ba8e0c53b0b0d46be1ca91aea37f02b4176810ca37b0cdc20651bb865e0e62844c04b0325409681290850e6e42228dcc14703ad123e237848ea36f11b4125804d004546d628785b6a367344468785b69027212440951b190ea1f2a8d7c6e70e5d123e2b0848ea35b19dc8d4516f8ac2124a3e9c14908191dfe3bf87d28167084c05947bfa2de1efa8d5c46f091d46a62378490a34319f434282f88f8f11bc8d047898f8e17e43c48856a34f17142df8bde97a317842f38bd0a33346643df51a589da1f163c287c4a3471a8436351a18d0a12428cfc68305090a1e1268286a33b051c0e847bb8b9a1eea8cdc431044d209e4139199910a212a8cbc18702ea008a8cac1710302008a8c9c6310e25464615a82fc844f174c113518f8b9e15028c6c46f0929462e8b885f8a31311bc3428494a2db08348b65187849a1a141435185884e117a8c1c50f0a8d4606407879990ca1e628b5c20d22d545fe4428826902305ac40887a390ba1e8a8bec6e70e211fa63c487e8a2f7172c21791798e8a1d7a8bbc875101945d63428284a2e7212c41ac885106920a63db884c8f0b1e144145171a1c621328b7c88510ed20f642a883c90731e0c41c515d841a45728b6c5d722d7109c1145169902621243e851678baa137a8b2c425225143562eb90d4a2c71f9443687b8a2bb17648ae5161841e084c087515f86520c4c4f4515d886a08a28adc6fb08361d428acc6a10d79455e3f2886d10f9455633d86c6a2a70ad417c51518cea1a4a8a7c6510e2645363158692a297187c395469d9fa61ce47cd469b8d36187c34e514984aa3de28a3c62b0c621b1a8a2c61f0c421b1a8a1c7871101450605a913f8d5244a289cc509227144f63468b8aa27719cc34d513994260c9c5c548618f0a2182884c41d221144de871911ca26b109422c511d88324472899c3d321b144c61d08401060144be06e8228a25b093c128840ca2570ca45095129856a0b72893c7351f35449625c85b6a2471d1421986bb0ec143ce3a190f2a2431ccc7e9511f80ce0274006810ea23b1d0c2e286fb0ea1446e87e8452a23320043dbc87b0f6d445e0a7823c8fc721ec3f1511588e211cc2db5113865a0d1a888c50d0a45443e1da8f9aa21b0d2c882510b82aa1bd42a151098b8a1ab43a95107865e441615a842b0819440e10485c5043544060aa81e2a1ff0c7c19489dca1fb438c40050fb885a05ec86650f9942203e44dc478b8f1620d42a950f7845208942168192a1eb0cb41bf50f38b8a1d42878c183040d43be10781b9047943b63288692a1d7197424146cf8f921b3643987d4822b1b3431486ce8227044c0098114900f1e2440350e9828e008a873c20f047d43962878542a1c721ec43c50e18ffe437e44287bea1bb02d416e50db87e20e6286cc42308b1435e21582d8a1ab083407087bb886208a23c3c7870f75434e27d90d18bbe17e2867c6310c4210d42ec90cd044e1d840bd8716844f08340be8226a19b083411350cb841216fc209821a8bfb082c2f0843d046117ee2fe858f0bf5432635384070b6d) (ReplayFast.packedGroup 6 0x68459052f78346122a97ac2e504e14bce020809e8eef1ddc07e52f1884e4332977c44904714bb62268238a21330140d68bec8f3f442480082951fed1dde3cf8776a5d700cc33291db25d349cc24552e78b5a1362972c5a70c1d4b8e2eb8224a5c317ac11d52df828a00bc0528772a5bb14f487552db80da46aa96cc67303b14b0625c80b29b3b366c6ce85b6a263112c89852ad8ef61f7293ec5a709b149c602e82e50cce09c28c6c67d2319207640e9282a25f44bc857526f8186008a931d2d50ce20b948975231a28e4b328e9c5eb21cd470e33991a2a2b717341124f1b89ca138c78d512f903e1f7c138510985560a447fd50f78cfe0a0a867c7a300111f5633787d4a19316fc2fb502b8d0648c2442c20d21ed21ee3a490c890eb1d24867469d8d3a3f62439c1fb24e121b602992c090c7015c93e485b88da498a42cc06524dd19b6233866c90ab019495648538e6640aa424c2432385211e3a291d28437082410d4233841608ca422c5d7225d1d563a1875484b3090c12c421d8412087210fc209043d085e10482168433082410c447b88ca11ea11ac20b046908c61058230845f082c1174275848a09d2137c24504dd122e233848a84e3091413848438e864422404c74322b51d463a187508ea71d0c3a947f190121fc23dec8090f791ece40487b28ffb215442947b190aa1ec23bec7fd0ef91dee424877a8f5321243d440a790c6029a412c86310491f9643687e48feb21ec3fa477990f61de23fbc8850fed1fae44287ea8f2f21d43cb477190e61dc230ec85b0c39210642c861c8b3321142cc47f9908e16623fbc8410b311fd6421859887db1fe41f647938fee0fb23bcc7f507d9029e3c980a680131de400447778eee00223b8c77100111dee3bd80088efb1df400451f78eae195c8fb52d78c621af296ac67100ca139424452a7841a4a9a957c05f255d49662bd9258a5a707f4050528380ca4a0a1b6c46f06d949261259248a45b1d1c91642578c8e095a90ac473242942be03290ae88c71d1423151cd8bce47328ebc2a523ad44d62239134891f01dc247516f80ee45ba8e3c679238d46fe03891be8f7708343dd41538422054a379c7470de50afe12782be850709341414281849a0a02111c20d044508961068224845708341154269849609a2133c24b04cd098e125826284cb092c132427f849a09fa353c7490d4d1d763a2875c8eb71d143ad433b84a20cea28cc4730a31098612582608477083c11d4241841e090211cc20f04711d863a28760a1e71084879439580ea0e52940c0752501461e03c9186a247175489152d18a1e15ba16fc1b100450b6e16d83f305bd484603691078cfa46a21cfc46f0abe0e7a179c44b220d0a16035824d242219fc17782f305094b3e19e81928fbf1ff43ef438189721372142c28507021032966c67b0e514b2e020925ea33f00340884395849a0e548cf52c9849a0e2c3418280a49f175c9275295849a4a52929c68124a54b1e426882d90f620b28c4c07923114b160a585b688f3119423c4273848a09ca961c11b01194a2e32b928aa4d7091493552c18cce49f2055c0ab0b6d4afe039918ca52b1a0c94a52b78d061ca22b5c1f7256d15962b585648a5f14bc2db485d80c2217295ec5cf0a854aee33b849188de01b4248479b90e61e6a95cc1f9256f00f404f52b58ca64a1629c92848fe722143f983eca56719d434c86230e5549f6122829324f94ac61c5872ca55f19a42748488a55b0dc494152ab83f200f404d52a98dce1caa8bac24d22e915260f5809e8a8b15142ce8548890711b4241481b81fa1e7c40d52a78ba60892952c40105ed4a8e1f982f686af11141cb83f108b10d361ab834d081902461228090a54305140d7529f8c5a18bc011529d8706103294dc2e1022149be233837b0cda4a0c40ed26f1039134e26984c30b6d15962b285b6a533070410252978cee1a4a1c7c38f072610321b9c24d0509024e33b81d8812319bc1b9400181220004049529587160a128dcc1ed23714a4e33986caa50b11b494252918c9e1a4a947c64f251b19e4349528b8dce1d5c3885207857a1032406d207101908861108194a5130914337837b04e54a1e3738728a50b012c2415283848a19c413952818cf2471293fc46d0ca6120a93ec2e504e149ee1708116a4f3152c39652778016006432e8537090549d629c818ea4e745dc40c52718a760d740c9526f90921f72936c5a709ad155e2ae85570b6d49ae1738270a3ef1af431887108aef11bc8fb45758aea16942bb5269809607fa3e3c0790f8d499e2be92658a1e15ca931c6e70cba18e2930c65d0a6e47e2875c46d21d521961bd88649e0300ac0138f008cdb19b42a6848a8f2321243c8525f83e6124e034809e873f1a040368492873b0e741fc839ea3af090c8eb525b8e220ccc38a4865848a496a3cfc8650f3d4976007800b03a1496e333806104e51236237848c90bb09140a281e106e209cc0d787db0f4f21743d3436d80e612421b4c36d07e20da292cc5c70bd2183a8bac07922e9495e0dd85ed0ae549560be85d30a85494e2af848c83b3194c34941d583b200540ea5251a4a2494c7bf82a31f39494e15382af1ef149467448e7f054a39ea738ce711d1e0d0c73d471984960114130418d828e063238ac7190c461c52927c01b019643da926c6fb0dfe)) (q (ReplayFast.packedGroup 6 0x211e2e8842f108d0f560c4817d07a95236127824d05ed522e2e980af015216dc1fb8228a91316fc9d55487a2ba010c92d41cb838a072c011548585760bf2a41c7050e1618e2a40c44d0bda073411e547f8c56187c38b547d8b7e517aa3dc44d037208e2a3cc5ed037608eaa3bc4ed0f0a20eaa3ac5ed037608f2a39c44d039208e2a38c5bf28be20a42fb546f89fa177ca36c5bf28be51ae41485f8a8d303b427e823328cf46642fd546581ba08aaa31c23328c346642fb545f883a02e410e545d8bc22cbaa29c50b09b541268248ecb0936418aa27c4350eb950462ec9410a4b71764a275157a4b60d8a1a4d15706910bfe2ec945285f70bfc1fd82faa8b705f49535431885a50c2a2cc50d0fed515e0728234a8ab173487d545382f6513aa28c0d722b9513e21a90cca89b10d48ae84cf08c5512e06b8224a89317a42bf860e8fc31fac3f0542b8b9650aaa23c683050151162de8808a8871c041a354418a2e054a508c4fb142150fe214876306f150f63468b88a877108c1e9845ca87301c413f5407a80e21f2a1bc765014550d63f48740a867105c12a83c1069150c60bd8222a85f196c13253c782aa4f1aa16c447226550ae3b19178a85309dc1ec53758dde4dd2a13c86b21e5509603a827ea847196c1315421a2ae0d129c9c5c72725507e19683ab06895076213845ca83719ec36454198b7617caa0bc263282b197c32d8760a827035c8b65411886a45e2a07c435044d50360aa8520a8171624a04c5e90c251fa63f48870a80f20bc291540584ee48faa01c7152161500604b8140a627111498953ff91064e8a9fec5f327f71ff443753f98a12172430753f781a2031401153f5865e0d9a9f9c50901b21aec97253f18972137426c93ef8cb2120a9f6c7e910654f4638093d0a71f170439e938f0ea14fae06c8140a7d317343dd90cd008603240b68022a7cf0cb49e8c41b27a14f9622085e5035a1c8411a837f0fdf1fbc3e153e38afe18529f0c67f05014f7e03882fca7b310c49ec53dd8a26054a9edc7bd10654f662e69380a7af035411182dd05ae05e49e953d585ae4f4e32d8266a7a30d1c3f2887d0ea14f3e21085c50d521d4a9e6c17b06cd4f2e212939ca793143c2b853c78dea0d9a1bec26d06f94ece2e293b2a78b17a42bf8610a5cb4b9426e53c383060d9a9e0c07100450b8e171837ca77f019c08b53bd81b20b729ddc5c110111f163e284eea77317ac87753b788524e729cac44f27294ed6340848ca7670cb420d870102d20d1c3f387e50f0e21f410f8755276302d435482dca75f179c0d68487234a08d29d6c1691e8d4eae0af821aa753438c40453a788020b629d2c5c10df21d429d1c6f921e54e860c490cca73f20bc28f539d888e117a9cdc44705f914b629685b6a7331734978539783460dfa9c9c5e927254e5608391d2a72715ec30853918cf20a029c7c78310f94e36102938b8d0212429c4c65f04c54e1e43e93858f061d029c1c41b1012057c440878704354e0606a8228a1b311141e690d8a6ff0124130537d8f0a13b29bdc65504c54de62e6916a8f27173411444b580ee46aa1bcc44507a211721bbc64d26810b2632a82c3807e09920d4c05302420222053c24308ce1e3c3c691b10d9a47b48f392830912122c16482c306f20ddc0d487930ee612d405350e980de43a29bbc67104e1149e3fb882b0a4d1f2e9a081270f954dd60a4833aa6e700ac09387cb26b54dc62f6823ca6df049c000536d80e6441a599c51d16654dae8bb802d26a914d603885348443010c1108195225a49ba9b4c42708b14d9e0228264a6af19849ab529b8c9a4a6a9b2c5ed21cd4d8e0058266a6c31bac19d4221808608828e2c07523894d7e024865f06c2099a9aec8370a9d4d6e32193408d4b111489942bf8d4a0afa9acc02d011d18c631886210e2d4b0e013805325854d5e02684828ab315642aa85b68f9f1f3c12c53558c8211da96ec04b25b949ae335926aa6a70d6413353518c9a11da9a7c669004e04a42719208a69b0cbc1cd534b8cee0db23e7c7cf02d54d26046921704e1205e3428282811719a402c802709c604a4244881701154d1e035809ea68b1dc43ca80c0a68707cc8f250f780ce04bc05490f6a68300c416591e6a67f00dc19f8258a67b01841b88272a67720bc2cc53398cbe099a99bc32f08960e6a99ac59b0ae54cce30f91a8a66310ac894532f81b2136a996c18321c94cae0da8152a6530a541728b5aa64f01a40f8809ea64b1694307532386e60a0c13382f304c94c8633082668337066c3b8531f884a116498ec3fb05b94c6e3308264a63300fc130531780da02723e7c7a30f9d4c56020809c96eb0e8c1ce837116e94b3e0bd842d0bae433294dc03908f2096428d92ce89c3199c14d827089b7136c2cf84e0a25f19c403282e709c644ba87bc67100ca1b3494d82708a6b0bd487b452f8a6a14ba8d7c683235d4c4e1e8845888b7111422d53118bee1fd4426481b80be4abc174881aa61f051c844530d865e0d8a985c68305054c2615e8638a60f054c01153058892117a8c0c645014a00cc16780c1230211da981c5d725e14c063cd80fa8eb7172c3ad52ff8f6e432a97ec3f304510e0e1c181d6a5f7171c2a0526380ba498a97cc17702a530f601991da8dcf1b9c9664b338c9211e2590cb211666067c61e4b218346) (ReplayFast.packedGroup 6 0x189c01140559b6a1a6c47e8055080e0fd40ab824b049a0b5c6de88e9120e23bc1658d0d049a331c1fe948d19760b9447548ef8c5e092c8d48d9b11dd055e6cc83f5080e0154478803f05ae36d434d8da11986357c1658b4b02ae441c6ce4da1807e354a6ccc05511e200fc6da82a11aa523c66da82130422008c478862500aa0a5415082ab1b32027a6cdc4991b35366694f8d531aaa356c13383cf06e523c6237869b11e2349e0ab8d5e99f745a423b491f893a128c6f248fd80aa23f4126891e987b00fc6d049079c3e3332480cd53053a356a47ec8fd193a23f4480936d1acd23f6480840726de35b402a80bd07fa0bdc48388fd2926331467d80310596349c72f87cd0fa21e644098d99187a383a6ccccdd19fa010448e4d279a120b946dc4cfb9b2a0b946784cc58d424a4a47ec90707fa101c17b890107ea4dbc16b8cc50c5e23f416591a91b35331602a891fa3d20844109846d0082008a483c90100aa333c483891da53e46a2483c5b50b46010426c4901a6de35b420383fd12020bdc4838cc71976331414484e505ca2d72483c407120216d478083f526de0b5c6b680550b4613641fe840705ee241c108821300824a7c0118635123a1b44a4949078422084c24b890700824a7c01186350d96524c47e891f05963c6a483cd9919f636a416584e505ca2e7a480cf0107ea101c9b782d71ada015405e85b50b46330c8c984d90422084c02080231202241c1658d5292030fd4201849d27de367c71b85370a720b2c7278d2706d60d0c4805193817a193ca4a8692993b101c1fe8c9c9e0316d42d1846d09b1387e1658d989c0f023490b926a9bdb04dc4e3405580aa36d634d8d78994b0aa46eb4ca1998e37046d6881b19e5327617c94909917009c0168ccc9913357c24d8d668487090c189830913b5090e12189d6911b464c35e4243863e279a0d4c6692411066e703849b1bd9015605e80551b3a066c26491070352129c2508db48353328424c8c9c8337367402a821104264dcc8db819b1912325465282cb00620a849ad849d0f9a32843cc936d19ba322a0cdc3f5080e084c108805526e646dc16b8d9d041e0ab425484a12966387c6698f011ef6380c12182cb26b64db48c687c90fa204ec68085610f2222344d780a500a635140cd81a8a6e74dcc25384a91bd14dce65284a31939486e8c08d209b9713246f2405580aa367636c8d809a7b1b64709405580aa34f46488d9d024e009c05e82ad220e468c331867f1b5a015c93d808d19fa1e34366886c9b6b441c6f24d3d992201546ce8127004e084c10891b7055a199402c808d0f1a47b4a55854b1b6a37b4108820f246237f439b866d1b96486c69e4db5992201546ce8127055a009c02c93729b3b084c10891b7199a1b6466f802d220e36d4a4d8cce80ab015464880bd0db236746628cdf0056441c6678db529361324666549b80b20ab49b9c08d0f1e38f68bb93549b3b1b6464882ad1c7a367402c93731aa538f68838d809b6b04648b094ae80ab01543708cd280ab16d42d18213042238f464894b3055a526c6ce8d5326b61b646da87d10f221b8402a8e28a937009c1568213041e199402c920926e63dec9a784e51b4633c493d811705ea36526cec2ad0b6a16ac2d185b11b3a4dcc36c805700a6384c6d6853519f94dbe2da82110b46084c71ed1b709b136d615693730db2015c0298e3d1b6a526c6824055804e4dbc961808d03ba015c02a94a11a6e526c67454b3825a049c66954b1811a01646b354af8242049c65d481b814a0474274881aa95b19ec8d14e5f85424d6a6e2ce5f0cfe19ec6e24e5f9cbe1a0c6e054ab80b2122aa54c6a12431529e1c5872aa9430844107856103a5525e12d82d6a53f0844109929ea92b101c1fe8213041e19cc33c82f9022d02f605e8d7ea30301540ef808899bb029408e80c0817b337405e94951921055e6b384991af102f6661949719ba0094a5094a700b202f436e8d0929220b8417a8db9052619c4138927b0fae126c8d88df104ae01346cf40bd80b2119c09382cf004a029436e91811be201340258d9f1a4e090c14f82570f921f343e887710f321e4405e815701114606093849b2301529e88386dd1c155296254936d1c15528e703849f1c3d5286a4b86730b6a168c0ec84dea93f11dca4ec80d0119526e109820f05ea045aa4ac5b50b465252a4cc5e128c5525e36a8d80a54301540ef92a0a92b010426f5493a9260ba41728dc0a92716d42d585a30b6233cc17391b2a923084c10781169c1f36a41728cfa9b4308441098e0e99bb33742da82110b46084c6d082cd059e33148db84dea4f7084c107811722c20b8408c93489c8f485c0464da18b6a168c6d084de9c1f09941258625004537d621e84529b7b36f415082951b2936f66cf82891b7136861fa840705ba084c108846d004652446de8da10c5e189c15082890d2e36e26dec213042246dc6a94da18426084423688e900453436099916099bb5244108821319ba36f46fa80230496189c3178da1051246a47078d0d0fae46c49ad86931c8d3436109820f0ce201946864df587ea101c16e94911b7a3374109820f08da11bc6fa8e0f006619c403294931b420b2c326828923ce49ec3e454938c4a099293dc6cd1a1b4bd4138927b1a1952462da82110b46084c126802308da137aa47c1a1045d))) (q (q (ReplayFast.packedGroup 6 0x48404649018f1a1b342708caa90cb0484680485b83a6000403c86e1220e01e420383fd10b20bf440b485981ca212636c85b50b56168c2d891b300f638a240dc16304b11e7602b8d5483a700046bf8d9d03a61dfe01684d51abd074e07e8d7f041a084c0e9881b0f3a046426780e310920b0416a88150efe3dea3cec81b01fa35fc3ce8059011a1e3c8bb8849a6aa024240dc0fd025a206c3c794b0903745dc40d91db1abd206e26a8d7e83a735fc07e800b0086034c0e9917726aa1b8404841d390360844107878f10320234047812103ba359c332848b0a9645840e98ce703be33a240dc213041e016402b80531b5a33f417a810c8eff1dfc424479d9afe133c7014091899e13546f4407b82624582000c05500f601c40008cab01fa015403d8071000235fc3ce8ded0122206c01386d919bd206e02a8051017a03f4046878d0d9a1384173805500a203f405e808d0f1e101c1fe807105f201f46bf820f02260504264936b1bf1024602a8051017a33646dc8e4b004e381a000c79d1afe37b403d8d7f0d42015403780710f3a014405e80fd103600046678dad1a82009c046878d0d9a138443282e12836385a000c0fd017a0154028879d00f601c40378d7f0d42000440d8859295a024242cc0fd004e02343c7878d0d9a47b442c8d37241a138242ccd7f0d4219b442c84e105c2506c9b584c91bf9216635f8d7f1b8a468a40dce0b19b236e46a580270ce221640468e510f1a4a4ca0d40019afe1a8402a807b00de01c43ce80fd1036216c0008e0b1b72352c42c941b1ca100063ce807b10360154028800b017a03f448087dd0f2202340008c8b004e00a40ee8cbd120e3352480c0fd0f3a01ec40d885b1afe1a8402a806f00e2506c4808dad1a82219470b490180aa01ec037807101fa1b846d88d4510b238c242dc05500e20144170885b1c1636b448084e090b7015402880bd10b633646dc80270ce24d2242dc05500a202f4370885a9203015402880bd0fba1e4404680271985216e6698db1004e391c270481b9e36388c2508e02812333646608cc719c6128442c407b8f3a01ec7058cfd01fa333c6bf8dcb25861e3436692711b5a240469e407b8f3a015402880bd01fa206c250866500f60244013808d24121e3c3c6917723da326442d86d91a1d216e03a8ce90d7e1b8442d4c9980aa01d46bf84e509d2216c4808d4e90b71994028848b0a96005c3369355193209ac6e28d7f1bd238a471886a110b638b439c92b11ba132661358dc51afe13248d18df88123199425080fd1afe32ec64c878f0f1a45dc8f6848909ca334c2648c8b26aa333203dc4a101fa35fc03d8c8b004e32ec66392630992334a03dc3fd080e0bdc03e805500f619942508051017a03f46bf85b50b56168c2d8820f011a1e3436691ed0916152c6848cf324d64a0c8d9836f03aa0244689867b248d0246046878d0d9a024468281f519ed3426250805500a202f407e808d0f1a1b341fe840705ee03f42509271022a328240dc05500a202f407e8d7f19b234240138d9f011a1e34366881b1a9601d46dc88638ce2218a40dcd0919b201543ce807d0332206c03d521385c2491a40dcd7f1b3e206c725867f1be3468c6bf4ded9bda12846cfcd9f093e388a6f6ce0b1b9712a42538dcb1c05367e250849b099237c2678ccf1255e368a6cbc4e9241132ae6dc86d91b8132966808d4519a636c464c8027014a0b9493a4c99a586330a3cec05507fa01cc203807905ee02f403e80fd0f3a524c6f648fda3161d4a3cec3fd00aa01cc203807905ee35fc3cbc6a10cfa1b2a07ecd7f0d361e5c47e879d187a015403c869b0f2e1e7461e8055194a23f40388075080e16ac1fe85b1055a382c6a58d09195603f464c82fd1c9615e472882e9242532ae70584e91c96240633f91a28f3b0ab414f8d9e8f2f240464840fd8d421a6c20185b111fa3294156829f1c1634246cf80590242196c61e805519b200640058027014a4864133826506b60b0437992c905c203f43ce879719b932961568ca4987b011461e4c99880e0ff496493df2529325664a93731b2d325664c8c951955375e02589069b2f375c1538d96a6e70abc9b94c95854a0abc64a537399560a8c6cf4d5b8382080a67dc1eb013130f632d82d504c924066ad8d5500d633ec02a8c3d1201356e67d82911ab533ee67d81fd1ae54dbe8b0935b825e01529a7c2eb09d244268848b14a53f00ec04f4c3d85aa30f267dccfb1b7b002c01d805482af084410981568c6b084410986330c6a008a67dccfb013e01ac34d8dbca42715346024cfb99f6196c13282d500aa019c9094cfb814204d402a806b0d3633ea949c2e125251f3e32583430f9d4a4e3668270a4eb03ec3c646cf8d9e479a8dbc135232700ec04e479b8422084c1268079004509be146808c834b0d642a140fb848a1e6c366827104de03ec30c81a50ee1433e2bf848c9e37127ca524f018016045a727c071022d387e714926b1b61383e2e284210ea5368687084529b372e0c5ad80f915f1366668684e709ca384a40bc079102d34362da85ab0b4616c468091b309c633f267dcd79052a3552483c211041a49d247ec293055a36e2478c49f269d23be1cb829106e22d5a475d0cf02d502f602a8cc3023a049c67680671921015605e88fd09920152474c0390c9a33ec1bb41578c4a) (ReplayFast.packedGroup 6 0x216a6f2c0712529374603883729b970ccc206472f8c46187c3974da38856368a6e2cda1239d370611e90e700de04426dec01b03ad36e6035827e9b6b0ad42158001221a0b5a6d8c0ed0bce08ca6d6c25b05b536a66c882f29b470b646cfc34b081906260c4822a998f174c6634d9d8862038416e4d9b889a103267ec42d19f936660d685e50461365e215818901c208aa6cac5c528bd360642185c52286517a6aac17b085a08aa6a7c42d2199352e22093ae8f970a7c3e54d45841a522a6a0c5df28d134f62e593f29a6f1274975464b801a493a135c64b04d534862f2948e9a3f00a48c04d13885a4f32687c4192755022e24f808a870705341c1405d80ba4bd242cc42110b1343603691b69a1300e49a84d0580ca4dda599c03716653406218938099fb174c9d04cf78ac646ba679c65504cd33c614a927099db11bc929466d80c619b2674c44923a5339e81787330e6e40b2422c20d10890d4e213822682930d4c0a44ce3809a4c6a66fc429285533662ec944e99af01349244cd58e8a083421a87610d6a1abc2db85150c71334e2249474999f17ac2c08610999b16fc20c85f710525222663d0cd045202a48cb4cc3884217143db90e304364f1c8794cc18b820584210821a997b10bc0c1870d06cd32ee2e1945e995710c49f44ca581aa50c2650c5e1035a154c2fe859128c1327606b945a993317748644c8b89f617ea644ccd719aa16da3bac77504612556216822691d7029401788ea923f17940d08230923b06e4226839692030be417e80a92781219621593a706c9216e20a93a490b3171410e48498bae08a2231c6bb08c5134626084d10b6d1e762f1850d28ee15420a4c14926c1138602b84e08f3745dc8d8929a8eff00e432684788cd301a40a381eb03ad18d63ab84778c161d92135c34304b106a6175837b17e1066e93b91a8817b01bc08b409180ce4d6a000c0011ae501ee3268090800301ec000806d1b7a2472000c001192236d46bf8dbd017a066c02a84d50352359c6b6826b09ca4dbc676426b8422084c4aa8959004506a648f8e03093237a20cdc0bd1b6a066c3708e028337019c67680fd1b6a02f41fe806b080e019c17b806900a2083c6cd846701fa35fc24c849d1bd236c46a2865923f2135412292710a72334c3eb92df1a4104ee87c89e8817b36d434d8d7f080e0ff426484cf00aa01ac03382f7017a019c67640bd80d6349c9948d54812300e40d4407b80023242012c0390c9a479a000cd7f00024a3c6bf8001238635fc012807b0276066c04882e70179066e6d6849b093e36a42648db08277066c26494a2817b35fc012807b0122101c1fe82f9000201f407e826b1092135495a8055017a014423b813b00de19a43ee87910c6a009c0148cbc8cd349ac70f849f1b5918d631a849f1a3e46046a04635a436351223bc20f022627ac6cc8d0d09d2380a135cd7f004a01ec2648c888123384c24d849f1bf21324714407b9afe024400040259afe0004327929700f635fc000802510b209ac05e80fd00aa0144046878d0d9a193c8e18e1324d64a346d6402580f6359c23b802501fa35fc237879b09aa219431a916102321e746af846f0f36084c108802304961dfc016808d0f1a1b34935936d0cd118d623780250f3618d402b805319e518d61fe846f004a1e6c20382f7042608444328023049618d423b80011afe135433b80fd0d96216a432c477000235fc26a846f004a1e6c07e840707fa014403982f710ca30f442d48658cee491a42dc8650cd21b6c6f48e1f005a391a334cda30cd237e23bfcd951b5219a6015949d26a111de03d802501fa015405e847700a20064701879b00ee01cc6524477a3d20004049807b000235fc8e186db1c2501ee000807b004e00a423b8c8b197a4ad466a44779afe1dfc03d426b8992133c645407b9afe11dc2678c9908ee0164242802501fa35fc1358c3d00f62194046878d23da33c43348d0d1b324abc714466980b203f4046878f22ee35fc904866909aa4d446fc407b9afe30f412680fd0422084c10780712456008c08c846d00f6016407e808d0f1e45dc6f493511ef509ae02c840707fa083c17c885b02260464046878d0d9a09aa42dc85b090a21949048d0d1b3224046d84865825a219264cc0010ce637c2436c0192449216e33486711b8111de6bf80012386016407e80bd011a1e34366864f08ee4a342428ca129264dda23bc059017a02343c686cd00aa01c4135cd8124d635520d4c47722d2479a012cd7f00024a3c012407b9b02138c0d4402584d601ec6bf800101fa470c0058055008e36a46d6849b004a370464e866919e604846cb426b80f635fc00080fd10b621b48e1826b004a002c64e890119fa34048978d0e9203015c1358121011a1e3436691ed24d6387c96a8e1290db002c267805490b7002c02a8047099e2126424849b094a380a424cde5093e37a20e9c64d267d024633b929080f7002c8d680019afe000403d8d790952129c048407b9af200046bf86e100f600b4048407b8dc2074c00080fd1afe216c03d805100e6133c4368db080f7216c37081d3000235fc424807b1b62015c480407b880e0ff43cb807b05ed2406333890090db34040908e4710d9240607e8d7f080e0ff43cb927b05ed212642d86e1000203f44244859899e35fa424c859292621240298901120f)) (q (ReplayFast.packedGroup 6 0x545606e8224aa2710543a955118a1e463a376c6810dd9543e0b19110aa1b1104623550b8566105c3bc5305884e4c123a7c6fb0e9d1d5620d87548f631ec41a355098fc60d1a919d25b290e064a350d1590d4248caa7ac50f29e9541e219840ca26f106489b42e385c61fcaa82c6fb1fe5540e2e7850b09b953be32e8716803b1064a7794ce802f007400b810c8e7b1c8439e55018036005408854ff88fe013aa7ed18f2482150a63ec6ff18f91bae3758712a9f71bc428b833aa98b10cc35d94c522450d161968344a9f3142c7e843398e8e0ce420654f78eca4f2a231c43308c553d62be8542a9e7533c8a193baa9e30eec9d08d0ea5634ac460754ef82d2458aa76c335073553ae22494e9884a117a9c1c5c527054ab623392aca9cf06840f154e581da3482a71c6f70dfa1872a70c1690dfe0d1aa6fc6770c71537636284eea9b70fc41cd41cd889a0732956c065255a3412a32d4650f7144de89b880129b30ef422951038842440a288c5130a220cea15fc2f1057d1f9e02192448f631ec43f34e9582b605943be488d8cae223248ed47b03723a5448e54d784ee0bdaa6ac3350819534e15a912905b253460228cf2a2071edc8719103068243caa21c1692885533e20c85c302d2086a9e8c5c502d24f42a66c43908a5450621085c50f6e438c8a04d99888236626cac6fb1b29532e30f8712a28321648a08752a6431edc10d47ef809a4c821bfc1ad0bca0dfc3f78230a2c7458c1a354c991021e1c68754c7801e005404c54c585ba0b640229338a98701140218362a983113c22c54bf988e52f63908c82a9770bf417c8071245552e6217870d0ba21d82a5bc5cf09be16b42a34c638a0a318aa47d48f0132010426d54af885a52baa5ac31d17bd5296a52803f06c552be0bd9367286152ae34694af274903f607e94aaa29b19448a68710a9672f8418e8c5ea963108c9134ea985323aa2a57c6f9270d52b615d80cb258152ae5cb831917c121c632b86bc8fe31fc4438424f849e093417c54a586c6513c13252078e92481a314c6290d7907260e481c30045528ea4d807505ed52862208db09b971d1c6e5549d808601141b4549b85fa0bdca4ac67f06e546d62e791b4a9273a2473e828f1cf552466238b9704da303a15fc0ad057d523e984803b0026038a938c0e524e106162eb842d0309522e3db945ea72f1c849cb54778a1e13542a354698f8651963d781e29bf333f4216820d0bae4b3c422864b1bf2353a9b3d44f26ce0d8aa27c3630cbe0d9a6cdc32f1b35511e0aa925a921f0d9432d890ea857107c9d2541b8baa1d829ffc3cb010207a29f9c06701314fa60239244a7bf170c0b08528a79b112487353c78b9e135a975c16125d54bd61e581e6839b17b40e682409e371a043954ea58e4214340d685529b2b3c6c6ca4e9f889244ca74ad2f507350a9674f8e95054a3a929e0c59b0a814ec62d785a10a814b5696a8e7f1f0e0a6c7ce53ab8eda211a9d0d11908a54e06390850d0eeb17943ba53738eda45e2882c5c322094ca62ec925b06ba1d821a5c76d069547762e18413220b058410d4da380ce01ac17b40fd81fa4a6a358c1bd28090d46200835105b103f65cb937327564ca422382b50b461ac435b86a9079a1d1407e910505a60ccc6d191df23ba47aa6d1d37327564ca422382b50b461aa407e87451b6a0f341e9811905f2185c9d0807126124e022d1c7450856368c16c85a306b61d821a5c42b08c50b4e215834b05a54ebe0b09110a75744d499453a78c5a18cc36353a1856a19e46e8842b23be470c12e82d8a6e70ca49b99329088e317a064c5a7019202ca9b0d3610f854e3e2109102a6e70ca49b98c5ea7034e040408a76a703324c744910505420d2c73d4ebf89323afa9bbcea9052a3b929b9c42b0eca117a9b7c32f072d4dae04181e6a6c31ebc0f351af884217148d742d385a610329adc23d00de439a9a8c099261200f411147bf8f7e1d3299fcc9b055632b2994cc0f061a2e5a98dc7691fb94c2601d809aa5eb1a0c0388282a5d7108488187bd27fd4b7e033809d001a04328f2d25d23c94b5696a8299052e3a2296acf8d055e39f2964c76508b94b0e7ea8fd70da63f4a958c6c518ed4abe03481d6a30310848c0529b8652317a94bc03b05ad219612e8864a52701ac985528f85fa0bdc33f927b80d60dca93ac5470a8a143c2c5527183320902929c1990479365e2e98d968313174c0c4524fa88e461c13f80750ae9492620a8750a48f1cc46c95225822a3fba90dc3cf1ab5065e88a8196a413019c0378200a3d307d411e51db887a36c28d9c59d0b5a137a128c2511c0d46be3a9914310b1460687187b70856171466188590ea610049d851698b7243ea15cc7490572103216fc1b705bd458637a8368a21b019c04e40e181c2088a883c1b127b943e6103820300d20272864c443046540be10883312209388e0858e22a05b1be49c74185830a519278dd14321e5394687380a91b81392e0b981850045391e37a873c9c6310f41e48da1123d38b60e5823c9c5310041f984071bd9388e08480229c3f05bc0114e17847a445c0eb4e138df23fca705c3330de5243e1b2836700920992486c90d121e18e2703c3310045380e61e836a9bfb1bd41b54df982e6008a6e8c2f91ba20bf26f8cfc71ef60a3c7c44deda25a4c242064de9a1c6) (q (ReplayFast.packedGroup 6 0x1a041b655e79b9e01946d355e58e6e3752af1c7470e51578630f8728abbf1d243a3824b08da198431c4e5b8e92396c36c92211bb9396e23787490b661d1c20585a90b42092c72d86ed0c7219f436c87371cc5577636c8e589cb7196c32f86dd0e72396a71dce3b0992388231fc6410c7e37eaadbc4292b6d576e16691e69d3701ac74d4223884e088a973c5cf25ce151a7bbd493054e0a6c7bb55d982c2519488255d7883e1ab447e55d58bc216f4aa755d381da13f4aa854cd87625332ae8c161271e573e4148c98ab9b17ac224823c8a9301a401e8548ab8f571c83a55cb88060ff41cb55c980ba33743ecc7990fb1571e76d849b20ad4a0e1b786cd250509be015826eab8b015c149808ca43f19c490f55c38b9e137aae0c3ef07e21254adfd189072d007e213801eab0717a49e45193ab06464aadec0d905b551aea358218ab774b1c2fa4e2d889238b2adcc19f0882367aadbc7630eb943962e3857b21c956d62e285f322e243caad9c4290ec6117aad8c68d076a1d02a1bc3d3286d4f0e19783cf278556be4359248ab5b109498955ab88a647242fd486f8b7e26aa41ec83d10dd56a62f8876cab4f3f1c7da95a58cee1232ad1c6b50e121d82ad0c40f29b11f1607c87c4ab3f17c43b68462ab3b17742fb5407a7761c04a03559b8832086a9b1c28104fe187c9b14ea58bca3a92325c20d0c9555be209956e846b110411a510782e2441a667c5c7199d09ae01a826aa9131064a444cd5880e000435483f505b9029e03280a69203176466a424f849e240207dc05b01f54f5e21893d696eb06645ba47d580ca1f52650c721194123f62de88fc8673084419c48658ca22192accc43b08722fc275aceb509463b52acbc36525ba0d8a78ed0151e3a0b9c7915595883e1d42ac9c41d043956462f08afeaadf1074ab7532b82de4caaac7c5e10bba2cf29e3c539278d563629b8366aa9303acaa4558b8bc2270aac4c43d123d561e03a923ca3e71edc42c80b508560b742008cc2a1bb330c42c840121b927be21e91f2936327bc4d850c981d64322ac2c84d0bf1560e009800b01c53a5e74b85f89ddf1a1431c4e6d8bc21ed43db90df109a08cc09285f89cd739ac73681271ddd0e561ca856ea45b48b4736812d1e195606153828d202155367e382ad1d0940ee81d8eb52a9a3b522cfc5ad0b3e150aabfc41d043555f62178760aaf70c1c5e4557996a60c744e95577969251c454855758296063aab9c289053e3a82ab8c5d90ec155be2108bc6831310b40c443318a260cc2ab6c08703cd14ce1998532a08f129c8234d9b841e366a99fd33f05520ab46ec4e4b9c964332aacc413043940ee81d9053093641b2aa6c4991d8140ee25084a720751c1eaa6955906461c1aaacd55913594cae28b932aaad73e647e382af1d0955a6328865506c94ca62179328aacf16f42dd8c56aacb51c45e4435188560d427fcc42f29061d82751cdcb0e213a667fc8ea305123a627fcc29f05263fe2ab1c1291be91e262f08789045d4be6069802286630cc497c553d852644baa9cc65b05854cae198932a93df27946cc89eea45b04840928e848e0f26bc18b954c8a671c1c916436199c615041b0853e8a5b14cc2965461905a147a983c5bd0b7e16ec57250019f8a1b847e94ff7aa7a54e2779d061210a12847644e1f807a387c04f4b1f963e0f1c1d88af49cd7048408e8e6a8253104c20884151559047e094811f1fee3bca7fdc1f703e24c1a7fbc11b1d09047e08f81231cd53ab60368e9b807e027274bd199046104a67868eef025239b26cfc5e128c208c251ac03f22190d561aa8d9e854b2ed44fe947115850a8e51a83b1146d0a2e1458e9705460a3c15382a49d2f0a2c157829905490a8e74b829b1fed0a2e74d8ead05160a8c1524eada01a0a347564e9ba0023fec14b8e9aaac3558477981271d095586095812d1cd5557e20083f306d555763158518aab701bc038936eaab30c745785557aaaa54ea703d12d1c0e1032aa3c06d027d3e3e17482e51f1d54eeaab953b2a8e2d22aabcb9d16b20c644f3501585d20b9480a55559686271aaa9c62b0c3e1c42424c0d71091446e42d8415223555462f0843d2a9f17e48cc8232aa9b2bdc5818319136d552e6d08232aa93110ca4c4b1f95ee0ed458f437d887e0df2aa3c303060e272aa31c5e1087a518aaa2c7fd0bf5271e18989d7062e271a5a1c31d06220c8c5a15543882210544f055418bba153aa9fcb9d083e2fe26dec0131b7954f65bf841f169154ee186830313b554e65bd93a516fd54de2e98d00aa6b00540058194846b17940d68234aa6718dc31287168fc31f841a355198342110ca8c53d385ba01249e9553199c6508c38c84daaa5f0f4405151cb8ba2472c3ae401d8dfe0072a96c1a12a3351a448f54c98b8a53244215361837a09dc1ce4c7d9a4206849b04c2f8cbe1c4a377c6ef18fa30ba377c6fb2a31007e2e98228802f005c00f863881b7036c0bc822287230e44377552b801a002c0875529a98e4aba086c03f0131007e436801f02191bbe0a686ef06750dfe220837eaa4f09fc6dc807503fd2a0e104820b150554562eb81792a2954960df8067040938b62f68e2c81c310c40705523972e5486346951f8d363f9aa8ec28f1d95546e9c494230e32335c9bf94b6aa331be4613474f8d5a1d3aa8bc40f068d) (ReplayFast.packedGroup 6 0x2fba4f5c9eb16ba0c8c1488bf307a6374a273c4e5024a27aa0d2c0510286097433095df161e02841ff840900ce01ac17b8e0519fe36bc0d282e51c1a04944f5867309ce3852587c3ff0812019c03582f700d2025408a8b0f1c0a2fb636d8e14961f0ffc20482f7022a2c3c2bc8d470db635422bcc3ff08120bdc08a85791b662dce36d8dc28af316a408a83ff048215e468186db1a2115e608a85a907fe10142d782e514a23934715867509ca0e842bc910894a30b942d485af09d22c5452881a10db6301471291510af12c3e24e88ef8db238aa12ec05108120fdc12e80a1026a35ac47784991ac6579467148ef80a2050c033806b00d20064477869b1a9923be6ac8d6b07fe102417b87490e8e16a420285af049623bc68586550c7219d433983a10af23454afb8d1091df35ac1ff840905ee0dc61ff85a904821d243a384050b5e092c6be86550c7219d433983a10af24d3c6c1425d87fe050c03385a900d20904035801900a21d242048747080a092c04a825d19fe36bc6a181a51c1a195431c82f70cea0b941d08e1b06f62fb44f280ed161d06960a1806900a2350c0358daf00ce33fc04a85a907fe101414c8dcf03fa069214cc24107460a641b8839713922bd40768b7284bb050c1ff806900d6101412e849917de0e8c1cb8c8d19120fdc2028d4911de34fa646c3f7080a36dc6d588ef83f223ba644c37105322de25f7c3f7080a06940fe81f91b9a23be9308366834b01442d085af2bda37549ab8461034909760a183ff00ce16a4034806b00a2102420285af05ee09746be86750ce60e842bc88ee96eb2fbc67a8cf916ea34525f7cc891b4e371c6e1854d06ea0ba45f74c89a69e37747318b75852215345ba48ef87fe16a41208d5919de360c9a78d348c3b35346dd83ff080a23bc6ec425d87fe10240a1806700d60bdc04a80190e921d1c125863904ba44ccaab4143807e014420483f7013e050c23686250c5a09941338c89236e0b7430e95ed0d2a38e230ec09f08da18b464483f7080a187431a90ed1cae57c42368d6299130fdc202869f2bde18748768e0d048b37cc24b8e24828700fc04e809f081216cc1fb8405028609146448c8d191e1fba644c5b3081200fc04e8143048a006c04f805107ee1014125869f257207f464493f726ce0982644c03f0b66102404e8143048a0e7e2d084d8848b46dc09980b2828700fc04f809d00a21d2420485b30e8e0fdc2d483ff0b4210142d7824b0046050c1cf8c8d236e04cc2bb8e1f02a607c40d994a5289e526c16e86392a4e1324af68e091c7232246f78d071baa36dc33990150066029414882452559323601f809d00a216cc2d0869f19c6036426e869b0d52382471c849d1c751a7e6f78e09092e3882028cc8d0d3e00fc036809f1d5a11bc20485b30496014468681330166008c2bb932b25b515de20483f704c2099c32d82dc873f497c95c815280a30144646869f2c2600fc036809f0aee57ec0fe839f2be515de646869f2c2600fc036809f2c1e11bc3a485b308160fdc2d485a1080a16bc12586610fde15dc3768183191e150c23086e12049323e930861c991b0144b078c8d1be60b56b0782d519c5323602884a9191a338caef8c8f0e6e1ccc6ef8c2f2c0238ba647c5a908de092c2d087490b66102c33086ed19c658047194c8d8e8e37bc64696031bfd323639b87331b9a30bc6fd4b579cc621763998e5c8d3f092c0288c9f0cc216a423785a10e9216cc20586ed196a583c34f8cac8dcb06a4653469fa6ae32a429b86678e6632ca0d4d60119c501462378749081216cc3a3840b0b520ffc2d084050496584c25380511dde1bb431c867d0cce01dc039806d191e0e841808c8d192e32d40d48cb08ccf584c253824b00a23bbc2518667192e1d1c3a4846f0c7219f42d485a10b66102c3768cb519520ffc202848f191e0e841bd8cb1192e10241ff82f9052a2d5a333c24b0e8e1d2423786390cfa198c77784090b6610142d7803f1d5a027c132866724be4ae40fe815300464fdc059813325b636cc6a38d231ba6152c14a885c8ccf1b6471f461da57207f41b34051ac26129c32f865b0c3e1904232836d2666014403b807900da323c64b8ca9195e32cc646866723c632c434f82eb0c3a582465a461d848a1b941bd861d0fbf1f7c13a5613ac1e35f2b08c4090b6610142d78133026a02cc0118e1f02a6497c71c560f84961954a6f4b5785ce2d5ab06c37116f13bbe3a4874708de3bbaac6d3570a725632b05c3f707fe182c22c8730a56f1d1c95b56098e8e580ab03c6e11b66132436e8dbe9e371d1c78d560589322ccab01c6810abe1ca2b00c40907ee5802617c7470e8a30ba93cc78d23da49e490f4e519ca25582617c35b185d478e3a4840907fe19f49b691e2ac03132caf2c4c905b90b56aef867d1c9a579466d82d50daa3922af2d5df0cfa393420483f7016a0b7426486db1c4920763a387290e56152c1b7881d243d537e3a4874708de537a65fc027005232fa6efc7450e6657946ef85372aa511de3a284772bc957fe3a49220a6b3129c9ac55f786f61534afb55fd8e8a11643b355fb9bde128c71055f98ae21cb2afbc2e717dd57d671987371ba557ce6ff87371b9939a66f187371cd157c624c8d6aabdf57bc24e84a31bcd57be70284991bd557b670484991bdd57ae2738becabd3))))) (q (q (q (ReplayFast.packedGroup 6 0x19c03582f7048211dc34d8dbb1c1a35346858a511c9900a601480632bbe1b8416a82999c1a19cc5f640298532018caef80290e9211b43a38661243219e4175933f0dc21b7c7248e4d187a23c466d42eb80c61fbc1ad80292bbe19e46be80632bbe00a4341874908da1d1c33092190dae2d5a14cc0630052577c33c86e1195900a602880632bbe00a4175812d0dbe0c04339867b1c9236ec7298c3d05260a643ea430196e604b436f80632bbe0144149912f1cb2393461e86750602398c01387d485d710241ff8c97195a19cc17c8cb109c60dc2014c05100520bac64b8cb1052a44ba175c689090a018caef86870dbe014402c82ad05d6102c096808d004e0c0461e835888171e349419278860344bc67042eb8dbe36fc6e18c3d11e23322014c06305d6581c03182ad2bbe19ec36f802900a204b418095c480531a24031866100520a6461e8fe91a561cdc3988dda86031e34366920d1a090a660318661004e32fc398829885d7018caef867b0fde32d439b8c9b06b6199a164c4e509c6344214cccdb19ca1cdc665414380de48aa031c06309e6050a12ec1fd013d018e031863508161aa4180825d0532383465686d50d3d0a6632a960f19460b248ef829905d6385212ec63509ce018c12e44e786021b4cb0795ff1c9a014420483ff0f8e36ec17c84e68da7583c14987c71b751b260348cfa8d3f48446c143018c6a018c180825d84ba3822180c69f0c6a57fc73282451c7d0bae01f86bf00a210242d483ff1d36443404e8daf19fe0c0403482eb17fa27a412080ed16251a7e31a86d30817018c2058de71c221a7c6519539058230f466880330d3638340289355101e1e6466e8b5b19fd1a7e61e8cd100661a6c70680510e92049c36c8e15241e36bc9aa880d2b89102e02887490e8e092c237960f081637cc7248c3d0cb6336c7778639006636ec331867d1c9a0b9c31f8cad007e01b4756961104cd18fe149812700ae4d22205c749244211bc3a485b3081616a42d0824b2bba1b6432d86ed1cb6398c617885c8c7b00cc9aa463580c63814b078e250c6a018c702960f1c4a11bc3a485b3081616a42d0824b0cbe1bb461795f48c6b38bc3998e332c12388223bc74908120ffc36381150cfe0bda1b8c2e717f9018e031814286b344bc72c406386b2018c1b884770e72375230ec36f0a9619a223bc37100c60d6423b83592c1511de39c8de286e31a6c6be40638d3635f403186410c7a18fc6f78df70c6a3802031c3711b0e01445c5935f0cbe19941ac847700a21d1c3a282ab1bc2373468e80370e22146c23c880b23da187467b92b71a76152c031848a8c3b1994242805107fe1014af38da709160a6c2a58c9b0e5a2c3c1cb43598d3e30bc1ac82451ccd0d6623b83591b1d158e3a38683294d0d6634f869b00a21d243a3824506b21874332881d0e521cac2a5856306de0e2c4f580650dca487c364881f05c21f7a4f5cdab1a3634e4599806325d1207634f82450d06372433d869f185e014434d824506b21874372836f0e5a152c40e921e8dcb1a7c617824513d61b9240ec81d103127ae40e87d68dcb019434f8665048a01443728274903b45dc4f546e58aee399230ecdf31a522ccc40586cd23da1b9433186830cf636ec7268065243e42bc2a5861d0e591b963a387290e56152c1c5921f1b750d6634d80510e620d640fd937f0c3e196c1ec838b16ba1b946568dbb052620725aec29901411b9665c8dc90536207234fc4770d36121402887470b5216bc71c8def1c8619946178e410d3e3494398861f0e520e34395469f890a1d1c2d785a9205636dc0328b3310161b348f690af243e152c918872d1c7e18761b786c504e90dc6720865f06e111de34f861d08ee1ccc12286e488ef11dc34f4b5b826628d2587c03f24bd187634d8e570e3618746178e6893d7399c70096051a611cc602493528dcb30bc720469f8d3638e41228e5688ef1c6c23b8e688c3b395c3998e6686e31d1c3a2935f06e115de3628c6689cf0b9c5ad429988120fdc14c4371a7621c4212ece1d048b182c0d240518d3601420d2c7450ec9050e2d985a109b230f426b40519afa01440a19203034a128424c86e5193d069602881432406328c70284a70352379a0a1c05108120fdc01f8143034a33cc13087ef04ce196c1228e0d2bde57b412e80a1053304d416e425d80d601a46a18daf00ce33fc2d483ff080a02540fe82991b9d09160d287ef007e33cc0a1806700d201ac02882450aee04d40508d6307fe102417b84991a1636ec71c82e503fa1872122d5ef048906960a1806700a20974034806b00321d24204874707fe101412582f7034a57bc1b88e0519fe36bc6a18e0d05ca19548a886390742386c339837b2bd638521b8c14306e2014412e81a52bde00643a487470496091432a8b0f0c710dc6028825d034a57bc34f83ff0812050c033806b05ee01a400c874707ee1d1420280a11afa07f40fc865508b20d9c38885810e6238746ac8cef06e234d20d2c14300d6097423a80510cc2577c58780a1034a2d749ab806700d2139c4f54b5d9b6e07f464649eb81420ffc20482f70b5209042028ceb1a0612746838d7d03fa45442be8673072e2dd2273c1a500a2050c12e86612bbe2c3c050847507fe1024033806b05ee16a4034840505ca139c6a389eb09d238ac3398d7d0532) (ReplayFast.packedGroup 6 0x4467f8cfb004118d634986490bdf17bc00b8011068232bc31286370e2225844ae86f91fb117be1a0801700221632237c6f92b29005e00b9413084e174c866869322d6133c49087610a7611ba00bd413260a109c9ce801688df1a6431a8896804318b431b872b004217b44c18fda804311bc010801903a215d42f74cff931225fc2dd88b911ca56e44a34cfb884e17b48e090cc8c6b046431a479fa9162132274c79f053a0a84144900c802f18b431986370c4a005c9d3846f1fde3f0c2748f188d2f16fc467401180221a4c31ac3410a15004631680190c6a10a498983730c4a1a54008826523d623e231ac69309e60d044c486971216258431a95d69177462c1ac46978c4a18b434b86330d7a4e9ca0988bb0d1e3f8436a8fde99f307f40f8857491e311249d3862d020e0bf497782fb07e6471422c469392ca1a4c4784cf7888a536c9894cd1884e4c4a490c3410ec9236e2048cd0913712742548eb089d313a446d892101d6226a67ad5731ef50a16212828499e7041c0e64cef87a244d24b9c5df12e5116e211845a99d725b4a444c9b92e6233c45c89390bbe326a23dc10708f50e261f9838905ed339605a813c99c311c423695c291eb336429d925a917722ec16488f499b7000436e8d789307251c390898299a300a416c47df8fbe207a142c811050a44d2665c41d059e08724c6c98d0592233a664c02908120fdc16c4cbfab1243846fa4cb983423d62478c8f108de11b47d38fb509323f1a65ac1a11e9932ce27d8507113525de23689771f65231e2df85bb118d32c62508eb2995f163434c4cada392114a654c5f319474ea44264c9f8bbe178446d4c9b8bea20a4a444c978b9e151a647c15f03c532369fd8740991300a49914c2f8b862ff637f911097e7533c9ed852285c70cb4171418981ae06225f7d0fd1be92fb62eb80d704552e1e21a822a88b70f3422d4a51884629425c1c5d728952dd6217836688e711b4239870d0ba2151a5b9c49b1d110dfe19683ab0e420dfa5aecfff05263a725abc47108da1aec06c9166962717442a04b0f8e8a08342ec911494a30cbc1e6836693d7121c7e149e9865e0f34222839692ef11bc7e1869309323f9a4b6c8290bf524c61b581fb06c9243642690e3277523ce0b0946a913f17a42b7485f8bd215c240ec44926c920462239200850f56b4143480f8bd6173430846d78c8e576a369c44f28e91b2e2cd90cc8d3311bc7db862d0c4a1a642368fd309323ea2330d2c70a411926267915c8af33ea47db849b1d0d14b62f084411d2d14763b28fd088f7113c873434192ca11bc1a042c988de259416483418682147423d8d731ace125c2bc451d88de35ac24c86931af911ee23d847108e6147429686010c0e16da296c46f0d260baa28ec47108e6180c30485b688f7227c2bc8fdc868311b46b18fb31abe1b4c7d442c992ca11bc23689590d260b247d28fab09423a047d483410bf6213487190f308f607f439c8f9488f70064008809e86830b24236846f1f4a25943498fab1f52128474080190022027c23681fd1f2a0aac47942c992ca256434980190592126c24c8fc71fa63a242968f9d08f602d409a885925561edc3de8f2f109a220c2fd90f30682198223dc965059212644ac86931fa6126c744852d1f3a00640088ef7006611ec955934301363cbc7a881dd028a147442685fb0cc20cf4a79881d12ed147628e91031022192223dc9650d260b2424c8ef70e9618cc312847b05820b3c35e8fde88f72594164849912b21a4c24d8e891f8e04cc7888ef7006618cc31686250c6e33743cc880f0c92213442f85fb121a25b42748fe10dc61b2c3548645266211eca7989308c93438c28e90f30c9211ea296c01900220972164c9650d2611bc00c80111f72129c7418fb7059209747cb42c992ca11bc3498fb91f6e35ac2368d270e961894238863705921c4429687371f82156c36b42c988de1a4c1648fb892b3259434988f188de11b44788fa5093a3eaa478c49709463ee244fc46f08da3ecc24b8fc28d2718b4312869290bb129c75f481d8e96189431b871308e211b423985cf0a8e137c0aa86a90cab19549c7480d848e09243bc47d590c21b8a376c4e90dc515e62bc8d6d1ade1b4c7e846e58df256d236bc62d0c6e1ca2369c6070c02445234fc7b9105e1482333c42308bd198644f80fd126119568a18e0e8a3b1edc871938f0a3a43ca2bcc60b1b2215e231ac5df12b115e630585ff0c0a364c88a456b82c6057c54b454996d22a340b08a32823701ac2b5408982360222273c6cd23da4bdc13944e58a1e4f049e444e39efa0a7c743440b8bd618421b8c70d27850d6620f86ad0b7a1d4a180c427198d0bae7e98fc5093a3eda16acf9705931ce47df42998b8e183a120c0a308b210a43b241a98d1a1a2c5c34063807211e2028c5cb2b6d00a6028802903523882028c0630fde0fdc20280512b1906a60d4806280a300a40318ce32c02014434d8e2480a30144014806319c6580471987ef06b61ccc717405180c6577c33d86750052338cb0088ef1c4900a637080292c26018caef87ef0cc20134028935704820a6427982d50306152404f806700d615e423b82c91a7234ec1488b8285ab0fdc202836724c21a6c71c424189e6018c9ab80292c26198402684090b520ffc2d784610e624af496581fd013e)) (q (ReplayFast.packedGroup 6 0x3b2a702d35f05b538062dd8b91148216fc7008353153938062df8dff23360ca45484dff86520c845a44dfb8b7a2e62289c5130a8132b665685f69a3b34744254df988661aec9de4b5d96ba3cac17290229be71d14a8342c988620b22173cf8f1e160b9c7894def83ea0f6a6f6c5bf21a537ae2868bf29bcf14246df4de385120a8480e4de18b821be4ad74ddf8b7a2fbe20a83bd17de20226eec5bd1bb236ae8b8959c859f36ac77c82cd859e0b347784ddb8bc2473a6ecc5bd249137560d693809a37104c68d4dd39db63db40ef8f409b9f17a42bd860c9b9b17846e4c5bd0bed2e1e2ec8b869b8f17848644b5d85d20b9c78f4879856621e2317c52b09a5189e6e38b5c849b402414a8ffe849718bc313824d04961a548f54dc7853e0a247534dc387ee43326dfc5c925c936ee7bb8db7a9263e341468f7e868f1bd41a34d278bca06846934db3841a1d1421a912c9b5f17842f38c769b570b3c1658f809b4f1c349964da18cee4afa508c5011421266628384fb1331367617e898d05ed361ea32938e9afb1124ad94d6f835a0eac390844121e935b66d082309ad70cbca024d3f8026002c69f4d67865e0f3c1b34d63890e41ca6afc6bb1b3935662f58cfe9aa3113c8e94d4d8a0617ea6a4c1a11b3d351e22781070471350e22780109a7f17ac16f8103047534d621385cd0f2634d48664d3ba1ce4d6c5874d398bba340269ad5cd1a1633a2456c2b5115934c615a9191115b0bdc89488ad05ad34ae2a684ae9a53103c2e294f0802317ac8e980110479349e21e8d25a8d208c2691c7b721c64e3c88587509a3b437c8e647c58f8a473268dd3a122092fce2e1816917e51b3e015828d00ae1b3c1394d15852649aa688c02d094a015ca4f4d0b8152010c0084d07a1ce0fbc1144d058e1a51dca5c490786d2338ca5b481b8b9617ac21a90cd0f26521c8e9823d01520042031c03522ee46c440d806280a7014c4834d0380e646aa044c053004e0222680c5bb0bed23ae9c788eb10b133fe2e485090c2533ee0d981bd118d004600890e8860300441804ce1802238b2663c0111c9532ce0088ff884a300441284caf8022381a655c0112395072600881c885bf004416f4ca7802237e264fc0111c45326e0088dec96af00447144b0f8022331a127c011049d263600894a8931300446554901802224020e5c0110395260e008919492ff0044a4149778022465a110c011044125ce00893f692cb004491449618022486231cc0110c71008e008802292bb1d94a9142d585aa3ee24acc5390b11251e29c81ef261d24e69f784dc924f01ac0f988ee92431704a0348efa6160e6c13f48db828e07ac01e879a90e34e2c2b846bd8b5216bc78d95f88d431d1c2d087450b5e1c4c38a865d0a8101ee1ff8d9300f60fdcafe46798c9e1af22b1d2eb18d1135e33c927a84df015c13742458bbe333203dcd9300f609146bb439f8c16162a03dc7490e8a01ec1cf84d70d3635f437086dd1c4d135e32c86bc88ef0b9c013863e873f00a420483f705ae135446d407b8d3635f426b80290dc23dec15088ef1bd600a47bd87490e8a0e7c65384a700f60b04350887105c238bc684880b0d9a138423b407b894e00a403d8f7a88ef1ccc2b1439f873e0ffc3a2811508ee189ca46915926da0b04af7807a873f16cc1cf4477924211dc008803b080a16bc09780a91ff6026a490c06708ed135e2d085b309ad158e71985631b65246e63a86c5181915de2bb8c008d9300f436449158296445c485c3ef219923e627e90d091e710f420985bf1cda0872478c3bb197d2396287857b0a7d233e008844b056a0cbc179902f04263354a6180232ab6535a465c40107e60d8a463c011018e4be2460c011019e49ba2b5c56b146e0ef4519456b87860f245b245498ad6152245cc4d529de1d82456c0110cb652a2452c8a51d120a4c7c648a5855a0a5473e4897879e4cda1a0c3bd195900464b2834100211a66403869788265332349c44d03720f3c9a64649820e51ea31bc43d1a8118d686f95888c671aeca5c462da5fe2132238c107089e4642236c40f0776114a143c5ed08f500664149104802300443b68976802311c4008834113124e9c2368959193e17e442590df050e006423988e50c5a3e3c493462d8466110c4934287850e504c467846d11ca25642388341131211b464f85f9109a1edc42590df1172473ca44894721b224e2238c28700220d044c485b90b7a16fc6808b57119511b614388f111f20c3c4934287914a0a1c86a8010850f0a1c4c6834113121a5c1a0898912e632cc008847108da22e44678c9b0d76175426f94b9016a23cc4bf4021888a0082312c3cd23750a1e00893a7050e00642394287862a249a00cc011274e18b400c8447056a33bc6e84019802218b400c828688e7111c8a942c981aa0b5a00bc19f0a59004648d8341131218dc2df86350d2613cc00880170592189442687b7083a086c0aa847309e6326a312c69309e60d042fd8988859316fc31986250d7a0b2448a896d2b2602d46704637802e233a31ac341002218dc31a8caf12b918de1a08011195e22b231ac3411312005c463869309e625cc00885f5109a1edc65788c1121617be20e910480430f349a64017884e17bc2ec86350ec2005ca998341004211141e68240804317bc2ec8635084e1d845878341002e) (ReplayFast.packedGroup 6 0x65e125819689c3092c58744cd849624020e5c24b0395122e125898288ef092c4bf439f849625da1cac24b12e50dde1258988859b092c31c40238496008a030c061251109ce3358476809b013471342718b3608f2125c24b11ed09be2de85df09ea32a2135c5cd28910766287857d2579074e3908004826b09b48104133885a2122098c5bd11f103ee28395d6814f16f48c593ba811f48542db408d889e17ac8f4880e80c7143c2bd857280bb338c024854480af45d41ca4053a02e1d5c80c4039a4e619b201bc14500b61dc201ac05b014a1dda002c69b1fca00e47d88005094e3a4424c80351f8100c6365823c800b1a6c7f280391f620014748802d1c7a20643c780391f620014748802d0d363f9415686d900a63fb478b936d1f82016433286e11fb6122c9ac8fcf0a960774047400580723ec434d8fe50c8211940028f9100d601747e0866500ae3f6c47692b91e6600dc01888190dc21b647e78fed236e19fc29a8ff51dfa0dcc1418f170c16017c052848b0a96160c2c5851b28b607f40f9847915264cdc40a8e9516cd00c601c8fb11fb600147c8806b25723ccc02b869b1fca19048bb91b116663fc40188fa103fa118451c80631f0500c6035869b1fca362c8eb8f83007e197c01840578d363f9402b82a11f05015e0028f9100d61a6c7f2803f00ae3f6a02ec00500b900ae19a9440800b00e47d8869b1fca02347f480a71f9e001478b802b19e21f5c8bb863c800b00147c180a716b63f3a053c69b0dc23f92046c69b0119023e1cf8ff480bb1f1c7c840578556015a01cc69b1fca00e434d8fe509920172046c6dd1fc9017636e8fe88063322433f803080af09747d040398dc23f3a012c041262d00160128e91000a3f0495d8fe5006b4844018c6d91fd900ae2678efc804b00147e0802b006a3ec401c8fe50cee3f6c8b7934b1eae3c5c0188121004a3bf2018c121006100e601a8fb1000a3f0436e80390db23fa417087971fd900d602b80051f820a2401a8fe500ba49ac6788fed26da3c5a02ec02b0fae46c472f86d71dfa13547f44035800a024c7e04031800a3f04144864d00621b5c01a8fe88073015c14484a709c21b340464035899e34447e7403185ca015c6c58d8f0f921f44366879104e2014c33184a51fb63f3c25f848d099a1562012c03905ca0a241bb80a501f61f22002c025011e0014748849f09363f3c7d892d91fda1b542648fe8800b023c3388065051200147d880390c9a125c7e78fdb00624b4c7d080350fae46c49a086d71dfa133c7f4403584e2017499e82e11e2e3d5c033919f2685001601286710512010432984830a36029c08c8fdb24c24ad47f88f33006a09ac3e487cd0d9a1e6402e8f17025e019c77e82cb018200143e781dd013d029e01286530082120c28d82891fb64d0c9699261256a3d5c7d08ff11e6600d40a281e10f9d023e33880650512094c0478e9102663f3c01880a71f6213242658fe905b63bf4166825713ba1f24366831504e1029e0478e9102663f3c0188485051221540e98fa103e20282047c0250ce2019401580a71f9e023c77e87cb024e18fc3238e2f05c23fa46628fec814f00ac012867100ca0a24897812d1fda09bc339878f0f1a46c436686d704e2484c7f4408f8512132c7d8808f10163422047c67100ca1b349358271241a3fb2012c0651fca190c053808f1d221b843e580251f9d023e7f280a7051204cc7e7808f0dba3fa426488e91f61029e7f286710512128424e84991d223f3c7d88031011e010404e8e5f00ce1f2478b86cd00b9023e7f28efd004a12642658fb0804b3bf4321867100ca0a246c48d8d004a3a44015808d0d9a218c2708f1705c204c4054811100de3d5c27380a7011d023601586430f1a1f24046832123cd00963218289026a1f2440586dd1fd23fd42648fb1007200943bf82590582146c37f91f71fe104d636690f719e23c5a099c28924c63c5c03381331dfa43dc097880b1a124c547d84133851244bc7f686e11fca19cc14488e903b23ec2018c671051204d40998efd1e2e0b2c01895c883a709cc79981d30f921f447ed91ed1026487c3bf854b0a3607cc2c442738ce2019446d87d7103209cc30e921e90ab3f0442a92d31fb521567ab82891f4221543eb91771a1138be13792171a2938b62de86fb10d620223a7c3c30df64e1c3a74e2b886a55c2714c3d10e59131e24184c7097614ac2db4e2786b64ce2712c00f0016075a711c03f268d3886108897319a9387e4268c989c3b2dbc54e8b9717262904706d5cf291134c622582b505ee09dc3a284331a6225cc10894d49a6310cc3a2844b056a33548de8d309c0f0ef4656456b9bf638042dd85bf0ad62a5ca2889d08ad737ec2288e071c0238342b58c9d13a915ae386856b07ba496c29d8f9a9bab32949eb4da78afa369a682c5d11a09373e2208dd491e3103c4784c2f82d230ba42ec4a310b936ce2e38dce9a2b015c68a481b9b66206a312c4450c4923962e388e486e310bc1b84e1b8baa568a5abc3fb16ad029e14480a69c2f4d6c70b41978e8a065a663c42d198d1d3e20b874e9c2b0edc9cb4e118842510a169c02905a51f2e01887ca90cb193c432435580520d525abc40916ad38366fd8e072b523362704c4f50bf5381e2df8a9c9c032e3427e8e010be2077408c80a10d36142c5c580830d16))) (q (q (ReplayFast.packedGroup 6 0x20b44c588c10a3d149e47187f51312102c233846919d2573407281990f3a25c2256c7f50a4e26243b1840b12c6262c46693a3095a1fe2293c989081608542e692f102aa2084419897704161794293482193121d8c4c547f592c613dc4b844eb8e861c6c3fa44ada1c6208a205c4eb12a620ec4be88cd08ca102c2568581116e20844c5876300a2211c29d8537126e057c79644ad8412258c27c89810c2a1d8c4b8898b0e8634d2205c96309f226042e384ad116e1604410898b0ec650fc205872d128a238c4b88721035a358c25a8f6a904313e44c0896304121d0c2e28d0b12e112b6256850912c62c3c45144ad89f2077427985ff095a20848bf85091146153c1b78cab12e222a447144ad92c613cc256850911451fd623584670fe920ee419897d042a0d4c67e883b0ec6262c4bb88b712c624dc1e1868b0df61794463883d0e8120ee1a984270b9a08542338469110e184430a8977116e176c27988c712e220ec3c284ed01f24e74492488799fa0d4c2e692f1042a13e423284670a7623d429c8977116e24dc4c581a10df63d7c25a9042906713e44c045258a1248ba27cc52509f120c63b184628a4b17a467f8b330af625f429289890ec625fc4c545258a4a20c445f84f7118520c64c4941309f313e445147f988ca119c56d45258a4a20c441287f9131213e4232846728262b6c44a47f98a4a20c4412846508ce2b6c45f452589f22624599857b0bd2149446287f9110e1d8c67f452589f22624599857b0a4a504c44e452593121734978815509f2119423585210a4a170437a8051282622823fcc8af119113e6599857b09f215fc4ad868b1162020c08c80a10d363a2227cc4f912fe13e43fc8831104a2ccc2bf883312be22cc28284ac906720cc3de8831104a13e44c48b330afe1d8c23188a70bde24244b984ac914f119423388ab0a0a2b6a3fcc5c313122ccc2bf846508d6148428f81610dea014445944f98ff22624599857f114e22fc27c84ad104620b445788c90ec6118c19088bc915f119423588da89f31fe445f84f911851fe62e489890bd21fe445784f30c261d8c282895e915f1fe44c485c925e205543358b330afe119423588af0a4214942c786f500a223844af88b30dfe12b4499882121be43648e78942915f04644c48b330afe20ac418917f104a22bc3b1895f095a22ca457c9890cd617242f48613289a25bc47088a98bce233a3fcc9890b924bc40aa90d50cd62ccc2bf846508d617042908831105e209443e8b750ff222a4256820b115d1fe62e088d904161fe44ab4b75a85625ce28289088ff311ac233846912e603b42f383e90ff122a625688a8961f119423381dd161d2cce4b1868b08ca119c5994a398b961d8c308498989d6254a34fc46b08ce26222a7ca39130113ae4b88d3b0b9634c446684eb0a9e25f434f88b72892142418988a3124a1b4c64f454f8bd2258c92c857b0a12228c64f8b75191222da275c96309ee1a2c235846708d226042f18cf1104245fc41a84ed09d615442a7831301ca1afc0cc871b0e4224944a291310d3646247dc4d3b9a7623a44c54d3b88a21d9c6988963131634ec9c9897c9a771d0c46689711302082469ac5c51a1534c686a831f1231344628492589a1711ac2348cf10bc61fdc4104d0981fe0e7c5c14cfb8b9244e43074cf188ca119c34584f70955018e2f4806299c3122c011847f0a81331e0d68d990ebe154264fc97112c613e464f4cc5808e43aa659c07b0b6d32ae45b8971128a258ca40844d1302178c235846708d212b4410917f106a13b4938855096eb07745ba4ca791c225cc4b74c9f91c625c421e8972991351e40dd92670a1e307eaf4857097e7119423593bb0e0247f25bac11908ca119c587c0831d0e3ea45878fb692e703b44b947f58fea4d72256c46508ce020c2564b5ba6761482599cfa91fa6024c7db4b0f808201b404d4adb8d1612aa55ed40d219929a637f8bf28d3f119423585c302c21a7c8ee4a39928a277639681d293131fd441b8550930720ac28f497f8b8a119423593a30df247f24bbc8e30cd623324b9c46708d2179c8d28232922b0f24480c4151be923de528894491db1aa48b245278e86119423584690b821be429348cf88ce11a427680ed11451fe69be87f8915f233c2f388ae91d3119423586f90b8247f442d48cf8b82233a46dc6f90b82147a467c46508d611a43a186f90b334e7c2cc48c788d6119c0d0855091831bd4028487f81020efc0f4486388464872292c5250b2214a2367c37b0d9d215637a874090330bdcaab4815a9721c347014297a06a3b9414b901e90270cbc5ba480f81da519c11747f588d211ac3fa480b884223f23efc6af05991f569dd8921110216543fe8d008fa310c406a91288f9f172c3b047cd8cbe4bf405947cb8bd6072411e47c9841a24542db47998aee3fba3cbc10705f51e3e3ea887e80cb01943ef90ae8eff1dfc3c78a2502d229a23c7c15f02c62b6a3bfcabd14b2058460f47778cae1a8c166424b849634c236bc24b1c411b361258d0a8d97092c69f467f849633ea33bc24b1a85004612580108cdb092c69d466b849634d2332c24b119d197e12588c08c9b092c463430184960c02321c24b19c1190612594de8c7f092c663463d849632ca31cc24b1955072612581c885bf092c16f461d8496329a273c24b193d) (ReplayFast.packedGroup 6 0x1d1413884ad0b7e082423584690bee4c44666884d07c624dc3db821b29721c340aa84d10a8d001e13884ad0b7e08242358469047626042fb9311199a212c42683e907c60fac49b87eb0f6e086c3868e1502aa23da001c003095a09c42df898b0e861fd2001c4ad0bc209c42df852700061fd42fb83e907c6212c4268d9f21be1edc10d8155000e15f445b8d0f239e078449b894506021c345288952800f09c425685bf1aea1fd2001c00304e212b42df83e90fe9000e29384ad04e216fc20584670fea367c6ba8d690abe16342a58d8d08ce35a4003800303ba186441081ae8c33119c6b4861b0c321ea4433872310430dbc1bd91751aad149e43f88210a4d204e37a88128a4f12b44a985271301208625685e110fe09c42df87f507d2367c0cc85f7109620d4235846713022084aa0871b12fa25144158021126d21fe13884ad0b7e21fc3fa840b0b1635d243fc4ad0bc209c42df887f110e253418083b1077a25041b8892c910f21fc25685e1104209c42df87f507d20f8cace8857100e20fe4a9894529b220fa43fc4ad0bc22604410883d128920fe1b88936907b10a4989423b847612b241bc35b21ad20ce1e694b0905709c42358a689047104c0d685e51ad91a8e35191788f67057c1e191128f0b11242f68785103908ae21880d504551a7e20794cc8cdb032c06e80228ca319443278e2a8cc3089c1f794748477177434f41cb9706035c2eb951502da1eca055c5ed0a1e174c106823b21ce341c0e583ff0155166665185f68b0b15f498d44ed88ca11ac2dd86611a0109c62058987119a09c42c2866d131613b44a983290b3113b63fb88e32826228c283897101da13b23fbc5ed103a11248ae925b0f0b1b3411e466d84e22602276c4ed0f0a21442fd4585930212b42c288e30bda16f43fb88a30652254c336844912fa4d6c5f9861d126d1fde2f6847b124a504c4a988e912fa54dc18289188feb11ac234820b0bc24c4234fc5df12d117d62ef89708b33514445145858bc21fda276c46708d2177c276427184e22332290c1b3037a197a138c2710816175c2908c9d01ae43ec114915d170654541f883ef02da1ecc2c288df130a1a7c4ba892f041616622c2c1550b0a17d44c547b384520fbc08182391a0e06dc3fa82de8207040c07f80228beb11ac46e892111a916162ee81550a961194233820b0fee25e43d98d611ad235d4410894703f656fc4a1452184e2161425685dd0bea14843fbc20b106514862fa822d0a420d4c25688a1129e10f44b784fd194d17d64c5852123360d4c25685dd0a961d0c2de88a30bea235c18e88d28beb089ca8a945b07de032c16f88230471148625685dd0bea20ac290889d259e1fdc447452192fa12b42ee85f5105616f42ee85d708ca11ac233846921aa4b3ca8a88370fee24a446a92f122d605540658521125520de2de8bf3063a240a415c8e112f2228486a891310560c744a7482baa2a16ec2eb846508d6119c23492f122d60554065896f0a43148416f84fd10564bbc8bf80e509d917d6256883712f217d4450482188d6119c66345f58b76082c2ee883d07d217d442590df1b6225ba2fac8210be920f62dd85dd107711ac2349310906f082c2ee883388d211ac3a185bd2621209e22784e704711fde2e08bf28d3f102c2f1896a8b331d0c232846b08d2170438085988b0b09c434f85848f67119423584690b762d6a34fc35324b6055425685dd08ca11ac4be85bb0a4220b442694190a0e228a2c2c40b130e254c2c285278a4e25f22c2d40f04e1149e2ee846508d616ec68085270602213439a946084e309c445b44eb87c211342e9823921ce070c2d3865f0f9a1fe21f0c10328e509c613888cc860311ac23485f70602212c1f183e10fed09c63d981a1095a1774275854b04e2254c2c2897d11c6068c0cc898b128a1a7c976458588ca11ac23487430b7a105498883010b0a35746b881e10a72345a411c46b08ce11a49888d031ac91a7e21a925b09c201cc41344f98b7a36ac40443e78dea448a180c46b08d232b41f383e9262109c621381a1033209c486685d309f22372138c199034209c4a09830084e3109c0c3804311ba08a42248270860305540cc81a108a2068c2ee830125de23744448cfd11aa1a7c41185fa8d3f213c3d7887f11a10c06233846901ca20cc180889d12ce13f434f85fa9067066400a807300e2209c0c989e9127d209e23284671f4a14e47db47b3895a23343d985dd08ce11ac2a88839109e17ec4a9850709f6504c44c482391ae504c2838888904313f44b747b3895a1774233846b0aa220e442785f70b7a262c25685dd08ce11ac2a88839109e17ec466883f0f6610d41e481e303ce05540968bed11451fe61cf92a68feb169c3e6479d82063422336c427089219b22c2c40b0b0a35c227cc44904e24bc2275c8cd09d6262c20584f9130d1a7e41384ec8a4f11ac233954122e634e227cc5dd1a02213441688ae89d7119423585d9086a12b42ee85bb157a20b48fa44ad930e102e27c898109d612b43fa89890816119c2348963119a25dc213884912e2228c0768d4b0f3a25140d08379116d13ae41985270bca1a7c27581a1116d13ae4c485270bca1a7c0d68945088a066420585c3041212b41e88379287e0fc44c584eb07351a7e20585c304122624232846b08ce154434f88370e86)) (q (ReplayFast.packedGroup 6 0x142c46b8289022611242f68bf31ca1327e2248cd3290232261ec8458851317c42858288982f188c8a5428991ae305c0508425262636e42838288983f1b647e54289a3aa3c347c482e516c60a4414482951f323dec7e383d329a1305e2f8850b2459301679081211d552fce96f8cd301411cae28a872a97cb143c5b98b5b01352dd634092a896e7010401e854096b701a403693c896671f1c9c5839c962f21c4496402b838e00aa587c5f10b192b8678a81211d1d2af62df89698b762b9a157c5f10a1503be07780eb12d103be59c80ef16310a5e14b82af1d5e0a6c8074a19856a10949ea91649373166c2d384de8b5f16c42d7498b856a368c04e803f252d2626466908d0db2425a466c6d50dba423a3e9c2110fa5204622384250c2e20444669147228a481c4b048cd888e0ad4a4d8617002a23324c3cea1052a3b2a32dc2dd0cb60b5a359c8990d6516be2d794fb081925a60768c068eab50843aa48d7ab52235c4bf473b92d23f9a1bac73b06ea1d024c2cd1d21a526062e88da692ff17c450894f892fb143c2b7807724c925e6ae98ae292ef10e459349758b2a3402351c5bb15c118f62ea863c832f1a8c0cb4973937213d44dd49718a6e514a095c5bf025525be2de85bf15ad25ae2df85bb15a525a624c8fc292cf21343db896398b23074a678ad892bf0c8c1888b6292b71bec6154957a6ae0b6a46bc5f10a16141c46b4953837617b460f9256929f122c2a1494d929a253c24c8b72929f3ee42538e82929b3e947d584a11d01251e020804b040125166118adf02d231a24a1c43d2b41250621890cc927f1784aa74937a49a306c37c8c1692670edc5b8492f8bbe2852496c59d26691ae62c68fdc8d671ae435982cc925716f42dd8a1890db1c9c392886c855f0abc14b492986460c345fd49258df2148a48cd04910ba32c481c47d582c61f52489c8f918a924263e3936d22a51bce28a86f291e706fc4794341881e0d042fc4903881e381a47bc3351be523d62f6844f21ce08f40e284e686fb0ed41be48f3836a008a475c84f07821a349c248e98d8a29ba471c0730045238615a94c483270054005819291bf142c7e248dda89a185246dc6ff0e81206e227881a8817102c17b48d9835e1e9c00448d78eda3f4246ac3430e81234e37f81632a2d234650e88cf864e2e4a466d1470675007619683ab003923263b291848193113c15a843101b600c441384e705be03248734031836205b40184867943a219c62d48c788320872462c62325ad230e2e486031965230632e9156917f010410342998b020a6206dc43101b522f6336916c916f175c8b6951525e2032c0b682df104d22ce3db90dc91631a341e08740915f3e1c9c88f9c91571fbc26f42af855e3aa2454c41f08c9229e050828a914711d425848998e8e46f201bc1530045000e0018036806b000c01a488f800623aa420c00329c51fd60018e948013000c004477d80061df23b8c0030ee11dee00188408ee7000c3bd418d80061dca056ca75112a316c3fa8aeb031a02b234cc68b0e7d06364478a1d031a10948a087c1167a22649c18698911f223c9e58a1d1b022f2c450c68b2a3d223e03d95cd096a33a4085820f088e28746c0888f11422f72447ca1d18d6389404d807b0bd6172404185051d0a182c44748a1888e109415a929d2269223e7128e17013612ec2bc418d9b022f72056ca1d15d61fd40568113123604544478315162d02b650e820f0bd6112467495cd1b8200340568dbd022a246c6c18863031a3cc40af831517c92276211939c91333114a508c74912b287486a832117b9223e78980eb01da3012444cfb30c163ea2443c42d008521fe2e28d0e8feb1fd450e886786462e4a3fac7f518b520fe27394ac907740bc17981d69027204c57547f58fea320a415d4bd00091fd63fa8c85143a1d949e58c7517ba177c07d4821a2da211491a80cb0392209a409cc7528de2f722cfc58b0b3d1fd650e8c0d061a2e4a3e5c5df18e91ea61d78dc4825723cc08e812b2aa11c8e8a0884c8d3320cc616461b8b7a328c6e645998b7a166230cc6f9270e4e8a2fad43904fe01d4977454f8d1a50cc1e094348a4f113c6a8823d0362139a021c5cd0f264334021851f889a1f2c05491d289db496c366915c895b161c7ee446baa8a2202205c14d081511a692d816d22ba521c41380cb05bd119e1e48cac88cb4e948b88d00881701d40eb43eb89f6575a138c7b704e10fa622184fb01f257521f1c84b1b910c0637a92bc84e3000c21085c5271e08740a2802f26890176130938900b9001e15a8d5e800712b42fa8003000e254c4be88e9131620ac49b8271095a16fc232846b1a0213b4180884d02aa0e8c1d8882d128a204c28f40038a4e260428780030bda102c1f58271000e254c20984ad0b7e08242358469262217dc18083e307d2119c42b452788160fac138800712a6104c25685bf041211ac234959d26220c0442b83e90792119e1d88807107e22da205c5f509590fae4c584ad0bea1d0c13884ad0b7e082441d40038006238a11dc69910ad001e003800311c6334c11d8271095a16fc104846b08ce11a42a7931128f6340c6b44007895a09c42df846b08d2001c4c58743041217d4988400784e212b445b800712fa05842fa84ec800f000c47184ad000e17b428785f507c7174400188e3041e) (q (ReplayFast.packedGroup 6 0x3843d791008e7b35bc3f8873c99c3173c670467f8cfe0cd43264037812e07dc01b4ebb8e323c2a1a4d3bb0e0205a41a44ea7836653b274ec79d01550a361468e9d20120a6c7ff4d799d8e3b7c24c8eba854f0fc40a9428f801e002c0ed428d851a0a3c1538ea6851b40741468ee09aa735e464882a71aa53ad675a8ec89e0300347804f379bf20fec21984589b5b03446d648ef91de0e5a36bc325172d092e3a2824b05e6041436b4ecb9d962fdc1878b7c9e6708141ae82009e5b0d6c1204dd18c3e45146e84f1b9e36036435d84332252303c1878b9691b71fa446d4f2ba582008a77ed4a503fd2c4e2be850f1df91fb62be8b12866b0cd40b893dc86fb1de43f6837c89bb193426e478b82be078c3c584e09e4344ec94087968c4b0f3419795690d2a4a3433a86248f171e2c3d54f1b97c20c6c5cb47a988721ea278bc2bd22a93c4621793729e17335ca1184de9de330bc9f68ef090571cb44158c469d4b0c1460744dd89b6137423f84b90045349e13c928691b3057446c475f8792349a31ec6b50c790e8695283a0809310d42ec9415009108d6752875f04693bf64a99478866710041998d9c9df3055437a85d129e921061e788409ddf0ad477740c5818a0e54479809504093bde3ab890e9de31064a704eef8c92113c7104ecf812a008a420c32f295d1b0e2c1820282df05bc0bf80228d831b0c36088409d970c941898b5e9d7f15f4968478d83561e3468f48238762208a759c50d14d10926004816a848f091c12487f28c27172c3b18612924b14344924a6b84b6008a2f1c5e328b129161898309148928fe5358085147d348e2108d229a1f343c2464d4f885a353c0b9865f04513ac63b193b69d5f00148908fd89d5b1b6c7f04eaba3520db4aa34ea987ba362c1ed4d0f9a06343a47bc2b5089623da474c8e914ad3a5e7bd8ecf054e423a687c67d0f8e0bea518c3c71481185e30b8a31064a293251bca5f076a28da30bc313061e28da142c2850c2d223e0a2888e89c3138468744eb89d6343a3c5c5910f153a5673485912b7138b63908e2c9d2316f4a89480f89fa203a736c1c91c2a351a734c4410e421dd23fcc2bb004513ae0af83c328c913860af946483930f8427580ff09c21fe41cf83f1019e197c0e493dc9ccf0efc79b4b01863e2c02236c43b08d9399604092f49cc717c42564e5f8576362a72ecd5708d938be5de830517e11f3621b84392b3225dc7178a068387041c23d83e11a8e166c2d381c30f9a18fa72dccd505e5396620083f306cd395e1e28b769ca7438c20a8753195a1aa41d191f3151d39463b688470959391e3c18e469c9b162c7ee4e4b8342079a721c72116f10ece0d183b29c83068c39085529c7f44049784cc7822a331a71ec9dd159938ee4ee8c409c7343646124e33889238be15a8e209c4f27745934e21820e528c6a34e15a90e48ec92d4e058e5a380e0e98c3a9be73d3c6e6c1a303422c9a6e2c3f919851f2e2ee87ca9a93110c6a44dc18b7632b20f0c4130b7e178421e85f7195a07846cf4db5a1c60d621d9c0810766079a6d5cdcd22e20d623cfc79f0bf5369e43182ed13d1363e2ef8c549b1b17c4a7b4d8b889648723c6c7710f191f460c381750cb70404082802281ab112c1068431056a03543e888990cb63672550c31f15412c7e1ed8b1f1f450b2615a82c8803f109c00f92350cbd1ade06a83548b4740bc2d186a90d6e00046da8dcb072a04146ce4d89a1b22b02404d3871011360ea84884c9aeb1d94a754d71876e5762164c42701aa0b249e9822288d7141c23583589adb177c4544d69a0220a448134d6582ee062c0114c8f95c64734543497f8786323a316d5b9188107860f0862c81df03bc4bf48d38792234a411c441104520562178814919b1b7c46647b38a0e2842338c4190f650fae2ef83ea815b1d2c05640658ce20192431c44510c50976035825c92ef10f44bb4d61813223421aad135056a111c66a842506a9357e21e8d6c924f07f44934d5d887a367a2a4c1dd0a91199621586649aaf10ec21e8b189a9716f46a54d518b7a10546564d4b882a119a6a1c8291a0134fe2df84131959207e07c94988efb1df440f4d3b89f62b4269ac5df167134c620990cb03c237d23d1c5e128ce473a004c7a30011341e3d7884f0bf533c61e495aa998f1db47f785d38d8a3152055c5d30bda02ac0678d0684d32d0cabd8bfa809309a40248045170d151e38685468133235c04c93cb11ae331c04c497f93e2270c07c8a149167438c459486d9336270cadc8a06839f10941978863057225940e7886d2699043608688a48513339c85240998512235c04c8cd30277275408985f10d3628442858f0d1f8e1a4409d409992fe235c21285f119e21d946988099007600fc35d82da9a630a244ea85f10d362844285954c99e30a244ea869b01422292459d3cf116525fe144897e8d9f27eca6789aa8cdf19bc367428991ae33c49e582889a3b0ab4149901e88fb173c23e85409a2f3b4c7b481df1e791cae39585749a17259416b4d098e664272678c8d70512331e2f8923922ca037c89a88f52472459415a84472976037c21282d90eca45142d18266996316f4adc4cab864e2bfa653ce7905263d221aac35505ad043608691ea9627143c5894ca38b3649b204cc06b1b724c4c04c4bf38d76381489142898be2) (ReplayFast.packedGroup 6 0x2e844eb846507be35045cf48b38bc2107c23289ed259e300c55b488f8c4a1edc4268dc88c4b016c447821a88cf03840b988af14aa26c458c81190bc216f42fb884d10ae438c40386250856119c21e84151bb2240419294cd0dea0e8c72988b327861fda233c74b0be2119a312c5e10b7a17dc42690e306b21edc3a58625153e23ec20a94631aba087402d8a8b814a09c252ac9b114a710b40bd8bec93632c6452985e10b7a17dc42590df109a555c2158d6114aa26c41e793c323021bd46ee8ab2936335846cc8099156226c40958be894ab17842de85f71096437caab8d611b3202644268a55079e46045458ab294ab29545f44a53963217842de85f7109a438c1ac874b21aa1784312832913ad22be0b980e114a62c6460888af08462bce9898f86957317844d89471174636645cd48af85fe260455c85e10bee213c3c1884b21be0f4c2119313226610dc1188bf116c61a341da88af06f61cfa128c3d3084608c4119819901ca07fc77e8095012e10049608250849300bc1244a5594aa219a55cc5bf0b762ada46cc21b005e2362545c3291345295652a812b1046279252acab71b9e2ac2529c17301c22c645298bf9087a17849678ab91a7e0f1c5b04685879e0704393839d0d0a15d2529c5f106962fec18f8ba6949b10446e0417382e62f9a3aeca5329c918965fc85bd0f020d645ce417381c205cc52b875d0be22c64312876508b6504c5264625a826108c52a863301b21aec89195bd17e60d6c52686251576302c5b1816107961a3479c4a558bc2504c52a870d149a29440aa8abb0b7e17dc42687b72afe2e9a526cabb0b7e293252ac5e1157616fc2fb884d0f6e2e9c2f78c0a94a7466447c4a4dab722fc2521c1a11d291d7658c86170eba28a604c90d91f0d1d762f08fe48c2f43544f883b386422e9a13ec0ef293105ce07083b302e609f430b8a291b2e295c3ae85e1087a07846a58ab89453290c5148a5514a6178420a846494872c642f0843d1a96304230bc5f102e6119e3b7952116b109f60b9827d0312119c5808a4303c22a7c6d58ab888cf2c445ce8dab17f109f613e8b010bc210f45218ba71a9610442338c0884fb2c442f08e5082e705cc31991230dea04cc13e86170eba07841928a8a8ebb0c94579427d949a2fd45ac945d1a020f2c3468c8c82e717c49d58b150be2175478886af085e1db43ae847727562fb41ae8bfb1aae2c6452185e102e6061406b827d1a023dda13ec5e11096437c2fe95891bb608cc0cc8ef701ca09f43938c0c84fb4d341ce83fb04fa3caa58acd311a862c5452181e11f01350e5888bf51e5a17846a14d318bf6212c426885721be1edc4038f2d160217f45218d311f030c7c54f4f2d949a2e745fa85ef15652c5627d8b1494870c7c5214ef7863e2e6a728cbf517f254fc23243b38be2555c04c83b312db1dbc72643b38be2026472840e19f0203841d98be71d3e2fea1d9c0e11f020ecc5f38bfb12da11242f88d718eca199a4b6ca57026611242f88f2d157635c44b68ba69ae3108ca5c88471ae23e1c19783cd1ded35c63a2820f1f4125b608a84230be225b47c385871cc60cbc1e686251dee4b0a4b6c41d089217b4a40823d03322fc46b88c0a876703845f38fdf01c2295c4b690d513e23fc442787af109a35842118f950c662aec1d9832f079a330c60843b397e20ecc5b14f95909a20b42118abb0b7e3e5419783cd1986302c60883e7275d3e5642588350bba302c7ca8bf092db27c44b68fdb1fda3fc628385fa9fdb21343db8abb28fa2e9a4b6c9f101323fb44b68ba69fdb108c1148aba980751bc6014fe5957627c4a388ba69fb718747ed8f869fbf03847c08bfa9f8318aca6540e1822a038461286c518461a2c378c69b1fc105d60e4879d02ea08e4957813886771bc419d496d8a0e25b26b6cd6d15ad006600c8d009adb2b445528d6d15a53e562868e409f1f1404aeb446b93962d2407d8b7e81c303847c08e9f08d53db63908a06998f1774a388f6c88d717c466340e19f023e3c070846b061e2a7254bc4f515bd1fde37c8a9688d7504c0998ad881c33e3c7c0846b01c23e542f88cfd0fee161c30e8895022a3f6c3968315142a281c3628721215511ae07085f10696555a070cfc115b231842de8a0f0a0e17ec235884d179220b40708d611b2e05544928c589fb711241e6955b28e51e161838aae8453175c978878504513f062f88765260a3e5618a89aa9f1f3e547c08fb11f823e3c2ef85bf0be23f6c9d585f7109a1edc62c85ef06962f227edc5f108923f6c796d1230d763cb4ade4fdb89f6177c2df85f10bf221343db8fdb083a17bc10d81551fbe0c3c5c84fdf822a175438694b90d8a3f2c26492749fb70c3c5aa4fc19f823ec27e7c5df09ea17ca483d0e30f6e108442c938f0ea602d40aa86a9120d3f062f88765022a1b147f74fb1861e2e327d0c5ed1ebe20740c5817702053e5618a8f91861e27527c7c30f148125b64b6947c9bc30ec46f04f8186263e027c3c72d000a2fc43908c0c9f07121c83a4f81864a2d8a7bbc31f17413d7e2ea8f5e9edb2f743908bbc9ed7113419783cf1239119e2dd84669ed3177c5714f5f8e1a52e428784d123053d5e3628c789e83257c4f84e9199963a4279ec32316c537863908de09dbf13f45714ec98a9a3f0a726c5f11c993b1e459884c8fe3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x32bc41d82f105da49147eb8f8b1dea09cc28088de945f108c1b385dd0a960cf41f4844f0be2298c67e8a2f07460f349e692ef0b4a1d9439681991c4a36f4a94870d297218cc70d80e3285e382c6ce8e6b080221bc1b585f702aa46e442780750f5e0bec0f1913b114a263a531c3670a9617c42c382af148b1ecc7e24a43a2da133c9944a2f867a0fa421194c08817100420549a790b2564c4f0436786ce0cf41f489a7050e43647198bdd06362e4a4d3c8d10be2269c28ec2af0f661472515cb891526210c5a5468f8d1e2a724d3c2af0f663f1410785ed067a0fa41b3881d0212042c58787451aca3d7a395c72b0ae125b64c78321145d1a3e347816117211a3e54e821b083a2d521b3c68f06ce269c2f8896c8cfb0bdc8a391450cfa2d5a456c107089e083c15a842b08e203646e588ac934f0cf414383e8932b0ad4215949686cf1a3c19e83e9050e0d9a48fc4fb14dd1a3e43385f10d1e1dbc2dcc5f10a1616e2347c5ed067a0fa422785f1047a083c3a285d51e2217c43b68fdd0aae12f42dcc7b31fa10fa61f490d90b710086aa99287004116e62dc8779044603842a5872d03aa17c4347891f19fa161c7318f4f000a15347db91870eca17646a78073022a3c7248fca2d144e16fc2218d9f035a2982347ca2d0d1e437c4258d3914e6326467e8a268eeb36640d690df109656742c88e688d1f36646e389948b731de41f4822301c216e21f6c32b07d916e621185f10d1e352448f8445079a1dd49fa85b90e1a24f63b2845a8b7316ec2df85b925e22b9a48fc68f123e33f46a485bf14862b3248fcd490b76290c621468fa1b2152c2f881d50e5a1a3c3b28b2703461c847ba468f8d1e18cc558468f8a9617c42c3868f079a247c3a5876520620f2c57f491f923e1efcace8a87168221343db882d167617bc9d783e71619247e86a8ab08d1f2cec2ee8d390a1a212c41a8e41164d12c62f893aa87d31de411180e1123e24f42588313145629941f48a6289630c4c86a896f1a9256745968a7d109a2144ae884210f6e438c4128b2b043608743a9875102aa02d435486f5296e2bdc23a8b290a02021c34784b0923f1de411180e1127a291448f89a693db140462649a7934e26a6189896e934f3524128491f948a094467e8443123e437c4258d491a7216f44f69566927b1de42a583678be21db41b3477582aa110c2ee854b1a9206842c88d250eea0e8c38d934d2b0e46ea3bcc22301c2033c59e83b118e918b6a09889486cf211c73141d997c60764557427d827e04f404a864c83b32a7c5ec41cf935218b44d340cf86ce073c55a822304fa1de41e98f3713020f4c0678abd127a261422185e10bee07645e9493d957a261457141d9909a1edc42590df083a564c10d80b503b1033e995817b2862030c067865f11e602540ff427d84462ad40e792cf0be209f449e857d0eca1ecc285908a927b4c1caa48985142909f655a81cf01c2088c9678981157a09f2316c8a913410d4657388a9155d073e1b38ab515a2088ca098119039e16f422185e1293217dc07c884d06a22e6c49e435188460cbc1e68cc315c5073ea098b61162a03e463c80d919aa504c2218745224618cc35d8df917e61c2c1a88abd2b7a36b41fd8d9f06b60664a2081cf0c5a29ba5b0cb1501f22d825cdd5b914dd2d861848bd2962b1784221823321be212ca4c85fb0b7e2c462808ade927b24f41388ac695a3088c07085f102261ecc2858f0d01f203ac50a427d888609f24c8c9912b72276255cc0971d9d2ade3668204937b26bc4de958b11512ad611180e1061e2bfa559c35915f92ac61848b0c911f10842f09499111e367a54fc42108c929564ed88a9141105ce69f83a302e528a60c1857d243527b61828bd693cb03e45e949d7a93203e462a494992de110c2f094990bee367c07c884d15a2314c4a487b72ade18924d8cc5318a222a45df49a38b7a16fc5424973828204f4033809e91f704f49df814091b317dc459c84d0f6e438c6658752915f107ca2e84648f7f16fc2dd8a8084e316fc22185e11b3e52642fb805b01e22134871884304e10d9e1b384678626088a1b3c22306ce31541d8d1cd09f6519a1b3c0e104460c4c597425b8b7a16ec638425186260c2458141678a0e25ca07bc5cf1a4503ce20985bf087a1784680816728c632b46cf884d01ee03cc1d887b711b20872111c0c517cd07660aa8250835711042f085bd0bee367ca4c884d03561edc13880a510b105ce2158ec71b91059e2df843d0bc2212c42690df0f6e17f411990cb2ab2059c0ae8034818b05cc23383d3084622bc2de80e1163217840ec8223030622cc989913307f210dc1b183671f0e096c37a932b0afa0314101931f03321aa43df823091670f4c0c184230d4a44cc7c383f90afa529487842238bc2088c65288b28447178435291331f0e0fe411188b3957610842328c0a84470f4c211817b04463bf406180cf11e51de62f8943683b3119c51480e102e622bc2338b1907a6108c45983530ef22a7c21081830bc216f42fb884b109a437c8718cc30ea20cbc37a81d915711de658c88b307a6108c47d841f0bc2082c2de87430bee51c442687b721c6330c10e875306560cbc16389e508821de247dc353163217842de89a30bee0d4c21185bd1096213486f90e32b2a1bd49e18ab129422ad2459c5e11166) (ReplayFast.packedGroup 6 0x17c419e83e9005a071c3b293cb08560ad406c8cd505ae00a46c58ea9054233f47d183c912de1784adc85f718721c8c56142a1846e00b419e83e901b2335421582b505ae00a46c585f1038e1d949e5829505ba1aa415089770bc2352c14a85f1067a0fa401681c70eca4f2c21582b501b20b743548cd505ae00a46c582a11d5232042dd858d2b72395c81842a18bc2559cadc8c39055e30da14ac5f1067a0fa411b802d038e1d949e5842b056a0a546b085dd248e36446c58b2f168225dc6a54295867a0fa411b802d279610ac15a80d919aa0b5c0148d8b163d071e15a834b22461aec41b94b0834b28145dd831916ed063e58188af1655062e18e89c28313110453041338bbe2c12086cac31bda30d2038cac306ce2ed201cc54714e900b6086802d1fa21a6c3708fe6805b00b408685f100e204cc35c884709e617ec42690e30d363f9c01c829505423e4c7118f8480731a2c515402d821a39342f8823700e204cc19e83e9113a1ae47ee8e93005a039408280390282193419881c7031100e619e83e900e204347268fdd0be208dc44e86b9005a0394749884709e617ec42690e30d363f9c1568dfb031e55445c0402d9d26173c28d8d911b26167c09f81371fd612fc26591b50aae15647d9855b1eb23f0c0168645000a126c01c847883130f6c58f8fa30552046ca318189293102fe3ec80be831311045b8410d8be2138c086411b8b7e15ac548410d85ea0cf41f48071046e17c408d810c81670aec08084b9018e02ca0c2c13f02820414326410d83aa0cc40d2840b0eca1cb42118447296252e470d85330d521abc1668001030a062c1a682bb004617bc13d8673069e04345c941858e1a075419881890b1615140c28ef519c62f741658f7c831352e440a864d020a0cca08dc33d07d217c40d282f500e2062411b840b0eca108c22394b12972386c1d186a90d3600042ae83310c7e05540c5834d0576008c082859f00fa046c1a795910cfa17ec2fb85bf152919f642787af03d2290231fc70d2972173c682918308fe338c264955f028218f66d1809e8abb52e4354800124ba4c9c2ae919d020a167a2aec70d0a1e3d7c2ae92bc8bdf041453145b98d0615d2271d0d90ed90bd62f8876505de01c409982370be2163434d82f51fa60d3c15682a11d0e388c7be44cd883a57621aed28f027d0d3e8f582c311490bd6ac88b911a0221343db8a9d148217bc5aa42ef8c3e188431e407180e216e2167c1d51972151a086c58b030901c603885f10816436411b850b0f66028434d8e850bf63f1c42582ad21be564408682bf86422d52157c6f90f2d09964de89c0831f2acc57840718be201c43b686b8830b37cc2a34071a1b201c4468823703aa17c42c38f4f0a8e06840d18cab136904364c789c9239e26b2038c33d07d2111c211845f021a01c419e83e90be206941068185046e48140c7844708460f34aad87f91b15063e19e83e9088e08dc0c791bf05ea52ec8b6418f846e48140c293f3041a17c43b281a5067a0fa422394b122da496c52184ed265248ac26a8c3d069a01cc15f818f194e33d44cc84fb04ca067c28389fe84cb141c4dd418fa3fe3e247428f7b1f963ed47d38d1509361e6c3eb4071821a0cf41f48237296243640c78de522ea01c42f8920503a20d3a0c7c237021a54ac13293f3031e25b2132c7b32a560b3c9f9818f8d362292086c33d07d2111c211845f021a2904193899a821b17c43b285d5034a0cf41f4844708460abca0d86a90d6a0ccc4878001079a103415d810d0c7e45b452184c5031e0bec531827b0de613342ad8a44831f17c48ef858d2001043619e83e9057617c43b2941b0d6a08dc086826501c60dac0c794c705dd04362f887652836243c11b833d07d2002c92e810d05f64a548ba834f8b1a15d2177ce6b10de21b2086c5f10eca506c35a833d07d204343d982cf8bf620a434742afa1b217c43b287050e161d5c0d2833d07d2111c211823715624ca41ae834f06b60b3ca2082af09ce298c8ef87b30bf621343db868f23d60bbc13d927b1aa61032157c5f100160abca47922d2b1621bc2fb884d0f6e19f42c684e2821b477c177810c8d1f19f4700868e859f4974a5191e50576038c73582cf10de26444d74ab18be20cf41f48a65888e0902531d39b05f609ec5ab425f8316097caaf4a2fa642213246fd1a1257d20ee24f906c8f2f16f43c091ee8cfb27144e8899f0bde263a334cd1d26ed187603a83728a8f152c39692370009139e3fc949a88174eac3b44367883a16fc10d4273a31219f417d4237846e0d9c2a58e4c846f17c43b6833d07d2083c2f881a5046e09cc6d3844f0816173c19884e7031611fc11e85a50a8e1d92205c3670a9617c42c3833d07d209cc08582370e5a3d3c002854d1f6e46346d08fd70db23f4a139d2ef046f0cf41f48273020e08da139c42306ce152c19e83e9089e17c45178133115a43643b28e25081609cc38694b9285e0dac334859f827e133c09b4273867a0fa422783670a9643642058e251c4252c479085f10b0e47447e9827305de1b647eb42739fa6108c3cb914504ca1b741b591f71fa908de19e83e9145e042c30e823708460d9c2a5844f0be2116486c91b92a52075c13987650b9e1d14386859f222d09ce1b3854b21b2389419e83e902160424211844f041e17c42c38e871aee)) (q (ReplayFast.packedGroup 6 0x92a079c02d034a0bfc0b3811b034a0a8407989c310de26ac0168745085e09942f085f7109e1e0c4f1884d0f6e0f4c1b38155140e275417795b105864582079c16710de00b408d81a50e8a10bc13282a105c2077415482a50a960d440798587134903ce2a585e10bee215c40382e1005a07740798697141d03ce4fe8a01112203ca1a8c9db1342277c44580f2854b21bc2f085f71096437c50e82a51b3227f418b89c88553059c15089c282cf00b40d282ff02ce1784154802d034a10bc7f8884b21be046c3a2826506a25284a388ae286a31784163d471058d0aa60b3802d034a10bc7f8884b21be046c3a28265055252845e9416785421efc22e81670bf621343db945f150d0b1e1938a8e85530c9c5a342a590ce139c1528c991a722aa2152c5e11096215c86f88071b320b2c1e382a484cb0cbc1e7855c84b716f42df8aac834b0694150825b04ca11ac67e835084cb096c0d282a104ca0aa4235886f0bc217dc42690e30a360cf401681dd134a283444990f3111e1bd42208907079e27f2154c02d10de27044ce89b707a60f7c426958b0bed099612d886f034a0a84016835108460f4c13285e10bee213442b8a230bc2073c43787b7134e02d4871820b0e861084661938f1c1e0cac19781550d52102c23c82c70ff6136c22084f3055111e69d189de84cb0a8412d826486a30b742f089b684b7096c67e825b034a046c150846b06a111761508b0c87bf438c23c86f5120d0d46016818300fa25bc1a885e10ab617dc426885121c620941ef841f28e256543a98a910dea1aa48c98acf296e1a4428188a287bf17842fb884d21c6146c19e802d03ba2414552888f21e6110437a82a5079e241a1a8cb0314fa5174a38425b834a046c01684e306a2117423583df18722dfc1da825a88d750b401643df89c617842de85f7109a438c42590df005a046c1a8845d034a0f7c4d8445d82f610b419783cf29490d460d284e30bc20d442ad8447005a0f4c21185f108d611722aec34f2949156e56b9471178d0d4627185e1260e17dc42690e3034a046c2ad855d28e20d422aec55d005a0f4c21185e1260e17dc426859f1986529454481f9221d167e200836f260e1104a4c80e5088e4a3a2aec02d07a6108c2f093070bee213487181d928e2565437a855d065e29441b2c36500520d3a2aec6f9159107662f081d88ab7156ca3895950df22b4a2adcbc127462a92271c2a1005a50b43834479a1e6565453d41a5834a4b3c01641a588f221bc0d285e109c617dc42687b721c60f1c4e9899f1d22271223cc1a502561046191831d151106962288478823700b408d83d3034a283c016811b07a6157417f81a50ab61784ab28ad8834b156c01681a50aba0bfc08d83cf07a60e8c21e85e11a7e10444d08587862e267a208c5e1087a34fc01689811a821a8c2fb8cad10ae10444038323059516161808dd88abb00b4967855c89c717842fb8857100e138c48095788abb0694016811b07a617c42c2855b0bc200b408d83cf07a60e8c98385f7109a215c87188072ac6096c7fb455b805a046c1e9847985421c1a0d2c11b0542069401682ff07a6219c2ee83cf0746157423c855b0eea0a922adc55b0ad736643e18839194111e62ee84792aee272a2aec3d30e0d151e29584d089cf177427387070a8e25ac2b545478aba156a0d2c02d02360f4c1e783a30542219c2ee81a519fa1c1c2a3896f0ad717dc42590df1b320a922a3c5dd025210f46af8d511a7e06b456544e78bba151c273455d887a17740d68d9f1abe16ec208832313bd156e191831713b1151e23c8b711b9e2dea23cc5dd0ad610f46cf8cad035a11e2273caf715f62bc457a84391499096e12d85e10bee212c42690df21c6138c4d882dd07bf3504a5083df186e4e9461c44e38bc210f465683232a8511be0d68d5e834b234438381a504b7559c495863704b506962ee87070bee212c42690df21c636640d28c37187211bc5da41a5887a35440d2447988222d1a235d4b10ed1102e67188c106d10f6e8ba85b906e50d3e19786b1066605ba08dc2a1005a046c17f834f0be21a6c28587b32ad50d3eac889d516aa141ca368a9c823717c408d8423088e4b2208dc2a1005a4b3c08d42a98dca280208dc5f10ede3a4c7d187070552178408d846b28c6048418f89c4869b178469a43338426397a16eca5514190a8601682a105ba0bd66a381b703621924083844f012e139a16ec2a1005a0b3e6a381b70362041c326813685430a84227802d059e0bfc21682270be21da47ee94750be2160a167c44f005a0b3c19781b90d260f3c358923f04f251d4877947b0b4a04240b781ff02a6209c01f928706d10b3e150844f005a51d4125886685972d245a3869715110abe18f831b13950a8622791330059092e39680050e422b346638a06805b00b419e83e9046e17c4150824b10661da441992471b510a8615782a10be21dbc0e383db1f4628c451b42af805a0cf41f48237055b0ad46fc42a1805a08dc19e83e91b1a52c4223842b056a1d142d14295800a3d342a68fb4846f00b404c833d07d217c414a924705420bcc6c8802d0be208dc6b942a1805a35840e38546852b00b46b081c7067a0fa44198546846f1dbc3198586838f00b4215833d07d20ad411b85f1038e1d949e582950542358404c9247059e36446c542a1852a) (ReplayFast.packedGroup 6 0xfc448e40f395d62bbc566870107561c84079425b81ea038403885d508522abc08a9417107a17d4124cae3153a2b34362824784aa09b47fe41af887e0cb443c41a7865a0eac778413397f604361848bc881ef0f4c91340f585ea0b3a079c86b2b2903c6059827d020a1934a008022818b0c24557407181ee03c4086833d01e6038407a807113461de4062959d109a438c182813306b22cb2099c33d01e603840388a87067a00b41e9842301e61de407080f500e2268cace884d226637145a0410d80e20aa207ac33d01e60384038802d01ee0dc43bc854b1c4d03c64aa802c80e300b407b895501e20434038833d01e626a406240f181ee00b44aa833d01e61de42ee85f7109a1edc06284431b3e069c425949901ea03c407c810d00e203dc28d802d03ba04cc221833d005a0774553956f048e086c10e8911049104ce1828948821b0cf401680f706a601c407987790a9604342de85bf0d4a06ba086c33d005a0f4c21180f701e6031422181831b3e066477e83f908b101c6038833d005a03dc4aa825b06e203cc06287790a9616fc17783050eea2a8a038c33d005a03dc4aa825b06e203cc06284430a361de42ee854b03ba52642fb8d9f01e2212c42681ad21be1edc0868305158601c4ac980bb0265043601680f712aa0dc40868aa284b700b407b85f107a632f41fc8240839f0a945de40f7867a03cc070802d0ef2177412d82c701ee4b3c5408a7b11522a1207bc2c7005a0b2c07b82a1067a03cc06282c704b61de42ee802d0bee21348718a53039e0c146b641cf955a2aa442d8aa481ef0a84163833d01e6031407b9567062224aa07bc33d005a03cc0628779054203dc1e7832f058e096c2ee9549039e0b7468983050dea37744f042a1867a00b416382cb01e60314221825b0ef217742a585f10bee367c4268199035a20b4150815502f61a94565892515910b2e8b4930681ef03dc2dd877514020c4461b40f78886367caa480f7035a0c144fe42c781e6096c01682ff12d20cf43bc80c50bba03842fb884b21be323a12dc33d01e6096c154830901890aa619e80f301c22c3212dc33d005a096c2df80f30ef2326442687b72afe05542f8854b018a110c6cf819905420c144eb42a187a61b0a12dc33d01e6031422185bf13ca5262086c33d01e61de406284430b7e367c0d6949901f22eda07bc4432a92367c0d689d881e7043401680f305422554543802d01e603dc51483cf04b60b2c2df89550552043415082c72b1e0f7c8fa42c7862e2bf207bc25b05960aa408682a101ee104c2df82c7164a2c8c459959c858f16fc34b88050ffa563c2fb40f781e6143c016857d05960aa42df810d05422c9c34b880101ee2d0212dc10d08b906be565877515d104a63db8246821b03cc0168955035e04341b8831f02520c94544412984b6178419e802d0a3607742fb825b0252212c426885721be1edc40385fd0602558c1e38b52821b06bc18f81af005a03cc4aa810d285a0b1a180c43d0bc2091c1f142cb805a03cca1684b0858f178416385f70b7e2a8c2b58aaa858f215c40382c6835f00b40798955285a1784165837112de17dc079802d285a0b2c1b88bc9109a438c0d742cb821a00b40798955285a0bbc2df82ca85df2b0c3ba8ad4859700b4a1680f3021a0bbc4aa85e10bee212c86f82cb1586366456a42cb909a1edc42590df0bc2146c19e802d03ba107410e821b017602dc099844106362dc2099c2330462016c0a2816b0f421dc449d81ad1295043601680f312aa50b40c1857d130228a4086831f0266143c163880121c61612163c325059504ce1928b52821b00b4079813312aa50b44c0896f0a1e15f408c85e10306146c1808351083e0b1c43b88810f0e1ff419e802d285a25bc2f085f921be077469d810d048e08c2086c4410219091e86f8743041608cc123862486a325bc287857d187227b45bf868d0bf20ed442792bd0f062152180cbb5154a2f1c48281aa85df2ed43ba8bc2858f0c04aca4133826617c428e41af88d606ba11dc6a900021342099c0f3026600b41a984b0826708ec09980f3005a260446883710bc2212c86f8d99054b0b1c503413381e600b44c088d10266212c11dc7b30bf504ce01680f306e2437c6cc8bbc81e700b40998a5301e507664f195d317a506be1ac8c60831b16f42dd8bd682670a840ec8b0d03b22abc0ec8133085e0aa420985e10b7e17dc42b88071bea0e8c42687b7219655640179463014a212c86f85fd028a05540cc805b005a077411d818d0a960a945de418d835e1e9448b818c855307642358bc8854b0cbc2258d67112e349c1cb41d9863e00b4a1681a586362e020c7c4fb18a9057642687b72b2602ecabf815d016e069418d878c82670a840c781d9160e0a84585813305422a7c53d41d9831e0762132c43d08421d0c2f0820b0bee518c6cf884d00b61edc4068a8b0439063e13282a1054a063c59d8de9109a34d4680418f805a50b415282650542063a152c26505422d02132d307005a0994152942d083e1784154846515a50aa62f085f7109a438caca83170fed0a96016942d15ae0c5c54d426584ca4c1c20e85e111b10996132831717310996016942d18c1069642687b710a22184412868b095e332c376416787d6312a08dc3eb18a103ce016811b034a1d14217826501e626042e888d121f6))) (q (q (ReplayFast.packedGroup 6 0xc2411142a5a58207660118095026d04e69608ecf0271069607a8c588237315c08d8bc080070a940ec81a500060764027945d18c2063caeb8bc8800707640c782b303b2013ca2e82a50b7e000c07280710be224fc2fc87890882110c426819918762fec3db8101020a258c245833500461db423f87ed0b7e039449f8c4f08862fec0828c5518b646ac4f542b3809e076459742a595b207660018351087a1784072823321be1ffc21e95a1056506ce0d9833482d717847034003800605ac0e6cad9034b283c62a946f179105ae027800302d616fc0d281d9161906960b581a5000601c40e6843d0bc2104c2df8e06839b04ac4fd41a582d6013c0d2946f167106960278003138505ae557831d000626aa0b3cbfb189e0b2c62a41459582095454e40f386122fe205dc68b00b502de0b38c4c80b716fc2f085f7109a1edc1b3815b2b2602dc05d884f0f06214443084410a5a0eac49f805b06ea1cfc3fa87730dfa1bdc38f86c10ef61aac3714003800606945e4402f842603ca001c1cd06a2000c2df8009864a0a92001c51b0bc217dc42687b7087a367ca3181dd063e00241808325219655640b280a519ba1e5447380028013016c0388aa111fe432caac802f028a05ac052800886a30c7c177c04f16190b2e22180f909ea24fa0aec4fb0bc205742fb42c7874a11ba159c071063e0c945a242a9809e0aa2128c25116010576296844102ba52620e6c04f00e207344b5945d06a107360e684f305660b2c2f082c7039a13cc15982cb12d210f42f089028567013c15485e105de16fc159435192ce17da163c5bf0bee21343db82c6860310f42f0840f195a0ee415242cb809e2a1c07a8b3a856717dc42687b705650b1e67288c685673394aac42a980e22c72152c31f151107362fd8857100e21343db8071039a258c2f8876d009e1a6c7f389430d1629fc07a8b30839b17c43b688a1039909b60388c1b1f1e2ea2123c19504224b120e6c071184506be8d9918e81e7173c2db84b919c1013e079824706a6013c0d7824719a6204a027c0f3009e06bc50e857d0a1e334c507807113f60ef41368953039909b64978cd30cc226ac5078a07087234fa125c5dd19522f8a124c0711765073e27c8a22835f013c07981af06a600c4aab41af848e11242f882a9035e177402781ce848f013c46b41d387561c8434c41bb854a2bba0d7c54b009e0dbc125419783ea090207fc36f0a962772027c0f300e2072c02780e101fe065c58981bb181a106c3a18aeb188a2f74a228209035d06ee0798071009e038407f819716261f2c2de82a5188232a427a8c3e81ff173c877947b07c206e42d380ff0cfe0cd475d80230916025ca7f419781e6065c0dd8b13190906ee0cb854b0e5a074c6244197837601c4079804f01c217c41898249009e04540cb8cd30852246c6228bdd1c362e4c2fa8263048d065e3b6819718b509262a5872d062601c4079804f022a03840e585f1058e10a470d85f504c6092410485bf083209b41878b7884db1c84136843f065a2f4c5c682b304aa36941be426d887e0cb42ee84fb0d8a17cc7309021109a09b4a858b548493092455742c78a961cb43b68c55058e30ea0cbc7450b9e083c0cb42c78d8a1c8486241bb80e203cc0278b131f0d06c61f89106832f17b4a3a81bb0afa143c2b89257236a0fbc3408196809f173c23d8d4705ea02cc16385a7036e06c416f81ef0c9a11fc785804e858f11ec6a380b30b4a06dc0d88ce081e70b1c16580f318160c1c5ec42c785960b1c50d40f381e600c6a8a8031036220fc16f4031889e209c11e816d00620a9e2d282a6859716ec16380f300e2175c1a882cb0a96334ca3a94810602363c5078bc918aa0fbc61d86ff082e13f4866832d075617cc0aa8d8285970d4407982c70bae16ec03888950f9614341cb80e106e20f7c16592f102aa248463c8bfd09fa56ea1efca2307be283a1b8c071072e038492d815506e10f8e42685070be50dc62dd8bfd105a1eccac24351858e555407982c708a201c42f884690e2a1da41a883710e023fca1efd2f102aa24821cbc8b708d2283c60e82cb98c20b2c62a437197c60c74511435180e227ec18bc31d17650b1e0e580f282674b1c5fe40f5a99e1edc426897514d103ce09980f501e62f64a378c7281e703d40798a1a82672b9c07ac0f301ea0b1c03881330f6e213469c85bb11a2334c4898a0e860330746698c2c858f03d407985bb00e204cc3db884d058e23e418e8bd2858f24bc6804133a99e27ec65d8bb281eb03d407980711ed22b6466982c701e6092c57540f581ea0c5c21d8aba81eb01c456085bb0da61f2c2fb884f0f061bfc4588a9c81e703d407982a1181503d607980710da60bd408387cb15ce16fc615813f026e13cc05a85f91052231a079c0f501c203cca6787b7109a16ec0998cd3060104ce07094cf0f6e20041a881332902038434f8e2e86a30384a6787b7109a16ec180c7cb0bed03ce18080f50b7603cc55d430186022bac56c9475086e03d418bc0e1081e3da42dd8e06860303d40388d39109a1edc5578963060a2aea163c83d058d0bbe0388ac085bb1c8456642cf8a0e22ea165c4fd014d0b1e4d58ac115de3b7c05342a987a20902152c3ab1c590a861848bd884b70c245ee40f381ea0384669825b05422b9c0798aae854303d422483d12626) (ReplayFast.packedGroup 6 0x201c06780f50d2e254415681ab18c103d661d832516f1033e026801d0006140402d85fb10ae201c42690e30f6e1a2c2f8876d00f6029c08c82ad0d360e9472a826505e6307202dc0031dde2cbc1928afe803b17c400e876511410076026805b000656b40d280f50b7e140434585fb1096213486f87b7003a1784221893f046203940cc80cf026e02d410c88c702aa07fc1e9830f16dd033e6dc869b05ca3e3200ecb27003a2c743bc80cf13b9007628085fb109e1e0c42687b70d1616fc00e83ab03a6566c59d87411df22cf207ac2230d1603d46058f870afa092a0d2c00300b601342df85f119a61124a7587cb04821d941d185010d1617cc427878307ce1d0202dc2c5009a046402d81a517f631844a88271165d06962338d57077a0d6c69f85e11681016e026800300b60e9c63081a509f22c4c62d43a78006016c1898c1104de301a132c5bf2ab21a5c13280b51892396c61943a580063bbc026911d18c2250c5a043979aae56821bac43b06b7568487e9444831b0f3c332404d809a063400185f106b61d941b8d18507f637521adc371009a000c0c695ad06b60dc40268aef0df6511443e8a9d0f0656c21b8c04d031a17c43b280a307a62b021adcac7159609bc562404d86e2000c0c680d922461aecade804d06b64c7a1b8c2ad0005013606c91230baa1aec23195bd1bf2045498f8455056e118499c804d0d3604dc00584df022e169c8f492c2831b000c86a818c8683164c1a0418d95b20dc41ba8397162206321cbc5bd058a2bba1bac37506fb0c4c55d437580063bbc543437186e20c94546437186ea0dc423380030856178457184fb15de105447e80d9227d0dd6001843301b21aec894846686e3000c02d8a86805f00bc67041d98b8207621a7c3cf069d0d9e2e784dc869310641a441c3838639b21b0c5c112490d062f387c4867f0d8402e433b8b864eba164c6b70591097e387825e81a303444ca4229884e08a219ac6491ed50c0610888f6814f0b0405341c783ba071a177c33d07d105460a8833a8597177440742c5ab3e000a02dceef01c1000e0538bcf0006016c0538bdd0afa1a2c125c69b1fa5000e03880a70006092c27c8baa84970b140018421059617842df805b014e01c42808c99101656d405b884d10a21aa437a81550f6e209442c80b5296e11d46548bad090e2b6a001c2cb014e092c5e687750005092e03882cb058a16fc05385011932212c86f8d990006092c5d84003800610a41658003014e2ef41e89227174e0ec45e942cb814e0bba162c0a70006016c105c353155d029e053820b058a2e2c2f08f8f17310b16105805b00e217c41628c2304aa1d94a8d8f84858b082c2f8869b0eca1a447f3420b8006029c02d80710852174434d941705961074105831b171616fc2f080b70bee213c3c1868b1efe0cfc46a420b85961a6c2148c2316de10742df85e104161a442fb8d7b1efe3f4c42687fd0afa1edc180959307a21114162922724a213a4111892708860fb2165c353058f0c6c54e41d38a0217749fe81d284931d949ce40a7809e0c6c57f405b80b62f6412480a700b61bfc2f08d0111d62d52124c05b04910aa620c82ca814f0bbc02dc05b06362e4202dc32100b6284c02d804f00e20aa419a82c70bc214040538a22858f16ec4fc89f72b2a22043fe8fcf13e90aa6154805b00e227ec92d8155058e275219ac9b3138209bc4dd42cb8b7605a405b42a98642016c02780710b76562c2fb884d0f6e1b3a10dcab7040d057627d8c72816f178451785f680b7000ca09807100b617c43b280b702ba1c547f986fb0dfe32020aec5e1260e30cc3c08358816f016c2f8876500e21c5402782a905961a6c3458b410df642fa02dc00328260d9c0ae8003085201c405b80f50682105c2df85e10bee21343db821b01ea25ec62189450a021a2c02d8c72816f05740018429016e0cd456640b795ce1bfc54e80b70fd256c20aec367000601c46158429158205749898c1482bb16ec49a81191846057461243678006504c0278071163a2a1c59d8aff166e05a4163435199020acc624434587820954346900326f640ca1a0c3d1172217541e08255282e3de219ac3d1244e0c2455d4301985a1dd460a42cb94fe2cd4a798b30858f1bfc1e0869111b650ca159c6ff07561cf2152c0ed18a502de20b8255016d063621e85e1068105ae21e816a81e730cc1638c48800703cc5e4832101e6000c50740f381e60a940c68d4d179d06360c682a581e6000c4f1418d81e6013c4258857100e2c3486f843d23b603cc03895a1175903ce18e80f3000601c40c6826d942a38245094251886a50443578638831b215c403843d2b4227ea0c5c90d1a71046e50a83eb144503ce0278003031502de1d383448007000c0278071193a2e0ca28816d031a5174ab380b716062ea45df8bc717824eec43b888121be1ff48e685f9173a13cc07840b78006514464e818d2ace013ca2e811b016e03cc1598781277504e63fe85f6816f06340018c9d28a2046c027945d10920fcc5c1816d2a2a035c03885f10cb604e405b84f326fe09b40538b7f04aa1dbc7c241d98e024eec8fd8528831b000c42483f3170605b4a8a945101ae32742eb804f03b210f418f818d054a039432d893f09e6050404a93f1022d07660278003170605b4a8a80d704a202cc32d81d88567)) (q (ReplayFast.packedGroup 6 0x13453c821914ce29d46ef82871459013e4cd80c5009a013c070942d13f50386026800301920ad42188139041a27ec5118a0f01c205ec6ee8405005237f2027c04d0006032409c80c507be013c67783a6818b51440628237086a1d14106804d000604e415a80c901c301344fd89c31b161dd450340c5a8a2013c497899b082e04e2027c04f0816266a027c04d1336286c50780030b76103c064816b1385013602680c52826013c30b40c5818a0136086804f009a038455d8245180d0316086804f009a03845fd8c0719160ca442b89f1100e514486a869f1c5e0724062410d821a04e40278a568273000c00e8d60821b013c2a5810d14ae013c001842515e504360268249009e3d045fd40c5809e01340708c110faa302a055ce9d02e9013e02680e1009e02ac0628119021a13e46b0878529121edc4268d4d0262319a086c04d01c202ac0ac80c5023204e402680e109f202aa062c167021a0134070804f01561d2c9c185f11aea03120b3c10d009a0384055804f06ea16f46c78ad929121edc0c79584821b013407080ab021a056611484f90c5904360ac80ab0b7a1d2c027804d01c2043423688050ffa567408d8e9d21aa096a08dc11b1ac2278a086d0d50219056602680e1009e02ac3ea90d5054104ee2838cea81570c5405541399ac209a2074c16302be2b9a055c04f009a02ac22480e90b7e013407083c3199a13842ed925281d304ec055804d009e03a409c820f15de3da4571874504e22bac27d85ed103a17ec8da80e5109612cc8bf94dc827702ac026804f01d20774070833d032204ec0af8159157a0454798891b06b60664275413b81d2013c0ee804d01c20cf40c8813a82b3013c0ee804d01c20cf40c88e0d02772b9c571811502c61b147984139809a03844d5886f29121edc42690d3142903a6055941321aa0c244f140ab809e013407080ab01d210ec207846d10021edca448ae315be13d467840e9809a038456c8d8f199902ae2f880ab28a21dac7ab92248157013c02680e1141e11b440287fd04d9013e055804f009a08c407040ab809a03840278003003a0faa027c04f015603a4533843b14ce289c2df804d01c2568453788050bbe04e2099c309149503a60558a7908520134070833d01d2074c64f8a7481d303a4055c315003a3e42027c04d01c2013c20581330276074c3ce80ab14e904ee188899a8267299c86a941314960c1c4cd404f809a038402783ed14e6062c53a822914ce0c1486a8a4a809f013c2058a7928a203a618a899a809f013402783ed14f20c44a28899a809f038419e90d5009e29e453392331c2a5144a8092ee809b03a41a6804d003a0bbc58e8a2d02663334543413381d22ce4026801d05de2c74516941302662cba074c04d003a03a452b8223180e04ec1228aba827703a40268c07003a295c111941317f604ce72e88050ffa322a074c0e9009a16fc22185e1003a0bbc099881f199a3092099c98514dd03a607483b115c503a602694130626174c62a816709f60d02073c9c3145a2c74a4487b7109a353459b407f94f2511452e404d809a2c6418a813a809b107c1cb83b3083e0e5c03f8c110446141c026407f883e0e5c21f8c0b0a0e248c11185e1026616442df8abb0816295c0d085fb1096214442790df106a20943d7878307860b2c69085530aa20f9c72581e301d2039c38e848900fe05643be4133883e0e5c21f8c0b0b9e141c11185e10be217e4425884d10ae437c3db880701de348452b800302661aec89181af157510fe21f83b39ac20eca21fc2230a0e17842dd85f9109a1edca678abb21aa088c001824b14ad107e18a839793e20ec450a413384460e5c5fd835325e204cc605441786a617649788a1b02670554099433388560f3c199834f065e4c343588a6a8817466c00143eda1aa000a115cd0729cd08762078cf10bf60f94426822b06520c7c4ef41338b7604cc68041af8832566c10e8155016a25c4a8181af09763f12115c7e311a5035611587d101a90fae27c8d6087d30ad4212916519aa1aca026c5bd00990f9e041936b0d1634ac34c43e187b2028a1efc4f9138108de11b89928773520446842dd85ba2baa1d3c37f140d0e9618a83b2844b1c649bf822486b711249b841458322289c5738a9d028a058c73342e58e4230ea11cd1ab096a01cc11c4271822a09240708e0d003a17c4138854b0e5a2aec36282dd0b1642aa138c11504920384706801d0be20f8413886c505c905160a28aae85cb152c2c591ab0d3641bc85184870d1a2a4a138ce0d157509be35d932e849300740e980e114ba22b403841d383a6007453785bd0bba13ec65441d3803a092400e8a270b7e007453790d310a2209448f854b0be2162c53681d30d16121c53084af09560f8403e8475235615e2132c1e1163905d642483ef1706035c0ba424b8bba34042dd86ff258e543a124d45114f108c6537826f14d9086627c8a78835748dc53a41a580d204fa094c4fb0a023192053c129100101362ee8ca8803b000c2f8804d056a029c00e8135989e03d61928b8a809b007402685bf000603d4ad68c01026a2cdc4c28c66826b30fc6008cd3022a15dc3968c6b0bea2e2c390813481eb007462780cf8626300202dc1150f31007600185f1003a0ad402d80a7884a37e4124405b8006007402680a70232140402d85fb10ae) (q (ReplayFast.packedGroup 6 0x2dc0278009006a000c0268017050e02ec70f8c2c802f000c01a801d14ba002405b8421009a013c2278c1d184a0c7c2ef8bb3003230ac2e78016809f013c00485bf000602dc05d884d21a6309205dc009000601343db90e310b20d6470780b511da2eca05bc003009a00d461982ad176602b618d8b6e809f000c01a801d001230741328a5c806b013c01a8003000e27ec5608d8102522eca03fd14107c5013e00189fb0652307201ac0090b7e000c02689fb1866141c3cf88e1176500260038ac1000700d40048003009a013c2df807f29121edc42685f70bb611ec1a6407f800600d400e804d145a074c1438a74809f001c0268a87050e38f457540358bc20024001801d000e00d402785bf083202dc2fb815f109a438c03f404f944e2b346588aee806b178400e8119009a0b84156804f0b7e106405b85f702be05940ad884d14c222d40c48a4b0f6e52646cf88c7006a247c05d8a6c809f00740038a27159a376c86f884b162217ea019c0d922c9005e08380d9056a11c417b9147228a25844c684b7115656f2004c003009a00242df8419002e00cc00e823114f1005e00484190b7e000c0268017006752240af87b7016e21342fb85df0f9633cc59c40178066000c0048017009a0ab420c85bf003a29d46798a6f145a0d3405b85f7109e215c3c1880714da250c27a8a670852013c4588a40809f05542ea86f5068603548c140338006002402682ad003a3834525831b1481005e02685bf003a00cc00b94890f6e21342fb87cb19e60d3200bc01d14e629d41548cf31459002600380ad000600740038a27009a0ab400b800915b210a41e1804f15d62b8c54b85fb109e1ebc3c180e703d22a740438ade81cf143c2ea815515be1a2c3a086f50686325c06ac76119ae13247bd404f8006001c02682ad155e152c00e80070be20c6c70e4009800e01341568008802f001c0268003055a2abc00e8a2715ce03a437f854f1539000e02780170006043406a400381ce16fc09c8c99109a1edc46380b5000601342f8813b22ca48e49e5413b81ce04e464c8857100e13e4630869f1891039e09c800703762b3200bc04f002e04340734129809a3584212811b8e463262086c10d025235849c1899b1b2a292a086ca790276288a073c04f01ab001c056caef000e3da42cc4017802e013c06a810d023604a46b088d1015a520409580e68253383410c411b9336283c08d8e0d07710436027810d027213e46308323173104360e7813881ab001c5778ad907d60352027c04f021a04a40ac8d611c1a326491b8a61109e448c1d58e46825316fc02680030272326442687b7118e02d4acf86bb22c90436027810d025205660ac87b319d505662df899b1496141c3cf412991c2013208dc99b03c2270a086c04d000633bc162404f800e26ac02688e1009d03ee00383291355035620889aa8067383401940ad800e0732027c321155d00ce7598a72802f01346778002800f013c0e3800721aa2ecc18f80172826001c02781c71839005e003804f038e27ec86a83211765001e026804f000e11441dd8017015a17c407d876b021a046401985d716820c7c586834d01aa1f346a8410d83922e0c1ea8fa281f75144056405386520c7c4f1401780a600cc0278007009a005c1438b3b0faa2d04156831f1619005e003801721aa0c7c5ec401781f6013c0298033000e103c1dd84510b761f546428b410bba005c6568439189103eea28805380a6026402780070f660872029c007009e22541258052817f0ca44ea40538652286a019c04f015a035c08c8053009a1784003840f077610f4aa580e5295a37d440287fd1abe06743d48451042a0b842f8876d1aa217ec0948251170e3364a088663073e1bd429d853d04f600ca056c00708a2235a029c007009e17841dd840f1bea20143fe8d0102ba17ea019d0571e06014c79280a5006602fc13a4017809e152c0ee804d0be2070c3b584ac800f001c02785bd03ba005ca09810d023613e40568d6104520d3407d8bbd2b722c3208dc10d002e504c02780070e96281c1d4811b282628440b5410d802e504c003804f0b7a07740ac810d015a08a4283834d1951043602787d50b7a01342ee90d502f6043407d8b0d0eba2f4a0bdc5bd059e2f620acd4130e96046ca0985bd2b3a43544268db513c5005e027800702b230ec1d48017141e06bc2de804f0bba56740d182cf109e1fc45e44017831e16f4027804d02f6316c1438017165d05ee2ee95d702f505660038159141e062c0d7cd611792363c07d418b941e16f42ee82cf02f743545e44159809e001c3ea8c590392186c597400782b2141c0038119009e0f0c0bd8d6106422f8a0bdc04f0bf6213c3c187af10a220941f38c6e800f01340038175864e0afa0b3c32117b105660ac8167142105660b38159009e283c50383a902d6287411487a3138505ae02785d7034617ec42787af1c7d05660ac8167a826035c8ae8c6082b3059c6b0815882cf013c0ee804d02ce05aca098b2f038631820b5c04f009a283c4e1810d0496286a0b3c04f02ce504c06b8c61170e055411583bf1701059e86a815993c604c618d89d4821b109c410404f87da013c086802d14f201fc44087fd026229ba086c04f07da013400380e18642292a062c20d02f60f3c98680291b15013e062804f003a00b452e9413003a) (ReplayFast.packedGroup 6 0x2cec58c858116722cdc6878f8282734474441880713de2cfa095c7eb077a103c6058c432b321c8417140fb81ee30cc0018c3101ee14243b380fa814f10f42e2841313de357c05387fe81f718542c087151c2630aa07bc0f701f60c945b740fb80063c6c07d85811a7903ee07d83bd025631ec5758b3d02d2170c4f791192b3504ae18982ad025504b61928a9c82572aec7598c0a81f7000c78d86cb27723bbc39691ab01f6160407e831317e2300460387211ac503ee07d80fd8626303207dc37d06262fc40d38c0a81ef2ecc07b80031e3614242c08bd3179e13dc7e240f797ba2f647598aae81ab000c5d78bdf27762f52039c007112a03542bf80730bd217343b3861080f301e4144407381aa496c03981f7281e45742e68007112a512486a816d0afe133c33688751c565494035947f0d8e03da03cc6f510a6339c8534073800e225410680d50bd217343a2944922ba12fc2db8515281e10d403986510e2e133c3e7407381aa10d403987cf22ba17340038895099e5122039c0d5281e18c4a3f8007112a17a42e6925b086a457410687452892435425f85b70a2a22e40b68007112a17a42bf86c719f619b481d807300f203de17d955681ab435406a40eb85160562074ceb501d24214252905281d312a482340e7892215d206ac003296600b2064c00318d903166028125025a39ba04cc099171e1bec5b440998df21bfc5b64031a45a00b2003c031085a001c07b8003006251542168099044e210406280fd01d1031600180310132039ca2a833d01aa52d450f4099800600c4a2a842d000e0ad406480c501fa0cf404c80fa81cf0bfc018c007027200c407590d501ce4e640aa835318662ecc61580f3825250aa075c03101d603cc86a831681e700c44fd40eb80623072024c5eb0a4d00c60188353000e04e4073939902aa19ac02480eb08361bec0388c4316760cb41d587e11add03ae1a88b4081cf4e640b68179088e1d8c028941d10e62372024d39902aa0d4ca1f8cef07a21c5402486fb00e202365c8834517b101265cc8c8102562f8a022c5eb24a500c60038049006203ac022808d0e422c9c073831f1886466c5de40eb808a0b94046c54b008a014e3968004809301242a580450e5a04e400383bd00a61d9c0758c490e4240dc0468b4081d7103c2f280f280a7001c40d805301b70ca44e1405386fe0ca45034049808a0b942a5872d0272001c507805301d630e40248b2c80a7206c597940f18760acc62c404987560cb415293e4808b04e40038049008a1d2c3b387152a09012622593b90b9a503c0be8581044e516c3b383f30c2216942a092550cba1c4c8a394ba808b011486a8052808b0114a078c60808b0114630915d24b605b40249487000e152c336827701b607ec0fb8e991701036e22586b126c2100419b92cd049d011609c800706ee1eec62c86ff18c209dc00a820d089610c415a889901b6368c1279145008a1c5c3138b808273000c2a581391055056e0018c8682b3000c5cb413b80062cfa09cccd1003904ae37f854e809b000c5f0404584ce01140bc8b86803b000c94d802c800f001c026945517ce0134a2a8007025627ec1a9866b28aa334458e8c2b003a3052095c04d000e04ac1889455183904ae0269455000e27ea094d1fb06c103a60018a0b01d2285a08dc0031861043600180fc81f7000c67e8a1681ab000c62e82ff1831026606a809881d3000c6f08a0281ab000c07e89bf1b9e280a04cc0031826373c58d404d80060134607407f8006311a026c04d01a9001e00380990cd603a403f8f3d17f503a603f831101d20262075c767199e1c5449b90c681d3001c9dc854b0e5a19ac70140bb80064a6a04cc54b0006548c05d876c80ff27c41898007005a19ac50740078132355c00383bd00fe0c4488d8c0b23362d0a03fc07f000e02642e680e92336271a074c451143601c40aa89410485039e2e08bee81ab005c001854b0177334441540b7800652fa04cc09900fe02dc00390d5273205541a9807102cd02de03f80072aae466c62c85cd086243340aa8070813301fc0038099273205541a980711435026603f8007013228248cd9556813317340388155219a10c4aab407f8006001c3a5895c80e31434490404f8006303a026c311005b000c5104007800e3d041898007805a43540038a2317c60c1c60840078bae4bc40b69515000e1d8c02888dd10e6028a01aca150a0a319a003c00306a631fc6688006805b4354a9d401d81d608d200cc00318ed005e0018c5e800f000c62382b3167d000e003800300e200b40268035009e005c2de81390bba10ac03f4017800601c4016804d056a007404c8017089e006409c85dd140e10e40b9404f806a000c016801d01f5001e01a804f0872001c001802d0272177400e8d3f075a02fa027c00300e200b402682b5003a026400b844f003250b42f8834b189100d60018071005a0134a16801d056a026400b844f0032381409c4007800601c4016804d285a001c2f8834b15dd00662158d9b03720f3c34992b726dd005e001802d02720134038842b002e046c00b85bd000600b400e804d285a001c4d58a8712f22b6200bc00300e200b4026942d0be20d2c00b8003005a0074026942d14462d040958c60802f000c016813900e2001c0268aef150e00243ba8acc80131d1418083328007))))) (q (q (q (ReplayFast.packedGroup 6 0x1bec18d88b1155e21a487191e10d5200ca01fc2610e3200fc0a042c781fa0f4486c9429020a0d6a07ec44b26d244d407e82c7155d03f686c9135244e10a422580ad0376299417f884311021e1c43f831b1482142407e42ff96aa1a3437d83c105fd0d86154804c83772f8c18d8b98815b436489a8bb321b202b20cec31b046d063e0ce81af0386063ca6481ba86b7112c1d0435986b20d6c849849720b90d6e24e8499209d0d668349045094641f21a8c7690492500a1a6cefb244639c21a5c6b50fbd08c602f80bb04610d16128815a86831e3c70741df9ee23b940ef8f448677127476a43379ef65604a8e8ea0866b12a441d43338c163f9a17ac59d26490b869f78de685bf0f2449942a7a4c2448a116c22d1232217444d42979eca3d8424b8f5c850f1cb400282419c862e4a116c919045a129424b8ec2845b3adc24f903c836f174c5fd41b1a7de43aca0d4197925a512209bc5c924fa4fe2083c5e31305040e1e1952c818f1e2c2c784e0814b17a42bf8a3880bf017c06380a5050e351c0cb8e250926017c22480a5050e08e40838251018e0c5c09f813709961d9408141979a8e041c22482510eca09041c4845e818309443b240a584a21d9402f94eb06860d1202fc05f0006065a02fc2510ed60b842278107052e45148a3827b056a0bdc6ce87c70582031c18b822d02320364ade8e23238e06c4794907f1e123b9402f80a5004e06dc060429788e209ee026831f002d065e08a8196836f4c043ca41b18dba420436e84a11dcd040e2c595c6818f01641288333018e0cd408181151dde0bd46a3942d036e07d43b5913b292a0a5c13d4103818e016474f833b0361031e1998059018e0bd404b81f303f207f4133844925de116411e82a70205031e02c80c7036204543698340836301640d88003089e041c6a39485026e034c16f41b180b2065e128876b1fdd031e02c833304a2065c06980c705be06c4977419780b20ccc1288137032e06c60818cd308921d942c181b108bd065e18b8059026e041c08a800319a6112411c8333032e11fc2c14197889209440cb823d13720cdc94882e3247253aa19bcd79066e128424d905a866f41e4253904086670164128833319a61b4c3b58003022a42b2199c059066e09443b28332868b08d418d81b886870c3c18481ae866754bc0518e2903520cca19bc059066e0d060e58138866f0164128876b066a0cda19dc2f504cd0cde0d4872d066702dc34d90c0865f1b1462042e585ca316a18bc05901910c463908c3e80b3016418383110d8a3ec2188d395022a1bc2183c68b22790b4e33383e083cb011c0a0412b8892109422c820f05a6327a02cc0591a220c442248239272a14246038c0d180213dc243868b0d36418a02cc307272a295c095805906220ab49ca8161157504ae9ca8c0a80b34e546038311055a4e5455d8307272a295c18b939527461be402c887d105e0cec48d948117e230041db868b0c31016618b84210b820c4467480e52b9a066418393a30df221dc43e888122fe1ebc41787870676148c9ef821f0b2e165427784f109ee04ac1db861903ca016469b412b825616249ca948117d50c5e1888d7d272a3042188c50906224e546038c0d180213dc243868b2b4d0c461889395025615ec6054311862217ac197823d062e474a197d39507de10dc226832f17e221241d78d1b15750cbe9ca830714ad0c5e183939514ae4e541888d5903321d9c1e484ed1576104caec4311a72a2fea183c3070afe04aa183d395181a301c36591ab180213dc2439395181a4ee45f885090e5a47c2182c32f06ca4fd2180c1b502e2510210dc12f04350bfe7cf914f1f390bbe2e2875485c7187c3144055842204143268054859f346464881df1a650b2e35689d2858b1a6c66d42bf880a00a41b142b3a70e1d32156c66b21aa013433582a986360562144c28903c10a9600b82a1077a046a150c10d00590a261e48016850709443b7427b834e0c7c0d74277919a262436d86e1216909d67708293203900de0f8803684e30254141426d8a120d9a134c4131c61000e00192b084cf000c765426580061b5a12dc003292109460018f1a849f000c41541a9800606a2125c0032a45092600186ee848b000c54142438006543211bc003149108d60018ba48463000c505422b800629c2114c00318fd089e0018bda8447000c641421d80062eba10cc00314b508360018c2683c3000c53b41d380062ee20e7c00317bd07360018b088393000c5e241c780062f520e1c003147906ee0018b6a8373000c5af41af80062d420d3c00316f906760018b94831f000c54c417d80062fda061d45b02fa06cc2c080c30a422ae4100418b83061c342a1417b9e6a3d640ef8e9282f3447463741738b9a43ec039416da0c212d47b1416b8bd6474c6a2801082cf1d1c3a482cc82cb0fbc98e415d800613fc631413981ee005a095c5c90a4903f675380f081f7000c75240f7863e000c0958c8301ee03ec0958139272a03f209ccc85077a2bac88e8883100e27bc59e412b800603dc0958c87025603ec07b81390a121d9c30a8eb30b02320209cc12b01ee2bba095c00301f604ac09c831317c23bbc607413980060ef409c812d80062bb2095c74301f60ef407b8767025a082488e887710fa220c4178807185e0c4c4f7815d27724e54667812a82bb) (ReplayFast.packedGroup 6 0x8040a68391113e076a0c2c7d30e62088416b40d18c164faa01cd3d9056a526ca51813f2a6a182c100403782a6007c2238037056a44d403d80390b02182c1ec902f01a2196c1ae4039816600dc15a8447015a00e401b8167a26a007c1ec80d906a900e62848039006e1a6ca16807b053205142d5828501cb025c0978a1881a74a342394039888e00dc15a80392b661094a16801f1ba216042e3807b0d36336c20688110a221bac0808105129d02ce2f493f88073007c6888038815b237c1394039a72a075401c8b21015a14247a640ad8dbe1b8436d8f531ea2470c7aa4037888e56cc9ca801f01660af42849259006e075406980ad00722c847a686df0dc23d4c33c8f5081a700dc22380b307e6116400f8cfd07b102b6284925902ce4b6c0a9844701660fcc22c80d302ce1a6c300850924b2007c9ca80370812101cad980e5027a00ec12e82fb228a0614396835903aa0b0c0ce80ad035647ac5c941ab9b9a48da0cec1d51be22e4c91b8cb515fd061690584d281cb1a6c178812f05da039403e92590e5a0e8c15e8401272a1a1c0c2865b07b214cc12f82cc830b49640ea872d27ba055429c8359033a0b740d586a903d219543d58c8521be34845a0416781a6142492c801f272a00dc0ea80b3057a100409f814105e2343c0b3822d0a72011c9ee865a82cf496468784472b6619e40b38fcb1f7a127c74641678db61b547e440d3806e142492c80b3272a007c069813f05da0bc468781670d3605120b3c1d500723f5c5908e791e923d34a9e8f4a81a7142417a85c724b2007c9ca8037088e02cc1f9845905762dcc0ea83d9067e0cc432d802304e601ac34d82eb01a500de2849259088e02cc1f9845905761004a16858105ea059c04a803682cf017409f82ed1a1e1a6c06981459de60cd419d8ec081a747ac5c540b38a12007c92c872d0166111cad9939502ce50b429981d506620514069864d0cb6368c09f41458b8e05046d1814504da136497382e30eed059e0c280b30b8e054c22395b30b0203c417a8543042201ec0b3847d0e26379c19c914708ae086c17e41858166111cad981bb030a368c0a2864d04da223497341bba4b2007c9ca81d50166111c9ee83f11911059e44692bd192e180426840b382ce02cc2238da3007a122c04f419d8a12136c29c8de682cf007c284925902a605040ce8601027e015403d852f098a041422393950d9a237c059848b0a721a6c116816700710676284813f020a0504326814b02ee111c2e381532b66007c9fc85a90fa6115c0ce84d5111a14fa0ced2590e5a328c29e869b00f1059e59081671ea5054e22380a308be0fc4046850919fe03c430a85a503ea07ec0a9418fa34246a20b3c6dd1ea10516020863c815b0a5c251849d1eb5023600f844705a500fe31195e0803f063c22395b3003e00fc2e48509011a0e2c1c281a500aa059c23981ba811b063c01f84472b6644d40dd403f815a504c0c784472b66007c86c8509033a44d401f808d24620832046c5090b921beca2492590e2a0514a79808c833b063c28485c9015a106ca0984472b66007c1d1838b070a069402a816708e6070c0ce925905fe2b9ca558a9c841b06740e1c67505c609da0b3c4470cf648c48a291472812059c22b8c9a834b0bdc78b82fa833b1ca431188c50d2a09da056d4131b12007c056838b031e111cad990d9033a107416083a30e3630cc5b7902d1856546c28491eb24b219d4394862322a1067686c819d056a2eca0cec01f015a0e2c22382f700aa0be433d838521b22ecc36384250571063e12884471192063c1068344831f056412890d90eca54bc0c7834521b209443b2952f0339063e128818f06362aba07ec11b0782056200fc01f04a208640ad401f81fa070c22395b307a2436411b8255042a0984577869b088e007c8c281a50c163f4a130c4472b661a6c38a826128262afa130c4472b6608dc13086ff1fc509865728b8f05920c6c5eb4255888e56cc53c4215842a03f422395b3038608dc34d83d121b23f4c637833304aa49640c88f2f02be0584614425581fa1a6c1e881a51f8e1b6c7f0918d1f72125c24f8fab25e63a2211bc68b2879070e284826121b203f41e881c3046e09549c185c508420e8c92c869b058e3f1c36f8753185a308c5b7887d03421ebcab642c78d161a345b34255a1b24e5458e826121b203f41e89383046d069608281a5058d08de52e85c508420e8c37d875110fa1e0c1ad422b8b96094210cc0fd04c243641e8874b041a08540c7819d833a4e0c18d821c841b1d2ca7b41c384c208543a580fd07a243640c8871503860864115824904aa08dc1064255a1b21d2c1248715042a0f440c881611e8d08de0af8f468457070c07e83d1045508660e190d901fa09841e88219045714242e4940b0c2908663a58715042a06441248219275a08aa0e1d0d90e9603f438a8261042a0f440c883a30896115c1b1824921e621f43f2836503860864115834902d2384412a8d2d1a5e0cac8ec823686cb03f4130836321b21d2c12490f310fa1e0c38a821507a20e8c0c8858d0e823cfc2a486910efd0d8e07e90d90e961c5413082ff0c161a6c75742ffa1b21d2c38a821507a206441d182ff14e64e0c61542ff8df24e8c43e878305fe0d6e520868d0e810bfe37c861902c21b8479d4261a1b2504c5609413153a)) (q (ReplayFast.packedGroup 6 0x4f140d9c59d125a4e2c42f41678bd20bd44388196826f0b8409b41398a1218549fc85a50b9204dc6f387570a864fba073c0e713960c3c4f340e792520c545ac402b82b2094407383d1079e07f40fb813900561da40d981e904a2059c7f3914f0455059e38a824902ce3d1a0d9c251012a07f40fb81f106a104e607383cf04a207f40f481390e2a092434d90a48273039c1e7809507a207dc0d9813903e3197c95340e781ce093a086d14f23d5039e086802d04160f4c03f931904a202540ac81f103fa07dc1ed869b045a08a47e080e723521392073cfc12482039a116c7150492378c126422b8a1e4af2114c50f0a86166c58b420b821a00b41288054821b0434026c15900fe0c6402640d58e9601fc10e911d04160352086c10d07ad010e2538042810b0214021422589ee010a111c505008508862528042843f128c02142198942010a10bc49f0085085624e8042841b126402141fb892e010a0f4c691008500be2be802e832f15fc0cb41378a1204da0c3c2ad017505ae0c3816a8387111c1f4405b9aaa016a0ddc3cf0609062e2e8818a8157327405541b5823205ca0d7c3f7057d06b632991f880b3016402f41ab9d6209420d1c0f92af903ee07d8235061606ba017c50f12fa49940da802e833b0ad421284470819020e0418042830b4354525937901ae0c844cd4179897e46d20afca150d8a27c20a2c2510a12051209ac2e71f0d03f609a80fc82a30e546854145a7d6094469e82a704dd03a60748042826b1b8460f40fd9d5a3f1a07cc22b0b960a8207bc0430e763eca07ac4870085038e1908327035d034e37c895a819f3db450e40c9a1ce08f470b80c90d9a370a064cdbd1c4a038a063c0c707960f1c1da8a5e818f0b7c1514087810e010a061c145008502de9ca805e815f253402140a7845a010a046d03b008501de05788e280b745ac0394045821a03f2021c0f5189e030c5368045014e010a022c0c91d62016a021c0b715be010c6378cc118d1010e0218c23019201143b180c300ee02343dc87af108e02dc56f8a6d18d2284c5c5816127fd01de022805b81921d8c02d4045819201dc02280b715be158c6374045818629b2021c0430f7a220c06480b715be01143b18178808b0cf406380c3016e064406480451e69031e9c980c8818703242e491392892010a05bc13521aa504c5098321179d029e0648077808617a406340658ec65134309404582aa4e643bf404398d60114536804315be01946278269166e0c5c895406580862b7c635804514da03240328c2302be10641e18077166e0684a96897f1b0e0f943d68c6f0fc60d1c0284077808a29b40328c230786010c56f815f019235f4ae6815118dd019686c80b6808b01140218adf016e019450995ad003e2f3c1848c0080cb0324a1f8c6f1b0256b45e74045808a284c1948c4e808b01146378c4f008602dc07b80f90012033a022cc4f0e9601145c54043816e010c6278cd1019217349788155055a2cdc1b78c6b14da029c5098c6b14da2cdc0d08155171602841e580811cca54b473c87ab088648f403b807521be3a0c73e94e500c9029e00f8b8b18020f2ca8c4043971603246358045086a010c59b80a714da514400340a7a88e1d7a022cc6b18de03241e38451014e2cdc05b93b9008a010c2e688870862308c11283dd22922f3a022c0b718de2b7c1e38c6b014e2cdc10780c900f64ee453693831846011421d8c01272a0bcc87f4045878e31bc63580a7166e03249dc8a6d06de105422988030f5e011473280d314250116064844d0089029e20a80c9087a32fc2f2911b14da357c63481ad187e030c56f9137014d030e061800682cf046c1148169025904169ab959681a70c5c06980f9863e0c945a540d3987e034c03d845121aa44ac07b818d019d034e069832515f1034e06980f9020a24543ff90df2b122b749ec831f1795041651293d9063e291a07cc45110ce03e403d8415197e23c41d1832921fe457c33289f281a7105422880d310ce03e465f83c50652273207cc329132d034e18f85c500f6034c52380d919aa0c4c52782f317de2962069c0d30f8256241928b8481a710f4694831f00f610543db8859016a0f2465f8bcb18423354179831317fd031e2bd8cfa806304fc01840b780a60c44635407fa1aa01fcad680b681731094a6991c30c9e034a03fc2510eca02e403f8371005901fe05c802d084a4e74027842506f201fc212845f01460f4c1d1939d29d60de41fd83f904a204b409d811b04b600640ad84210b8a0cb437d93b301f24f9411482230afa0c049278f1f07f63c0406393d502c9031e05a8395241205548b1821e8173435408c94eb084a0de40b340b780fe00b405d8167005a11240968185020a07849c1815b016e17b492983ab02be10640f187ad0f6e1f8c10b867101721bd4891804c816f0eac11180b70346031a0c2ccd3049d059e096813b00fe059c0168315009e043408d8419048636bc11987c121be1f8c87187ff223a1a5c0ad801708520c8402682b522461aec37a82d904a6507a0b3c02d01da00620a8c1991b0d05362bf8200820b043408d40b181621032072c251005903460cf807e80ab1dbc1254039856a007c2238167285a00e4072928e8073054c03d8167285a111c00f82b51ba244d42128037272a00e402a8105121210340a880d1030a) (q (ReplayFast.packedGroup 6 0x3847d581fb1f71038610f82151f49015607c85a10eca116c02a869b035240d41448267031a09ea02ac3cd00a9037e1c6856e81b305f40e48303034d034e3d7897e81a3017c068813a819b00b4285815d1f3102d67da8fa7041a3f1a02cc0a101a500ce0198a67064a2902019c05914ae00cc09940598066292c53781e100b20c844cd850902a600dc0d58a7323ee29e417186f9044a0c1c948909080b3078466f8a790066292c53780591336142401b8a730d5a089437c830721324534846405981c200ce05a8059006502d602c81e10b92042c066850901b20e0447d405983c220c453c86a900b223a40f08a6f030a289c1128307068101663548059016a28b202cc2b5084a016447a80df02560b5a05ac1e1106229e40c28a271c1e21dc86f803913360ad4210842514de179c0768233235e08bc1f28189016a06644198127038609e416b8a5d08e6094c33d82ef07460e7202cc059133603840f0810b089217ac9ad95cd041e44d41c1807b0339042e02c80cd93360c5452b403383c220c453c8185144e10948b28cc9228202d406f80cd0f8221643de888321e6049c0198a2d041e33a4ae68643021606741c19134806700cc4cd81891b6229ba093c1e1106229e441986fb14b904961f792a2821b3e5c7cc82171cfd034e34d80ae817f046405f8b80817708a401d90f880bb0174026800901a600140a180a5024e02ec05c914d021902ee02680a5009204641e982290e2a02ec092414381a6017411888ce824f01741d2804d084a034c0a185e9024e11641ff802e824f017408c804d01a6050c92c80490226143c03185c7001208a40f68e6b09961502069c05d009a00241d2872d182e4acc0528cdb01a645f4093869d07a6115405d8ff2824f0e942128049023244cc22c80bb045204960898ae081a71cb49c992590a1e034c2d988c281a71cb428792590b8e17a42db80d302f212f40b240d38e5a143c2f485c70b6e49640528c172266490c25d88e480bb017400480d30d3a04349598004821b449c7ec40d3809a017422395b3226600247e092a9229e02e60028f9b0e6e3f4a03bd1450905017602684472b6644cc004822900ba109415a80b9028617a42d780770e2a034c1008057114a02647ec40d3884a0ad422385af03da15cc9ba86bd058a067203bc05d084a0ad402684472266050c2d7800924b2034c0f6815900ed034e15a92fb0fde132c16b405d8452013422395b3226600240698201024a017409386a11f824aa48e2810d0bd200ba086c04d2b6644cc7e092a9000a0464468810d1c85049e8728142824b034c114804d088e56cc8998715024a002402481191d1e2b84093920924563bea069c22901a6013422395b3226604640f6815900ee1c547478ae1024e1f9c77d407783da08a402684472b6644cc00481710302050c2f48063182e1af49218d8500ee2b820acc229009a111c00486f5024a050c2f4925900c623949e4868109960db473541438232234439681430009049602695b3226602ea090c0851d25034e02684472b6644cc00483530e2a3f6405dc3270131013602680ba80130024026800901a6028c305857f119e1a6c09280050242050e1938e42824304640039313088a0fc42128399073646240f98120824b0024069857f119e1cb498984252b820952090c1192ac248b49f480a681a715fc004858103fa0f4c1e888cf1c5200141188e43088e0214ad9871501a63a3a003c007112904767e380431f4d002608e81190012039c2c0857f024a05640908e8f028639fc0d795570e6a1ce40028e8910ca45420d7cc931d1e324412781bb05e610bc5c0831d16a61be45a741438afe06ba090c12501ce15fc0d781250232039c2bf81b50012047402481210c165584916949d248a10ac12781bb0225048609081270092046478c8eff028602a40ff816f022635ac1274159823a039c2bf8125010a056473f81af879e093a0acc2ab05220a747448e7d238e39ea092c0e7036a15fc2c08009023a04940ac80851d1d05665b781250232219c1948b7b1bd62a42092c327024a1bfc126412586522d92073c32702b1002605d825b0b02002438a88e101cd0026073857f0b020024aa9812503ea07bc0d7818d049d0026004824e824b15fc127818d2bc6225a08ec11903f207cc0fe80bb0b0215fc08e81af04be0494aa9825d0856039c4c583fd05e6093a12ec1192aae093c9438896824b04641b48e59146a3a6c09283ef08562062092d3f5049d047605d85810092046412f871504ba047488f8f14823b049408e8fcd1df6132c686869b1f5e3efc1068fe284bf039c05d857f04b60464219898b0896093a03bc5c70a1e4f2403b85b681cf04644af80e68093012418a832716c508c67c38005061a390a024c04906520134118425d865224da12dc3271bfd0126227947527720124127423983ee012c45f40498232113ca3a88d1009217ac11c869b04aa44d411491e903ee030c023847f0992255a12ac32706421a6c5a6830701ea3ee2127c11910ce1cb400282e50646390a069c72101a63122126c329064e2dea124c5e92369090e060850a846f002c2414235a5b6340c09f41619dc2424410b907a82530584094422d8b9a001c9e28894825304a49d2422b8dea439404c42298d3607f41838fd2841724b49e241f79fa63edc1068fa883e3) (ReplayFast.packedGroup 6 0xa0adccff000505464728002829b5734001405180a2000a09dd5b3000504b66748002823b433c001411b99be000a08cd39300050446925800282134ee40014107a4b2000a07dc5e9000503ae300800281cf17fc00140e58af6000a071c581000503862bf800281bf171c00140d98bd6000a06ac763000503462848002819b185400140c18c22000a05ec60f000502ee306800280ff182400140738c0e000a02ac6050005013e3018002805b172c001402b8b92000a014d3f90005006e2a393ee803308348334017802e0064768821f1dc5006602182212125005e82e86e1209d004e10a82191da10036001848f1b7d000e00b80e700060d8407294f68007013c07380e502b601cc001811b002e039c0169413025a00ac43f87b521be0062001c07f04ce436402a800d00fe000c05e942501ce039408a876501822d740dc400381ce039449e807f0005003603f8361085600ac0ee805501ce00b400680130036084c15b8151005202ec43181d100070454001802b01ce0394016876501a23dca05dc26700ff005c073844701ca35c2015c07f0056435413d407f817600ae01980e701ca005ca1b812d00aa091400b80e7005a01fc07280cd003e111c15481cf039a469c0e9821d0e86108406a86fb08820cb41d5887727ce1fcc9e890df0fd6055415881c71ade089c5e8857d00560664a2b94a2819b005c027807f0685031622290db262500668e6801881830c3c027402b81ce00b4101802b040102ee0739413005902ce37d938723c101ce02a813a802f099400b405f816a016e02081e480ab039c02f802c809b013403e81190b9a020c0c2822d000e5124305805d000e0f4494c404da1aa038a022c25b00630abc4f1401d80620074060804c803b00c403d801d017607042f4857f0c1202cc02282291666356c9e4885f007a01542d6824700b6132c34d81f680cf07a404c4045816600c400e86090afe01ec05d81c1040a08041e783d10d3601cc022953500ce46a43938eae80cf15fc10085e910be02342d68947048d01162bf81c10062007410283d10bd202ec28788e5099212ec3b3811d02f900c601880b3049500c60189393009900c600e81c10062142c2bf822d278a082c0a6820501be03843939535235100c600e81c1016e142a00ec01d27c6092c00ec1c1006215fc00e8045018a11140668095003e019c98940cd806215fc026401d87a20a0c00e4045806215fc02280c585060332022c69b006215f40e0804501b21f1c053926909050116018857f0d3603643e380a70cb209dc29a86210c3e1b4400f802d008a031206cc57f0afa07041ce855f014e4d5c07540c9a56a07fa018c0310192032e34d80c28193070401885750192032c114804d012a007c985835681971db4064c1c102cd00c60e0803104522cca018c1c10f8e00c41ce83d1032e1db2018c727235203241b6803081930704135944924b208040709534817703ec05d943f0192036205dc0cb01761d9a06cc0fb0afe01ec0e080d90e2902ee08480fb02e615fc06581c10eae1d64088816b02f2041c05d947f0922217a0bcc041036102ee28b810901f615fc08391b30076065405d416b81f615fc0e082011e661a6c96e953528fe46a4046411181f6032c2bf85e90b961d5c0e0850f00c64f2438187090e4e57a49c587c7059a081425b887b070e069408a410981f602ce2bf80b2820f03ec2bf807b0382036679980d9243503ee065804d04a203ec38a86a50ed103ee12881c10afa1da4352801f07a20d5c1028fc104e1033615280cc8197092c9c980fb079e032c38a40fb81f615fc94c40fb8afe07040f8405580aa4f140e0857f079e2ccc2ba87250d0a03ec352876681f70d2c0d140d9838215fc2f483cf166615c42d885ad0aea07c40bf868526560d7c945834f079e045406c8393071e01ac138896508b2555a06cd36f13d20fec3b386a708ed035e1e181788197172c9e240c98af617a40e083d12b064e3493240b78afe07c2056c72d019e001204dc069013502ae286810680cf0fc4477404d809a00b202cc05900ce435405b80d880cf01640c3802c80b30ab40558059259e01ca02cc0ab21aa175c1568059108a1e4c86680cb0cee555a02cc0ab00ce43542f585d707de0fcc1fb823f26b608f402c866d019254040e287c9098602b434d80a680b308fc05590d5055a0164084955680b317ac05583ef047a10b4971814701f64d6c1f9823f022217ac9ad818f00b102ae28480d7109202ac0e58b8302820fbc325803d0021037614989d4819317342f580dd0cda12fc28f8147038a242c06440fba11214c40b5406780ce01a4364930922b5019e2f592e1047a019c1f79350816f02dc07d40d9855a02dc06c409b8b8e026c712857b17c906ae2e48380835306a40d5907703f642320d5c21f041a41920d4d059207e085482541a78c16090a0cec5652769062630f8eaa82fb182465941798df620220b8c0b50c1607da08ec3f50f9d042e085811d1d02087c744411d8dc204720b2ce77042a39ca08ecfab044204720aed08d04423b720acc21f00863b320a1c4b50119015e2f4917500ae217a099ced720aa010c85040b1816216da095c72d000a36ec120412784323a12085c11d1d0903e685486e1211501562e4805481c301542bf81c1079e06cc10240df8b36167406f40b5816a)))) (q (q (ReplayFast.packedGroup 6 0x49440d98549069a28ca045c1650106021451f8a3b03b228ca03ac20f00964d5c1b488cb0902022c022c0c702190036053809f01224b2c000935708ea00ac03a84b3001a49dc96e92e30b1207340ee81f52ac20112045c17d0892108c75140458dea234402286e7292a0a2c4e789d1133e272407a82090b861c8470c80aa808b1cb47b6801321723c1c8498ee3011641f2006c0010b12029c04f8091259600049ab81f503de0da405a93ef0906003430f8125008902d6000809126ae07bc0fa8369005601d404f92cb001613040e680450516525413b4045808a1cb405e404580a2448c0224075814e024400080751c4a24e203ac09100f607d414392cb00024d5c64a828b00ea0dcc315861f242a120c2db80d9051d029e04f8091259600049ab802b008e135466284c30906188c30f921522de01ec05380b509a60364075872f03aa06ec0fa81ef06d202f4092c61d051502f604c8241038902d6000848325964d5c107840307ea055c0ea81b1126201d40fa828b01323612053c00109064d5c070855708060fd46eb815703620dac03a83d9114e06cc6c2409f81224b2c0008141008e120c3119215027e01ec037815709a603ac26a81508123123c05a401784821cb400b4087ab4a4ed400b40018002038c0488033010e020c4ea409180021a6c07180a1060e3a2202fce89042a3a0a01dc05f017a00ec10b8ee480bf425483582191da500ee10a80bc8003045c068807b00be04f4000862f03920572000c0d100be04f409f803b01c6027c03583fd080e000417b86a90d36045413b405f81a2038c02f82110b6a000404886a9278e068c03782cf0065017e068807b0392038c34d80a700be0492053c11701a204bc31780a6839303440e3c0e5046901b6068813f027a01b494f415d81a2056634d80b4824b03444b9411781a2072204bc69b01c6049404b815d01c2034408b412581a2038409280e301a2016c9f781588353034402d84828327038c068805b02bb4fbc03b41598dbe009a03bc15901a21a6c13b813f26da029c068869b04ee016c03b415982ba0564068869b0352484413b415d81a206b413b804100ed056636f80d10d361b747e34027804e048c74582171f91009e0138fba8297048c013814b1d8a3b3410a8edc8297052c370821720ed052e846821920c9024e03d805501ce012c29c84cb0976131c65986230126052c07085188267146465941239faa069c7f540938096052c4429574804f009c23a869b0266024c0d38ee70086069c85b40938d36009c0ac815c804f0c1c0e780930f8e3eb40e8901b05261f1c80d8d7f214207342478ced1ede3fa41bd80610fae1f6c8d887a70246152c07d855501ca4a8426993571e863c148039285004e18ec30f825923520cf40c94123a14233b47f487c72036123c7b780610fba1e446bf81c7211a072c68185391e4e3d0c0918d1e83a33eb418381cf1afe56948d6800b24fe06d425d8106839f39246fb86530c81024e1838eb901263b720cec02b097606720e5d1ab039612320e6c0e101c604748d581cb8c3e08da0e3c05501ce12ec0e38cb30aaa46ac24680152ab905960b28e748027004c3709068839303ac09a41518d3645140a841c5a106004c85e40bd8dc241fa014c0bd00524b6c7db869b01a23f4c10a8fc482f3104c6af40cba1163b6c10b9074817b034401580bd019500a607d8028817b034405e80fb046905460bc81510389071e06f80e70a5632ca0e2c6d9218505e685b81518dba1b5485d41459d0e3f4c0218fa882733b6c854804320ad04de7f38e9300863eca09ac167046a3f447e182152a3d01f603e8d170dc2077a092c235014d045e11a80b48033045c36c8018822f1b6482641119db2429c10c9072817303ec06f8be4803b1a6c070801d004a12140fb40b781f623cc2b48062803b0384020848321d606b400e8025090a305c67c8078812b041c08c850f097605e201ec30913e1009601e802501c201a4036801d012a07da01ec0e1045202dc01e8203022215b495d80b8822303847db40b781f60384014809c804b03ec0708029004a2d6c98a4025816e03ec0708029004a08a47cb40b7835a03ec0708029004a010483690eb0e7241c204ac5750cea03ec39540638056084c892403780c62dd40a8401f81a2007c088801f0d7e08a401b821b0052025c04a80b724fe19fc26b82fb01f604d205bc0d1012a00a407d91ab1f523edc0fd8fc4803f1a6c0688095005203ec8d580b7045200dc10d80d1012a00a407d801f028a04548a292310586045c2258ea704f9045ea4a84e9050d007e1148037043603440668095022a007c3b34101a1d601e201bc0d1027a00dc0808095005203ec8d581150d3602dc088c3070db6421205bd0a3210e085483740378052025406c80d1027a045c04b8137006e122c09c8110803f489c00f94950249000e05b8002835706ac001405780ae000a0e1d17b000506ee3ad80028137026c001417182e2000a0dcd583000506d61248002836708ac00141af9062000a032c065000506160c28002827304e40014137826e000a01cc039000500de01b800282a7054c00141a59afa000a052c0a50005068e1368002832f0bd4001418fa78a000a0c3c299000505f6309800282f3230c00141739112000a0b5ca390005018e031800282cf36cc00140118022) (ReplayFast.packedGroup 6 0x4b6c0d6800910ce003c01f8004801f153416a400d803e1a6c0c980e101a2000c11a81708007003c00680030056005c7ee80e303fa039c00c91f90e5e4c5403595cb00290066001869b25b603da00bc00325b600240068092801f033407180090006003443392db001e47e401f8072801f4b6c0ac400d803e025c0688fd080130024051802301c600740d3800f039600340f980138d36017a006c01d0046038c0d3800f0396005c468801323f200fc0064013803a008c0718009034e003c0e580c900bd003e01181a7003a003c96d8023034e0562006c00d0529003e34d810a8017024402f40098046004c02a83d301c60024028811b027618c4a3f865707fa0b34374800e8013005c0118013034e038c00483d307a208a40fa814d00161a6c08986690e2a0092005c69b102e0a0413f861f0016120c05740138d3608a41e883d3002e002400e802f00260064067824126c64f8411180451d2d006634d822907a2005c00e8013019e09040428223130d004e011869b0452021c00940178012008c00e80d1012e00641e983d104521a6c09f93eb2a6250e471483370482005c0e6801280330064011809701a2007434d809f00420d5c3968035048207a46b44035a0523d9c80982912c1900860ff80092a4e4a4c67b401981a2002401180e3003a07e40f78141027e0534054869b1c9e034496a83570482005c39681cb00250026223813b0011003e07384bd196500260118009034e54bc0118009034e111ca1d93cb001e1a6c00c81fd0145006601180e3003a006408e91890c3e098c09540198e2a069c00c8fe31f7e0864749401993ee048404c40098012003c006c22500690026004869b0046038c00e800d0032008438a40198012008c03d869b01c60064211834f14a100667e380671f99002601180e3001250b438a4009803a008c396800f285a006484d8009019d006601180e3001e00244fb400f8046038c00e80d1012e054c078803900f603ac108800f1a1e01dc00d82e30d36468c00c8fc68047008c00f8037008201249898425007a278a024c023003a007c01b80ac8083008c00f8037045244d44f1801f026100de00e8023003e08a496d8037088e11641f98da30d3608e404e4037806e007401192db003e2344024811502263f5c7db8f0f01ea0ba41908b9e806f1094989805c80471a6c020801d004600dc02587ef02550106011804080970f4c03440238d3600741e882050146008c02780c3092a46240624023806e0f441038cd121b2012c1028147032a14c40de802326260fdc03140418d360074014918911a2017404740378d36023400e9189006e0f441ab8495018900de34d808d003a343c00e872d0d3602348c480e901a2045401b805d02be3ba406e9020806f090419380ce805f38a400ec69b0039009604c8ae113a90076052802f003a009424280e101f6037c020850f1d7e06e40f594fc805f02c403c80d1005e0f4c01b87ef07a2029407089d50d1a01fc28780571b6d01fe38a89f720120a7c7704079816200bc1e980370fde0f4405280e101f6061c0cb871500ae01e44fb80b680f303840144037816201fc01780a501c202341e883d3006e01e205bc28d13a902c601783d100b901fe01783d101c20f4c05281ed2a22017403cc71501d20344046917513ee27543468274805f01ec07080fb040e08140df802f0082108c0b7802b00c6063c2b38079011a0fe4082402f81c208140df8207028e01ec07d88bd00fe0604017407f832a012c0a2407981c2081c10281bf02de05fc21181c100f601e405b810080f3084c07d808d01d2159c2b6807f00f205240584069a96200a486c806900ba057a034c0291d3e044c08a80ef1e450116396800512361c841978bf0808302e402280e3030601a411480408173011407194b9031613240cb40698306038c10383d30ece01a2017c0b7005d01a60718fdc808b060c07180df231e169406085450e1a1d9c05c818301c608a41018069008a544474f90d903b502e607181832a22080434d814280e301c463980b901aa31e405e8ae306a60ab40c2930319fa2ce40aa8c2503420f0c37d841b0206078c1f287b0817b01c463980c714de038c05e8029142902f605c80bd018e29bc06a8c791b0256b45e940c7817202f406a8c79270638e205ec54b1c7502e60388c7300023f72038c0ff1882111486c813b184a31e4038815502d24c0c57140b581ca02e2023c69b008d02ae2c48028814f034409a408f8e5a3db408840418052081c02090f880bf017c047409390ce01ce0398004810f03840e68086812303840e695a50215017e02f82170dc23ee2047cfb5024e3f1a045c6e120bd005600a800b0906188c25d813280eb375c04940739d923d6202ccf4b1ea208547a6404781ca0512022c0df02ee144a006c09f008a01cc075800d004e06f40fa810900f6000404892cb26ae016403a80470986120c0ab8623011d01d608f925113a90166a95922b021e4fbc0d540458122123c965803a804f00042c440138026424c771821720f9003604892cb001a158401d80910002009c9f78483228a09da013c073001a158407080fb00f6029c04f8091259600049ab925d041e155c2608027008a37bc0be956105b6278c18d82ca808b012c07d935708ea01d4022817d00b21c544fb830702c1016638a80590116)) (q (ReplayFast.packedGroup 5 0x1400b8b6e803b000407d88d0803700040ba800701f62344001842501da03ec1208013800600542228013074631f200bd4e50342034c3e1401388b2000a003c0d91955001686c80038002004c001801b0652000406c80ef022a044c00e40038002000c21e8a0f18aa13fc00b8005003e005c0028fdc8007000407d801710ce16a40038021141e0c845e48003031a3812001c00101f6005c5078c5506422f246d887c121c613fc0028867183a4474630846301ea000c027819902d9008600080230652285400380fb002e219c2ed85a91046281c0c689fb077a00840bc402380020ca401840218332000e00b8005044a000c00fc04f1f89001e00080fb002e001c4d5832915b100760db8f1280370004507831313e1005e00b80330792005c01983cb1701005e0008017141e006619289d4802f000407d8867002e00cc0d080bf010231f40f380ed0f5618d462a40178002004e06c80db165d003e00089e3001e13340008a1a801f00044d5400b941e000634d800f01a20004005817100da4db407e40018052000400c807b01a2016c2d8801b0d3609dc00080290026451490540018d3601ec00c823b000206a4310861f01a21b1c13b4001800200a2009c0d1002e004a00cc029001603ec08b80aa802f00a406881c701a206240d440038006003e00780fb02b5003e005800e8007000c05080168007000c00bc019002e001400e951f00323a4c0218172803b01d40bd80328033005c00c8689007600740118ed3043e3af4344803b000a00842c4855f1dda46a493b801e8047010c370905119da427c399819b213900860b3848c803b0064344803b002e01ec340802100861b848288e35213e007468440218d1200ec340807b1da632dc776821f1d7a007400fc7331dd5007630f862b000a14dca3f87110b1200b40e184c10ab1006600c869b1dc9006600c869b2129006634d82210116005c0028f590032256403e80328033395401d807b01f6059c2af855509a64d5c86084d11e12402c3e380190295005e00b80cb01f2569407d802b0175005e03d8f590d3604e400b8e451db642a410c9075003a42cc25d84c909961f1c0918f0320320a6c03087d70fba46c43c88257011240147929357036a340a00ecedb043241d4722807b0339006680f864705a219ba00bc69b0272374c96e813900f6391476d90b12152086483a819d0e6642ca00ac0090065003e05380aa801b0014013400b8052001634d80050016069c00681cd026d003600581a7000a0034749400b801600160f98004801b3f9c10c8fc2800b000c07081a725b6056407092db001a000c0d381fd01c606b48fc926100b2) (q (ReplayFast.packedGroup 4 0x2c060801707962752005c00501ca4364001800114360c1c004803313f6058c1e18015144601940c8869b1e5d00160018001000a288c006816a800b000450e80090066002c50d800513564c0c86a815501e6278a005c001001200cc183800b1356171406b90d913f5002e000830721aa33f44f1874f13f5001e000800b0012281c01983b7000e04b40a681a508920ab40378a231356003c50e80cf1c4a36f40eb8005284e00440a78a1b0dea003495e400f8002001c0d28a23029a083c0048033140e0edc00980151435001e0018001001200cc50383b7000e005c4e1819f0232286c00a8a23035e019400740178002002418380d51446005c0d38015143602d434d80471c6e025200ac001060e005200bc00101aa288c18381071436005637c85c10c320acc4d586ad21aa278a009c0030002026c04a8046800f00040564005884204a2001c00101f600140018015000e035402780eb144602b486c89fb1f8a0f0c37086df0165001e00080050006001c222801329d2278a009c001000a04c2003c00101b200144e180fb0006005450e81a1001207547ac400581f6000c002807118e9001600e8327000605d4212800701da005c002800301f6014c009804d1539001607d8007002e0c9c0028052802f0c9c00180150106006a002c003002a) (ReplayFast.packedGroup 1 0x69b060e3f9c1838fd3034e0c1c7e382230006000400c40038002001c5078003000200240158033000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31884 : (runProg 6 (evenMask 217) (s31884,get4 s31884 0) p31884).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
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
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1479 := (m.upC 28 0 [24, 60] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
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
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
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
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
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
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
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
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4481 := (m.poolC true [26, 38] [16] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4669 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6299 := (m.poolC false [15, 18] [60] 0 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6327 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 58] [60] 0 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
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
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 58] [60] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6695 := (m.poolC false [54, 58] [60] 0 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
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
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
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
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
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
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h16 h24 h44 h56 h60 h63 h64 h80 h84 h88 h100 h102 h103 h120 h124 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s31884 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3615,Z7516,(R u1 Z3 1)⟩,⟨(R Z613 u80 80),Z4842,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1493 93),(R (R (R Z5550 u63 63) u100 100) u127 127),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2467,(R Z6568 u64 64),Z2467,Z2467⟩⟩,⟨⟨Z158,Z3878,(R Z7790 u64 64),Z158⟩,⟨(R Z984 u84 84),Z5066,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u102 Z1757 102),(R (R Z5852 u63 63) u127 127),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u113 Z2615 113),(R (R Z6783 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z329,Z4318,Z329,Z329⟩,⟨Z1200,Z5208,Z1200,Z1200⟩,⟨(R u56 Z2047 56),Z6138,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z2965,Z6951,Z2965,Z2965⟩⟩,⟨⟨Z500,(R (R Z4691 u63 63) u127 127),Z500,Z500⟩,⟨Z1388,(R (R (R Z5372 u63 63) u84 84) u127 127),Z1388,Z1388⟩,⟨Z2281,(R (R Z6334 u16 16) u80 80),Z2281,Z2281⟩,⟨Z3331,(R (R Z7406 u16 16) u80 80),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3652,Z7628,(R u65 Z32 65)⟩,⟨Z714,(R (R Z4897 u63 63) u127 127),Z714,Z714⟩,⟨(R u29 Z1510 29),(R Z5611 u100 100),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2507 113),(R Z6604 u44 44),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R (R Z192 u84 84) u100 100),Z4043,(R Z7818 u44 44),(R (R Z192 u84 84) u100 100)⟩,⟨(R u24 Z1002 24),Z5089,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1828,Z5994,Z1828,Z1828⟩,⟨(R u113 Z2708 113),Z6810,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u24 Z359 24),(R Z4392 u103 103),(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R u56 (R u24 Z1217 24) 56),(R Z5248 u100 100),(R u56 (R u24 Z1217 24) 56),(R u56 (R u24 Z1217 24) 56)⟩,⟨(R Z2158 u44 44),Z6202,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u60 Z3009 60),Z7120,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z519,Z4753,Z519,Z519⟩,⟨Z1412,Z5424,Z1412,Z1412⟩,⟨(R u109 Z2316 109),Z6382,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3412,(R (R Z7442 u16 16) u80 80),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3733,Z7737,(R u65 Z65 65)⟩,⟨Z776,(R (R (R Z4951 u63 63) u84 84) u127 127),Z776,Z776⟩,⟨(R u29 Z1565 29),(R (R (R Z5686 u63 63) u103 103) u127 127),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2525 49),(R Z6644 u44 44),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R Z270 u38 38),(R Z4152 u100 100),(R Z7842 u64 64),(R Z270 u38 38)⟩,⟨Z1095,(R (R Z5126 u63 63) u127 127),Z1095,Z1095⟩,⟨(R u102 Z1956 102),Z6038,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u56 Z2790 56),(R Z6849 u44 44),(R u56 Z2790 56),(R u56 Z2790 56)⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z4491,(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨Z1323,(R (R Z5312 u63 63) u127 127),Z1323,Z1323⟩,⟨Z2184,Z6258,Z2184,Z2184⟩,⟨(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R Z7277 u44 44) u64 64),(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩⟩,⟨⟨Z548,Z4782,Z548,Z548⟩,⟨(R u60 Z1428 60),Z5457,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u45 Z2335 45),Z6434,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3462,(R (R Z7459 u16 16) u80 80),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3829,(R Z7769 u44 44),(R u1 Z102 1)⟩,⟨(R Z930 u84 84),(R (R Z5001 u63 63) u127 127),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R (R Z1657 u80 80) u88 88),(R (R Z5752 u63 63) u127 127),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2558 113),Z6695,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u102 Z293 102),Z4247,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1148,(R Z5165 u103 103),Z1148,Z1148⟩,⟨(R u102 Z1976 102),Z6088,(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨(R u56 (R u24 Z2859 24) 56),Z6871,(R u56 (R u24 Z2859 24) 56),(R u56 (R u24 Z2859 24) 56)⟩⟩,⟨⟨Z472,(R Z4584 u100 100),Z472,Z472⟩,⟨Z1353,(R Z5338 u84 84),Z1353,Z1353⟩,⟨Z2224,(R (R Z6311 u16 16) u80 80),Z2224,Z2224⟩,⟨Z3209,Z7364,Z3209,Z3209⟩⟩,⟨⟨Z568,Z4811,Z568,Z568⟩,⟨(R u29 Z1471 29),(R (R Z5502 u63 63) u127 127),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2386 45),Z6528,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3563,(R (R Z7475 u16 16) u80 80),Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3620,Z7554,(R u1 Z18 1)⟩,⟨(R u45 (R u29 Z628 29) 45),Z4852,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1497 93),Z5570,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2475,(R Z6576 u44 44),Z2475,Z2475⟩⟩,⟨⟨Z162,Z3983,(R Z7801 u44 44),Z162⟩,⟨(R u24 Z990 24),(R Z5073 u84 84),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1788,Z5954,Z1788,Z1788⟩,⟨Z2628,(R (R Z6787 u16 16) u80 80),Z2628,Z2628⟩⟩,⟨⟨Z340,(R Z4331 u100 100),Z340,Z340⟩,⟨(R u56 (R u24 Z1205 24) 56),Z5217,(R u56 (R u24 Z1205 24) 56),(R u56 (R u24 Z1205 24) 56)⟩,⟨(R u102 Z2071 102),Z6146,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨Z2989,(R Z7026 u64 64),Z2989,Z2989⟩⟩,⟨⟨Z504,(R (R Z4708 u63 63) u127 127),Z504,Z504⟩,⟨Z1394,(R (R Z5380 u84 84) u100 100),Z1394,Z1394⟩,⟨(R (R Z2292 u100 100) u124 124),(R (R Z6341 u16 16) u80 80),(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩,⟨Z3339,(R (R Z7415 u16 16) u80 80),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3684,Z7710,(R u1 Z37 1)⟩,⟨(R Z721 u80 80),Z4923,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1530 93),Z5636,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2511 113),Z6614,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u65 Z221 65),Z4055,(R (R Z7822 u44 44) u64 64),(R u65 Z221 65)⟩,⟨(R u24 Z1006 24),Z5095,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1837,(R Z6004 u44 44),Z1837,Z1837⟩,⟨Z2734,(R Z6817 u64 64),Z2734,Z2734⟩⟩,⟨⟨Z366,Z4427,Z366,Z366⟩,⟨(R u56 (R u24 Z1221 24) 56),(R Z5258 u100 100),(R u56 (R u24 Z1221 24) 56),(R u56 (R u24 Z1221 24) 56)⟩,⟨(R Z2162 u44 44),Z6212,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R (R Z3046 u124 124) u127 127),(R Z7162 u64 64),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z528,Z4766,Z528,Z528⟩,⟨Z1416,Z5432,Z1416,Z1416⟩,⟨(R u109 Z2320 109),Z6410,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3428,(R (R (R Z7446 u16 16) u44 44) u80 80),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3756,Z7742,(R u65 Z69 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4961,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1582 93),(R (R Z5707 u63 63) u127 127),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2530 49),Z6656,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z281,Z4183,Z281,Z281⟩,⟨(R u24 Z1106 24),Z5131,(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨(R u102 Z1962 102),Z6052,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R (R Z2835 u120 120) u127 127),(R Z6856 u44 44),(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4521 u103 103),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1333,(R Z5316 u84 84),Z1333,Z1333⟩,⟨Z2188,(R Z6268 u44 44),Z2188,Z2188⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7294 u16 16) u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z555,(R Z4787 u84 84),Z555,Z555⟩,⟨(R u60 Z1432 60),(R (R Z5463 u63 63) u127 127),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u109 (R u102 Z2357 102) 109),(R Z6448 u64 64),(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,⟨Z3488,(R (R Z7463 u16 16) u80 80),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3859,Z7774,(R u65 Z116 65)⟩,⟨Z934,(R Z5014 u100 100),Z934,Z934⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z5773 u63 63) u100 100) u127 127),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2587 49),(R Z6712 u64 64),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z305,(R Z4254 u84 84),Z305,Z305⟩,⟨(R u24 Z1158 24),Z5181,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z1996,Z6106,Z1996,Z1996⟩,⟨(R u113 Z2927 113),Z6879,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z478,(R Z4627 u103 103),Z478,Z478⟩,⟨Z1357,(R Z5345 u84 84),Z1357,Z1357⟩,⟨Z2231,(R (R Z6315 u16 16) u80 80),Z2231,Z2231⟩,⟨(R (R Z3313 u124 124) u127 127),(R Z7376 u64 64),(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨(R (R Z591 u16 16) u44 44),(R Z4816 u100 100),(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨(R u29 Z1476 29),Z5521,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2409 109),Z6538,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3570,(R (R Z7481 u16 16) u80 80),Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3637,Z7606,(R u65 Z23 65)⟩,⟨(R u109 (R u93 Z663 93) 109),(R (R Z4860 u100 100) u103 103),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1502 29),(R (R Z5586 u63 63) u127 127),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R Z2484 u80 80),Z6584,(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨Z166,Z4001,Z7805,Z166⟩,⟨(R u24 Z994 24),(R Z5077 u84 84),(R u24 Z994 24),(R u24 Z994 24)⟩,⟨(R (R Z1814 u100 100) u103 103),(R (R Z5970 u16 16) u80 80),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u60 Z2648 60),(R (R Z6791 u16 16) u80 80),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R Z349 u103 103),Z4361,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨(R u24 Z1209 24),Z5224,(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨(R u109 Z2115 109),Z6156,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R Z2993 u124 124),(R (R Z7076 u16 16) u80 80),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z508,Z4736,Z508,Z508⟩,⟨Z1402,(R (R (R Z5402 u63 63) u84 84) u127 127),Z1402,Z1402⟩,⟨(R u45 Z2298 45),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3357,(R (R Z7421 u16 16) u80 80),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3712,(R (R Z7717 u44 44) u64 64),(R u1 Z41 1)⟩,⟨(R Z747 u16 16),(R Z4938 u84 84),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1534 93),(R (R Z5646 u63 63) u127 127),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2515 113),Z6622,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u65 Z239 65),Z4095,(R (R Z7831 u44 44) u64 64),(R u65 Z239 65)⟩,⟨Z1042,Z5103,Z1042,Z1042⟩,⟨(R Z1844 u44 44),Z6016,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨Z2769,Z6839,Z2769,Z2769⟩⟩,⟨⟨Z383,Z4452,Z383,Z383⟩,⟨(R u93 Z1286 93),(R Z5270 u100 100),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2171,(R Z6232 u64 64),Z2171,Z2171⟩,⟨(R (R Z3050 u124 124) u127 127),(R (R Z7198 u16 16) u80 80),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨Z539,Z4770,Z539,Z539⟩,⟨(R u60 Z1420 60),Z5441,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u109 Z2324 109),Z6418,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3437,(R (R Z7451 u16 16) u80 80),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z88,Z3761,(R Z7747 u64 64),Z88⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4971 u103 103),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1606,(R Z5725 u103 103),Z1606,Z1606⟩,⟨(R u113 Z2550 113),Z6666,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z285,(R Z4191 u84 84),Z285,Z285⟩,⟨Z1114,(R Z5140 u103 103),Z1114,Z1114⟩,⟨(R u102 Z1967 102),Z6068,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R (R Z2839 u103 103) u127 127),Z6861,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4549 u63 63) u127 127),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1342,(R Z5322 u84 84),Z1342,Z1342⟩,⟨(R Z2211 u44 44),Z6280,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R Z3181 u64 64),(R (R Z7301 u16 16) u80 80),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z559,(R Z4792 u84 84),Z559,Z559⟩,⟨Z1445,(R Z5483 u103 103),Z1445,Z1445⟩,⟨(R u109 Z2361 109),Z6502,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3495,(R (R (R Z7467 u16 16) u64 64) u80 80),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3864,(R Z7779 u44 44),(R u65 Z126 65)⟩,⟨Z959,Z5037,Z959,Z959⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5821 u103 103),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2591 49),(R (R Z6749 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z314,(R (R Z4276 u84 84) u100 100),Z314,Z314⟩,⟨Z1190,(R Z5193 u84 84),Z1190,Z1190⟩,⟨Z2003,Z6114,Z2003,Z2003⟩,⟨(R u113 Z2939 113),(R (R Z6932 u16 16) u80 80),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z489,(R (R (R Z4647 u63 63) u103 103) u127 127),Z489,Z489⟩,⟨Z1368,(R Z5352 u84 84),Z1368,Z1368⟩,⟨Z2237,(R (R (R Z6321 u16 16) u44 44) u80 80),Z2237,Z2237⟩,⟨Z3317,(R Z7387 u64 64),Z3317,Z3317⟩⟩,⟨⟨Z599,(R (R Z4825 u63 63) u127 127),Z599,Z599⟩,⟨(R u93 Z1485 93),(R (R Z5531 u63 63) u127 127),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2435,Z6546,Z2435,Z2435⟩,⟨Z3579,(R (R Z7486 u16 16) u80 80),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3644,(R (R Z7617 u44 44) u64 64),(R u65 Z27 65)⟩,⟨(R Z693 u16 16),Z4887,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u29 Z1506 29),Z5603,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2497 49),Z6595,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R Z188 u84 84),(R Z4019 u103 103),Z7809,(R Z188 u84 84)⟩,⟨Z998,(R Z5083 u84 84),Z998,Z998⟩,⟨Z1821,Z5986,Z1821,Z1821⟩,⟨(R (R (R Z2678 u84 84) u100 100) u124 124),(R Z6799 u44 44),(R (R (R Z2678 u84 84) u100 100) u124 124),(R (R (R Z2678 u84 84) u100 100) u124 124)⟩⟩,⟨⟨Z353,(R (R Z4367 u63 63) u127 127),Z353,Z353⟩,⟨(R u24 Z1213 24),(R (R Z5234 u63 63) u127 127),(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨Z2133,(R (R Z6174 u16 16) u80 80),Z2133,Z2133⟩,⟨(R Z2998 u124 124),(R (R (R Z7081 u16 16) u64 64) u80 80),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z512,(R Z4743 u103 103),Z512,Z512⟩,⟨Z1408,(R (R (R Z5417 u63 63) u84 84) u127 127),Z1408,Z1408⟩,⟨(R u45 Z2312 45),Z6362,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3375,(R (R Z7436 u16 16) u80 80),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3719,Z7733,(R u1 Z45 1)⟩,⟨(R Z771 u80 80),(R (R Z4942 u84 84) u100 100),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1554 29),Z5661,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2521 113),(R Z6632 u44 44),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z261,(R (R Z4120 u63 63) u127 127),Z7838,Z261⟩,⟨(R u93 Z1077 93),Z5113,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u109 (R u102 Z1906 102) 109),(R Z6028 u64 64),(R u109 (R u102 Z1906 102) 109),(R u109 (R u102 Z1906 102) 109)⟩,⟨(R u102 Z2779 102),Z6843,(R u102 Z2779 102),(R u102 Z2779 102)⟩⟩,⟨⟨(R Z401 u80 80),(R (R Z4468 u63 63) u127 127),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R u93 Z1299 93),(R (R (R Z5291 u63 63) u103 103) u127 127),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2177,Z6244,Z2177,Z2177⟩,⟨(R u60 Z3067 60),Z7242,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z544,(R Z4774 u100 100),Z544,Z544⟩,⟨Z1424,Z5449,Z1424,Z1424⟩,⟨Z2329,Z6426,Z2329,Z2329⟩,⟨Z3454,(R (R Z7455 u16 16) u80 80),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3773,Z7754,(R u1 Z92 1)⟩,⟨Z907,(R Z4981 u100 100),Z907,Z907⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R Z5737 u63 63) u127 127),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2554 113),Z6676,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u102 Z289 102),(R Z4215 u100 100),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R Z1143 u88 88),(R (R Z5147 u63 63) u127 127),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u102 Z1972 102),Z6078,(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨(R u56 (R u24 Z2847 24) 56),(R Z6867 u44 44),(R u56 (R u24 Z2847 24) 56),(R u56 (R u24 Z2847 24) 56)⟩⟩,⟨⟨Z462,(R (R Z4560 u100 100) u103 103),Z462,Z462⟩,⟨Z1347,(R Z5329 u84 84),Z1347,Z1347⟩,⟨Z2220,(R (R Z6300 u16 16) u80 80),Z2220,Z2220⟩,⟨Z3197,(R (R (R Z7306 u16 16) u64 64) u80 80),Z3197,Z3197⟩⟩,⟨⟨Z563,Z4801,Z563,Z563⟩,⟨(R (R Z1463 u84 84) u124 124),(R (R Z5493 u63 63) u127 127),(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R u109 Z2365 109),Z6512,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3501,(R (R (R Z7471 u16 16) u44 44) u80 80),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3874,Z7783,(R u65 Z130 65)⟩,⟨Z980,(R (R Z5056 u63 63) u127 127),Z980,Z980⟩,⟨Z1736,(R (R (R Z5837 u63 63) u103 103) u127 127),Z1736,Z1736⟩,⟨(R u113 Z2605 113),(R (R Z6764 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z320,(R (R (R Z4312 u63 63) u84 84) u127 127),Z320,Z320⟩,⟨(R Z1196 u88 88),(R (R Z5198 u84 84) u100 100),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2037,Z6128,Z2037,Z2037⟩,⟨(R u60 Z2958 60),(R (R Z6941 u16 16) u80 80),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z496,Z4667,Z496,Z496⟩,⟨Z1377,(R (R (R Z5362 u63 63) u84 84) u127 127),Z1377,Z1377⟩,⟨Z2241,(R (R Z6326 u16 16) u80 80),Z2241,Z2241⟩,⟨Z3323,(R (R Z7400 u16 16) u80 80),Z3323,Z3323⟩⟩,⟨⟨Z606,Z4836,Z606,Z606⟩,⟨(R u93 Z1489 93),Z5540,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6554,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3595,(R Z7494 u44 44),Z3595,Z3595⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3616,Z7519,(R u1 Z11 1)⟩,⟨(R Z614 u80 80),Z4844,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u93 Z1494 93),(R Z5559 u103 103),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2469,Z6570,Z2469,Z2469⟩⟩,⟨⟨Z159,Z3879,Z7794,Z159⟩,⟨(R Z985 u84 84),Z5068,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R Z1762 u100 100),(R (R Z5856 u63 63) u127 127),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2616 113),(R (R Z6784 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z331,Z4319,Z331,Z331⟩,⟨(R u24 Z1202 24),Z5211,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2048,Z6140,Z2048,Z2048⟩,⟨Z2978,(R (R Z7021 u44 44) u64 64),Z2978,Z2978⟩⟩,⟨⟨Z501,(R (R Z4692 u63 63) u127 127),Z501,Z501⟩,⟨Z1389,(R (R (R Z5374 u84 84) u100 100) u103 103),Z1389,Z1389⟩,⟨(R (R Z2289 u100 100) u124 124),(R (R Z6336 u16 16) u80 80),(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,⟨Z3333,(R (R Z7409 u16 16) u80 80),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3653,(R Z7629 u64 64),(R u65 Z34 65)⟩,⟨(R Z718 u80 80),(R (R Z4903 u63 63) u127 127),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1527 93),(R (R (R Z5616 u63 63) u100 100) u127 127),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2508 113),Z6606,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R (R Z193 u84 84) u100 100),(R (R Z4047 u63 63) u127 127),(R Z7819 u44 44),(R (R Z193 u84 84) u100 100)⟩,⟨Z1003,Z5090,Z1003,Z1003⟩,⟨Z1830,Z5996,Z1830,Z1830⟩,⟨(R u113 Z2713 113),(R Z6811 u44 44),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z360,(R (R Z4417 u63 63) u127 127),Z360,Z360⟩,⟨(R u24 Z1218 24),Z5252,(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨(R Z2159 u44 44),Z6204,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R Z3025 u63 63),(R Z7154 u44 44),(R Z3025 u63 63),(R Z3025 u63 63)⟩⟩,⟨⟨Z522,Z4754,Z522,Z522⟩,⟨Z1413,Z5425,Z1413,Z1413⟩,⟨(R u109 Z2317 109),Z6386,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3417,(R (R (R Z7443 u16 16) u64 64) u80 80),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3735,Z7738,(R u65 Z66 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4952,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1567 29),(R (R Z5692 u63 63) u127 127),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2526 49),(R Z6648 u44 44),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z275,(R Z4159 u103 103),(R Z7845 u64 64),Z275⟩,⟨(R u24 Z1096 24),Z5127,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨(R u102 Z1957 102),(R (R Z6042 u16 16) u80 80),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u56 Z2793 56),Z6850,(R u56 Z2793 56),(R u56 Z2793 56)⟩⟩,⟨⟨Z406,Z4507,Z406,Z406⟩,⟨Z1327,(R Z5313 u84 84),Z1327,Z1327⟩,⟨Z2185,Z6260,Z2185,Z2185⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7278,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z550,(R (R Z4783 u63 63) u127 127),Z550,Z550⟩,⟨(R u60 Z1429 60),Z5458,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u45 Z2336 45),Z6436,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3463,(R (R (R Z7460 u16 16) u64 64) u80 80),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3830,Z7770,(R u1 Z103 1)⟩,⟨(R Z931 u84 84),(R Z5004 u103 103),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R (R Z1658 u80 80) u88 88),(R (R Z5763 u100 100) u103 103),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨Z2575,Z6696,Z2575,Z2575⟩⟩,⟨⟨Z294,(R (R Z4251 u63 63) u127 127),Z294,Z294⟩,⟨(R u24 Z1149 24),(R (R (R Z5171 u63 63) u103 103) u127 127),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z1983,Z6094,Z1983,Z1983⟩,⟨(R (R u56 Z2861 56) u64 64),Z6872,(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨Z475,(R (R (R Z4587 u63 63) u100 100) u127 127),Z475,Z475⟩,⟨Z1354,(R (R (R Z5339 u63 63) u84 84) u127 127),Z1354,Z1354⟩,⟨Z2225,(R (R Z6312 u16 16) u80 80),Z2225,Z2225⟩,⟨Z3306,(R Z7370 u44 44),Z3306,Z3306⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),(R (R Z4812 u63 63) u127 127),(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨(R u29 Z1472 29),(R (R Z5508 u63 63) u127 127),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2393 45),(R Z6532 u64 64),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3564,(R (R Z7476 u16 16) u80 80),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3632,(R Z7556 u64 64),(R u65 Z19 65)⟩,⟨(R u45 (R u29 Z634 29) 45),Z4854,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1498 93),(R (R Z5571 u63 63) u127 127),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨Z2478,Z6578,Z2478,Z2478⟩⟩,⟨⟨Z163,Z3989,(R (R Z7802 u44 44) u64 64),Z163⟩,⟨Z991,(R Z5074 u84 84),Z991,Z991⟩,⟨Z1789,Z5958,Z1789,Z1789⟩,⟨(R u60 (R u56 Z2645 56) 60),(R (R Z6788 u16 16) u80 80),(R u60 (R u56 Z2645 56) 60),(R u60 (R u56 Z2645 56) 60)⟩⟩,⟨⟨Z343,(R Z4332 u100 100),Z343,Z343⟩,⟨(R u24 Z1206 24),Z5220,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R (R (R Z2081 u100 100) u103 103) u120 120),Z6148,(R (R (R Z2081 u100 100) u103 103) u120 120),(R (R (R Z2081 u100 100) u103 103) u120 120)⟩,⟨Z2990,(R (R Z7069 u16 16) u80 80),Z2990,Z2990⟩⟩,⟨⟨Z505,(R (R Z4731 u63 63) u127 127),Z505,Z505⟩,⟨Z1395,(R (R (R (R Z5381 u63 63) u84 84) u100 100) u127 127),Z1395,Z1395⟩,⟨(R (R Z2293 u100 100) u124 124),(R (R Z6342 u16 16) u80 80),(R (R Z2293 u100 100) u124 124),(R (R Z2293 u100 100) u124 124)⟩,⟨Z3341,(R (R (R Z7416 u16 16) u44 44) u80 80),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3707,(R Z7712 u44 44),(R u1 Z38 1)⟩,⟨Z722,Z4926,Z722,Z722⟩,⟨(R u93 Z1531 93),(R (R Z5637 u63 63) u127 127),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2512 113),Z6616,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4083 u100 100),(R Z7828 u44 44),(R u65 Z227 65)⟩,⟨(R u24 Z1007 24),Z5096,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨(R Z1839 u44 44),Z6006,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u56 Z2738 56),Z6831,(R u56 Z2738 56),(R u56 Z2738 56)⟩⟩,⟨⟨(R u24 Z369 24),(R Z4439 u103 103),(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1254,Z5261,Z1254,Z1254⟩,⟨Z2164,Z6216,Z2164,Z2164⟩,⟨(R (R Z3047 u124 124) u127 127),(R Z7169 u64 64),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z529,(R (R Z4767 u63 63) u127 127),Z529,Z529⟩,⟨(R u60 Z1417 60),(R Z5433 u100 100),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u109 Z2321 109),Z6412,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3432,(R (R Z7447 u16 16) u80 80),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3758,Z7743,(R u65 Z70 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4965 u63 63) u127 127),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1590 93),(R (R Z5709 u100 100) u103 103),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2531 49),Z6658,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u102 Z282 102),Z4184,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R u24 Z1107 24),Z5136,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u102 Z1963 102),Z6060,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R (R Z2836 u103 103) u120 120),Z6857,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R u65 Z441 65),Z4529,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1335,(R (R Z5317 u84 84) u100 100),Z1335,Z1335⟩,⟨Z2189,Z6270,Z2189,Z2189⟩,⟨Z3158,(R (R Z7298 u16 16) u80 80),Z3158,Z3158⟩⟩,⟨⟨Z556,(R Z4788 u84 84),Z556,Z556⟩,⟨(R u60 Z1433 60),(R Z5467 u100 100),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u109 Z2358 109),Z6494,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3489,(R (R Z7464 u16 16) u80 80),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3860,(R Z7775 u64 64),(R u65 Z117 65)⟩,⟨Z936,(R Z5019 u100 100),Z936,Z936⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z5778 u63 63) u100 100) u127 127),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2588 49),(R (R Z6716 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z308,(R Z4258 u84 84),Z308,Z308⟩,⟨Z1167,(R (R Z5182 u63 63) u127 127),Z1167,Z1167⟩,⟨Z1998,Z6108,Z1998,Z1998⟩,⟨(R u113 Z2928 113),(R Z6882 u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z483,(R Z4631 u103 103),Z483,Z483⟩,⟨Z1358,(R Z5347 u84 84),Z1358,Z1358⟩,⟨Z2232,(R (R Z6316 u16 16) u80 80),Z2232,Z2232⟩,⟨(R (R Z3314 u120 120) u127 127),(R Z7381 u44 44),(R (R Z3314 u120 120) u127 127),(R (R Z3314 u120 120) u127 127)⟩⟩,⟨⟨Z593,(R Z4818 u103 103),Z593,Z593⟩,⟨(R u29 Z1479 29),(R Z5522 u100 100),(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨(R u109 Z2412 109),Z6540,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3572,(R (R (R Z7482 u16 16) u64 64) u80 80),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3639,Z7610,(R u65 Z24 65)⟩,⟨(R u109 (R u93 Z664 93) 109),(R (R (R Z4867 u63 63) u100 100) u127 127),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1503 29),Z5593,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R Z2485 u80 80),Z6586,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨Z167,Z4005,Z7806,Z167⟩,⟨(R u24 Z995 24),(R (R Z5078 u84 84) u100 100),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R Z1815 u100 100),(R (R Z5972 u16 16) u80 80),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R (R (R Z2675 u100 100) u120 120) u124 124),(R (R (R Z6792 u16 16) u64 64) u80 80),(R (R (R Z2675 u100 100) u120 120) u124 124),(R (R (R Z2675 u100 100) u120 120) u124 124)⟩⟩,⟨⟨(R Z350 u103 103),Z4363,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨(R u56 (R u24 Z1210 24) 56),(R Z5225 u100 100),(R u56 (R u24 Z1210 24) 56),(R u56 (R u24 Z1210 24) 56)⟩,⟨(R u109 Z2116 109),Z6162,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R Z2994 u124 124),(R (R Z7078 u16 16) u80 80),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z509,Z4738,Z509,Z509⟩,⟨Z1404,(R (R (R Z5407 u63 63) u84 84) u127 127),Z1404,Z1404⟩,⟨(R u45 Z2299 45),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3366,(R (R (R Z7422 u16 16) u64 64) u80 80),Z3366,Z3366⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3715,Z7720,(R u1 Z42 1)⟩,⟨(R Z748 u16 16),(R Z4939 u84 84),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1535 93),(R (R Z5652 u63 63) u127 127),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2516 113),Z6624,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z244,Z4115,(R (R Z7832 u44 44) u64 64),Z244⟩,⟨(R u29 Z1044 29),Z5104,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1871,Z6020,Z1871,Z1871⟩,⟨(R u102 Z2770 102),Z6840,(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨Z386,Z4463,Z386,Z386⟩,⟨(R u93 Z1287 93),(R Z5271 u100 100),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2174,(R (R Z6234 u16 16) u80 80),Z2174,Z2174⟩,⟨(R u60 Z3054 60),(R (R Z7200 u16 16) u80 80),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z541,Z4771,Z541,Z541⟩,⟨Z1421,(R (R Z5442 u63 63) u127 127),Z1421,Z1421⟩,⟨(R u109 Z2325 109),Z6420,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3439,(R (R (R Z7452 u16 16) u64 64) u80 80),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3762,(R Z7748 u44 44),(R u1 Z89 1)⟩,⟨Z883,Z4972,Z883,Z883⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z5730 u103 103),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2551 113),Z6668,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u102 Z286 102),Z4195,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1128,Z5141,Z1128,Z1128⟩,⟨(R u102 Z1968 102),Z6070,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u56 Z2841 56),(R Z6862 u64 64),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z455,(R (R Z4551 u63 63) u127 127),Z455,Z455⟩,⟨Z1343,(R Z5325 u84 84),Z1343,Z1343⟩,⟨(R Z2212 u44 44),(R (R Z6294 u16 16) u80 80),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R Z3182 u64 64),(R (R Z7302 u16 16) u80 80),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z560,(R Z4797 u84 84),Z560,Z560⟩,⟨Z1451,(R (R (R Z5487 u63 63) u103 103) u127 127),Z1451,Z1451⟩,⟨(R u109 Z2362 109),Z6504,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3496,(R (R (R Z7468 u16 16) u44 44) u80 80),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3866,(R Z7780 u44 44),(R u65 Z127 65)⟩,⟨Z960,(R (R Z5041 u63 63) u127 127),Z960,Z960⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z5822 u63 63) u103 103) u127 127),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2602 113),Z6755,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z315,(R Z4296 u84 84),Z315,Z315⟩,⟨Z1192,(R Z5194 u84 84),Z1192,Z1192⟩,⟨Z2030,Z6118,Z2030,Z2030⟩,⟨Z2942,(R (R Z6938 u16 16) u80 80),Z2942,Z2942⟩⟩,⟨⟨Z491,(R (R (R Z4648 u63 63) u103 103) u127 127),Z491,Z491⟩,⟨Z1369,(R (R Z5355 u84 84) u103 103),Z1369,Z1369⟩,⟨Z2238,(R (R (R Z6322 u16 16) u44 44) u80 80),Z2238,Z2238⟩,⟨Z3319,(R Z7394 u64 64),Z3319,Z3319⟩⟩,⟨⟨Z600,(R Z4828 u100 100),Z600,Z600⟩,⟨(R u93 Z1486 93),(R Z5534 u103 103),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R (R Z2456 u44 44) u64 64),Z6548,(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,⟨Z3589,(R (R (R Z7487 u16 16) u64 64) u80 80),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3645,Z7618,(R u65 Z28 65)⟩,⟨(R Z694 u16 16),(R (R Z4888 u63 63) u127 127),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1507 29),Z5606,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2502 49),Z6596,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨(R Z189 u100 100),(R Z4020 u103 103),Z7815,(R Z189 u100 100)⟩,⟨Z999,(R Z5086 u84 84),Z999,Z999⟩,⟨Z1822,Z5988,Z1822,Z1822⟩,⟨(R (R (R (R Z2679 u84 84) u100 100) u120 120) u124 124),Z6800,(R (R (R (R Z2679 u84 84) u100 100) u120 120) u124 124),(R (R (R (R Z2679 u84 84) u100 100) u120 120) u124 124)⟩⟩,⟨⟨Z354,(R (R Z4368 u63 63) u127 127),Z354,Z354⟩,⟨(R u56 (R u24 Z1214 24) 56),Z5242,(R u56 (R u24 Z1214 24) 56),(R u56 (R u24 Z1214 24) 56)⟩,⟨Z2136,Z6184,Z2136,Z2136⟩,⟨Z2999,Z7091,Z2999,Z2999⟩⟩,⟨⟨Z513,(R (R Z4750 u63 63) u127 127),Z513,Z513⟩,⟨Z1409,Z5419,Z1409,Z1409⟩,⟨(R u109 Z2313 109),Z6366,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3382,(R (R (R Z7437 u16 16) u44 44) u80 80),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3721,(R Z7734 u44 44),(R u65 Z62 65)⟩,⟨(R Z772 u80 80),(R Z4945 u84 84),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u29 Z1555 29),(R (R Z5662 u63 63) u127 127),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2522,(R Z6636 u44 44),Z2522,Z2522⟩⟩,⟨⟨Z264,(R Z4128 u84 84),(R Z7839 u64 64),Z264⟩,⟨(R u93 Z1082 93),(R (R Z5114 u63 63) u127 127),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u102 Z1951 102),Z6030,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u102 Z2780 102),Z6844,(R u102 Z2780 102),(R u102 Z2780 102)⟩⟩,⟨⟨(R Z402 u88 88),Z4469,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1304,(R (R Z5297 u63 63) u127 127),Z1304,Z1304⟩,⟨Z2178,Z6252,Z2178,Z2178⟩,⟨(R (R u60 (R Z3073 u44 44) 60) u64 64),Z7269,(R (R u60 (R Z3073 u44 44) 60) u64 64),(R (R u60 (R Z3073 u44 44) 60) u64 64)⟩⟩,⟨⟨Z545,(R Z4776 u103 103),Z545,Z545⟩,⟨Z1425,Z5452,Z1425,Z1425⟩,⟨(R u45 Z2330 45),Z6428,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3456,(R (R Z7456 u16 16) u80 80),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3774,Z7755,(R u1 Z99 1)⟩,⟨Z926,Z4986,Z926,Z926⟩,⟨(R Z1654 u88 88),(R (R Z5742 u63 63) u127 127),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2555 113),Z6680,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z290,(R Z4224 u103 103),Z290,Z290⟩,⟨(R Z1144 u88 88),(R Z5150 u100 100),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u102 Z1973 102),Z6080,(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨(R u56 (R u24 Z2850 24) 56),(R (R Z6868 u44 44) u64 64),(R u56 (R u24 Z2850 24) 56),(R u56 (R u24 Z2850 24) 56)⟩⟩,⟨⟨Z465,(R Z4563 u100 100),Z465,Z465⟩,⟨Z1348,(R (R Z5330 u84 84) u100 100),Z1348,Z1348⟩,⟨Z2221,(R (R Z6306 u16 16) u80 80),Z2221,Z2221⟩,⟨Z3205,Z7353,Z3205,Z3205⟩⟩,⟨⟨Z564,Z4802,Z564,Z564⟩,⟨(R (R Z1464 u84 84) u124 124),Z5494,(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨Z2382,Z6516,Z2382,Z2382⟩,⟨Z3503,(R (R (R Z7472 u16 16) u44 44) u80 80),Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z139,Z3875,Z7784,Z139⟩,⟨Z981,Z5058,Z981,Z981⟩,⟨(R Z1737 u38 38),(R (R Z5842 u63 63) u127 127),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2612 113),(R (R Z6779 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z321,Z4313,Z321,Z321⟩,⟨(R Z1197 u88 88),(R Z5201 u84 84),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u56 Z2038 56),Z6130,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R u60 Z2959 60),(R (R Z6943 u16 16) u80 80),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z497,(R (R Z4669 u63 63) u127 127),Z497,Z497⟩,⟨Z1380,(R Z5366 u84 84),Z1380,Z1380⟩,⟨Z2269,(R (R Z6327 u16 16) u80 80),Z2269,Z2269⟩,⟨Z3325,(R (R Z7403 u16 16) u80 80),Z3325,Z3325⟩⟩,⟨⟨Z607,(R (R Z4837 u63 63) u127 127),Z607,Z607⟩,⟨(R u93 Z1490 93),(R (R Z5541 u63 63) u127 127),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),Z6560,(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,⟨Z3596,Z7495,Z3596,Z3596⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3618,(R (R Z7551 u44 44) u64 64),(R u1 Z12 1)⟩,⟨(R Z616 u80 80),Z4847,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 Z1495 93),(R Z5560 u103 103),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2472,Z6572,Z2472,Z2472⟩⟩,⟨⟨Z160,Z3881,(R Z7797 u44 44),Z160⟩,⟨(R Z986 u84 84),Z5071,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1765,(R (R Z5862 u63 63) u127 127),Z1765,Z1765⟩,⟨(R u113 Z2617 113),(R (R Z6785 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z332,Z4325,Z332,Z332⟩,⟨(R u24 Z1203 24),(R Z5214 u103 103),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u56 Z2049 56),(R Z6142 u44 44),(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨Z2979,Z7022,Z2979,Z2979⟩⟩,⟨⟨Z502,Z4703,Z502,Z502⟩,⟨Z1390,(R (R Z5376 u84 84) u100 100),Z1390,Z1390⟩,⟨(R Z2290 u100 100),(R (R Z6338 u16 16) u80 80),(R Z2290 u100 100),(R Z2290 u100 100)⟩,⟨Z3335,(R (R (R Z7410 u16 16) u64 64) u80 80),Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z35,Z3656,(R Z7705 u44 44),Z35⟩,⟨(R Z719 u80 80),(R Z4911 u100 100),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1528 93),(R (R (R Z5631 u63 63) u103 103) u127 127),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2509 113),Z6608,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4048 u63 63) u127 127),(R Z7820 u44 44),(R u1 Z195 1)⟩,⟨Z1004,Z5091,Z1004,Z1004⟩,⟨Z1831,Z5998,Z1831,Z1831⟩,⟨(R u113 Z2720 113),Z6812,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u24 Z363 24),(R (R Z4419 u63 63) u127 127),(R u24 Z363 24),(R u24 Z363 24)⟩,⟨(R u56 (R u24 Z1219 24) 56),Z5256,(R u56 (R u24 Z1219 24) 56),(R u56 (R u24 Z1219 24) 56)⟩,⟨(R Z2160 u44 44),(R Z6208 u44 44),(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨Z3041,(R (R Z7157 u44 44) u64 64),Z3041,Z3041⟩⟩,⟨⟨Z524,Z4757,Z524,Z524⟩,⟨Z1414,Z5426,Z1414,Z1414⟩,⟨(R u109 Z2318 109),Z6395,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3424,(R (R Z7444 u16 16) u80 80),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3737,Z7739,(R u65 Z67 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4955,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1580 93),(R (R Z5697 u63 63) u127 127),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2528 49),(R (R Z6650 u44 44) u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z276,Z4163,(R Z7851 u64 64),Z276⟩,⟨Z1101,(R Z5128 u100 100),Z1101,Z1101⟩,⟨(R u102 Z1960 102),Z6046,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u56 Z2797 56),Z6851,(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4511 u63 63) u127 127),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1329,(R Z5314 u84 84),Z1329,Z1329⟩,⟨Z2186,Z6262,Z2186,Z2186⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7282 u64 64),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z551,(R Z4784 u84 84),Z551,Z551⟩,⟨Z1430,Z5459,Z1430,Z1430⟩,⟨(R u45 Z2339 45),Z6442,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3464,(R (R (R Z7461 u16 16) u44 44) u80 80),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3854,Z7771,(R u1 Z104 1)⟩,⟨(R Z932 u84 84),Z5010,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5766 u100 100) u103 103),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2578 49),(R Z6700 u64 64),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z300,(R (R Z4252 u63 63) u127 127),Z300,Z300⟩,⟨(R u24 Z1154 24),Z5176,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1984,Z6096,Z1984,Z1984⟩,⟨(R u49 Z2895 49),(R Z6873 u64 64),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z476,(R (R (R Z4588 u63 63) u100 100) u127 127),Z476,Z476⟩,⟨Z1355,(R Z5341 u84 84),Z1355,Z1355⟩,⟨Z2229,(R (R Z6313 u16 16) u80 80),Z2229,Z2229⟩,⟨(R (R (R Z3311 u120 120) u124 124) u127 127),Z7371,(R (R (R Z3311 u120 120) u124 124) u127 127),(R (R (R Z3311 u120 120) u124 124) u127 127)⟩⟩,⟨⟨(R Z589 u44 44),Z4814,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u29 Z1473 29),Z5515,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2395 45),Z6534,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3566,(R (R Z7477 u16 16) u80 80),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3633,Z7582,(R u65 Z20 65)⟩,⟨(R u109 (R u93 Z654 93) 109),Z4857,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1499 93),(R (R Z5576 u63 63) u127 127),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2482,Z6580,Z2482,Z2482⟩⟩,⟨⟨Z164,Z3991,Z7803,Z164⟩,⟨Z992,(R Z5075 u84 84),Z992,Z992⟩,⟨(R (R Z1812 u100 100) u103 103),Z5960,(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u60 (R u56 Z2646 56) 60),(R (R Z6789 u16 16) u80 80),(R u60 (R u56 Z2646 56) 60),(R u60 (R u56 Z2646 56) 60)⟩⟩,⟨⟨Z347,Z4350,Z347,Z347⟩,⟨(R u24 Z1207 24),(R (R Z5221 u63 63) u127 127),(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨(R u45 Z2084 45),Z6150,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2991,(R (R Z7074 u16 16) u80 80),Z2991,Z2991⟩⟩,⟨⟨Z506,(R (R Z4732 u63 63) u127 127),Z506,Z506⟩,⟨Z1396,(R (R (R (R Z5396 u63 63) u84 84) u103 103) u127 127),Z1396,Z1396⟩,⟨(R (R Z2294 u100 100) u124 124),(R (R Z6343 u16 16) u80 80),(R (R Z2294 u100 100) u124 124),(R (R Z2294 u100 100) u124 124)⟩,⟨Z3351,(R (R Z7417 u16 16) u80 80),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3708,(R Z7715 u44 44),(R u1 Z39 1)⟩,⟨Z724,(R (R Z4936 u63 63) u127 127),Z724,Z724⟩,⟨(R u93 Z1532 93),(R (R Z5642 u63 63) u127 127),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2513 113),Z6618,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4084 u100 100),(R (R Z7829 u44 44) u64 64),(R u65 Z232 65)⟩,⟨(R u24 Z1008 24),Z5100,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R Z1840 u44 44),Z6008,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u56 Z2749 56),Z6833,(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨(R u24 Z372 24),Z4447,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨(R u29 Z1255 29),Z5266,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2165,Z6222,Z2165,Z2165⟩,⟨(R (R Z3048 u124 124) u127 127),(R (R Z7192 u16 16) u80 80),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨Z531,(R Z4768 u84 84),Z531,Z531⟩,⟨Z1418,(R Z5435 u103 103),Z1418,Z1418⟩,⟨(R u109 Z2322 109),Z6414,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3433,(R (R Z7448 u16 16) u80 80),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3759,Z7744,(R u65 Z71 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4968,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1591 93),(R Z5715 u100 100),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2532 49),Z6660,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u102 Z283 102),(R (R Z4187 u63 63) u127 127),(R u102 Z283 102),(R u102 Z283 102)⟩,⟨(R u24 Z1108 24),(R (R Z5137 u63 63) u127 127),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u102 Z1965 102),Z6062,(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨(R (R (R Z2837 u103 103) u120 120) u127 127),Z6858,(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R (R Z2837 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R u65 Z446 65),Z4531,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1336,(R (R Z5319 u84 84) u103 103),Z1336,Z1336⟩,⟨Z2209,Z6272,Z2209,Z2209⟩,⟨(R Z3179 u64 64),(R (R Z7299 u16 16) u80 80),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z557,(R (R Z4789 u84 84) u100 100),Z557,Z557⟩,⟨Z1440,(R Z5471 u100 100),Z1440,Z1440⟩,⟨(R u109 Z2359 109),Z6496,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3491,(R (R Z7465 u16 16) u80 80),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3861,(R Z7776 u44 44),(R u65 Z118 65)⟩,⟨Z941,(R (R (R Z5020 u63 63) u100 100) u127 127),Z941,Z941⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z5782 u63 63) u100 100) u127 127),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2589 49),(R (R Z6733 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z309,(R (R Z4273 u84 84) u100 100),Z309,Z309⟩,⟨Z1186,(R (R Z5186 u63 63) u127 127),Z1186,Z1186⟩,⟨Z1999,(R (R Z6110 u16 16) u80 80),Z1999,Z1999⟩,⟨(R u113 Z2933 113),(R Z6883 u64 64),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z486,(R Z4632 u103 103),Z486,Z486⟩,⟨Z1359,(R Z5350 u84 84),Z1359,Z1359⟩,⟨Z2235,(R (R Z6318 u16 16) u80 80),Z2235,Z2235⟩,⟨(R (R (R Z3315 u120 120) u124 124) u127 127),(R (R Z7382 u44 44) u64 64),(R (R (R Z3315 u120 120) u124 124) u127 127),(R (R (R Z3315 u120 120) u124 124) u127 127)⟩⟩,⟨⟨Z594,Z4819,Z594,Z594⟩,⟨(R u29 Z1483 29),(R Z5524 u103 103),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2421 109),(R Z6542 u44 44),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3574,(R (R Z7484 u16 16) u80 80),Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3641,(R Z7614 u44 44),(R u65 Z25 65)⟩,⟨Z671,(R (R (R Z4882 u63 63) u103 103) u127 127),Z671,Z671⟩,⟨(R u29 Z1504 29),(R (R Z5597 u63 63) u127 127),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R Z2486 u80 80),Z6588,(R Z2486 u80 80),(R Z2486 u80 80)⟩⟩,⟨⟨Z172,(R Z4011 u100 100),(R Z7807 u64 64),Z172⟩,⟨(R u24 Z996 24),(R (R Z5080 u84 84) u103 103),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R Z1817 u103 103),Z5974,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R (R (R Z2676 u84 84) u120 120) u124 124),Z6793,(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R (R Z2676 u84 84) u120 120) u124 124)⟩⟩,⟨⟨(R Z351 u103 103),Z4364,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨(R u56 (R u24 Z1211 24) 56),(R Z5227 u103 103),(R u56 (R u24 Z1211 24) 56),(R u56 (R u24 Z1211 24) 56)⟩,⟨(R u109 Z2121 109),Z6164,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z2995 u124 124),(R (R Z7079 u16 16) u80 80),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z510,Z4739,Z510,Z510⟩,⟨Z1406,(R Z5410 u84 84),Z1406,Z1406⟩,⟨(R u45 Z2302 45),Z6350,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3372,(R (R Z7434 u16 16) u80 80),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3716,(R Z7722 u64 64),(R u1 Z43 1)⟩,⟨Z750,(R Z4940 u84 84),Z750,Z750⟩,⟨(R u93 Z1536 93),(R Z5655 u103 103),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2517 113),(R Z6626 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z247,(R (R Z4117 u63 63) u127 127),Z7833,Z247⟩,⟨(R u93 Z1070 93),(R Z5107 u103 103),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u45 Z1886 45),Z6024,(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R u102 Z2777 102),(R Z6841 u44 44),(R u102 Z2777 102),(R u102 Z2777 102)⟩⟩,⟨⟨Z392,(R (R Z4465 u63 63) u127 127),Z392,Z392⟩,⟨(R u93 Z1292 93),(R Z5275 u100 100),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2175,(R (R Z6236 u16 16) u80 80),Z2175,Z2175⟩,⟨(R u60 Z3056 60),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z542,Z4772,Z542,Z542⟩,⟨(R u60 Z1422 60),Z5443,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u109 Z2326 109),(R Z6422 u44 44),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3451,(R (R Z7453 u16 16) u80 80),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3763,(R Z7749 u44 44),(R u1 Z90 1)⟩,⟨Z894,Z4977,Z894,Z894⟩,⟨Z1639,(R (R (R Z5731 u63 63) u103 103) u127 127),Z1639,Z1639⟩,⟨(R u113 Z2552 113),(R Z6670 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z287,Z4203,Z287,Z287⟩,⟨Z1140,Z5142,Z1140,Z1140⟩,⟨(R u102 Z1969 102),(R Z6074 u44 44),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u56 (R u24 Z2844 24) 56),(R Z6863 u44 44),(R u56 (R u24 Z2844 24) 56),(R u56 (R u24 Z2844 24) 56)⟩⟩,⟨⟨Z459,(R (R Z4558 u100 100) u103 103),Z459,Z459⟩,⟨Z1344,(R (R (R Z5326 u63 63) u84 84) u127 127),Z1344,Z1344⟩,⟨Z2217,(R (R Z6298 u16 16) u80 80),Z2217,Z2217⟩,⟨Z3183,(R (R Z7303 u16 16) u80 80),Z3183,Z3183⟩⟩,⟨⟨Z561,(R (R (R Z4798 u63 63) u84 84) u127 127),Z561,Z561⟩,⟨(R Z1460 u84 84),Z5489,(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u109 (R u102 Z2363 102) 109),(R Z6508 u44 44),(R u109 (R u102 Z2363 102) 109),(R u109 (R u102 Z2363 102) 109)⟩,⟨Z3498,(R (R (R Z7469 u16 16) u44 44) u80 80),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3868,(R (R Z7781 u44 44) u64 64),(R u65 Z128 65)⟩,⟨Z962,(R (R Z5046 u63 63) u127 127),Z962,Z962⟩,⟨Z1712,(R (R (R Z5827 u63 63) u103 103) u127 127),Z1712,Z1712⟩,⟨(R u113 Z2603 113),Z6756,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z317,(R Z4308 u84 84),Z317,Z317⟩,⟨Z1193,(R Z5196 u84 84),Z1193,Z1193⟩,⟨Z2035,Z6120,Z2035,Z2035⟩,⟨Z2946,(R (R (R Z6939 u16 16) u44 44) u80 80),Z2946,Z2946⟩⟩,⟨⟨Z492,Z4655,Z492,Z492⟩,⟨Z1370,(R Z5357 u84 84),Z1370,Z1370⟩,⟨Z2239,(R (R (R Z6323 u16 16) u44 44) u80 80),Z2239,Z2239⟩,⟨Z3320,(R Z7397 u64 64),Z3320,Z3320⟩⟩,⟨⟨Z601,(R Z4830 u103 103),Z601,Z601⟩,⟨(R u93 Z1487 93),Z5535,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R (R Z2457 u16 16) u44 44),Z6550,(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,⟨Z3591,(R (R (R Z7488 u16 16) u64 64) u80 80),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3649,Z7620,(R u65 Z29 65)⟩,⟨(R Z695 u16 16),(R (R Z4893 u63 63) u127 127),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1508 29),(R (R Z5607 u63 63) u127 127),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2505 49),(R Z6600 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z4023,(R Z7816 u64 64),(R (R Z190 u84 84) u100 100)⟩,⟨(R u24 Z1000 24),(R (R (R Z5087 u63 63) u84 84) u127 127),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1824,Z5990,Z1824,Z1824⟩,⟨(R (R (R (R Z2680 u84 84) u100 100) u120 120) u124 124),Z6803,(R (R (R (R Z2680 u84 84) u100 100) u120 120) u124 124),(R (R (R (R Z2680 u84 84) u100 100) u120 120) u124 124)⟩⟩,⟨⟨(R u24 Z356 24),(R Z4382 u100 100),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R u24 Z1215 24),(R (R Z5246 u63 63) u127 127),(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨Z2156,Z6192,Z2156,Z2156⟩,⟨(R u60 Z3007 60),(R Z7100 u44 44),(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩,⟨⟨Z517,Z4751,Z517,Z517⟩,⟨Z1410,Z5420,Z1410,Z1410⟩,⟨(R u109 Z2314 109),Z6368,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3384,(R (R Z7438 u16 16) u80 80),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3722,Z7735,(R u65 Z63 65)⟩,⟨(R Z773 u80 80),(R Z4947 u84 84),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u29 Z1556 29),(R Z5666 u100 100),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2523 49),(R Z6638 u44 44),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z268,Z4131,Z7840,Z268⟩,⟨(R u93 Z1083 93),(R Z5117 u100 100),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u102 Z1953 102),Z6034,(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨(R Z2782 u120 120),(R Z6847 u64 64),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),(R Z4481 u103 103),(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨Z1307,(R (R Z5302 u63 63) u127 127),Z1307,Z1307⟩,⟨Z2182,Z6254,Z2182,Z2182⟩,⟨(R (R u60 (R Z3075 u44 44) 60) u64 64),(R Z7271 u64 64),(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩⟩,⟨⟨Z546,Z4777,Z546,Z546⟩,⟨(R u60 Z1426 60),(R (R Z5453 u63 63) u127 127),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u45 Z2332 45),Z6430,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3458,(R (R Z7457 u16 16) u80 80),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3823,Z7757,(R u1 Z100 1)⟩,⟨Z927,(R (R Z4990 u63 63) u127 127),Z927,Z927⟩,⟨(R Z1655 u80 80),Z5745,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2556 113),Z6692,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u102 Z291 102),Z4227,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R Z1145 u88 88),(R Z5151 u100 100),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u102 Z1974 102),Z6082,(R u102 Z1974 102),(R u102 Z1974 102)⟩,⟨(R u56 (R u24 Z2853 24) 56),Z6869,(R u56 (R u24 Z2853 24) 56),(R u56 (R u24 Z2853 24) 56)⟩⟩,⟨⟨Z466,(R Z4564 u100 100),Z466,Z466⟩,⟨Z1349,(R (R Z5332 u84 84) u103 103),Z1349,Z1349⟩,⟨Z2222,(R (R Z6309 u16 16) u80 80),Z2222,Z2222⟩,⟨Z3207,Z7356,Z3207,Z3207⟩⟩,⟨⟨Z565,(R Z4803 u100 100),Z565,Z565⟩,⟨(R (R Z1465 u84 84) u124 124),(R (R Z5498 u63 63) u127 127),(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R u45 Z2383 45),Z6520,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3505,(R (R (R (R Z7473 u16 16) u44 44) u64 64) u80 80),Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z141,Z3876,Z7785,Z141⟩,⟨Z982,Z5062,Z982,Z982⟩,⟨(R u102 Z1755 102),Z5845,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u113 Z2613 113),(R (R Z6780 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z323,Z4314,Z323,Z323⟩,⟨(R Z1198 u88 88),(R Z5206 u84 84),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2039,Z6134,Z2039,Z2039⟩,⟨(R u60 Z2961 60),(R (R Z6944 u16 16) u80 80),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨Z498,(R (R Z4671 u63 63) u127 127),Z498,Z498⟩,⟨Z1382,(R Z5368 u84 84),Z1382,Z1382⟩,⟨Z2272,(R (R Z6328 u16 16) u80 80),Z2272,Z2272⟩,⟨Z3327,(R (R (R Z7404 u16 16) u44 44) u80 80),Z3327,Z3327⟩⟩,⟨⟨Z611,Z4838,Z611,Z611⟩,⟨(R u93 Z1491 93),(R (R Z5543 u100 100) u103 103),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),Z6562,(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,⟨Z3613,Z7497,Z3613,Z3613⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3619,Z7552,(R u1 Z16 1)⟩,⟨(R Z617 u80 80),(R (R Z4848 u63 63) u127 127),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u93 Z1496 93),(R (R (R Z5565 u63 63) u103 103) u127 127),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2473,(R Z6574 u44 44),Z2473,Z2473⟩⟩,⟨⟨Z161,Z3979,(R Z7799 u44 44),Z161⟩,⟨Z988,(R (R Z5072 u63 63) u127 127),Z988,Z988⟩,⟨Z1770,(R (R Z5868 u63 63) u127 127),Z1770,Z1770⟩,⟨Z2626,(R (R (R Z6786 u16 16) u44 44) u80 80),Z2626,Z2626⟩⟩,⟨⟨Z334,(R Z4330 u100 100),Z334,Z334⟩,⟨(R u24 Z1204 24),Z5215,(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨(R u56 Z2050 56),(R Z6144 u44 44),(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨Z2982,Z7025,Z2982,Z2982⟩⟩,⟨⟨Z503,(R (R Z4707 u63 63) u127 127),Z503,Z503⟩,⟨Z1393,(R (R Z5377 u84 84) u100 100),Z1393,Z1393⟩,⟨(R Z2291 u124 124),(R (R Z6340 u16 16) u80 80),(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨Z3337,(R (R Z7412 u16 16) u80 80),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3680,Z7706,(R u1 Z36 1)⟩,⟨(R Z720 u80 80),(R (R Z4920 u63 63) u127 127),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1529 93),Z5633,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2510 113),Z6612,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z218,Z4051,(R Z7821 u44 44),Z218⟩,⟨Z1005,(R Z5094 u103 103),Z1005,Z1005⟩,⟨Z1834,Z6000,Z1834,Z1834⟩,⟨Z2731,Z6815,Z2731,Z2731⟩⟩,⟨⟨(R u24 Z365 24),(R (R Z4420 u63 63) u127 127),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R u56 (R u24 Z1220 24) 56),(R (R Z5257 u63 63) u127 127),(R u56 (R u24 Z1220 24) 56),(R u56 (R u24 Z1220 24) 56)⟩,⟨Z2161,Z6210,Z2161,Z2161⟩,⟨Z3045,Z7158,Z3045,Z3045⟩⟩,⟨⟨Z525,Z4761,Z525,Z525⟩,⟨Z1415,(R (R Z5430 u63 63) u127 127),Z1415,Z1415⟩,⟨(R u109 Z2319 109),Z6408,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3427,(R (R Z7445 u16 16) u80 80),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3738,(R Z7741 u44 44),(R u65 Z68 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4956 u100 100),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1581 93),(R (R Z5701 u63 63) u127 127),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2529 49),Z6654,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u102 Z277 102),Z4164,(R Z7852 u64 64),(R u102 Z277 102)⟩,⟨Z1105,(R Z5130 u103 103),Z1105,Z1105⟩,⟨(R u102 Z1961 102),Z6050,(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R (R (R Z2834 u103 103) u120 120) u127 127),Z6852,(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R (R Z2834 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4512 u63 63) u127 127),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1330,(R Z5315 u84 84),Z1330,Z1330⟩,⟨Z2187,Z6264,Z2187,Z2187⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7291 u64 64),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z554,(R Z4785 u84 84),Z554,Z554⟩,⟨(R u60 Z1431 60),Z5462,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u109 Z2356 109),Z6444,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3467,(R (R Z7462 u16 16) u80 80),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3856,Z7772,(R u65 Z115 65)⟩,⟨(R Z933 u84 84),(R (R Z5011 u63 63) u127 127),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R (R Z5767 u63 63) u100 100) u103 103) u127 127),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2579 49),(R Z6708 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z302,(R Z4253 u84 84),Z302,Z302⟩,⟨(R u24 Z1155 24),(R (R Z5177 u63 63) u127 127),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z1987,Z6102,Z1987,Z1987⟩,⟨(R u113 Z2921 113),(R Z6877 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z477,(R Z4623 u103 103),Z477,Z477⟩,⟨Z1356,(R (R Z5342 u84 84) u100 100),Z1356,Z1356⟩,⟨Z2230,(R (R Z6314 u16 16) u80 80),Z2230,Z2230⟩,⟨(R (R (R Z3312 u120 120) u124 124) u127 127),Z7375,(R (R (R Z3312 u120 120) u124 124) u127 127),(R (R (R Z3312 u120 120) u124 124) u127 127)⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z4815,(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R u29 Z1475 29),(R (R Z5520 u63 63) u127 127),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2397 45),Z6536,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3569,(R (R (R Z7478 u16 16) u64 64) u80 80),Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3635,(R Z7587 u64 64),(R u65 Z21 65)⟩,⟨(R u109 (R u93 Z660 93) 109),(R (R Z4858 u63 63) u127 127),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1501 29),(R (R Z5580 u63 63) u127 127),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R Z2483 u80 80),Z6582,(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨Z165,Z3999,Z7804,Z165⟩,⟨Z993,(R Z5076 u84 84),Z993,Z993⟩,⟨(R (R Z1813 u100 100) u103 103),Z5968,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u56 Z2647 56),(R (R Z6790 u16 16) u80 80),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨(R Z348 u103 103),Z4352,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨(R u56 (R u24 Z1208 24) 56),Z5223,(R u56 (R u24 Z1208 24) 56),(R u56 (R u24 Z1208 24) 56)⟩,⟨(R u109 Z2110 109),Z6154,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2992,(R (R (R Z7075 u16 16) u44 44) u80 80),Z2992,Z2992⟩⟩,⟨⟨Z507,(R Z4735 u84 84),Z507,Z507⟩,⟨Z1401,(R Z5401 u84 84),Z1401,Z1401⟩,⟨(R u45 Z2297 45),(R (R Z6344 u16 16) u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3352,(R (R Z7419 u16 16) u80 80),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3710,(R Z7716 u44 44),(R u1 Z40 1)⟩,⟨(R Z746 u16 16),(R Z4937 u84 84),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1533 93),Z5645,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2514 113),Z6620,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4091 u103 103),(R Z7830 u44 44),(R u65 Z233 65)⟩,⟨Z1009,(R (R Z5101 u63 63) u127 127),Z1009,Z1009⟩,⟨(R Z1843 u44 44),Z6012,(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u102 Z2768 102),(R Z6838 u64 64),(R u102 Z2768 102),(R u102 Z2768 102)⟩⟩,⟨⟨Z380,Z4451,Z380,Z380⟩,⟨(R u93 Z1281 93),(R (R Z5267 u63 63) u127 127),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2166,Z6224,Z2166,Z2166⟩,⟨(R Z3049 u124 124),(R (R Z7196 u16 16) u80 80),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z536,Z4769,Z536,Z536⟩,⟨Z1419,Z5438,Z1419,Z1419⟩,⟨(R u109 Z2323 109),Z6416,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3434,(R (R Z7450 u16 16) u80 80),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z87,Z3760,Z7746,Z87⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4969 u100 100),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1593 93),(R (R (R Z5716 u63 63) u100 100) u127 127),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2549 113),Z6662,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z284,(R (R Z4188 u63 63) u127 127),Z284,Z284⟩,⟨(R u24 Z1111 24),(R Z5138 u100 100),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u102 Z1966 102),Z6066,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R (R (R Z2838 u103 103) u120 120) u127 127),Z6859,(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R (R Z2838 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R u65 Z447 65),Z4547,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1337,(R Z5320 u84 84),Z1337,Z1337⟩,⟨(R Z2210 u44 44),Z6278,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R Z3180 u64 64),(R (R (R Z7300 u16 16) u44 44) u80 80),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z558,(R (R Z4791 u84 84) u103 103),Z558,Z558⟩,⟨Z1442,(R (R (R Z5472 u63 63) u100 100) u127 127),Z1442,Z1442⟩,⟨(R u109 (R u102 Z2360 102) 109),Z6500,(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩,⟨Z3493,(R (R Z7466 u16 16) u80 80),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3863,(R Z7778 u44 44),(R u65 Z125 65)⟩,⟨Z957,(R (R (R Z5035 u63 63) u103 103) u127 127),Z957,Z957⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z5788 u63 63) u100 100) u127 127),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2590 49),Z6737,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z310,(R (R Z4274 u84 84) u100 100),Z310,Z310⟩,⟨Z1187,(R (R Z5192 u63 63) u127 127),Z1187,Z1187⟩,⟨Z2001,(R (R Z6112 u16 16) u80 80),Z2001,Z2001⟩,⟨(R u113 Z2934 113),(R (R Z6886 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z488,(R Z4643 u103 103),Z488,Z488⟩,⟨Z1360,(R (R (R Z5351 u63 63) u84 84) u127 127),Z1360,Z1360⟩,⟨Z2236,(R (R Z6320 u16 16) u80 80),Z2236,Z2236⟩,⟨(R (R Z3316 u120 120) u124 124),Z7383,(R (R Z3316 u120 120) u124 124),(R (R Z3316 u120 120) u124 124)⟩⟩,⟨⟨Z595,Z4820,Z595,Z595⟩,⟨(R u93 Z1484 93),Z5526,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R Z2433 u103 103) u127 127),(R Z6544 u44 44),(R (R Z2433 u103 103) u127 127),(R (R Z2433 u103 103) u127 127)⟩,⟨Z3575,(R (R (R Z7485 u16 16) u64 64) u80 80),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3642,(R Z7615 u44 44),(R u65 Z26 65)⟩,⟨(R Z692 u16 16),Z4884,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1505 29),Z5601,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R Z2487 u80 80),Z6594,(R Z2487 u80 80),(R Z2487 u80 80)⟩⟩,⟨⟨Z178,(R Z4012 u100 100),Z7808,Z178⟩,⟨Z997,(R Z5081 u84 84),Z997,Z997⟩,⟨Z1819,Z5980,Z1819,Z1819⟩,⟨(R (R (R Z2677 u84 84) u100 100) u120 120),Z6795,(R (R (R Z2677 u84 84) u100 100) u120 120),(R (R (R Z2677 u84 84) u100 100) u120 120)⟩⟩,⟨⟨(R Z352 u103 103),(R (R Z4365 u63 63) u127 127),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u24 Z1212 24),Z5229,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R u109 Z2122 109),(R (R Z6173 u16 16) u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z2996 u124 124),(R (R Z7080 u16 16) u80 80),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z511,(R Z4741 u100 100),Z511,Z511⟩,⟨Z1407,(R (R (R Z5411 u63 63) u84 84) u127 127),Z1407,Z1407⟩,⟨(R u45 Z2306 45),Z6358,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3373,(R (R Z7435 u16 16) u80 80),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3718,(R Z7732 u64 64),(R u1 Z44 1)⟩,⟨Z768,(R Z4941 u84 84),Z768,Z768⟩,⟨Z1553,Z5656,Z1553,Z1553⟩,⟨(R u113 Z2518 113),(R Z6630 u44 44),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z255,(R (R Z4119 u63 63) u127 127),(R Z7836 u64 64),Z255⟩,⟨(R u93 Z1076 93),Z5108,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u109 (R u102 Z1905 102) 109),(R Z6026 u64 64),(R u109 (R u102 Z1905 102) 109),(R u109 (R u102 Z1905 102) 109)⟩,⟨Z2778,Z6842,Z2778,Z2778⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R (R Z4467 u63 63) u127 127),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R u93 Z1293 93),(R (R (R Z5276 u63 63) u100 100) u127 127),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2176,Z6242,Z2176,Z2176⟩,⟨(R u60 Z3061 60),Z7204,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z543,Z4773,Z543,Z543⟩,⟨(R u60 Z1423 60),(R Z5446 u103 103),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u109 Z2328 109),(R Z6424 u44 44),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3452,(R (R (R Z7454 u16 16) u44 44) u80 80),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3764,(R (R Z7753 u44 44) u64 64),(R u1 Z91 1)⟩,⟨Z906,(R (R Z4978 u63 63) u127 127),Z906,Z906⟩,⟨Z1645,Z5736,Z1645,Z1645⟩,⟨(R u113 Z2553 113),(R Z6672 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u102 Z288 102),Z4211,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R Z1142 u88 88),Z5146,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u102 Z1971 102),(R Z6076 u44 44),(R u102 Z1971 102),(R u102 Z1971 102)⟩,⟨(R u56 Z2846 56),(R Z6864 u44 44),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z460,(R (R Z4559 u100 100) u103 103),Z460,Z460⟩,⟨Z1345,(R Z5328 u84 84),Z1345,Z1345⟩,⟨Z2219,(R (R Z6299 u16 16) u80 80),Z2219,Z2219⟩,⟨Z3195,(R (R Z7305 u16 16) u80 80),Z3195,Z3195⟩⟩,⟨⟨Z562,Z4799,Z562,Z562⟩,⟨(R (R Z1461 u84 84) u124 124),Z5492,(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u109 (R u102 Z2364 102) 109),Z6510,(R u109 (R u102 Z2364 102) 109),(R u109 (R u102 Z2364 102) 109)⟩,⟨Z3500,(R (R (R Z7470 u16 16) u44 44) u80 80),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3873,Z7782,(R u65 Z129 65)⟩,⟨Z979,(R (R Z5050 u63 63) u127 127),Z979,Z979⟩,⟨(R Z1735 u38 38),(R (R (R Z5831 u63 63) u103 103) u127 127),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u113 Z2604 113),Z6758,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z318,(R (R (R Z4310 u63 63) u84 84) u127 127),Z318,Z318⟩,⟨(R Z1195 u88 88),(R Z5197 u84 84),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u56 Z2036 56),Z6126,(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R u60 Z2950 60),(R (R Z6940 u16 16) u80 80),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨Z495,Z4656,Z495,Z495⟩,⟨Z1374,(R Z5361 u84 84),Z1374,Z1374⟩,⟨Z2240,(R (R (R Z6324 u16 16) u44 44) u80 80),Z2240,Z2240⟩,⟨Z3321,(R (R Z7398 u16 16) u80 80),Z3321,Z3321⟩⟩,⟨⟨Z605,Z4831,Z605,Z605⟩,⟨(R u93 Z1488 93),Z5537,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),Z6552,(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,⟨Z3594,Z7490,Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3651,(R Z7622 u64 64),(R u65 Z30 65)⟩,⟨Z696,Z4896,Z696,Z696⟩,⟨(R u29 Z1509 29),(R Z5610 u100 100),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2506 113),(R Z6602 u44 44),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),Z4032,(R Z7817 u64 64),(R (R Z191 u84 84) u100 100)⟩,⟨(R u24 Z1001 24),Z5088,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1825,Z5992,Z1825,Z1825⟩,⟨(R u49 Z2682 49),Z6807,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z357,(R Z4390 u103 103),Z357,Z357⟩,⟨(R u56 (R u24 Z1216 24) 56),Z5247,(R u56 (R u24 Z1216 24) 56),(R u56 (R u24 Z1216 24) 56)⟩,⟨(R Z2157 u44 44),Z6198,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u60 Z3008 60),(R Z7106 u64 64),(R u60 Z3008 60),(R u60 Z3008 60)⟩⟩,⟨⟨Z518,(R Z4752 u84 84),Z518,Z518⟩,⟨Z1411,(R Z5423 u103 103),Z1411,Z1411⟩,⟨(R u109 Z2315 109),Z6378,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3385,(R (R Z7441 u16 16) u80 80),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3724,Z7736,(R u65 Z64 65)⟩,⟨(R Z774 u80 80),(R Z4950 u84 84),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u29 Z1564 29),(R (R (R Z5671 u63 63) u100 100) u127 127),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2524 49),(R Z6640 u44 44),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R Z269 u38 38),(R Z4151 u100 100),(R Z7841 u64 64),(R Z269 u38 38)⟩,⟨Z1091,Z5125,Z1091,Z1091⟩,⟨(R u102 Z1954 102),Z6036,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨Z2787,Z6848,Z2787,Z2787⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z4487,(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1321,(R (R Z5306 u63 63) u127 127),Z1321,Z1321⟩,⟨Z2183,Z6256,Z2183,Z2183⟩,⟨(R (R u60 (R Z3077 u44 44) 60) u64 64),(R Z7275 u44 44),(R (R u60 (R Z3077 u44 44) 60) u64 64),(R (R u60 (R Z3077 u44 44) 60) u64 64)⟩⟩,⟨⟨Z547,Z4779,Z547,Z547⟩,⟨Z1427,(R Z5456 u103 103),Z1427,Z1427⟩,⟨(R u45 Z2333 45),Z6432,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3460,(R (R Z7458 u16 16) u80 80),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3827,(R Z7758 u64 64),(R u1 Z101 1)⟩,⟨Z929,Z4991,Z929,Z929⟩,⟨(R (R Z1656 u80 80) u88 88),(R (R Z5746 u63 63) u127 127),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2557 113),Z6694,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u102 Z292 102),Z4235,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R Z1147 u88 88),(R (R (R Z5156 u63 63) u100 100) u127 127),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u102 Z1975 102),Z6086,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u56 (R u24 Z2856 24) 56),Z6870,(R u56 (R u24 Z2856 24) 56),(R u56 (R u24 Z2856 24) 56)⟩⟩,⟨⟨Z471,(R Z4583 u100 100),Z471,Z471⟩,⟨Z1352,(R Z5335 u84 84),Z1352,Z1352⟩,⟨Z2223,(R (R Z6310 u16 16) u80 80),Z2223,Z2223⟩,⟨Z3208,Z7359,Z3208,Z3208⟩⟩,⟨⟨Z567,Z4806,Z567,Z567⟩,⟨(R u29 Z1468 29),Z5501,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2384 45),Z6524,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3506,(R (R Z7474 u16 16) u80 80),Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z152,Z3877,(R Z7786 u64 64),Z152⟩,⟨(R Z983 u84 84),(R Z5063 u100 100),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u102 Z1756 102),(R (R Z5846 u63 63) u127 127),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u113 Z2614 113),(R (R Z6782 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z328,Z4317,Z328,Z328⟩,⟨(R Z1199 u88 88),(R (R (R Z5207 u63 63) u84 84) u127 127),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u56 Z2040 56),Z6136,(R u56 Z2040 56),(R u56 Z2040 56)⟩,⟨(R u60 Z2962 60),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z499,(R (R Z4672 u63 63) u127 127),Z499,Z499⟩,⟨Z1383,(R Z5371 u84 84),Z1383,Z1383⟩,⟨Z2275,(R (R Z6330 u16 16) u80 80),Z2275,Z2275⟩,⟨Z3328,(R (R Z7405 u16 16) u80 80),Z3328,Z3328⟩⟩,⟨⟨(R Z612 u80 80),(R Z4841 u103 103),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1492 93),(R Z5545 u100 100),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2466,Z6564,Z2466,Z2466⟩,⟨Z3614,Z7498,Z3614,Z3614⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31884 ok31884)
