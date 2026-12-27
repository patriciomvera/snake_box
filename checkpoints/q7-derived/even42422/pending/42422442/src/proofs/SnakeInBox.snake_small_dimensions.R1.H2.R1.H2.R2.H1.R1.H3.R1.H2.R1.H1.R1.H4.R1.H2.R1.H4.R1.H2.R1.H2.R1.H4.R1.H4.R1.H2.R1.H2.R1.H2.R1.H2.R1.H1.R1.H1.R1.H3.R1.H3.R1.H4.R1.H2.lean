import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1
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
private def s26125 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 83567984533528) (lf 57349) (lf 57349)) (node (lf 8412490009117514285188) (lf 8264925057125391384604) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1646665) (lf 15973179502) (lf 1646665) (lf 1646665)) (lf 15503777959)) (node (node (lf 4899151881) (lf 92369916100648) (lf 4899151881) (lf 4899151881)) (node (lf 1062952877763674276) (lf 7896071241543333707806) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 122059348295822) (lf 134149814779916) (lf 122059348295822) (lf 122059348295822)) (lf 1153054011731837160)) (node (node (lf 10134659219) (lf 1080973874818842696) (lf 10134659219) (lf 10134659219)) (node (lf 6936804533563976614036) (lf 8264952087519248678956) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 53332287332425) (lf 134152767569976) (lf 53332287332425) (lf 53332287332425)) (lf 3211529)) (node (node (lf 84122774184073) (lf 8264925054926368129048) (lf 84122774184073) (lf 84122774184073)) (node (lf 4094009373) (lf 8855401024664405458996) (lf 4094009373) (lf 4094009373)) (node (lf 1585320401323098192) (lf 1062958370958999622) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3440973))) (node (node (node (lf 1335435) (lf 878296495806578716) (lf 1335435) (lf 1335435)) (node (lf 22542605918217) (lf 7896107269240841109532) (lf 22542605918217) (lf 22542605918217)) (node (lf 57729259970569) (lf 118757658394704) (lf 57729259970569) (lf 57729259970569)) (lf 1080992019110232232)) (node (node (lf 1006739467) (lf 1008900885470511148) (lf 1006739467) (lf 1006739467)) (node (lf 1071952929991475342) (lf 6641602578033813061672) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 5704933395) (lf 130851414065166) (lf 5704933395) (lf 5704933395)) (lf 16443662517)) (node (node (lf 99516339626131) (lf 1008923970718318659) (lf 99516339626131) (lf 99516339626131)) (node (lf 855785096216887446) (lf 963864884029325356) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 119311374549144) (lf 14496235600) (lf 119311374549144) (lf 119311374549144)) (lf 3473693)) (node (node (lf 1286299) (lf 900803493995544600) (lf 1286299) (lf 1286299)) (node (lf 516143) (lf 8855446067257749012544) (lf 516143) (lf 516143)) (node (lf 1876131) (lf 1153049062452035672) (lf 1876131) (lf 1876131)) (lf 3539291))) (node (node (node (lf 11074084997) (lf 1008913529384468508) (lf 11074084997) (lf 11074084997)) (node (lf 128104447402121) (lf 7084306415907579953182) (lf 128104447402121) (lf 128104447402121)) (node (lf 128107668906181) (lf 134149546344456) (lf 128107668906181) (lf 128107668906181)) (lf 16175177963)) (node (node (lf 774704907278172292) (lf 1008913530592428078) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 7583670313) (lf 7896017203845363302440) (lf 7583670313) (lf 7583670313)) (node (lf 48934106488855) (lf 1044916484390387732) (lf 48934106488855) (lf 48934106488855)) (lf 7852597305)) (node (node (lf 10256777031044682629126) (lf 8855139800492854706200) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12416622761) (lf 7896071250339426730030) (lf 12416622761) (lf 12416622761)) (node (lf 1728715) (lf 17181818990) (lf 1728715) (lf 1728715)) (lf 3195187)) (node (node (lf 1302559) (lf 6641539521041959993372) (lf 1302559) (lf 1302559)) (node (lf 565315) (lf 1008923970718318676) (lf 565315) (lf 565315)) (lf 7315693605) (lf 3309933))) (node (node (node (lf 4764917767) (lf 107212987531294) (lf 4764917767) (lf 4764917767)) (node (lf 15772016811) (lf 7084333437505344225310) (lf 15772016811) (lf 15772016811)) (node (lf 59928820162629) (lf 1044909887320621064) (lf 59928820162629) (lf 59928820162629)) (lf 132507192058031)) (node (node (lf 11745222791) (lf 107215269232704) (lf 11745222791) (lf 11745222791)) (node (lf 1482805) (lf 8265105207707556298792) (lf 1482805) (lf 1482805)) (node (lf 135804116066455) (lf 134151425392676) (lf 135804116066455) (lf 135804116066455)) (lf 134156258083004)) (node (node (lf 14429642887) (lf 8855193843688383250456) (lf 14429642887) (lf 14429642887)) (node (lf 1548467) (lf 7379562419573154644020) (lf 1548467) (lf 1548467)) (node (lf 6510338079) (lf 7969885260326791331908) (lf 6510338079) (lf 6510338079)) (lf 3227973)) (node (node (lf 1466531) (lf 8855193845887406506012) (lf 1466531) (lf 1466531)) (node (lf 109964384813188) (lf 10403086356) (lf 109964384813188) (lf 109964384813188)) (lf 7986815079) (lf 3383707)))) (node (node (node (node (lf 548883) (lf 963853888912908312) (lf 548883) (lf 548883)) (node (lf 10847144907794660253730) (lf 810733700471226396) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 40136939708425) (lf 747687708499165220) (lf 40136939708425) (lf 40136939708425)) (lf 62129453998121)) (node (node (lf 110511187370119) (lf 1008913530189774888) (lf 110511187370119) (lf 110511187370119)) (node (lf 1062952877763625100) (lf 8265042151815214858270) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1071978770662473870) (lf 891789697402585100) (lf 1071978770662473870) (lf 1071978770662473870)) (lf 140753663541480)) (node (node (lf 29139004465171) (lf 117660831105100) (lf 29139004465171) (lf 29139004465171)) (node (lf 9002857884217955877012) (lf 864785692092792876) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 48933972287513) (lf 13153992772) (lf 48933972287513) (lf 48933972287513)) (lf 3162391)) (node (node (lf 101715094446217) (lf 810731500911099928) (lf 101715094446217) (lf 101715094446217)) (node (lf 1581245) (lf 7896107289032050409536) (lf 1581245) (lf 1581245)) (node (lf 123709958095064) (lf 8560262136579375169606) (lf 123709958095064) (lf 123709958095064)) (lf 3424597))) (node (node (node (lf 7158066364012550996100) (lf 810737553593761820) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 31338833174537) (lf 963856087936237596) (lf 31338833174537) (lf 31338833174537)) (node (lf 57730333745161) (lf 1152998479547695112) (lf 57730333745161) (lf 57730333745161)) (lf 16040960235)) (node (node (lf 11476787339) (lf 1080971124496269356) (lf 11476787339) (lf 11476787339)) (node (lf 3154485289) (lf 7895981175048344272936) (lf 3154485289) (lf 3154485289)) (node (lf 64327403610181) (lf 107762072190996) (lf 64327403610181) (lf 64327403610181)) (lf 974963)) (node (node (lf 99516339626117) (lf 1080987066810892384) (lf 99516339626117) (lf 99516339626117)) (node (lf 1107989974287171734) (lf 8855401020266358947884) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 761939) (lf 16375513168) (lf 761939) (lf 761939)) (lf 3440927)) (node (node (lf 1286173) (lf 963853888912982040) (lf 1286173) (lf 1286173)) (node (lf 12953575583) (lf 1080973869248512072) (lf 12953575583) (lf 12953575583)) (lf 1892515) (lf 3440993))) (node (node (node (lf 13221601413) (lf 878294296917508126) (lf 13221601413) (lf 13221601413)) (node (lf 128105521160329) (lf 8264898036627138740254) (lf 128105521160329) (lf 128105521160329)) (node (lf 1044953874296258756) (lf 747672310303211528) (lf 1044953874296258756) (lf 1044953874296258756)) (lf 132507057823917)) (node (node (lf 774704907278172292) (lf 878307492533633076) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 532521) (lf 864783492532666408) (lf 532521) (lf 532521)) (node (lf 103366625961301253300994070) (lf 101165136543766) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 1693418338862694456)) (node (node (lf 87421443301511) (lf 6641539518842936737816) (lf 87421443301511) (lf 87421443301511)) (node (lf 12416524441) (lf 8265042160611307880494) (lf 12416524441) (lf 12416524441)) (node (lf 1810525) (lf 8560118002699601379364) (lf 1810525) (lf 1810525)) (lf 3424565)) (node (node (lf 855771350710796430) (lf 711654508668895260) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1614019) (lf 10402988040) (lf 1614019) (lf 1614019)) (lf 15906709733) (lf 3342703))) (node (node (node (lf 11208302727) (lf 963877533244899358) (lf 11208302727) (lf 11208302727)) (node (lf 3020251149) (lf 7895990176750040891422) (lf 3020251149) (lf 3020251149)) (node (lf 100344237589254090412032012) (lf 8560262102494514708488) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 1080995317913796782)) (node (node (lf 122893) (lf 963877535526600768) (lf 122893) (lf 122893)) (node (lf 64324987297813) (lf 7084333445201925619756) (lf 64324987297813) (lf 64324987297813)) (node (lf 9076770979996205891734) (lf 107763280150566) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 17248952545)) (node (node (lf 31337759301653) (lf 7379472332187444281368) (lf 31337759301653) (lf 31337759301653)) (node (lf 1564843) (lf 8265006135112823734324) (lf 1564843) (lf 1564843)) (node (lf 15101321431) (lf 972885277557784644) (lf 15101321431) (lf 15101321431)) (lf 3211591)) (node (node (lf 88255274378863047984037892) (lf 7379472334386467536924) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1630279) (lf 11007123492) (lf 1630279) (lf 1630279)) (lf 7449927719) (lf 3539327)))) (node (node (node (node (lf 1204357) (lf 1080971123154092056) (lf 1204357) (lf 1204357)) (node (lf 127005338443943) (lf 7379562406379015110684) (lf 127005338443943) (lf 127005338443943)) (node (lf 57730333745223) (lf 891803996086911014) (lf 57730333745223) (lf 57730333745223)) (lf 132506789404841)) (node (node (lf 110512261111941) (lf 878300894926897196) (lf 110512261111941) (lf 110512261111941)) (node (lf 7449468943) (lf 1008893184392658974) (lf 7449468943) (lf 7449468943)) (node (lf 62128917192781) (lf 1071933684510752780) (lf 62128917192781) (lf 62128917192781)) (lf 16443662515)) (node (node (lf 46731190542357) (lf 131952334995532) (lf 46731190542357) (lf 46731190542357)) (node (lf 12819308711) (lf 900814488574951468) (lf 12819308711) (lf 12819308711)) (node (lf 6510288921) (lf 134153572876356) (lf 6510288921) (lf 6510288921)) (lf 3375385)) (node (node (lf 828746454143238280) (lf 8855247886883911794712) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12684992669) (lf 963875879145537600) (lf 12684992669) (lf 12684992669)) (node (lf 140752589652184) (lf 1071975465952673872) (lf 140752589652184) (lf 140752589652184)) (lf 3359063))) (node (node (node (lf 4630585349) (lf 900809546141335580) (lf 4630585349) (lf 4630585349)) (node (lf 7046766629) (lf 1008892084881096732) (lf 7046766629) (lf 7046766629)) (node (lf 99135754527527676485877768) (lf 7305586267904576503816) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 1071986469458493610)) (node (node (lf 1946263563) (lf 864786796906020910) (lf 1946263563) (lf 1946263563)) (node (lf 4362461225) (lf 7379481348182792060968) (lf 4362461225) (lf 4362461225)) (node (lf 102762974726248130400632900) (lf 135249863294996) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 16577781975)) (node (node (lf 810731505810817156) (lf 6420169582758764707864) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 4362543157) (lf 810743595539005486) (lf 4362543157) (lf 4362543157)) (node (lf 12765570287955020955674) (lf 129756868477016) (lf 12765570287955020955674) (lf 12765570287955020955674)) (lf 3195173)) (node (node (lf 10478164998020038606860) (lf 1008889885857841176) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1581121) (lf 8265105225299742343240) (lf 1581121) (lf 1581121)) (lf 1990851) (lf 3539297))) (node (node (node (lf 1006706695) (lf 810737553727979550) (lf 1006706695) (lf 1006706695)) (node (lf 1044936279962468488) (lf 7084324430306089467934) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1044953874296242312) (lf 8560172030501967134728) (lf 1044953874296242312) (lf 1044953874296242312)) (lf 1957999)) (node (node (lf 2080497671) (lf 1008905279020490804) (lf 2080497671) (lf 2080497671)) (node (lf 1466419) (lf 8855301938875533361192) (lf 1466419) (lf 1466419)) (node (lf 122610110881991) (lf 135249997512726) (lf 122610110881991) (lf 122610110881991)) (lf 17248985309)) (node (node (lf 118207768879239) (lf 7895918115857467949080) (lf 118207768879239) (lf 118207768879239)) (node (lf 106115288604825) (lf 1008901980485681198) (lf 106115288604825) (lf 106115288604825)) (node (lf 6241820749) (lf 882796791798988838) (lf 6241820749) (lf 6241820749)) (lf 3375425)) (node (node (lf 8191210140077751713934) (lf 6346436651858344083484) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1613893) (lf 85221278613512) (lf 1613893) (lf 1613893)) (lf 16443613413) (lf 3408249))) (node (node (node (lf 13355835527) (lf 1080953531370700830) (lf 13355835527) (lf 13355835527)) (node (lf 59926403915789) (lf 7379508364282998194206) (lf 59926403915789) (lf 59926403915789)) (node (lf 100344827939109294114897932) (lf 81373255860236) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 62129856913489)) (node (node (lf 663567) (lf 1080969474624847936) (lf 663567) (lf 663567)) (node (lf 101716973740181) (lf 7895990184446622285868) (lf 101716973740181) (lf 101716973740181)) (node (lf 53332287348821) (lf 135251071254566) (lf 53332287348821) (lf 53332287348821)) (lf 3187075)) (node (node (lf 48932092846103) (lf 8264916047727113371672) (lf 48932092846103) (lf 48932092846103)) (node (lf 1400987) (lf 8265042163909842763828) (lf 1400987) (lf 1400987)) (node (lf 14967038111) (lf 1098986069003206724) (lf 14967038111) (lf 14967038111)) (lf 3342663)) (node (node (lf 95119098552453) (lf 8264916049926136627228) (lf 95119098552453) (lf 95119098552453)) (node (lf 98531217821732469624815622) (lf 13154607172) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 16577798375) (lf 878288798956634136)))) (node (node (node (node (lf 1204359) (lf 756694358065217564) (lf 1204359) (lf 1204359)) (node (lf 15503581351) (lf 8265006121918684200988) (lf 15503581351) (lf 15503581351)) (node (lf 57729796874309) (lf 891820488761327684) (lf 57729796874309) (lf 57729796874309)) (lf 132506789159081)) (node (node (lf 900812293645844612) (lf 94563100622883) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 131404458746023) (lf 8265105202209998159902) (lf 131404458746023) (lf 131404458746023)) (node (lf 7583965257) (lf 101164599672846) (lf 7583965257) (lf 7583965257)) (lf 1108019665060905138)) (node (node (lf 46732801187861) (lf 117660831105108) (lf 46732801187861) (lf 46732801187861)) (node (lf 16577405079) (lf 94563637755948) (lf 16577405079) (lf 16577405079)) (node (lf 119311441666201) (lf 118760544075846) (lf 119311441666201) (lf 119311441666201)) (lf 3522841)) (node (node (lf 972878684850667656) (lf 7896071238244798824472) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 4362592303) (lf 1008911876090396736) (lf 4362592303) (lf 4362592303)) (node (lf 1892581) (lf 140753058463824) (lf 1892581) (lf 1892581)) (lf 3359067))) (node (node (node (lf 4630683653) (lf 85767544659996) (lf 4630683653) (lf 4630683653)) (node (lf 92919941079177) (lf 8855446047466539712540) (lf 92919941079177) (lf 92919941079177)) (node (lf 110514274869385) (lf 108860778528776) (lf 110514274869385) (lf 110514274869385)) (lf 13429734148749317144620)) (node (node (lf 5167751181) (lf 963865983540813870) (lf 5167751181) (lf 5167751181)) (node (lf 7583834159) (lf 8264925063722461151272) (lf 7583834159) (lf 7583834159)) (node (lf 102762974726246480931749908) (lf 8560036929110215540756) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 7986815065)) (node (node (lf 47830836387863) (lf 702645109854011416) (lf 47830836387863) (lf 47830836387863)) (node (lf 4362543145) (lf 8855247898978539700270) (lf 4362543145) (lf 4362543145)) (node (lf 1810587) (lf 17181769832) (lf 1810587) (lf 1810587)) (lf 3211559)) (node (node (lf 990878240020267148) (lf 8855446045267516456984) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1153027620231151800) (lf 131948912214092) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 7852597349) (lf 3211625))) (node (node (node (lf 1543626759) (lf 878307491057238046) (lf 1543626759) (lf 1543626759)) (node (lf 11745468587) (lf 7895981169550786134046) (lf 11745468587) (lf 11745468587)) (node (lf 12175328511995280900106) (lf 7969885227341442498568) (lf 12175328511995280900106) (lf 12175328511995280900106)) (lf 13503521126143666995246)) (node (node (lf 10671480971) (lf 900825483422728227) (lf 10671480971) (lf 10671480971)) (node (lf 12148170899) (lf 1008898681950797864) (lf 12148170899) (lf 12148170899)) (node (lf 135804250415255) (lf 1153049058022850582) (lf 135804250415255) (lf 135804250415255)) (lf 16443613373)) (node (node (lf 14429642899) (lf 7084306412609045069848) (lf 14429642899) (lf 14429642899)) (node (lf 516123) (lf 1080959575597416494) (lf 516123) (lf 516123)) (node (lf 15101304989) (lf 1062940778772955174) (lf 15101304989) (lf 15101304989)) (lf 3522881)) (node (node (lf 417827) (lf 7379454319987958022172) (lf 417827) (lf 417827)) (node (lf 97926090784102505085681668) (lf 882790748645785614) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 16443547813) (lf 3187075))) (node (node (node (lf 1677795335) (lf 878296496611885096) (lf 1677795335) (lf 1677795335)) (node (lf 103915460010125) (lf 8855247890182446678046) (lf 103915460010125) (lf 103915460010125)) (node (lf 14966907023) (lf 101164465455116) (lf 14966907023) (lf 14966907023)) (lf 132507192107241)) (node (node (lf 663561) (lf 109956800512067) (lf 663561) (lf 663561)) (node (lf 101716973625493) (lf 7379508371979579588652) (lf 101716973625493) (lf 101716973625493)) (node (lf 6510288983) (lf 12348686392) (lf 6510288983) (lf 6510288983)) (lf 3449251)) (node (node (lf 48932092846089) (lf 7379481339386699038744) (lf 48932092846089) (lf 48932092846089)) (node (lf 4362575917) (lf 1080962874132234292) (lf 4362575917) (lf 4362575917)) (node (lf 12986944728738600517712) (lf 8781623064364780814404) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3457353)) (node (node (lf 99517413499013) (lf 7379481341585722294300) (lf 99517413499013) (lf 99517413499013)) (node (lf 118210990497927) (lf 14496235547) (lf 118210990497927) (lf 118210990497927)) (lf 16040911047) (lf 878297595049787416))))) (node (node (node (node (node (lf 548869) (lf 107212584878104) (lf 548869) (lf 548869)) (node (lf 8412526037914533249156) (lf 8855220867485170778140) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 44535120453701) (lf 16375832692) (lf 44535120453701) (lf 44535120453701)) (lf 1908841)) (node (node (lf 4899282953) (lf 92364614426664) (lf 4899282953) (lf 4899282953)) (node (lf 1062944631225090188) (lf 8265006123018195828766) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 130855441318030) (lf 135249326424076) (lf 130855441318030) (lf 130855441318030)) (lf 1153054011731837160)) (node (node (lf 12013707411) (lf 5637767235) (lf 12013707411) (lf 12013707411)) (node (lf 9002857885867424759972) (lf 8855247897879028072492) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6510288981) (lf 135252279214136) (lf 6510288981) (lf 6510288981)) (lf 3293449)) (node (node (lf 119307280507029) (lf 8855220865286147522584) (lf 119307280507029) (lf 119307280507029)) (node (lf 12953559221) (lf 8855446060660679245876) (lf 12953559221) (lf 12953559221)) (node (lf 141302345490649) (lf 1071965570347958342) (lf 141302345490649) (lf 141302345490649)) (lf 3457357))) (node (node (node (lf 1597579) (lf 783715955829489692) (lf 1597579) (lf 1597579)) (node (lf 3825541159) (lf 8265042150715703230492) (lf 3825541159) (lf 3825541159)) (node (lf 57730333810761) (lf 130852286480464) (lf 57730333810761) (lf 57730333810761)) (lf 1080992018976014504)) (node (node (lf 9597722763) (lf 1008913530458210348) (lf 9597722763) (lf 9597722763)) (node (lf 1071961176664260750) (lf 7084324435803647606824) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 16309215443) (lf 134149948997646) (lf 16309215443) (lf 16309215443)) (lf 16443547829)) (node (node (lf 86321931657349) (lf 1008923977362178134) (lf 86321931657349) (lf 86321931657349)) (node (lf 1107989974287270054) (lf 1008900880974118956) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 1008925627905540248) (lf 15570108496) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 3522845)) (node (node (lf 1302683) (lf 8265042148516679974936) (lf 1302683) (lf 1302683)) (node (lf 516127) (lf 109956800544840) (lf 516127) (lf 516127)) (lf 1925351) (lf 3318163))) (node (node (node (lf 13221568645) (lf 1080953531236483100) (lf 13221568645) (lf 13221568645)) (node (lf 101716168319113) (lf 7379454321087469649950) (lf 101716168319113) (lf 101716168319113)) (node (lf 119310502109321) (lf 135249057988616) (lf 119310502109321) (lf 119310502109321)) (lf 132507057873069)) (node (node (lf 85771370446980) (lf 1080959579020197934) (lf 85771370446980) (lf 85771370446980)) (node (lf 532525) (lf 8264952085320225423400) (lf 532525) (lf 532525)) (node (lf 65426915254295) (lf 140747421122580) (lf 65426915254295) (lf 65426915254295)) (lf 7852466233)) (node (node (lf 87421443301523) (lf 6198817661073102192664) (lf 87421443301523) (lf 87421443301523)) (node (lf 12416622745) (lf 8265006131814288850990) (lf 12416622745) (lf 12416622745)) (node (lf 1728667) (lf 135256305746036) (lf 1728667) (lf 1728667)) (lf 3309875)) (node (node (lf 10551960965571011592206) (lf 7084261378811794538524) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 581699) (lf 1080981565829988436) (lf 581699) (lf 581699)) (lf 7852564549) (lf 3244399))) (node (node (node (lf 4765048839) (lf 86867056287774) (lf 4765048839) (lf 4765048839)) (node (lf 15771984011) (lf 7379481342685233922078) (lf 15771984011) (lf 15771984011)) (node (lf 44535388872717) (lf 1071931485487497224) (lf 44535388872717) (lf 44535388872717)) (lf 16175194287)) (node (node (lf 11745353871) (lf 105558753960000) (lf 11745353871) (lf 11745353871)) (node (lf 31339638579237) (lf 8855401018067335692328) (lf 31339638579237) (lf 31339638579237)) (node (lf 9076798002144061571270) (lf 135250937036836) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 210014640652382)) (node (node (lf 7895918115861830975622) (lf 6420241640352802766872) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1548459) (lf 864790089602433076) (lf 1548459) (lf 1548459)) (node (lf 778327) (lf 8560181070686570725444) (lf 778327) (lf 778327)) (lf 3293509)) (node (node (lf 1351717) (lf 6420241642551826022428) (lf 1351717) (lf 1351717)) (node (lf 1026930679425286276) (lf 85222083919892) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 7047274567) (lf 3408255)))) (node (node (node (node (lf 77978150488493595035746308) (lf 963877532842246168) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88859811084653856798556166) (lf 7896017197248293535772) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 48933703852103) (lf 882795697320525860) (lf 48933703852103) (lf 48933703852103)) (lf 7047028777)) (node (node (lf 110512261111943) (lf 783720904101576748) (lf 110512261111943) (lf 110512261111943)) (node (lf 1433647) (lf 8855337962174994251806) (lf 1433647) (lf 1433647)) (node (lf 53331750395977) (lf 972854491232206860) (lf 53331750395977) (lf 53331750395977)) (lf 140753663525096)) (node (node (lf 46731190509587) (lf 123156241842252) (lf 46731190509587) (lf 46731190509587)) (node (lf 9002857885867424645268) (lf 7896071249239915102252) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 5973385241) (lf 118760409858116) (lf 5973385241) (lf 5973385241)) (lf 3211543)) (node (node (lf 119307280490633) (lf 810731501447970840) (lf 119307280490633) (lf 119307280490633)) (node (lf 12685058221) (lf 8265042170506912530496) (lf 12685058221) (lf 12685058221)) (node (lf 1153045214564942040) (lf 1153040265150922822) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3473749))) (node (node (node (lf 1089541) (lf 864780749122306076) (lf 1089541) (lf 1089541)) (node (lf 57728185999399) (lf 1008892084881031196) (lf 57728185999399) (lf 57728185999399)) (node (lf 99135754527527676485877828) (lf 78074452492296) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 15906726059)) (node (node (lf 13624270987) (lf 810743593928343587) (lf 13624270987) (lf 13624270987)) (node (lf 4362461229) (lf 8264916056523206393896) (lf 4362461229) (lf 4362461229)) (node (lf 48933972254741) (lf 9932767252) (lf 48933972254741) (lf 48933972254741)) (lf 974951)) (node (node (lf 6641530511650192507012) (lf 1080987063388209219) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1107989973884518550) (lf 8855446056262632734764) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 761931) (lf 16509747280) (lf 761931) (lf 761931)) (lf 3490079)) (node (node (lf 10478020865789331144716) (lf 1008889885857775640) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1564847) (lf 963880277192114248) (lf 1564847) (lf 1564847)) (lf 1990891) (lf 3473761))) (node (node (node (lf 11074183301) (lf 774708756708950046) (lf 11074183301) (lf 11074183301)) (node (lf 828755251310133384) (lf 8855193846986918133790) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 972888033719779464) (lf 7305793433487435923464) (lf 972888033719779464) (lf 972888033719779464)) (lf 16175177901)) (node (node (lf 94568470126724) (lf 900818886352986164) (lf 94568470126724) (lf 94568470126724)) (node (lf 7583834153) (lf 864783493069537320) (lf 7583834153) (lf 7583834153)) (node (lf 103367511432038939215151126) (lf 108861718052886) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 1693418338057388088)) (node (node (lf 10671562903) (lf 7084261376612771282968) (lf 10671562903) (lf 10671562903)) (node (lf 106115288703145) (lf 8855337970971087274030) (lf 106115288703145) (lf 106115288703145)) (node (lf 6510321749) (lf 7305793448880598712356) (lf 6510321749) (lf 6510321749)) (lf 3359035)) (node (node (lf 999886538786652302) (lf 7895918118056491204636) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1630403) (lf 738675560167014408) (lf 1630403) (lf 1630403)) (lf 16443580645) (lf 3482023))) (node (node (node (lf 13355786375) (lf 1008895937332641822) (lf 13355786375) (lf 13355786375)) (node (lf 3020201997) (lf 8264925058224903012382) (lf 3020201997) (lf 3020201997)) (node (lf 100344827885064449117683724) (lf 1153040260990173192) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 1974385)) (node (node (lf 5435940877) (lf 1008911880586788928) (lf 5435940877) (lf 5435940877)) (node (lf 93091568025198314593337364) (lf 7379481350381815316524) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9076798002144061472918) (lf 11140726822) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 17248952513)) (node (node (lf 48929945346069) (lf 774702703892070424) (lf 48929945346069) (lf 48929945346069)) (node (lf 1564827) (lf 8855301945472603127860) (lf 1564827) (lf 1564827)) (node (lf 1843423) (lf 1044942872669454404) (lf 1843423) (lf 1843423)) (lf 3227975)) (node (node (lf 88255274414891845003001860) (lf 774704902915325980) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12027736550504451858498) (lf 11141341222) (lf 12027736550504451858498) (lf 12027736550504451858498)) (lf 7986798663) (lf 734172511369134104)))) (node (node (node (node (lf 1335429) (lf 734173611149213724) (lf 1335429) (lf 1335429)) (node (lf 11342766215) (lf 864776895462899740) (lf 11342766215) (lf 11342766215)) (node (lf 48933166964745) (lf 91269867634726) (lf 48933166964745) (lf 48933166964745)) (lf 128108608430249)) (node (node (lf 110512261243017) (lf 864785697394393132) (lf 110512261243017) (lf 110512261243017)) (node (lf 96218744414351) (lf 1080950779504328734) (lf 96218744414351) (lf 96218744414351)) (node (lf 6510223437) (lf 140746884251660) (lf 6510223437) (lf 6510223437)) (lf 16577880275)) (node (node (lf 46732801155093) (lf 131948912148547) (lf 46732801155093) (lf 46732801155093)) (node (lf 12819308695) (lf 900814489111822380) (lf 12819308695) (lf 12819308695)) (node (lf 5973286937) (lf 135253084520516) (lf 5973286937) (lf 5973286937)) (lf 3408153)) (node (node (lf 972861642219094152) (lf 7379562404179991855128) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1548461) (lf 1008911876090331200) (lf 1548461) (lf 1548461)) (node (lf 876645) (lf 1098997064119550032) (lf 876645) (lf 876645)) (lf 3408215))) (node (node (node (lf 2483134469) (lf 900827138327379996) (lf 2483134469) (lf 2483134469)) (node (lf 57728185999397) (lf 1080949679992766492) (lf 57728185999397) (lf 57728185999397)) (node (lf 99135754527527676485861384) (lf 91268592222216) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 1941613)) (node (node (lf 1946263557) (lf 864786790463569966) (lf 1946263557) (lf 1946263557)) (node (lf 385065) (lf 783718699239850024) (lf 385065) (lf 385065)) (node (lf 102762089264516544363790356) (lf 17181081620) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 135805928259798)) (node (node (lf 810733704834072708) (lf 6641530511643681980440) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 31339638497305) (lf 810743596075876398) (lf 31339638497305) (lf 31339638497305)) (node (lf 1827037) (lf 135254426697816) (lf 1827037) (lf 1827037)) (lf 3309861)) (node (node (lf 103914386137229) (lf 1080947480969510936) (lf 103914386137229) (lf 103914386137229)) (node (lf 1441187619047702584) (lf 8855446071655795523656) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 1990819) (lf 3162467))) (node (node (node (lf 1543577607) (lf 878300893987373086) (lf 1543577607) (lf 1543577607)) (node (lf 1044936279962452104) (lf 7379472335485979164702) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 1663051) (lf 9002893888271801679880) (lf 1663051) (lf 1663051)) (lf 7584211051)) (node (node (lf 3154370575) (lf 1008913530995081268) (lf 3154370575) (lf 3154370575)) (node (lf 3557187603) (lf 8265042157312772997160) (lf 3557187603) (lf 3557187603)) (node (lf 135804653084887) (lf 17181098006) (lf 135804653084887) (lf 135804653084887)) (lf 17248919773)) (node (node (lf 14429659287) (lf 8264852997332330070040) (lf 14429659287) (lf 14429659287)) (node (lf 864792845361676440) (lf 1080959575597350958) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 6241820701) (lf 7969876236634862157862) (lf 6241820701) (lf 6241820701)) (lf 3408193)) (node (node (lf 303139) (lf 6420223628153316507676) (lf 303139) (lf 303139)) (node (lf 46734412161093) (lf 140747891343368) (lf 46734412161093) (lf 46734412161093)) (lf 15906676933) (lf 3424633))) (node (node (node (lf 13355901063) (lf 1080950779504255006) (lf 13355901063) (lf 13355901063)) (node (lf 95119232770189) (lf 810734799445983262) (lf 95119232770189) (lf 95119232770189)) (node (lf 16040681671) (lf 1153002877862707212) (lf 16040681671) (lf 16040681671)) (lf 7584211049)) (node (node (lf 106505) (lf 1080969471201927232) (lf 106505) (lf 106505)) (node (lf 134702322573477) (lf 8264925065921484406828) (lf 134702322573477) (lf 134702322573477)) (node (lf 48934106603593) (lf 17181229094) (lf 48934106603593) (lf 48934106603593)) (lf 3260675)) (node (node (lf 31337759285257) (lf 8855211858086892765208) (lf 31337759285257) (lf 31337759285257)) (node (lf 855787295240175770) (lf 98961684267060) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1826975) (lf 140750642348100) (lf 1826975) (lf 1826975)) (lf 3375433)) (node (node (lf 125905692598437) (lf 8855211860285916020764) (lf 125905692598437) (lf 125905692598437)) (node (lf 12027736550504384708614) (lf 13288128539) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 15638257863) (lf 774708756306296856)))) (node (node (node (node (lf 1335431) (lf 878294296783290396) (lf 1335431) (lf 1335431)) (node (lf 8486285992611741450374) (lf 8855301932278463594524) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 44535120437257) (lf 107762542051396) (lf 44535120437257) (lf 44535120437257)) (lf 1080992019110461640)) (node (node (lf 7379454317793297612932) (lf 107213927055404) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 131403384938639) (lf 8855401012569777553438) (lf 131403384938639) (lf 131403384938639)) (node (lf 7584096337) (lf 108861181181966) (lf 7584096337) (lf 7584096337)) (lf 2007157)) (node (node (lf 83417800140907063963435012) (lf 123151745450051) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12013854871) (lf 963864884029259820) (lf 12013854871) (lf 12013854871)) (node (lf 123709622395033) (lf 127556637229126) (lf 123709622395033) (lf 123709622395033)) (lf 3375389)) (node (node (lf 972878684850651272) (lf 8265006119719660945432) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 4362592287) (lf 1080969471202066496) (lf 4362592287) (lf 4362592287)) (node (lf 1925349) (lf 1071986461069115472) (lf 1925349) (lf 1925349)) (lf 3391835))) (node (node (node (lf 4630814725) (lf 963859940924637212) (lf 4630814725) (lf 4630814725)) (node (lf 128104447402149) (lf 6346436652957855711262) (lf 128104447402149) (lf 128104447402149)) (node (lf 128107668906183) (lf 9127460872) (lf 128107668906183) (lf 128107668906183)) (lf 110016382146554406048989228)) (node (node (lf 42334217805837) (lf 963877534318641198) (lf 42334217805837) (lf 42334217805837)) (node (lf 925743) (lf 8855220874082240544808) (lf 925743) (lf 925743)) (node (lf 102762974726248130400518164) (lf 9002758786880050085908) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 7986815033)) (node (node (lf 10256777031044749778962) (lf 702645110390882328) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 4362543129) (lf 7379562416274619760686) (lf 4362543129) (lf 4362543129)) (node (lf 1827027) (lf 135255768875116) (lf 1827027) (lf 1827027)) (lf 3309863)) (node (node (lf 990895282651873428) (lf 6198817663272125448220) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 140750441922748) (lf 1008923970718318668) (lf 140750441922748) (lf 140750441922748)) (lf 7047258181) (lf 3309929))) (node (node (node (lf 2617368583) (lf 900806791725080606) (lf 2617368583) (lf 2617368583)) (node (lf 11611234443) (lf 8264916051025648255006) (lf 11611234443) (lf 11611234443)) (node (lf 1925323) (lf 8560181037701221892104) (lf 1925323) (lf 1925323)) (lf 16175194347)) (node (node (lf 11745222795) (lf 900825483422752832) (lf 11745222795) (lf 11745222795)) (node (lf 16308936883) (lf 1080956277062467624) (lf 16308936883) (lf 16308936883)) (node (lf 135804116164807) (lf 101166076067876) (lf 135804116164807) (lf 135804116164807)) (lf 140753864851644)) (node (node (lf 10671546503) (lf 7379454317788934766616) (lf 10671546503) (lf 10671546503)) (node (lf 417835) (lf 8265105211006091182126) (lf 417835) (lf 417835)) (node (lf 1810589) (lf 1153029269094957112) (lf 1810589) (lf 1810589)) (lf 3547567)) (node (node (lf 1351843) (lf 756690504405811228) (lf 1351843) (lf 1351843)) (node (lf 97926681079912863791333380) (lf 891797947900542990) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 15369543845) (lf 3219847))) (node (node (node (lf 4899020807) (lf 783718705078321192) (lf 4899020807) (lf 4899020807)) (node (lf 130304812884133) (lf 7379562407478526738462) (lf 130304812884133) (lf 130304812884133)) (node (lf 16040648847) (lf 107761535320076) (lf 16040648847) (lf 16040648847)) (lf 141303419363565)) (node (node (lf 1204243) (lf 109964249694280) (lf 1204243) (lf 1204243)) (node (lf 134702591025317) (lf 810742496027377708) (lf 134702591025317) (lf 134702591025317)) (node (lf 53332287348761) (lf 118759604551736) (lf 53332287348761) (lf 53332287348761)) (lf 3547567)) (node (node (lf 10330573011789929414664) (lf 783709903146827800) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 4362575901) (lf 1008905279020630068) (lf 4362575901) (lf 4362575901)) (node (lf 1585320401457348696) (lf 1153040265016705092) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3293515)) (node (node (lf 125906229502117) (lf 783712102170083356) (lf 125906229502117) (lf 125906229502117)) (node (lf 15503909063) (lf 14496784472) (lf 15503909063) (lf 15503909063)) (lf 16040911015) (lf 864774695835664408))))) (node (node (node (node (node (lf 155655) (lf 83568521404440) (lf 155655) (lf 155655)) (node (lf 8412526040113556504708) (lf 7084360458003596869660) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 48933166964805) (lf 16510050422) (lf 48933166964805) (lf 48933166964805)) (lf 7584161865)) (node (node (lf 79791760605869319544422404) (lf 963877533915988008) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1062952877763674252) (lf 8855301933377975222302) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 130856783528078) (lf 17181016076) (lf 130856783528078) (lf 130856783528078)) (lf 132507124990184)) (node (node (lf 7748434236364146507923) (lf 13086916684) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9002857885867424759956) (lf 7379562415175108132908) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 53332287332377) (lf 17181376568) (lf 53332287332377) (lf 53332287332377)) (lf 3326217)) (node (node (lf 101715094462601) (lf 7084360455804573614104) (lf 101715094462601) (lf 101715094462601)) (node (lf 12953559213) (lf 900825483691229248) (lf 12953559213) (lf 12953559213)) (node (lf 141302345474265) (lf 1098987168514834502) (lf 141302345474265) (lf 141302345474265)) (lf 3375445))) (node (node (node (lf 1335443) (lf 783712101566103580) (lf 1335443) (lf 1335443)) (node (lf 2751782921) (lf 8855337961075482624028) (lf 2751782921) (lf 2751782921)) (node (lf 48933703852041) (lf 17181139024) (lf 48933703852041) (lf 48933703852041)) (lf 7449976939)) (node (node (lf 11476770955) (lf 1080958479508570156) (lf 11476770955) (lf 11476770955)) (node (lf 1071961176664227982) (lf 774711499985092648) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14430134419) (lf 135249460641806) (lf 14430134419) (lf 14430134419)) (lf 134706416615604)) (node (node (lf 99516339658901) (lf 1080981571400237142) (lf 99516339658901) (lf 99516339658901)) (node (lf 1107989974287270038) (lf 1080958476085788716) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 123159866572952) (lf 15838576720) (lf 123159866572952) (lf 123159866572952)) (lf 3359007)) (node (node (lf 1269907) (lf 8855337958876459368472) (lf 1269907) (lf 1269907)) (node (lf 1581247) (lf 963880277192048712) (lf 1581247) (lf 1581247)) (lf 1990887) (lf 3375457))) (node (node (node (lf 10000375941) (lf 1080949679992627228) (lf 10000375941) (lf 10000375941)) (node (lf 128105521160357) (lf 756691603917439006) (lf 128105521160357) (lf 128105521160357)) (node (lf 128106595131529) (lf 17180983304) (lf 128106595131529) (lf 128106595131529)) (lf 15906726061)) (node (node (lf 94567463469188) (lf 864790095440904244) (lf 94567463469188) (lf 94567463469188)) (node (lf 7583834157) (lf 8855247895680004816936) (lf 7583834157) (lf 7583834157)) (node (lf 65426780905495) (lf 9076770943156391444500) (lf 65426780905495) (lf 65426780905495)) (lf 7047159865)) (node (node (lf 10268893331) (lf 6346391613663047041048) (lf 10268893331) (lf 10268893331)) (node (lf 12953526441) (lf 8855301942174068244526) (lf 12953526441) (lf 12953526441)) (node (lf 1663131) (lf 17181868148) (lf 1663131) (lf 1663131)) (lf 3375413)) (node (node (lf 10551960982613777399830) (lf 7379409283991684235292) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 614467) (lf 1080987063388209236) (lf 614467) (lf 614467)) (lf 7852564517) (lf 3285391))) (node (node (node (lf 9597689991) (lf 107212987596830) (lf 9597689991) (lf 9597689991)) (node (lf 8633859947400709554314) (lf 783713201681711134) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 59928820162573) (lf 1098953083654373384) (lf 59928820162573) (lf 59928820162573)) (lf 16040943791)) (node (node (lf 783713206178758790) (lf 107215269298240) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 31339638464533) (lf 8855446054063609479208) (lf 31339638464533) (lf 31339638464533)) (node (lf 8191327264458147414166) (lf 17181212708) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 210014640521278)) (node (node (lf 1253401) (lf 6641602569237720039448) (lf 1253401) (lf 1253401)) (node (lf 1548443) (lf 864790090139303988) (lf 1548443) (lf 1548443)) (node (lf 6376054815) (lf 9002902928456405270596) (lf 6376054815) (lf 6376054815)) (lf 3342661)) (node (node (lf 29140078370853) (lf 6641602571436743295004) (lf 29140078370853) (lf 29140078370853)) (node (lf 1026930679425286276) (lf 1044920335634071572) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 7047274535) (lf 3441023)))) (node (node (node (node (lf 1106053) (lf 1008889885857701912) (lf 1106053) (lf 1106053)) (node (lf 10847144904496058220550) (lf 8264952078723155656732) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 57729796874311) (lf 1044925283906158628) (lf 57729796874311) (lf 57729796874311)) (lf 108807456308923179341512744)) (node (node (lf 92919001325701) (lf 878297596391964716) (lf 92919001325701) (lf 92919001325701)) (node (lf 3154436111) (lf 86867056361502) (lf 3154436111) (lf 3154436111)) (node (lf 62127843418185) (lf 1044912086343876620) (lf 62127843418185) (lf 62127843418185)) (lf 16577896691)) (node (node (lf 46732801122323) (lf 123151745384515) (lf 46732801122323) (lf 46732801122323)) (node (lf 12416606375) (lf 8265006130714777223212) (lf 12416606375) (lf 12416606375)) (node (lf 6510288969) (lf 127556503011396) (lf 6510288969) (lf 6510288969)) (lf 3277079)) (node (node (lf 119309428007061) (lf 7896017195049270280216) (lf 119309428007061) (lf 119309428007061)) (node (lf 12685058205) (lf 8855337980866691924032) (lf 12685058205) (lf 12685058205)) (node (lf 140752589668572) (lf 1044953867785797712) (lf 140752589668572) (lf 140752589668572)) (lf 3490133))) (node (node (node (lf 1409359877) (lf 864776894858919964) (lf 1409359877) (lf 1409359877)) (node (lf 3825541157) (lf 1080949679992700956) (lf 3825541157) (lf 3825541157)) (node (lf 99135164195684672269221896) (lf 1153002877594271752) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 16040943819)) (node (node (lf 7453250302387237781643) (lf 810743601377476654) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 385069) (lf 8855211866882985787432) (lf 385069) (lf 385069)) (node (lf 64327403610133) (lf 118757188632596) (lf 64327403610133) (lf 64327403610133)) (lf 974935)) (node (node (lf 702645114753925252) (lf 1080987068958376032) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 1515577) (lf 7084360467899201519662) (lf 1515577) (lf 1515577)) (node (lf 778323) (lf 2097232) (lf 778323) (lf 778323)) (lf 3522847)) (node (node (lf 10478164980977407000588) (lf 1080947480969445400) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1564831) (lf 1008916274136907848) (lf 1564831) (lf 1564831)) (lf 1925315) (lf 3490145))) (node (node (node (lf 13221666949) (lf 774706001822973982) (lf 13221666949) (lf 13221666949)) (node (lf 1044936279962468516) (lf 6420241643651337650206) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1044945627757707400) (lf 882780299124572168) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 15906676909)) (node (node (lf 1171471) (lf 98961684193332) (lf 1171471) (lf 1171471)) (node (lf 925737) (lf 7896071247040891846696) (lf 925737) (lf 925737)) (node (lf 103367511432038389123694614) (lf 10066984982) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 1693417238545760312)) (node (node (lf 118208171548823) (lf 711652309108768792) (lf 118208171548823) (lf 118208171548823)) (node (lf 106115288703129) (lf 95663149383726) (lf 106115288703129) (lf 106115288703129)) (node (lf 6510321741) (lf 7969876235535350530084) (lf 6510321741) (lf 6510321741)) (lf 3506491)) (node (node (lf 999903581552459926) (lf 8264852999531353325596) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1663171) (lf 747682759421771784) (lf 1663171) (lf 1663171)) (lf 15638241477) (lf 3252619))) (node (node (node (lf 10134610055) (lf 1008893184392585246) (lf 10134610055) (lf 10134610055)) (node (lf 7315234853) (lf 8855220868584682405918) (lf 7315234853) (lf 7315234853)) (node (lf 100344827939109294114947084) (lf 1153049057083326472) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 62129856946281)) (node (node (lf 122889) (lf 1008911876090257472) (lf 122889) (lf 122889)) (node (lf 93091568025198314593222676) (lf 783720898263105580) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 9076798001593970114710) (lf 127554489745446) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 17248821441)) (node (node (lf 31337759301641) (lf 774702704428941336) (lf 31337759301641) (lf 31337759301641)) (node (lf 1466539) (lf 900818886621462580) (lf 1466539) (lf 1466539)) (node (lf 15101321375) (lf 1062957271447371844) (lf 15101321375) (lf 15101321375)) (lf 3260743)) (node (node (lf 88255274414894044026257412) (lf 774704903452196892) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12027664485213765386246) (lf 12349300792) (lf 12027664485213765386246) (lf 12027664485213765386246)) (lf 6912794663) (lf 702645109250031640)))) (node (node (node (node (lf 1597573) (lf 711654507528044572) (lf 1597573) (lf 1597573)) (node (lf 15503532199) (lf 864776895999770652) (lf 15503532199) (lf 15503532199)) (node (lf 57729259986953) (lf 1071947981182058534) (lf 57729259986953) (lf 57729259986953)) (lf 132506789388457)) (node (node (lf 756688309476966532) (lf 878307491996762156) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 131403384971431) (lf 1008893184392724510) (lf 131403384971431) (lf 131403384971431)) (node (lf 7583965261) (lf 90169483231246) (lf 7583965261) (lf 7583965261)) (lf 16577880243)) (node (node (lf 29139004465157) (lf 131954482479180) (lf 29139004465157) (lf 29139004465157)) (node (lf 12416508055) (lf 8265042159511796252716) (lf 12416508055) (lf 12416508055)) (node (lf 123709622509769) (lf 17181474884) (lf 123709622509769) (lf 123709622509769)) (lf 3424537)) (node (node (lf 972878684850667668) (lf 864774696439644184) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1548445) (lf 1080969471202000960) (lf 1548445) (lf 1548445)) (node (lf 876611) (lf 140751984590928) (lf 876611) (lf 876611)) (lf 3424599))) (node (node (node (lf 4630618117) (lf 85767007789084) (lf 4630618117) (lf 4630618117)) (node (lf 7046897705) (lf 8265105201110486532124) (lf 7046897705) (lf 7046897705)) (node (lf 119310502125765) (lf 101164197019656) (lf 119310502125765) (lf 119310502125765)) (lf 62129722466349)) (node (node (lf 3020136461) (lf 878307492130979886) (lf 3020136461) (lf 3020136461)) (node (lf 7583686697) (lf 783718699776720936) (lf 7583686697) (lf 7583686697)) (node (lf 102762974726248130400632852) (lf 8560027921910960783380) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 7986913385)) (node (node (lf 810733705035423876) (lf 7084252369413516525592) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 3825639465) (lf 7896017207143898185774) (lf 3825639465) (lf 3825639465)) (node (lf 1810643) (lf 17181638744) (lf 1810643) (lf 1810643)) (lf 3326245)) (node (node (lf 121506572181645) (lf 8265105198911463276568) (lf 121506572181645) (lf 121506572181645)) (node (lf 106115624304824) (lf 117653516222540) (lf 106115624304824) (lf 106115624304824)) (lf 8929278100447367282850) (lf 3309923))) (node (node (node (lf 2617319431) (lf 864780749256523806) (lf 2617319431) (lf 2617319431)) (node (lf 3154485291) (lf 774706002426953758) (lf 3154485291) (lf 3154485291)) (node (lf 7181279307) (lf 1153029265873731592) (lf 7181279307) (lf 7181279307)) (lf 7584210991)) (node (node (lf 25840603750407) (lf 1080962874132160564) (lf 25840603750407) (lf 25840603750407)) (node (lf 11289920812058490978322) (lf 8855337967672552390696) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 135804250415303) (lf 7305658333195195957270) (lf 135804250415303) (lf 135804250415303)) (lf 17248919741)) (node (node (lf 10671546515) (lf 8855148807692109463576) (lf 10671546515) (lf 10671546515)) (node (lf 516157) (lf 963865983540953134) (lf 516157) (lf 516157)) (node (lf 6241755165) (lf 891803991053746214) (lf 6241755165) (lf 6241755165)) (lf 3440961)) (node (node (lf 319523) (lf 6641584557038233780252) (lf 319523) (lf 319523)) (node (lf 55531042086981) (lf 10403020812) (lf 55531042086981) (lf 55531042086981)) (lf 15906676901) (lf 3449251))) (node (node (node (lf 13356032135) (lf 1080971123556745246) (lf 13356032135) (lf 13356032135)) (node (lf 130303739125925) (lf 810734799982854174) (lf 130303739125925) (lf 130303739125925)) (node (lf 13624729743) (lf 90169349013516) (lf 13624729743) (lf 13624729743)) (lf 7584194665)) (node (node (lf 5435924489) (lf 109956263641155) (lf 5435924489) (lf 5435924489)) (node (lf 103916265447589) (lf 8855220876281263800364) (lf 103916265447589) (lf 103916265447589)) (node (lf 5973401685) (lf 107764488110136) (lf 5973401685) (lf 5973401685)) (lf 3293443)) (node (node (lf 48929945329673) (lf 6641611576436974796824) (lf 48929945329673) (lf 48929945329673)) (node (lf 1548349) (lf 963869282075770932) (lf 1548349) (lf 1548349)) (node (lf 1843297) (lf 8560262135479863541828) (lf 1843297) (lf 1843297)) (lf 3408201)) (node (node (lf 99517145063557) (lf 6641611578635998052380) (lf 99517145063557) (lf 99517145063557)) (node (lf 14430052551) (lf 13288824902) (lf 14430052551) (lf 14430052551)) (lf 15638257831) (lf 878296495538143256)))) (node (node (node (node (lf 1597575) (lf 774708756574732316) (lf 1597575) (lf 1597575)) (node (lf 1384489) (lf 900805692481929244) (lf 1384489) (lf 1384489)) (node (lf 57730333745221) (lf 972885282054144068) (lf 57730333745221) (lf 57730333745221)) (lf 1080992019110461608)) (node (node (lf 900812294652502150) (lf 94563637682220) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 855780147877691534) (lf 8855446048566051340318) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1728595) (lf 9530114062) (lf 1728595) (lf 1728595)) (lf 7852564565)) (node (node (lf 86321931657363) (lf 123158389325908) (lf 86321931657363) (lf 86321931657363)) (node (lf 16577355943) (lf 1008900880974053420) (lf 16577355943) (lf 16577355943)) (node (lf 123159866687688) (lf 135253218738246) (lf 123159866687688) (lf 123159866687688)) (lf 3391773)) (node (node (lf 237595) (lf 8855301930079440338968) (lf 237595) (lf 237595)) (node (lf 532543) (lf 8265105220901695832128) (lf 532543) (lf 532543)) (node (lf 1990885) (lf 1099008059235991632) (lf 1990885) (lf 1990885)) (lf 3440987))) (node (node (node (lf 9463472261) (lf 963856087936163868) (lf 9463472261) (lf 9463472261)) (node (lf 101716168335497) (lf 6420223629252828135454) (lf 101716168335497) (lf 101716168335497)) (node (lf 119310502125705) (lf 118756383326216) (lf 119310502125705) (lf 119310502125705)) (lf 13429734148749316948012)) (node (node (lf 95118293049483) (lf 1008901984982138926) (lf 95118293049483) (lf 95118293049483)) (node (lf 4362444841) (lf 7084360464600666636328) (lf 4362444841) (lf 4362444841)) (node (lf 1761367) (lf 8781478922788425629716) (lf 1761367) (lf 1761367)) (lf 7986683961)) (node (node (lf 10256777027746147745798) (lf 7895909108658213191704) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 3825541145) (lf 864786791067549742) (lf 3825541145) (lf 3825541145)) (node (lf 1827019) (lf 17181802604) (lf 1827019) (lf 1827019)) (lf 3326247)) (node (node (lf 990895282651873420) (lf 6346391615862070296604) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 140750441922744) (lf 1080981565829988428) (lf 140750441922744) (lf 140750441922744)) (lf 7047258149) (lf 3195245))) (node (node (node (lf 4764852231) (lf 900827138461597726) (lf 4764852231) (lf 4764852231)) (node (lf 15772000427) (lf 8855211861385427648542) (lf 15772000427) (lf 15772000427)) (node (lf 1663115) (lf 9002902895471056437256) (lf 1663115) (lf 1663115)) (lf 132507192090799)) (node (node (lf 96217938911367) (lf 900827140743299136) (lf 96217938911367) (lf 96217938911367)) (node (lf 1466515) (lf 1008898681950863400) (lf 1466515) (lf 1466515)) (node (lf 118211661586583) (lf 11006509092) (lf 118211661586583) (lf 118211661586583)) (lf 140753864720572)) (node (node (lf 118208171532423) (lf 756688305382555672) (lf 118208171532423) (lf 118208171532423)) (node (lf 11584834534455200006170) (lf 8855401021365870575662) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 6510338135) (lf 1062950674377605176) (lf 6510338135) (lf 6510338135)) (lf 3178821)) (node (node (lf 1368227) (lf 756690504942682140) (lf 1368227) (lf 1368227)) (node (lf 97926681115941660810297348) (lf 85221681266702) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 1892455) (lf 3416479))) (node (node (node (lf 1677795333) (lf 878300894658461736) (lf 1677795333) (lf 1677795333)) (node (lf 130303739076749) (lf 864777994974527518) (lf 130303739076749) (lf 130303739076749)) (node (lf 16040845455) (lf 9395896332) (lf 16040845455) (lf 16040845455)) (lf 141303419363561)) (node (node (lf 1543675923) (lf 963880284506996808) (lf 1543675923) (lf 1543675923)) (node (lf 134702591025301) (lf 810742496564248620) (lf 134702591025301) (lf 134702591025301)) (node (lf 5973401673) (lf 127555697705016) (lf 5973401673) (lf 5973401673)) (lf 3383707)) (node (node (lf 10330573028832560988180) (lf 783709903683698712) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 4094074925) (lf 1080962874132299828) (lf 4094074925) (lf 4094074925)) (node (lf 1585320401457348688) (lf 1153049061109858372) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3375437)) (node (node (lf 125905692565637) (lf 783712102706954268) (lf 125905692565637) (lf 125905692565637)) (node (lf 14430036103) (lf 15570526312) (lf 14430036103) (lf 14430036103)) (lf 16577781959) (lf 878307490654584856))))) (node (node (node (node (node (lf 548871) (lf 107212584943640) (lf 548871) (lf 548871)) (node (lf 1368103) (lf 7379508363183486566428) (lf 1368103) (lf 1368103)) (node (lf 57729259987013) (lf 2097307) (lf 57729259987013) (lf 57729259987013)) (lf 7584161833)) (node (node (lf 92919001325703) (lf 1008898681950724136) (lf 92919001325703) (lf 92919001325703)) (node (lf 8707709974640019669132) (lf 900806791993557022) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130856783495310) (lf 747674509326467084) (lf 130856783495310) (lf 130856783495310)) (lf 140753663541484)) (node (node (lf 1220629) (lf 117653516156995) (lf 1220629) (lf 1220629)) (node (lf 9002839869819446395028) (lf 864785691555921964) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 5973385289) (lf 108864805060676) (lf 5973385289) (lf 5973385289)) (lf 3195157)) (node (node (lf 119307280507017) (lf 7379508360984463310872) (lf 119307280507017) (lf 119307280507017)) (node (lf 12953559197) (lf 900825484228100160) (lf 12953559197) (lf 12953559197)) (node (lf 1153045214564942040) (lf 140750776565830) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3391829))) (node (node (node (lf 1597587) (lf 878297595318222876) (lf 1597587) (lf 1597587)) (node (lf 7046766631) (lf 85767544733724) (lf 7046766631) (lf 7046766631)) (node (lf 57729796874249) (lf 76974940848136) (lf 57729796874249) (lf 57729796874249)) (lf 7449960523)) (node (node (lf 13624254603) (lf 1080958476085649452) (lf 13624254603) (lf 13624254603)) (node (lf 8781505959233624260750) (lf 774711500521963560) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1089988771729391762) (lf 101165002326036) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 2023543)) (node (node (lf 99516071190661) (lf 1080987063388209187) (lf 99516071190661) (lf 99516071190661)) (node (lf 1107986675349635222) (lf 8265105209906579554348) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 778333) (lf 15972810832) (lf 778333) (lf 778333)) (lf 3408159)) (node (node (lf 1269899) (lf 83568521478168) (lf 1269899) (lf 1269899)) (node (lf 12953575599) (lf 1008916274136842312) (lf 12953575599) (lf 12953575599)) (lf 1892547) (lf 3408225))) (node (node (node (lf 11074117765) (lf 1080971123422527516) (lf 11074117765) (lf 11074117765)) (node (lf 128104447385737) (lf 7895963155152276619294) (lf 128104447385737) (lf 128104447385737)) (node (lf 128107668906121) (lf 7305658325498614562824) (lf 128107668906121) (lf 128107668906121)) (lf 16175177957)) (node (node (lf 94568470126730) (lf 864790088998453300) (lf 94568470126730) (lf 94568470126730)) (node (lf 925741) (lf 7379562412976084877352) (lf 925741) (lf 925741)) (node (lf 103367511432038939215151174) (lf 1153049057888632852) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 1693418338862825560)) (node (node (lf 118207768879251) (lf 6420178589958019465240) (lf 118207768879251) (lf 118207768879251)) (node (lf 12953526425) (lf 900815588086579246) (lf 12953526425) (lf 12953526425)) (node (lf 999920077649821850) (lf 17181884534) (lf 999920077649821850) (lf 999920077649821850)) (lf 3391797)) (node (node (lf 10551960982613777399822) (lf 711654508132024348) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 680003) (lf 8855446079352376918102) (lf 680003) (lf 680003)) (lf 6778560549) (lf 3309935))) (node (node (node (lf 10134560903) (lf 963857187447791646) (lf 10134560903) (lf 10134560903)) (node (lf 1417261) (lf 783713202218582046) (lf 1417261) (lf 1417261)) (node (lf 59928551661581) (lf 140746615816200) (lf 59928551661581) (lf 59928551661581)) (lf 16040911023)) (node (node (lf 1006739465) (lf 963875879145463872) (lf 1006739465) (lf 1006739465)) (node (lf 64325255864357) (lf 6641611587432091074604) (lf 64325255864357) (lf 64325255864357)) (node (lf 9076798002144061571222) (lf 101166210285606) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 210014103650366)) (node (node (lf 13745439023113) (lf 7084324427007554584600) (lf 13745439023113) (lf 13745439023113)) (node (lf 1564851) (lf 7896071253637961613364) (lf 1564851) (lf 1564851)) (node (lf 778271) (lf 1153030369411907652) (lf 778271) (lf 778271)) (lf 3162439)) (node (node (lf 88255274414894044227608610) (lf 7084324429206577840156) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 125357547602052) (lf 85222218137622) (lf 125357547602052) (lf 125357547602052)) (lf 7449927751) (lf 3506559)))) (node (node (node (node (lf 1138821) (lf 1008913529116033048) (lf 1138821) (lf 1138821)) (node (lf 11745435815) (lf 8855247889082935050268) (lf 11745435815) (lf 11745435815)) (node (lf 44535120453641) (lf 140748495478820) (lf 44535120453641) (lf 44535120453641)) (lf 132506789404873)) (node (node (lf 110511187370117) (lf 810742501865848876) (lf 110511187370117) (lf 110511187370117)) (node (lf 7449468967) (lf 963857187447865374) (lf 7449468967) (lf 7449468967)) (node (lf 5436448841) (lf 1062926485121794060) (lf 5436448841) (lf 5436448841)) (lf 16443662547)) (node (node (lf 29139004497941) (lf 123158389325900) (lf 29139004497941) (lf 29139004497941)) (node (lf 12416606359) (lf 8855301941074556616748) (lf 12416606359) (lf 12416606359)) (node (lf 53332287234073) (lf 129755526299716) (lf 53332287234073) (lf 53332287234073)) (lf 3293463)) (node (node (lf 119309428007049) (lf 8264952076524132401176) (lf 119309428007049) (lf 119309428007049)) (node (lf 1548469) (lf 105558754033728) (lf 1548469) (lf 1548469)) (node (lf 140752589668568) (lf 1062968266563715152) (lf 140752589668568) (lf 140752589668568)) (lf 3539285))) (node (node (node (lf 2483101701) (lf 878307490923020316) (lf 2483101701) (lf 2483101701)) (node (lf 2751766537) (lf 963856087936303132) (lf 2751766537) (lf 2751766537)) (node (lf 99135754527523827993837576) (lf 6124994647185017716744) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (lf 16040943787)) (node (node (lf 1155085) (lf 878300895061114926) (lf 1155085) (lf 1155085)) (node (lf 7583686701) (lf 7084333443002902364200) (lf 7583686701) (lf 7583686701)) (node (lf 64327135043605) (lf 134150351650836) (lf 64327135043605) (lf 64327135043605)) (lf 16577880279)) (node (node (lf 810733705035423890) (lf 5829873772398985314328) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 35737953542169) (lf 7379508373079091216430) (lf 35737953542169) (lf 35737953542169)) (node (lf 680011) (lf 127557845188696) (lf 680011) (lf 680011)) (lf 3178789)) (node (node (lf 10478164998020038606868) (lf 963853888913047576) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 12819226783) (lf 1080973869248577608) (lf 12819226783) (lf 12819226783)) (lf 1925283) (lf 3514795))) (node (node (node (lf 13221798021) (lf 783715955963707422) (lf 13221798021) (lf 13221798021)) (node (lf 1044928033423917192) (lf 6641602572536254922782) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1044953874296258696) (lf 7969876220142187741192) (lf 1044953874296258696) (lf 1044953874296258696)) (lf 1080994218402152620)) (node (node (lf 2080497675) (lf 963869282075697204) (lf 2080497675) (lf 2080497675)) (node (lf 925761) (lf 8265006128515753967656) (lf 925761) (lf 925761)) (node (lf 119311441748167) (lf 118757322850326) (lf 119311441748167) (lf 119311441748167)) (lf 17248985325)) (node (node (lf 10268893319) (lf 711652309645639704) (lf 10268893319) (lf 10268893319)) (node (lf 101716973658265) (lf 963865983540887598) (lf 101716973658265) (lf 101716973658265)) (node (lf 6510321693) (lf 7969885242734605287460) (lf 6510321693) (lf 6510321693)) (lf 3350935)) (node (node (lf 999903581552459918) (lf 8855148809891132719132) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1728707) (lf 882790748243132424) (lf 1728707) (lf 1728707)) (lf 15638241445) (lf 3375481))) (node (node (node (lf 11208351879) (lf 1008913529518686238) (lf 11208351879) (lf 11208351879)) (node (lf 7315234829) (lf 7084360459103108497438) (lf 7315234829) (lf 7315234829)) (node (lf 100344827939107644646129676) (lf 78074720927756) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 7584211053)) (node (node (lf 5435940873) (lf 1008913531800387648) (lf 5435940873) (lf 5435940873)) (node (lf 101716973740197) (lf 783720898799976492) (lf 101716973740197) (lf 101716973740197)) (node (lf 1777753) (lf 134151559610406) (lf 1777753) (lf 1777753)) (lf 141303352131776)) (node (node (lf 48929945346057) (lf 7895981166252251250712) (lf 48929945346057) (lf 48929945346057)) (node (lf 1466523) (lf 900818887158333492) (lf 1466523) (lf 1466523)) (node (lf 1827031) (lf 1071964470836330564) (lf 1827031) (lf 1827031)) (lf 3293511)) (node (node (lf 99517413531813) (lf 7895981168451274506268) (lf 99517413531813) (lf 99517413531813)) (node (lf 12027736542807803314182) (lf 13153894427) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 16040927463) (lf 711652308504789016)))) (node (node (node (node (lf 1138823) (lf 878288799225069596) (lf 1138823) (lf 1138823)) (node (lf 11745419399) (lf 7896071240443822080028) (lf 11745419399) (lf 11745419399)) (node (lf 48933703852101) (lf 101165472284728) (lf 48933703852101) (lf 48933703852101)) (lf 128108474212521)) (node (node (lf 900803497552822404) (lf 900827139401121836) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 131403384971407) (lf 1080950779504394270) (lf 131403384971407) (lf 131403384971407)) (node (lf 6510223433) (lf 91268994875406) (lf 6510223433) (lf 6510223433)) (lf 16309182643)) (node (node (lf 46731190509573) (lf 117653516222531) (lf 46731190509573) (lf 46731190509573)) (node (lf 16577405095) (lf 8855337969871575646252) (lf 16577405095) (lf 16577405095)) (node (lf 123709622509721) (lf 13288210502) (lf 123709622509721) (lf 123709622509721)) (lf 3490073)) (node (node (lf 7969822186296669536392) (lf 864774696976515096) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1564735) (lf 963875879145603136) (lf 1564735) (lf 1564735)) (node (lf 106994141370981130044981282) (lf 1062977062656868432) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3490135))) (node (node (node (lf 2483200005) (lf 107212853313564) (lf 2483200005) (lf 2483200005)) (node (lf 7046766601) (lf 8855401011470265925660) (lf 7046766601) (lf 7046766601)) (node (lf 128106595147973) (lf 107761266884616) (lf 128106595147973) (lf 128106595147973)) (lf 13429734148749317144652)) (node (node (lf 5167620109) (lf 107214061273134) (lf 5167620109) (lf 5167620109)) (node (lf 532527) (lf 7895990182247599030312) (lf 532527) (lf 532527)) (node (lf 102762974708232082422267924) (lf 9002749779680795328532) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 7986913337)) (node (node (lf 1237015) (lf 7379400274593406222360) (lf 1237015) (lf 1237015)) (node (lf 3825639449) (lf 8264952088618760306734) (lf 3825639449) (lf 3825639449)) (node (lf 1810635) (lf 135255500439656) (lf 1810635) (lf 1810635)) (lf 3162407)) (node (node (lf 846763051944411276) (lf 8855401009271242670104) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1153027620231151800) (lf 123151745450060) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 7315726437) (lf 3178857))) (node (node (node (lf 4764803079) (lf 864777994370547742) (lf 4764803079) (lf 4764803079)) (node (lf 90068884478223274941366282) (lf 774706002963824670) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5167996939) (lf 891787498379329544) (lf 5167996939) (lf 5167996939)) (lf 7449960495)) (node (node (lf 96217938911371) (lf 1080971125033140276) (lf 96217938911371) (lf 96217938911371)) (node (lf 1482931) (lf 963862685006004264) (lf 1482931) (lf 1482931)) (node (lf 119311441649815) (lf 140747555340310) (lf 119311441649815) (lf 119311441649815)) (lf 16443613405)) (node (node (lf 118208171532435) (lf 6420223625954293252120) (lf 118208171532435) (lf 118208171532435)) (node (lf 516147) (lf 1008901980485746734) (lf 516147) (lf 516147)) (node (lf 1843421) (lf 972868784883367974) (lf 1843421) (lf 1843421)) (lf 3506497)) (node (node (lf 352291) (lf 7084306414808068325404) (lf 352291) (lf 352291)) (node (lf 46734412128261) (lf 747682759824424974) (lf 46734412128261) (lf 46734412128261)) (lf 16443547845) (lf 3539321))) (node (node (node (lf 1122313) (lf 774711505823563816) (lf 1122313) (lf 1122313)) (node (lf 130303739125901) (lf 8264952079822667284510) (lf 130303739125901) (lf 130303739125901)) (node (lf 16040681615) (lf 91268860657676) (lf 16040681615) (lf 16040681615)) (lf 7584161873)) (node (node (lf 663565) (lf 109964249628744) (lf 663565) (lf 663565)) (node (lf 103916265447573) (lf 7084360466799689891884) (lf 103916265447573) (lf 103916265447573)) (node (lf 48934106603545) (lf 108863999754296) (lf 48934106603545) (lf 48934106603545)) (lf 3350935)) (node (node (lf 48932092846101) (lf 7084333434206809341976) (lf 48932092846101) (lf 48932092846101)) (node (lf 4362575925) (lf 1008905279020564532) (lf 4362575925) (lf 4362575925)) (node (lf 12986944728738600517712) (lf 8707836088069808390212) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3424585)) (node (node (lf 125905424130181) (lf 7084333436405832597532) (lf 125905424130181) (lf 125905424130181)) (node (lf 15503794375) (lf 1269840) (lf 15503794375) (lf 15503794375)) (lf 16577847527) (lf 783709902542848024)))) (node (node (node (node (lf 1204363) (lf 774704902311346204) (lf 1204363) (lf 1204363)) (node (lf 2751782949) (lf 900805693018800156) (lf 2751782949) (lf 2751782949)) (node (lf 48933166948361) (lf 108862053679174) (lf 48933166948361) (lf 48933166948361)) (lf 1049465172316979368)) (node (node (lf 900812294652502148) (lf 963864884029186092) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 1071961176664260774) (lf 6420241649148895789096) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 5839167571) (lf 118756785979406) (lf 5839167571) (lf 5839167571)) (lf 7852433461)) (node (node (lf 99516071190675) (lf 131948912214083) (lf 99516071190675) (lf 99516071190675)) (node (lf 16577454247) (lf 1080958476085723180) (lf 16577454247) (lf 16577454247)) (node (lf 123159866687640) (lf 17181491270) (lf 123159866687640) (lf 123159866687640)) (lf 3440925)) (node (node (lf 253979) (lf 900803493458673688) (lf 253979) (lf 253979)) (node (lf 4228243487) (lf 8855401031261475225664) (lf 4228243487) (lf 4228243487)) (node (lf 1876163) (lf 140753326932048) (lf 1876163) (lf 1876163)) (lf 3490139))) (node (node (node (lf 10000343173) (lf 1008892084880957468) (lf 10000343173) (lf 10000343173)) (node (lf 128105521160359) (lf 6641584558137745408030) (lf 128105521160359) (lf 128105521160359)) (node (lf 128106595147913) (lf 127552476479496) (lf 128106595147913) (lf 128106595147913)) (lf 13429734148748914294828)) (node (node (lf 95118293049477) (lf 1008901980485607470) (lf 95118293049477) (lf 95118293049477)) (node (lf 368681) (lf 7379508369780556333096) (lf 368681) (lf 368681)) (node (lf 65426915254343) (lf 972858889278717972) (lf 65426915254343) (lf 65426915254343)) (lf 7852597337)) (node (node (lf 10256777031044749778950) (lf 8264843990133075312664) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 12953526453) (lf 864786791604420654) (lf 12953526453) (lf 12953526453)) (node (lf 1826971) (lf 135255903092846) (lf 1826971) (lf 1826971)) (lf 3309867)) (node (node (lf 8117414155484147122316) (lf 6420178592157042720796) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 140750441906360) (lf 1080987063388209228) (lf 140750441906360) (lf 140750441906360)) (lf 7315693637) (lf 3244397))) (node (node (node (lf 2617434119) (lf 86866519416862) (lf 2617434119) (lf 2617434119)) (node (lf 11745452171) (lf 6641611579735509680158) (lf 11745452171) (lf 11745452171)) (node (lf 15772246155) (lf 972852292208951304) (lf 15772246155) (lf 15772246155)) (lf 16175194343)) (node (node (lf 10671480967) (lf 105558217089088) (lf 10671480967) (lf 10671480967)) (node (lf 1990835) (lf 1080956277062533160) (lf 1990835) (lf 1990835)) (node (lf 122609976533143) (lf 118758262374436) (lf 122609976533143) (lf 122609976533143)) (lf 140753327849660)) (node (node (lf 14429708439) (lf 8264898033328603856920) (lf 14429708439) (lf 14429708439)) (node (lf 1564861) (lf 8855446057362144362542) (lf 1564861) (lf 1564861)) (node (lf 794719) (lf 891820483728162884) (lf 794719) (lf 794719)) (lf 3195205)) (node (node (lf 1400995) (lf 8264898035527627112476) (lf 1400995) (lf 1400995)) (node (lf 125357748953282) (lf 1071941932995690510) (lf 125357748953282) (lf 125357748953282)) (lf 7449944167) (lf 3359103))) (node (node (node (lf 2751668233) (lf 864783498371137576) (lf 2751668233) (lf 2751668233)) (node (lf 846771849111306380) (lf 864777995511398430) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 130856783528134) (lf 129751768203276) (lf 130856783528134) (lf 130856783528134)) (lf 141303419347177)) (node (node (lf 3422740499) (lf 1080973869248479299) (lf 3422740499) (lf 3422740499)) (node (lf 134702322458773) (lf 7896017206044386557996) (lf 134702322458773) (lf 134702322458773)) (node (lf 5973401625) (lf 129754720993336) (lf 5973401625) (lf 5973401625)) (lf 3178761)) (node (node (lf 10330573028832560971784) (lf 7895990173451506008088) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 4094074909) (lf 8265105214304626065460) (lf 4094074909) (lf 4094074909)) (node (lf 1585320401457315920) (lf 972886377069412422) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3391821)) (node (node (lf 6641602578041397330052) (lf 7895990175650529263644) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8486466154191170060422) (lf 15838961772) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 16577781927) (lf 900803493190197272))))))
set_option maxRecDepth 524288 in
private def p26125 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xbde2e982f685330eac6e7429583ba395414a82991dc11cf63a7873c845708ac76a4ee1861a0dca727c1d5051e19cc7274edf9c9a1832718c55f1c613b761d681c89db70f8c3db4ed98a8213b276bc7a70f0f1f743c34e99878216ec74c4ea59d4a1aca1eec3c107b908360ea820c9dab07542f2820c9da70e3c1b94ed18bc60fba767c02d02ea0212766c0db00513a860ea8ea09d97131c3cac5310f2a1f543ce4ec58b76177c339860c9c8f0624762407380e6391a764c4790a8d1f361e5807309c20ffa3dec3a50649121e3ed87bc8907120c29e84868f871f343e1463b84de16fc233863a9d8717b403181d5051e3b0a763c18b1d8b00fc04d4ec38c4a082c32c87c98e7a1d3c3e4474b8fc21d2c1ae46398c4a18e2760c68d0d653afe2e486290cf2193a1f6c3c307d93af60c58ebb807e025a755c0631d5a3aac39e43e587920f92759c5f10c393a9e2a0853d09c53a762f680631d391f661d2832106c20ed23aec5f5048211147594709807212ac07e83dd027a1d741f1c7d90e110bde1e4804907c50bc617b82f106e51c1638280848c77189431d4e8f81fa04f2723c5f3079610ec747430f861e0dca3e2cea70edd1c3638687c51c8d38961e585f10876389275cc5e707dd3ade02280c29d6b155c71c431f8d220dca18ec31d063e0dca759c5cd0c3d3ac617e86a489bf137c2a34eaf8e3a1c9a728c26106e51d7e728875e9d5b07542f6820c8e0b1c14755c74f0ee2397a754cdff0ed13a7674e873c9d4f1e8c39d4ea58b5619a2751ce430f6d3a86147820a9d3f0f042e184a907b93a763a7877107dd391e1e1876d07d913ae1e584391c8d13a6274853b09d53a6625583dc9d2f0f040308407098a3a5c74c813c9d3714941fa851e9b8b0f246e24e999d121db274bc5eb098a0fc2381c7a30e053a560c3806701350ca62fe806b07fd0c9e193836706513a4e01e8e709d23172c30f4e3783a638da747c4d707fd3a3600681629d170754114820b0dfe0212744c7c50e190c2e124844701390c1e1858361060d3a1e0cf855f07461b946dc81c49d0b15bc1fa84e29d0715ac2c640ab890e11fc05580e49d03028c0604e7f81b200a273ec3ab064139ee2cc859b0cd139e6281893a9cef02e451541e983a600cc13881e89ceb04040984e7381460392738c0a3018938661e48e189c130e9c70445918a6614dc23f43e787920f9a2c7c5910a66163a737c3c90bae0f9a736c2810512096c06141cf875e073a0dec1a1037939ae2b685889cd3028c0614e67834e06840614e6583be096c0144e63874e0ed2730c01b0b69397e2f683ef87860fba1efc3c907bd39761e1806307e1396e16b83729cb307742fd85b48dff1cdc37f4e578ad6120272ac23d0bf601a410d4e5380ca38d2728c7db0e01393e306820b1c9b1cdc3db47678ece1f6437f47df8fbe1f843c24e4b84b20a723c4c7d50f1139261e484431c8f010c1f24e458f4e15ea3e9c37b07651be637c87d287b70f041ed43eb87860faa721c7d90ecd39060e981e89c7f019c04b4e3d80ca01ac24046b9980a2fec35c8bfc9c770f042dd841907b538e62b585888d1f1a3c2a34e3785ca16f401b81ea9c6b096405480e48197032c07b80e91939032e63780f118f9031e063800f0195371e1d68dc68a571ab437144718f5a1ebc3ab41cd83460732235c46b0a5611c21dfc4cb1bf61ca209ac6dd0dbe1a342e885b4825f04bc0088134877b076c02085d905f6090c101409f877e0d7c1de409d813e003404e4e33809a0f82718c57d1c5f1b9c716cdb70f4938ae3d487158faa1c52714c5cd07bd389e2de81e89c4b13541ff4e2381520a4c0724e2185be0dca70fc2d7064538761e481db009e00a270dc5d307bd38662e983e69c2f096413f47078fb61c1a5efcbdf0a8d38562ed804f07c51d8e3d187628e631f6c3984e138956268239ac10306e51bde37b8734815b069c0564e0b83e200a237dc72d0afa1bec3d847259c161c92708c6510545383e14983729b5715646d54e0d81c60a8a705c7e10f49382612c82a29c0f0d446f441cf8ae6068c07181ce9c0b0e1c1dd4e0387120eea6fcc1a11bf11efe3e687be9c03155c1c786de9bff1f6c3af47918fc21e426fec71d0f4d1e5e3d787969bf71be43ca4def834237ba6fcc387037937de3b187a30e6537d61c28ddc9be71d243ea871e9bdf156c6f74df18ebe1f6c3dc4def872a06f26f6c39d07422cea6f5c259053d188e2f8861a8c4318842cc86229bd30e141da4de786a20ed26f2c34d1b61378e1958de186da0a9a6efc1df03c20dca6eec2590509376e16782c3162d37663a9871d8fba1c726ebc1ef071609fa3a3c7dd0e8d37561e683cf0a8d374e27a849f096933ee2858cfa9ba3127c2654dcf85ae373612c838b06e5372e1c6812503751bf637e8791099537260de81b9071a04c26e3c1a3029607326e2c5d707c91ece39787378fb21cda3acc6fb0eb11bc637887b30b2d370e1a48087029e06626e0c101005136fe0d181ce9b7b1d446ddc7e10e4936e63f3872b8f5e1caa6dbc7e10fbd36d61da8361064536ce1a58db187060ed26d7c38b050136b63ef87e10ea136ae1c881bc9b53323c3378c909b4f16ac2cd83950ab606ec37081250d4906ee0d081ba9b4b06742a7837b035d16060cf8561073607122bfc5810a4e15fa6d1c45b08fd) (q (ReplayFast.packedGroup 6 0x140c25a4fc7872a1b7a7e2c35705d53f0e24f84f509953f063748e828c93085c73e46438c92190c2da4fbf873a3e862b18fa09f7b1ab47ddc39d0dc93c1e1d28f069f730d141da4fb7893e1f7e27a86ad096a1f7c3724f8b87263e2a7dac1ef06013ece2fa861a9f6319543734faf85ae0c127d6c6a71f5704dc1934fa984260c827d3c5570db93e962ac87cd0376011405e811d00513e2e2ab8f8a8f1f198c14f47238e461e3a7c5c6e91f153e8e374858e9f431ab43724f9f8a06287a7cec5d504053e6e0f783029f330e147ba4f978d3e1b227cac5690a2e162a7c9c5351c713e4628b8e389f1f01bc0144f8d8a2e0ff40a884e89f17192c36f4f898ada371a7c3c3891ee93e1627c857e9f070e8c3728f819b72071a7bfc68f0d493df608781ae9ef71b247bcc6f90fc93dde3a087e69eeb0e9c1dd47978f2e1f9a7b9c71d0e2536c61d2833f1b61335609b86a70649311e107829c986315640de4c2f874a0d1c1dc47678ece30c40318061185d30c63b38c4700be30c23b3c05300aa015c66a420b80aa104c2f680850ece082a79ec5c71e793dc62e78f6f808208027b6ce27087e054c04d4e27887e389a0dac045026606840da85469b8301b46e04ed38d4a0b5c7694f6b8f0a12e22e1c5e50b7a19dc30644af895e170a3d6c06f0f593da62d586a49ecf00b420f8f229ecb011c1004f5180963d427b1c5711b7d3d862ed804f1e313d7e02585d905fe080a7aec04907c13d6e2de8f3c9eb3176c02783e68c5f0e946f242658c5e09922cdc5ab0b361a92268c5bd0bbe19cc7948f3c899f134426785469eaf171c7914f558b8e39041338e709ea7013c11d4dc5809a371278dc5c51e7908ee11d8f1a9d9311d47644ea18bd23a827a8c2450b9e0be41014f4f8b96186a7a6c5c707b52afe1728abe9e970b5c1924f49820207327a3c5f30876187a17ac601043509e617a82789e8b19dc206860c9e87061c71f4f4187c61cba79fc3db1be2183279ec03304d6390279dc03905ca07aa74ac4470082091c74a474d8f121d3279cc5d904053cde16b83ab06493cd629984e69e670e2c6ee4f318b9e10fc797c5f30c3d051e0a381049e5b019c0c2809a9e57091c02080691e3536ce1d38db29e531cc43dc860c9e4f173427547658076171c79182e50def1d9437b81ea9e4b018c2f68ea09e4712ac1ee4f219dd21cba78fceeb0c193c76118841d1e39137e26e84de84f309e40ff4ead8bde3ab278ec5c71c8237dc1ee4f1b8bea173c78cc21b04060a641004f178bb6080278ac56f09c53c4e035843f01313c462b981cc9e1f010c22280989e1b00ec2de860d0f721cc47208f0b84ce3a4a6e4c5e51b913c262ba86ee9b9f17b4031828f0e790f6601c83d88f5b0a6c3d647dd9b9e1f72783c34707693c161d283b69e0715ec39f87a69e030b5c1804eff8bfe086a77ec2610b693bee151836d04be00a40828ef98a7615042424ea98a7e15142404e5f9d52397a77bc2910cb13bd61d483ba9de7144427c89b69de317bc2e486790c3938ee2308e3a87b312ac1ec4eef8e3a3692115c05f04553bb61d383b89b93352c33b8dc89dd71edc774ce431c651f7601a87dc8b87170c1ee4ee78e6e0832772c5f10c3d3b8e1c381ba9dbb121476ac0a701851c1e383870a9d73198c3104ead8cfa186a752c2411d1701a404c4e4d80860f82713c06b0f3d353e0218d4e9bc70eac6f14dcf9be21f826e4ce4d0fc1353e2e683e49a9b11742424d4b80b60a342f281d48fc316ec30645f98bf20ffa3e2c7c51c6d1f762318e3a8f9701743e5473d8e7a38ca3edc5d307c91f5629d854109011f2e71985ed051a1cf23dac56d1b7d1dc62ac81b88e7b1dc439e81d48f5f19f431047ad8bf6086a3d1c7a31a9e100c6a647a3882e102c6a547a18c020ffa3cfc5f307fd1c260b587088f3b0154745479b834237223a7c5e50e9d1e660d18edc8c7717dc752452b8cde18ea0e9c1d31c4d0fc62b1852a835f06740d741c7833e071a0f3c1d303cd07b60e981ec83d7074c0f541b1833a06c20d5c19d035506b60ce81ac87b30f041ec41c5833e07120e1c19f0385082e1e183f083ab0754105420983aa08221f9c3c307e51d6e20e8dce8e5b1d6c39647238eb61c8a38cc75b0e311d063d787408f1b1ebc3d647838f5e1e3238bc7af0e2d11663d184588deb1e8c37a476f8f461dba387c7a30e1d1dfe3e587828ef31f2c3bc47778faa1dda3a4c7d50e911cfe3ee873e8ef71f743bf47438fc21d0a379c7db0de5165e3da85968a631e84298474d8f3a14c23a1c7990a611d063cf85308e7f1e6c29844598ef611621aec74d06b90b563a182d48de71d0416a42578e7e095a005c6f300151bd637a800a9cbf017475c430b831e0c2a71bc0631d590ca61e5832883d317040f44e3380c6397a119c2331c6d38a61e48e329bd30e9c6f44e1b8792386a711c3c91c5136ae0378e228f9b06846d54105834a0412132c1df04c9086e0ee821a836f06840db41b9834206e20dfc1a1037d08160ed82048407076c101420183b608021f0c3c907c10ffe1e583fe894f0f3c25341ff83b607fa0e5c1a3039507460d181d08393068c0e445fd8bfa1f3270ac3c91c293a661b683690645395601485a704350a260a1802885070a0c1b182889c9f175c2754dcf80723a623a7c2271c9d14de29985370901) (ReplayFast.packedGroup 6 0x2f8e14f82a301463e3a5eeca11016e2e125edc6fb038d2f6605b81b0979f140c5c34bc98a9a15f23cfc04704fa081213dc5d504f6080239ec04d07cd1bde0d281a717b118a676f81d487c72fc45fd840517e901ee2e3807a8657171c01d832a86df025c04c818f04990146028906317a50dae031836a80f700ec03d432b895e0ba437b405180a22f2214dc03b0b8e3902028c05117a5082e00e8e6080f70f6c6fb8e4080a301ec7ad8051041617d403d8bff0a8a14fc1f1829b0901082e10580f91825082e02a807b17fe0144105832b1eb617bc1f1828b06d603e460f436b8bda1cf2195d04b00920cac204841b183d0cae60c840f183501ee006904b00a201ec3148e2500e60dbc1b58207065518a60228049179e18a407c8be28c53012460e8055008e00ac10586290e0237fc07c8cdd1eae3082314cecf01f230821f1c6290cf219a211fc1751c2501ee5f5807b00a217cc8258047008a01241058bff07c603e43cf823f1dca30923cfcc1b17c6337460b876518410f8e00685c917ba410203dc051001a412c023804500922f6c20d8bff0b92082c6098be300f6020420d84010f3e12f460e8cdd00e6171c5f380fd17ba305c79d83e30e5d2f7611f8f4697b7412c0248bcf81f2306a028c07717fe412c028840105ee2f3c5fe4bd983b6011c014405180a22ff25ebc5d300920f9a028d04b17fe06840d380f900a200ac01780c904fa3372028c0f900a22fa4825805101f22f5c1e58bd920b6012460d4bd980a203e45eb8bdb034a069c5ec8e1d19ba308c60985bd18152f6682480ed17b12f5e07c805117ae2f6e0388bdc97af03e40288be917b616ec07c8051209203b45eb8c23181701543a74bdb81f201448258be90796416c023820b03422f6c3dc8731018e099c0e98cdc97d311ec5eec0ed17b92f6e7628c2283d7044c0f54bd39cce412a028d04b17fe3d6c028802b006200bc0d081a7019209f470c8c0a80a306840d380c317a6011c006820b04ce014439881d317d1014602887691da22fd2028c1a70346015c02a805118222f6c14d80e497a706840634bcb8b760f6a117c6290cf619a2105cbff1c7a082c10e8237045e2f2c606420b841608745e5d04b0d73011c35c420b841608745e585f5181e3b945e94c0f84162f2c10e822f0bea303c772c5c920a138f61058bc89813060404a46b98baa09f4100420b8d722fac034820b043a412c604904e8d73082c1118bec8417087471e818f04160c5c35c818f0a7e06142a1831709ce15147139042841738f40c2818f043a14fc2a190450416172421f8ee51c4d4116822820a981309f46044e3d9c7a418e01e904a9c7b38f410e80949c7b151429f8e3c8ebf1d7c7675061848a3d1a3d9c7b31c81417e1b883650342069c06180c7008e0a0282ec0450181416e0d281a703ba01d401450598ace071a82bcdbd07650bd603a82f484172ff41138bea82df05bc260820aa0ab19cc4804f3d8076171c79e8df707b5414e1e5847e9813010460450518cfe1872827cbe9045a2fb22e1ceeb0b8541360d381a301c9412e5fb80f717a941261b8836b034e068c072847b053d411e1a7824aa08b08742a2853f20873bc423f4c1da086307420d8c20a087107c2128c1a9f07159c7c14ee59dca139a1f1c3e3027941061b5836f1c4a01cc1924c158b92193c2d1861a97a31ecc7504bcf979e108460a4bcf97a210645e7503f8f5a0c541294f5b8a8a14fc23f4e5980c61d3a588c2311eb527a63148e5882f308a40bc808487e71dbc1f947c193d202dc58847638f821d8c1ed503d8ac2406a747c1671d1d40ee2fa821a982b109c60d4bdf97be0a441468c1497bf151429f85390a862f5c1478bde981306940d3820103b6167c0144bcd87360eca5e5cbcb043e08bc5e64bcb981208945e54f2984623ca40e9488d834a069c446888b00513d86045821304a1180630080751ec140e605d81b0a06f083c1a482508c5b18b42a3503583be077414e50338a9e3df20aecdef008a3fda0abc15702ba00a2818c55f033a153c39f502f84be0a8a320c6470c8216d2816c6a10d4616d2815c3ad0ae2057c0e645a58b4a16643525029875a052c0e441cb8ae205340e550278ae205340e650258a9e405a811c54f202e37f42bd50218a9e405c80fcdfd0af940762a0853d09cd406e0e387258e4a15ea80ccdb71b760e8c7f581c70ca203342444ed98ade3b642444e878d4e04dc7435017870202d40d85015841e0a82809c3950db9404624f84f709693f1e2ad8fc69fef156c7fb500f8bb20812806c55b1b95402e1a4821304950a962b783fd09110a86152836905411f7e2b283a3093e154434f87dea013083c19350078d1e129a802c20f20073a6414f50018a2e3f7a7ffc15103313e5e3728f7906623e5a7fec6ad1f853fee2ac8dca9ff31f943724ff7872a06ea7fac5571f813f862ab8fe0820b12940824de7874e379a7f9c3890dda30ba7f8c3890dbd3fbe2ab8e829fdb19547f5c3a30ace1b9a7f4c69f0c0e1b327f3c77b0f0e11b42978fc89fcb11740564fe3874e37927b4c5d11ed2193a7f0c6ed0dbd3f7e2ac8e388d271a4c2534fdd8a0626827edc5570dda3a0a7ecc38307713f5e3648f790dc938460668e109fab15647414fd3841e0a7a7e8c5f70cd13f3e375809e9f9b152c28185769f9717642ea86e09f93))) (q (q (ReplayFast.packedGroup 6 0x23ac477838b0c9207bc7cd828106d20974080821520592f9e324834117cd418e6ec83b297cf42ec3248be720c542ee6d8864916860aec5d0834117cf07bc1c58be7218e0c040228e6ca17319240f78db10c7a0d3c47788eb143244847a6830721762e4c16d8107174212542aa80b722162e64390877f217218cc326864508d616d41e98b8b0126184c12951219b6218f485c864b0d9e2e845c984951a5942e6324834f03de0e2c85c479993361e6450c4f739ee605fa88cc5532231447e739800d1cd1416e82d8acf059a2e8286cd0fd007a436288ec55b1fee0bf4370479982222e620a4c1490f31446e2a9837b223304440d750e1986a03e467c509380ca01a414e4649a1c2424a0a7c14f0c91424e6d8853885e70db41798280a0d3424c567833d133514e68348acf05662d0a177c38b05de0a0429c82fb0dc1445e0889010a22b0f9c7ac804904fd444e1c586a30c9a1b6a888c5fb215219a2887c56707460b5c1919103215f1a9c09b90aea21b1bac782510b816e06b229ec2b3059a2d7a056c53d017a02b2884c6630541441e73f8798a20b1ab47c150818c8642042da43bf893e0efa856c3a30ace42b47f54db9874636e2881c2d706414406061827ea1ff0e2c09480bf036d43f601e809483f70e2c0fd50fb85760acc57250f99c6a39cc14250f787ea43d62b7847ea1e70db413f50ef81f23272080c38b076a2d0c47588ef21de07bc125824d05ae0c8c1908f4d060217c408080670d1a172c01f80290b6a069c85450f1807a025a877c38b076a0acc567507b8ade41ea0fdc1fb0b960c0a876c0650132003c07250eb894e151a874c3a11f41439e1c581f902520c02872c39f21ad438e01e827ea1c30a6486fc05120964376319905e9b73096414e8deb019a19446dc9058a1b70ea41da50d9802e030a86bc65520e236e66dc8fea9f53056c7d450d58ac63dc2706c2591c1937361d78dcc9c1b0ebc7064dd189ee3742869c13703994346040851302fd43363ea84e482030b640808300a14b0db4184463da01a18f4161906720f241f41a789f1219a2c745ec871b0f220b5c1d590511846083c58a813702a60c8c5918b270d4e158c8524e0d8cc63832867c6a7184943361bd837913e118f61ce82c90c7a0cb41a789df06f60ecc3a990cb8e3a41aa31ec63d211a418c733c63300a20a6231ec64b071e42ec83482591e660a04023863c8c7f39fc6df463d9cce0a622c9c63f0b2618f25f3c64b17cd43260a681949fc30e2c7f08300a18f07bc14150c5892a2eea861c261210141ee83d84e4a1830fd422550bf8da2375481650bd83ea0c0285dc38f03de192c85cce6d17ce42de0938300a16b0dec5ec50b39572034c524504f84be0dca3f4d04f0fd142c61fa848287f305441fc84e8a15f3094856cdb9038933566128cd5038941fe0f0907e9c233fac7089058a15705340e850a984ba0dca838c56720e10a260a48288a14f019404c50a589e6374273fc0df1cfd428e168874aa1430e7c0e34ecd81c23b32843c1a505b2373206ec0dd210d427e5008bd916a142760fc8e689ec30e2c16b82b720d2230430c81ef1ec20c0484dc121025200a284cc36d053d425e0a581d0a12b0e6c19d90571825414630c9050a1270ce419d895ea1230e641cd8a6a82af055c0e6508f86762602846c2b7059e2d7a845c36d06c60dc477e508986da0d8c181508781ae00a2842c2db0d31420e181830500960802450c8a1114616d238bc7170ead24a6494892d0b69420622d8630a0ff0b64014507d85920b0c555507b8a8211fa77ecddf1dfa0dca83cc2b705862bca83bc0471d0141d602280c4a0e706f40dd80451ce141c606981c6a0df3f84184506d86e6377c12e85b4a0a70f3482942ef87160bba835cad917b2277a834c2c9056e2ae2833c2cf05862caa832cc0705310bbe14082ef06e5418e1c582b7059e416c5af81ef1f35416e16482cf15c94146107809304a1413e3ac83b2a0930e6c0e350458ea6410e38e8bd8a0830eb41b9503983de2f9c180501384be2faa805c2d71e993f861b682869f93196c32f85b49f630e340dd4fa583de094a242c56f09093e6e12c82808cbb197433085b4847f107c11f417980aa05e27c7c54b1f913c7601d8f1c9e8b178c7a247dd88321f726e4c4191b913df62eb83de9ee30e847d84f5b810e402a7abc37f1ef93d361c58f9a89a308c42684f2380723c8a16ac1d905a91bce0ec86f284af075c12b4459878a1162709c3811c2530962b38c248bef00ec7a6422f8bee08ba257c039095d09e602382789a97089c6a54f4787521ed22f3c66f0bce0a44312865883a315cc0e8479f8baa1e7a39ec5d70e793cee1e5905a9e2f013c78b4edf87123f82730c55b20251e861238f7080eb01d43d04e25874636ec6db8e249c7b0ea48134e258ace30940e286a7026e139a108c2111bd538762a684910af9384e2aa90389c0715541d98dd9207137de2a7837f0a2215ec6fe9032988f06f40ae80c4984b0e8c3724c23841e39f2610c553202d2f662aa8bd883a30ebc07181d0983f157c2bd4c1d87223e9260dc7a50af530662ae854f0af5305e0af8798877f0efc0e24c138aca04e40e24c118ac215f471887a50ca236ec70480cd038d303e3758e02981b15ec605ce2d0dc92fae1d58c4697d3052c1d6832097cf0db41b081ef0501) (ReplayFast.packedGroup 6 0x28044e683a121ca41c451c8dbb0ea245bc50c909f86ee45fa09fc46d020204fc59b837f23162d0c8bf87530e3a427a09fc46d02020e8409f918b231241c46dd87510e4e1c741bf8bd922fe2e4a8c7d0e5177d04fe8c0810114ee0dfc8c68a8322fe1d4c38e813ea31b11b48c5c393027504fe8348a9482770e947dc4005827e001409d518787ea113a8c0d1810202461c5008b3716862d44822c37f208a45fa8c3d181230e0adc50c51878202461c8c4c2b716d1461e15b837f17262f6438d8db721d240ac5ce5111822628c2755c32f20c63d5a6a0c1db03ba093218dc3ad034619546a08573039a36fc23d8d1f1a5a12647558cf3063644428c0d1810752461c375853ca30f1c842364df3823237ca8c2c12f0222329a8c1c03d0185460623683a91f0f0e147dc4721870a0eea236c72113e22aac2368f87039e296c0808b0106fe2c340808b012292198c80a917f019a43ec3a8517f873a458a8b0c751228736dc7d04f878e422aac8ba846c8e433e1c390917ea213309482c8feb038a1a9c0668651026e45a2390cf87228602d41c08f8708da1c848b082c30756083c0808a8316d244247c190590d4e1c9c395871d0fce06ac7f5810f0ca2266c14f83491d3145867c386ef22c145ee6dd8db720b23fac066917aa2c33e1c8b0917f858628628b0c0b522c144260669108a01f09348078250a2fb04dc35386511bc545ee32882a6a2ef0cc45414f879f0e1bac8bb8e76a2f31f8c7d0517788da3e1c0e786eb058e400c54e5175874e0e247dc51738ca20a7a7c3cf8708d945c634886a48e43073c236c46d0e4227c452d8af3073e0404580837f20e21c9c38e8bd916391c8683c8721055a2ae41c4916f8dd645b61d2916c8e430b1c3908b5e88db11b483c516d868a0eda8b5c3a9181d11b6236838907523ee28b4c20f1bc5400e1d5820f068a45a439587e7184a3fac3538651200545a61a283a30ace41640e280cd026e45968b28beaa2cf0a7c1a4916586da308a85ec3ab2179449e893871ea2c70cc41d9429785ba308a132c29704c945461a2809e9b6b083c1d48db4a01f01048075147842e0a72887c31b053943ee6dd9058a17b36ec6db8cd506da3842834c37f0aa604640d74e1187463842827c03f025537ce6f982ea9c1f004400c80949b8f43945c147bd850a0a0431ec0471e7114f687d853d1571040608087bd071e0b5c1d5863d0342156c1b9864984be311a31ec1010c7a192419f91488c9318f46d886ef071e1ef416b81010756371c64281010f7a383c10783ab221e073c3244e0f820218f473b4dc79842030485e81a7209d30860238045060118f63de810120ba18f41a091428c7b04043de863d20ba0eac6e39069041e451c0e7833b22a118f63de905d07560b5c1c781010c7a0d0c5868a191732308438d8cd51506068c8148e0f17d145860638c848f331e64682500ba0161d4282ec3a7181d413e827905ca2bf15cc6ea515d801a04b28adc38f21061b82891c38f002a40b4182804b0605417682e9122a2b300fc12550bda17a03040d38372a16f07d485b51578ace0e8c0e25059874641628aac60f07ee11328a9d13700820c028a8d10f1505453e8a785130a162eb28a7c9b10a0e268a6e3c0c71b8e31e28a6c3831cc5452e1fa90cd8ade43328a4d067161a0b1c5d05147933645161618970a28741f489fd13f1619450632880cd054144fe15f8acea27b1fa4373513b84be3f9289cc1df03ba0a7a897cecd225d3e067f583a30ace3e0289bc3012242080289ac6650cce16d2899c6511fd544c60ad8155005144be150902f042e00a2896c045008e0c1a85ec36d04be030402290bc9cef39dc55582c715c939de15f82cd16551ef60808e770f79371e6e389f1016e2c723ccc7991cc1099605482649cef11b41a590789783142c5e04dc7816a39da3cbc797098d18fe2b98dd50c7d1ef66e387bd071a44ae1d283b4a2531ca4893c71502f9449635386c6921f1a6c08390109217242c4878028a24744847b2830099ab159c1d18dbb1b6e3352890c3010bb20c12886c6a709d942e63bd878708d214bc2584fa9875a3ea2820c2d720810d761ae9070a0f341e485c8b42a1b7041c7fb43bf8aca13dc1df435d8e560d72841c3030baa420a85dc0d31f0542e615b82ad1619423e3f3872b1825402e6db8c249ec318642284ee782be440a733c33d00fe05fa3dec7bd1b8f04046e382ad020241e45864dc7a0f22d0a67dce73001a3a025f3cee70e5d17de23085f682f701dc0bd47bd8706436c3de48eb8ae6371a3dec8eb055a23ac5ab8a0118421c6c6db8dbb14d6159c1d181c5026e309435382d70f7923ae0808a5b15e623ac1c1910c91d74394595472185760ab4595464994b602d44e6446d88da0ab41598aaa88db2ae415f8af2820311b40808e611b620e2c2ad86e10c961bba080c10108da068414c4101820242340808db116860aec5d0410188da1e6439081010c92192c863846d03de0e2c14081df017a0adc7b0898116ae423c2928cfa820311b4080879985fa3fda080c64b02011c86806846d8c920d04236900b0c9111b62368e6711d511b6475864b1b6211b48468a1888db23ac32586330d3642e46d8908d13362e643cc8b931742142c2a9910b016e1254390871f0efe1e24236852f096923ae1c5864903de3e6c5f341019b62)) (q (ReplayFast.packedGroup 6 0x37e6d1864b034615cc06c80df23fa0e2c2ad8ff70dc2375484d82ff23ff077c14051fd825230f411f8684a3f71c743a98eb7873a0eca11fc5750a4a388c61d8d211a1208fc8eb8eb7195530f62ba852520da03e461e51f9880e31628fbc415084235828f9c54d0a962e3a8e6c54d0a962d328dcd1b9059247328f6c63300a137c63f08df11795051e2528146a3b30adc57651d5a3aa279c15b89e2a3ab0b0c15689f6a2bf14344fc50eb892e124c8f98a869dff3bfc7a5508382a6440a837c26d04d6323a836c4970926140c5d143079c2a0f7c71485d7060d3a061c6855b20e538662af857c9b47093c8f6499f8926125c5d18505133d1e0e2dd8e58849f37bc0ae8e70825304a430c9083049d11e625884758f061d5a127c1290c32093c22686851c3207d48ec424f8aea04a430c868508ea11e41fa824f1ce2475a16cc54f0a9a152c513424f8c6601440fa8253049e4754026838f0da61b3c16c83088d97013c83742f38df21b2a094ce811b4604a432586850716192c2c886e10d421a8c30782f321d639a41c582851e660da41b8825d20da457c82d50eb8716164437082f30d421a8c2ba81a107ce112c7d88dcb05fe147c140856f06d243aa179c38b05e547d62a6854b120943ae829906c9d03368c8758e8123ad43ae1c68da30252164473881bc90ff0b0c43f50838c961a126d1c1291b461134026804f071e1a1436782d70611368e09485910cfe183c6d190c32105368e2c8800f0ae6368c841c013002a41fe1c79007a05a1b82606c36903990b6e2af8c0c82530b6c0948e6923ad0b6e80383f508f211d41c782db0d0a18cc32586d30d9e014416c834321050b6e803812708760d0c0cd42d985b20b6a803c3f50aea3a6c4d78c3d01f2348270cc64707cd0b6e16d90ea825340342ba8e9b025106de1c6907f060a0c0c0ed909a825304a40db86851c3211420dbc3f508f211d433f838d200e156c0908fb0825315d474d8129071a47d4342845117ae06da8fac011071a0fd423c84750cfe401e0d091f10ab6401c37051f3874640f28f8c1a10ab6151a8eec1db23b947be05b89bca3db031c8eb51eb85860adc4454f6f94a2384c4e147258baa3dba0a3c2d9028d070e2b08725038547a661080c2a3cf03b40788c3aa3cb1b0467c51e38afe1e9c38e87a51b7603348df8561038e0d541cd839f167a2f644fb400f801e003407251e189262e128efd1df05920acc59d51df95620adc563506d871641b27cfc50d1f3d47760ee824aa3b71c7470951d98682094a55acab5179d309e1c590c703de3e6c88f40f581ea039e07580e718f926be28889ae81cf039c61d40eb81d603bc6134c9d80d6010404c40f5993a31bc07a8c2aa38f158439281c4935f13e44d750a78082429a17cc19305f20662837c38b0092013483751bda37a471a8ebd1d718fa03cc61d51d781ee03e461351d5869e08f428f8450a3a713e42818b96a14b39b41418281008a42928e8c14d0a3213928e7c06d00de440a8e6c2c31475472e05b89e6a38b0ab45a04a9f953e47128e4c78d0af92ad615b82c90a062ad28e3ca51055a29828e2d1c505660ab455151c595d20afc55751c38a22140c4a751c18c161b32823c1ef208d46fe8df82b7059228f28dfca61056629028dec2c3056e29328ddc56107362f6a8dcca41057e29428d9c511236546de1cf903c979f14345e751b58a062a328d9c503132d46c627c896ea03715841cd901aa35f150424449af8a0626ba54fc2c3056e0b2454f51ad8a221b2a216c50f0102125c2164e119b6e36ec12c83ab1c2146ae2d8859f0d4946a61d283baa34f086433382a0a34b1a7c6f9430d86e60c3414e505ba0d6416c2da5111817e048c0db50d3803e0064072505b8416008c0724fd983ca2b3a14bc145052d3de67bc86ca9f3315cc86945d186963f6229ec15100ca06620abc57102ad04fe29e813f20b514f62e8813f1f3214f2838c3a91e21419e1d090709cef043c88845d1827e39da18dc0af1bdd04fe10e831b027e419c8d282591f8e39842e88395034246441d58ddf06e60b7c167892d22694696846831aa0cf419c18d519f86ee0de4580502f82be0742809c5c51c8139fe6f7815d188e39c481741499cfe0524014431b8636467c09f91a50ab60e547e3864b1bde05746238e71202546967e3864b20f1452624f83d309612e86089901086370c6c8cf8ba1150643945a191932291468e0668482a33f467c09f508f8746423c7d051a1801e007c09851719fee0574098431b827e3bd48d081011f8e39842e8839503420eb418d825922e20dca18dcba106362d0a8d0c13f1dea45228bec0cd22f942be1d5820f0746159c61190af0645467e1c3916c9deb0e1c77a519d87260dca8cdc20f06922fa28ccc119195d45de2eb86a49be70dfc6f99068a0d7008400d80e488db0114095413f88da04fc12c810122ee277c561837f039e2924835871b232f0eac8b7518da2de1c6a8c5c64b0f7a1b6a8bbc13f08da46348c581012326273453b8a8306fe0e748bb83b30ea61c745ec8a90a32b0b7c1915193841e0eac6dc5191841e0eac6f5513d873a44f28c5c1cf027d462600f80110185460600f80c2a2df36ec6db8e10a19704dc0e850b38ca21b8a09fd181027e277c0808ac306fe2924859905921961c9a09fc46d07264604080813f141a) (ReplayFast.packedGroup 6 0x324a6abc2d7067e0c12419cdfd0afd02ee41988f70176225a6a9c6072359241648281111005333e1ce82da98b304dc35384e897a7124c2be4bd19c5a15da3e4c01517a519f62568cce897f0ea47b14411874e392a205c67d0f92102c25f8bd108211f261e484bf0796341a3d1c5c1241510461e583c90822358c2118d5e882310442058d6a8cfb31641e583c91e7608748298f1504821e8c6a991b10f9219ac78a867d0cfe35e47618d768f470f248298f150802169c2cf861b20a6100c3d18d8f07923c541e5867f0f911e8e8298c591e760f2478a82410806355c12387a3043a486439787371c6d4866136829aa42b14cc0dd51b1a362488c69751b1a0a6101c1e48d0aa0a70f2c68c4f3b8796346420085a70b3e187c79d47a387960f243d18cdc9e770f2478acf151ad2101c6c64f15881a100c6ba4e478b4e46c26bccd91080635e211fc23f082610a420f8d62880b10142088c5098b3391c62c4d7f87960f3c78a4d61904202dc44d4c5b883a316a62cc3cb079235846278c590806317a6b0c3cb079235fc207841b1ac135fe1e583c91ad210246bf4bf58ad6414a5f8c56b0a8d0f8e1e583c917e23cec1f18bf50806487279dcf3b17e20f341e784bf0b0616142a344bf879648ac5e884be9e772fc41e58d1f244e101490e8d3497e348641e583c91a2a341c5f8840b242a342a269c4d3242d2f461e58d171a5a486420484010b4e167c30f861b1d5a087433f8d27187634941248247048216fc67c8cdd19d600ec0318bd11e7548ae20b84031a3148a61e583c92452341c2068d0ca453100c20c8d1aa44f0f2c1e48d150806347a912c1111959488e20092218b4e167c30d4e479c8e0f2c1e492208447016c1115221a442312c2058c4ca443105c2028c569c8f107c723521f85ae0e2c7da50838686420a90ecbf7242a34b290dc511102148661e48d08a42f169c2d886b2a42b16142c18dd49e7b1c7c3c484b29a1f0404469446588ca343a770c49310c1391e1e583c9084a104c6af431186223b82688c0691c8d332e2de860c99530e1c7ba47c588c63cf2260c5bf0f8912fe90a8d2f1a42103468c44ad895a332c2618d1c895b130425f8cd0895312b465484a9195d12b625684ab1a21485690a8d230822345a90ac4230816346a909c5bd04623d121eec03b07b948062ab92009e7709b41168e408c03013c79d86008883110470a5211831e026a604c0671811483e02e8ed08f8b00d4907479f890e18da17fc2ff0f3d17fe2ff86b28bdb1f142f6520f88ce0f6a275c5db09d548061c49200a41b01a411e8098a41709b4720462980b6089c1468628a21f01a4020823901310fbe20184610b7e0fbc00083da8c5317943144ef786da443a6c5c111224e44626c3c5030a96307a6b3c6551c6118f62b683a9039907b601b85c503d90bee17d863c8f93482c6c38d67082e362a111c291044617a40ea87c91ded482e9058d7b08063652905c3e90816482a72ec065012d17b62f68e5c8ec7091c35c452b88ce00d43b1852aa41735cc2028d86a41300ec0f6465f8cbe3eea903c5610afa38b46124ba9892e124c5d452058abe196a8aec01922b9480e288857e82af0ea40ab52018dda1b721ddc3890dda0eea8ffc3851e0d47f61d984710afd47e62bf847122fd47de716857ea3e30e8c7d0516386ee458a8f3c60719f9478e2ae84f90af547261bf81aea27701bc81d4c2b9856120a885c3a105b536d61a28db4a18715548855051869241426e4c2271b910a5e1a48296a0670dfc819466581b644ea1b8c66521850d961b880510c660d941425035805e337277dd0351df530461d18c109eab00ec7aa4be3a2722f8a80cc56720313ede2b18fb68e130f043844f97873a3e5a8d8c59f0c3d43be1bd90ee9c5f157c717857aa35f313c20c8c68a25b14448d84e5583ba395288ec503139143be83181b0828f047c0a350eb8ac215ec3d28db71fd542fe06991b6a1430e6c60947d387361f4a291c0d3214110d621a8522a14b15d4292509d8cfa120a272c56f09c914ee29d91aea103158438d871d1b761e9c0e380f10af9410606380f4a00f156c7fb82ff0cf530ae24283fe81bf037c318d1e721de30aa131c2630c611b2e36583e084bb16d412e9080981708fc62791f918d119ee1c786e08cbf47243f3465b981615f223bc55f1f7509ce00f8011018909962338c7c81bf037c13982650cf60e2c77f847d0cb6197c23b8663200e410435186a1217e068c82d50419b56475a77fc1db23fd09ce132838b01be11f432d865f0cc619ec88e8273223e475a139c38b223a0bbc1b4827285df0e2c140909d050909ce0d1838b223a0bbc6ef90bf1dfe09cc8eb4eff87164292740c55b0dc1099606f866304ca3a0477f5007a3e2156c1e790069dff33ec8eb426584ca0e3c6134e03873a38c26d5d12d1cd1368e0378efe9b13124c24b8a1c987b10846b44c278346410217cc3811c05037e37580de825341b470c40df9b46192c09480cd01be403416c8c3d184e362417c84ef21d6478a6c4c38b01b609646c48f3285f30e2c87c800f00da0be47364d898502011c0614c3d91d6037a55ac37b036108fe8fb8d750812362206fcda30aea192c094852501be30f46d58c270d0a15d4292823f1a42036c55a4dab8c960e2c2ad8ff7223a1b8417f828104b236ac1258ab51a41)))) (q (q (q (ReplayFast.packedGroup 6 0x540118fb91ca9211e5fa821b108e126c90187a50f4e36dc38e892d11a7157c7b848a98d4e1ab490b48338a2220ca423cbf50436119c408884711ae1f262af8df6876b02ec1c283b7074e09643fa87c903460c441da47c9876e02ec70480cd0fea09641d38467070a169c2cf83b51152234c30e87c90621234e1d38f87017522a65fa821b08ce1a9c42388750a9e0e8c356903d124a13bc6bf489b8936225e1d08d668f43169c2d685b10b3e416c3d0480fa3fe02ea3fac3a71bd51e861db83cb09051e0e1db83cd0af615f447790f724311a262af8bd288cf02ec1db864b08cd19b61c091188b6f0cfc7a544d38ade13b2268c3a318250d760cf83a306b90f261e583c90c32024c226431787123c1a138c5110af509be1c38f0681772fd410d826f243209c469285ad0b3e193c7e78bf50b5a167c32783170cfe134413788d301760d4440744d184de391c18b40bb802a008c06480bb19250c5e2d6859f062e1a24327431784e209bc1db83cb079236046cd8d6d1b2e101c344905484e30c5c13783b70c661344829827089a31bac34043178c660edc18b84678dd61a1a18bc26f244109c644b88f70c6a2402137c5ad0b3e0f2c00a83c90046100463f8d610c9e1e84226827119ba080411c80c5062e09bc2338d6b0a563232137c3b7192209bc26944678b6e005401180c5079619b448a88a90172322472c8c86862f0edc1e583c91b02366c6b68d970f063562138c5ad0b3e35843278c7f04e20f243d08c7f002a008c18b84d11ad609b444d8467018a3232268c3171ac21342269c3b7079235bc00a80231136119c0628c9089a309b433a88a8862f0f242d6859f1ac2193c63f8d6d0b8e1e846cb83b71b360f2c6c08bff0892100418b8d9d0da237542688d5d0d76134c69d44d18da21e842d6859f1ac2193c63f8d97076e366c1c48401002a16c40118eb1037603242688c8e862f1b0435a8d5d1a760c5c72c8d588f43358463f8bf5043635a41e483cb08961e8466e85ad0b3e193c20083b7002a008c85080c51916486c3fa8da884e300541e480231f8e367c0648d5f04e2324a6b4c4471ad1363e2af90229ad3005401180c523ad322e1db83c91ad2363c6c8852b19151fd613585110fe9358634486eb11a6005463f859f0c32080466e801500460324649826b1ac114ae2df852a8d130edc375868898ff0f2c5fa821b076e16b42d3859f079a16c423f84830ae647ec82e905a84e309c444d4bf5876e2fd245bc3ad039911f60c581ba876f0edc10d847d0dd20edc7f7821a876f47d41db88b7076e11f4470c6eb1a5922de2af8c7f0af920de1a38de8876f11f42498663116e0edc15b88e0876f11f446986510abe124c23e8663116e0e8437387e70e561f8c38e9219079600541e480231216030c41b90251c5e419c44d83890dd613bc770864b05061b6c22583a9077a0eda90cc493092e23da63fc47d0ca21e946db8c7e9e0b0e0c782521787960f3c405857102be13b2821c55f0dc520ce419903280f709b403d4c7f8dce0e741d0866311692ff6231846118fd1f26028867517f9099668482651a4914fe066905888fb169c2d686690f9214cc2b5821b08fa14fc01191fb20860e5462382591a5a1bbc1d3830d1bd11f266b187c91baa155c821821aa4170444861517f87960f248bf5043a3f616b42d38669039e1944485855f1c6215f41aa83a30f4e205c8218860a3f7126c2498914a3570e1c1da517f889642862d3859f07960f2422480930c3936f68508dbd1799414e91483cb0792342468b84071a453dce2a4890b1ec706846ea4ba989362ea26bbd11902223dca6a4c77f0f55203e200880e9a1f11c41d94cbb8a3a102a65bd1db0f4d32d605c8c8497cb147c69a48078a22140c403492d904e40cc45749238a9a238248ec5791bfa40ca485c54f0a9a20da477c51109f2202a469c6eb1cc2167c2d88ff71d62027a420c5731ac50b0634f8dd28437009c00e801500460b04687821b0dd623bc1bb917f0ea61c744698d6310822f6448548d39a1e0b0410d86eb1ec623ba10dc2c10046086c460c55b072a22247e346db8726192c36d48a1a3f606ba444c64b188d21be83487230969086e420821b11de0b042d685a70b3e00542d88023056e0b0c46088a104b20e4c32580c30509203e292840a85830b0442088891246485c40786ad201a247446991ab20a5203e16088411ac615cc40788891246423c4374889858221042b78d62858324b410d82cf11dd086e6d881a9004e00540998be5058236c44698d770b4e167c00e8015068a2224101821b196a46ac65d821f196d32f63758cb98c963fc265ac69f12392f967e785b10b3e169c2d6892907120b044608db111a606a46bb8027002a19a432a8f07101e04ac19b8cbc85830b041d38c0f027d228e3258f9a858336c48ba81a911a6222419a859f002a080c2d685a70b620e2437589290c3a181c1608de91a92079445142c18c0e35dc0138015068e0b0409588a3196a2f9412c821f062232e28e8c1071dc50d2e1a5809e9e770e7479d4f05867e3c126abc3831aad46c61c78304a2c3102461f50538d3e350a7b1c5731ec60e6c4374f638ade248c79dc37722c245fa78ac6ef027d3b0e3758c2e9aef436c6bb4e4b869a027a6bcc57123a135de4208d0f023224726b1c1a10ab637526afcd7308ce) (ReplayFast.packedGroup 6 0xe2441487eb065e20aa18dd04b1bbd095605783ad075641ac0654181816a0cb40ee81e117d20c6c4098255030239f419388230d4e42ea0c0cc89103207840ed835d060206048ee435d816a0e0c171c2c310550956644831b103202d419681dd03c22fa40ed8829191a024c41882550302054c0c3883b09fa337c1728cac84ab0df4409832d03ba07840ed8e7d20d6208c0698255192a0b8c1ae4c8d99120c6c40c832d23b9322e1d283871bbd322615f878f83ba077c16482b3059a224c44588a5074e1e3a40cc877016a20623f5c7eb016a1fca1e6c3ab04b20a8c0d0839106e60b7416f83cd017a02fc0144c87841e387a420c2a310820a72625c405189531fe00b800d01850eee1d483ba98b3415c0e24c3385ae0d0c1824c218aaa02dc877452f88d214bc2594c1d85223faa609c13909f6471a5e4c493179123761d788dc97ff141c1e9855109752fd6866848317c704dc32890ac97c312cc0838fb093d31a7c7db492d873a450a492c5031129248e2928d34923b13ec2bd4905870e15646188905037524662ae8894922b1a7c25a490b89f63062484c39d06763e846d6859e920b18f44548f4692031584291420da022083460943cd84b20a746ee83cd04fd23f612c80bd01b63f9247dc4930aca153447bc57d11df1e94474cdb723e122861bd88a08e2f05fc38b83b291cb36ec2c048dd8ada1ed400a81cc91af0e6c464d129038922ee1c786dc90df0dec19d906322311ece2a9811910dd0efe09c83be841b1e24394402f805e088402a87b3041922d60478089005122be1128ea09153028c022801487bb155c2b68395037630c40ae87b5039a028c00a405b80b63a820f5c0371bfe1cc40f583dc80a7059c02946f39a5632940778c4281ff03fc379870b027922562a5857a912301245eb83e7110b175c3704015802a37020abc01502ad06de00a81b684bb005412e487d802a41fa43cc015213521d600a9130829300540a44289802a0a22434c015220d219600a912e90c3005489a485d802a3f2242cc0151d99037600a80dc90a7005477e4849802a422a423c01517c5210600a89e8905f005460e4643802a190a32ec0150cb9190600a8640904f00548164821802a3bea40dc0151cc904d600a81348b6b00542da4029802a00a240bc5e519951d7e3af8f6680a700bc0298084902301a41208ec6901f08f4908480b8cea16fc01d826d1e51201e2cc86b283630e6c1bd854f210206c2401c32f1b7906b608881ac8ff3005414282810146382a37bc0150756096416b8299210e069c1b28c210052473c8a344d387f63b62205c36d06c60c021e7cbd722ee1b821e6c0150baa27a21e5c0150dee412a1e4c0111d190ede5c98b771e762eea10dc21b187e0894676421b846e089c619402385ae00760928fb4802b2fd410d83b7002a13bc205850311f5005600a83cd0039005635383c9002a0f2c1e784d2803b0f2400e839d17ea086c011801507960f3c432854b05b61a9c269c15309a51fc61bb91f88b630d0c79b43c9876e2fd401183c9197621721e4c3c9079b16c47c143c98d5a2fd41db8cbb11f90ede1db83cb090603341e4910507920edc1e690f7003a0e745fa821b0fe2200c27c82da87930edc3fc83cd21ee00541e4801d059222123fcc8070e561f9c3fc8bf50436152c2af801d076e0f3487b8fbd1231201e3fc8803076e0f2c8d1905890072fd410d854b004621923fec55f1f791fc601187f08ff300741ce8bf50436008c00a917f09de146416d85b120361fc635688688b630edc1e591a28b4f131468c43e38f121e0200ec01d11ca008c42c83a307c6086c2a5801d076e0f2c281903d238e0b6c06681370d4e1ab42d343e3802a007475a851b07c623722d3ced911d100562d3880700290ed63a88bcc802b00741da855f002a248c2bd4015802a00741da882f0b62358a1dac015076a0edc16182b7059220843f88826876b0ed48fa8c1e876b0e740d087a51b6e3e841ca8d63076a15bc40543b58abe1e946db8fbb0d4e0e747d0833b0ff20b0c15b82c9076a0b5c14c83ab10f20dcc10783411d311fe61ce83b70f621d641d982c3056e0b241bb8891115e464443e45b18f4a36ec2b785730b611fc68c8881a88e30cec013c54f183e11c42cf40158a9e201c00a8c1f0f4e1c741bd81af17b2241200ac8070aea06a40138015025a00743fe88e502222f84656851f003a153c2af857b1bee408c3d288c9112a40ac14c8dbb10b2419c45a47a19dde1e9a2d6c3770b591e0e6dd8db70b0231647dd45b1803a1ff442c84d111d116b619783b28b4f2fd410d459f86f63ada233c0df0ddd0ed62b788ba82c71e942bf40bb86aa06c200ec80f003a2fd410d80bb0a9a058c1da856f10c2200c8478908876b15247b1416397ea086c2b98f7281770074420846701762fd410d83b70f42157c1da87a51b76058c43a9191059a21221dacbf50f06086a0b1c3b7017614fc704401d803a2fd4485821a803b2fd410d880f100e2fd410d80230abe203c233801d05b60e8c3f88875102e36c424d891d10a5008e1db83cb079a15cc23f401d8b4e16b41da85b10b3e008c82d86a7101e119c1db83cb004e00741e687f9108e12242b781630b6f0e942db47f990221fc487287f88047203c454880f076a008c35383a9108e0cfc70f4023875202ec1c28027003a)) (q (ReplayFast.packedGroup 6 0x32941738c43043e34ac07b8c83007a3d5433c8ca5006634743978737041217a623d8d3e8413087c2f4828f041119e60788d2a8ce303b4652426d883634aa019c03304da310c2078d2a84db00cc13685c39a26100c695426d806610046a7826c80670b9c0198c4284db09b42e0cc4305cf03e4695426d84da00ce0198d2a84db34dc2068d2a83cf1b3c6a14033843e00cc2e18d36830b3bac7a24033843e1f2c65280650066320c01e8ee90e5e3d54689844505ee3c3c69d82490b821e8c1368d03006e079c65882e71b8a350a019c21f1b9e34fc3e28d13088a3c8401985ef0f463c6c69d8d430cf23d3a02fc06b03c6081c79384391a6e026404b85bd0e9e09340c2805f19a118de37f86d080b7087411c827d19e23a4c02d8ca48c4b1b0468143ef88c2189433885df0b7618dc1f7879f0ed118de31287610f7e18da415c6c51a0520a6223882381f2310a40ec3951d01204e30580830a0e31a2408c331024905ae1bd87510ea636ec38e858102d606ba2d4c3ab0b51200e1bb8802835b154c0d6478f83463732202c41308091b661b38ef68da3015445743dd807e30220dbc1b707b91b2e22388108d3308f4688463f881a483a2e8c5c7241107b617481ec8b670da4424430d87560c322d7c1a30c7d16a689c88648b43386c365425d90ba0972009c01322450c6e1a790b6850f0e94607425585be1a620f4c8ef1f090496687857a81930c6c5e64025983a4162010c6ef1f8d006e0648395036e006c01083ad07560094092402180421e3c0f4801b1e2907a606481b7072e077415b82cf0042230c1d786d1122221c42a691bb228238c2012c1e90049008606483950ab6008462381e98c963bfa0efc5611202126c37d41258db2204c45840c9819204920c0c555092642d42af901e82570e4c45140c980260084061802503be076c1c9864b050d006e010801b030204ac06441818dd60e242ad8cb9188d006e0f4801b01920e9c12a401b83021e3c2d785a90b4216cc00d88bd10d64394494401b874a060483583890b5e16a40ee80130036377c33486d118022f7c2e8884f0ac2408412a888c902f0dfc5ec478f8042155c3c78395102e3e2c62348198a2a38e240bc81710320adc16788c290331e3c1d581b6902f3fbc37686e90f1e06dc1d6839707561b62409c39f10a904960098021018604923c7c78f1fea04923f9c51721911fae2ab858c824b077c0ed87eb024a0e4c13f47eb83be076c1c4827f019106060d181808f1f004c01080c28db322c447890d710a91b46249849b122117464118655108517161d68ee6876b127c3d9435d8682321a18dc7511b7636dc172426b84d63c72172d05922823faa062c4ff01890b8e2858d8a851b02d40d541e18a0a22520dcc55b0371049609288f1058e224a064c3a50026077c0f08021071206dc1b980c9209509560ef81e1070a3bfc8f6837283030ea40c041b38a0a48920c0c3891bbd04ae1c2801303be076c0109100824b0b0c16788a4818b159409c88d681830dfc755402583c2076c01280c10d3603141c78302818b0314447812504aa0094062888f039e078442890af024b0ab445640c5818200940c081db018a31d41738c788183009412a818103660b8c1d283ad07560302062c01300420312060d06b06be0a342d081dd0026006c2d980210d4a0b948ee8097024a030463b812b18dd0b960ee81db04961004835821d0b5e16a40ee8d410c3210fc33482e5025632846e78c9a85cb325c0788cea851b41ac00981e103b600841808ff7018231d463c8c6f18e20b9414642e3836606042d0801303be16cc01081b701822f5476941b78342077c0f0839506e506ce01281810026077c00d81e103b600846408c031a02338406081e9036e0b8c1b981b3195e0b9418d888e85c7077467783ad075641ac0958ca2851b214406988ac825747ac14688b0804b004c010818104aa0d041a28349025603040129170825737bc0ed8c750b42004c01285b3025631c4171831b05d21a94640431b85862312171c88f0fe6043c40e425584aa1e3c43b4255857e060412a8bd5055a16a42d085b303c221ec1d58853071221fa12ac013004203041ca80130042030415f81a1055a16a42d085b303c221ec1d5885283d306846454181815e32240c08def103106060f4818103b609541a2826b19b5095612a81e9016a02bc6f791d484ab07a405a8c89015e09548ba8def05c5095605c888083d30604644887703d20d041a2888f11260ddc12a831b039e212c1da81dd03be45ea18dcc8910ee07a41a2831a84ab0eac8f541e98302095444581e9075a212c83580d3193107a612a888b03ba060467381db19b62fb4644887703c20c8c1908ddf03d21cbc39887370f7238dc67b85fd06ba0aec452435d880219ac30c881719f907a601981e884ab076c0c08cdb006607746738bed191221dc2d485a10b66078414583ab1846214c19182550e721cc40f4c1e91c8233fc2e286d91a01095671b820919ee179407985fd19fa10fc61a418183020cb40ee81e104aa0c8c1d283ab063747ac449425583020cb412a85a90b661acc35381dd03c22fa442581531cfa42ec44542558302322443b87f3065a02bc009802503c2076c12a83a5066e223c1c185d106020c0c36881bd025909563f9833b112506060c08255016a02bc18d838f072a) (ReplayFast.packedGroup 6 0x8c4671404f843a017c02a8cf100d200c469b802d008208d40278d031a660ef47968699095a12a42748baa80bf01546788069006234dc04d805f0462013c0208ce280bf0154678805f221e338a02fc09b00aa33c4034805f1d8e32c417a807509ae03c4641803d101e340c79b8abe80bf0154678823919c603c46418d2b02da34fc23d805e82db00c469b8677005a344c2ef81459e1a017a078c02d1a261f14695409b9a66026c02a8cf1047a340c01886c51a6d026e699808500aa3a2c6784085806234dc0168d13007a00fc0208c831962338c255826a80b70b740824055806234dc11380551a3a34ac0188d37005a344c2dd818480ab00cc671805b194a015464e405b805a344c0188d371b9234aa02ac03319c6015469d80311a6e17940168d1308f634fc3398ec50f6e1cdc02d8c830fba34aa02ac03319c601040ed80311a6e17940168d130b76015430687b90f6e37fc39b84c11906021468e8c9d0486340c6a5822b194a33444548f4319621d6c6994085805a344c0188d370bca16ec78f8055806219d469b403181e233c40f38055010a00c4621802d1a26173c0208f311a3a0514699844702da32c40b7818f077a026c30f8d4300ca17bc2578ca51cbe34fa0b7c031188605146998e9501e20c9a0b6c031188605146998e9501e23d44193414582da32c47a8814482db34ac0188c43010a3cc468e805501e233c40168d131c661da46ff83d908c2118c69d87631905051668180851ebe087a02ac055010b00c462180f103a633c202ac401028a338c2e780551e5e347202ac02d0b8500c60788cf1005a344c0b68d030062102420f8d1d1a6600cc67185cf20c100c60788cf1044a05b4681802d1a2603c4678803102f232c40ca8ce3048a021402a875f0b7e05ba0cac0550b8e08843af417982da340c0788cf11ea2079a0b7cef11a7502160788cf1044a34fc018816d1a0603c46788055028a338c7a88cb10c6e3b3a018c0f119e2079c0b78cd102da340c0788cf100aa00b468980311ea209146588167044a02143808dff095e350c17d82f682df05b46818d3301e233c40b7814519c6173c12286d11a7e17bc30f88291a5505be69980731a3a03c474e8cf082db03c46788055005a344c01882290412065439d87030ede05e40428d3302da3344039816e841300b41368d1283bb00b468983db1e4611842318cb11a760bfc64141958ce2065468e80f119e211ec3688d3e832b03c467882291c6d05be7198d1c828b05bc078c0f104821702078c5c101e2320c07b8d2a81e300b46898c051e56338c2e3806920760eac0788cb1007a06543d68293108e3c4c75280951a3a100422381451a66334403081dc832b329401e806920760eac0788d2b0412065468e843f1d7220820caccd100b200b46898c051e56338c2e3806901e232c41f4840303ba34cc223880f032a026a0eec4ad0e1106566028f2b19c603c465885f51a0606540ee84471d22350a104c03d005a344c6028f2b19c601a40788cb1062a340c7b68d1d080608b40c38208845b00f40168d130136111c104cd33045a1d920eec02d1a26100c116832a81e303c425e82e718861b2c7138d3307ba12b2078c0f1227640ec03486f281e334ac0168d1301e23d44671803b062a33442fa82e718861b2c34c81891a66100421f8d1d00c20fb43b48dff0bee3a7c69d8d431dca0bf41a98ca9025d03c62e083dd00d240ec1d58c051e56338c01f8d0303ba00b4689832505ba00a410484011a5603c465280a3190608b43e24209807e3a92016c2e7188600b469b82090eba33c20e9c24703cd00b601681d30e7a350a0e9c1d305ce310c221817485ef03cc641421f8d86350a104cf5903cf00cc67141d39c5200b20bac6bf1a6505be0198cf0809f087411a8174805b013c67185db0b8239240168d370b8234cc0278ce302de0ef407c416f82de34da07cc6bf1a85014e35f805280bb340c360805383ce351a027c04f194a00b469b8cb1006e01740298d3b01f21ee43988b1117ae320a07ccd370412310c69b823103a611ec07c4053988600cc6788d37046200dc0f186750f461ccc39887030f72074c66580530bbe334481f8d3e83a7109c695405d9a6e017439887b903a6082668e92131a55074e021843907c101761188b1103a63c2c641404f805a34dc0278ce30b7a08c402e80ed188610e468e8d2b0c7e3a8c7a240f99a7e177c3398cca80bb013c671802d1a6e32c401b805d01f1081e33b8d2a80bb00cc678804301d2320c02e8d1d1c9e350c906862480bb08c417b8d3b0f461cbc7218206809f176c027802d1a6e30140768c43041208e403486011e3234742fd805d1a7e38542008ed101d21dac64187c30d72179c69d420981da310c0168d3719e2352c39d876f09d63474103c63f1a5505be4158d3281f303b4621402d9a5600b402fc0f1194900b6658805f00da0194038806f19a2310c68e8cf10066338c016822502de081a02fc05f19c603e4103c4411a6505d69088d0281f3017c671817501f234720bac4371c2903e602f8ce301f2310c6028f5319e208946588175005a0154209870481f3111470a405f9a5600cc678805f01f2310c12080430131017e22288228067082468982e7188600cc68e8679194a11ec69f8d2b1e4e34dc021843900d6078c103836f00be108c69942098cf2))) (q (q (ReplayFast.packedGroup 6 0x1544426881506f239841d9869b08f1001e148902b0a41000e2b3819f073a13bc167829107820f1c2ca83c3078a0e34217855909821d0c14983d90ea21e143f187271fd6416425b84b3020e000c28b877103763d741ba8d070766088c03a8ce8800706a42778009000e000c25584bd213e046c383813c885f10bc2aa8551107110be1c68567033e0f1c1e2874305261d443c287e3184a13bc1e083c70826133428b84a9085e20f2266c3c1078e20143f6842f89621adc2cf438d8ace067c1e383c5071a10bc2aa87430ea20f6a217c567033e0e7416783c7078a211441c855106761d0c3a88f8b07660de440f438d8522159c0cf839d09de0b3c1e083c707860f141c684c10e860a4c1ec87510ee61e143f185ad184a233446584b109661ad40b3842e89830a441e08551123e1ba47e38e1b1a290e362ac82910ace067c27782cf07820f1c1e2838d09821d443aa87430df2154448f88f906761ba47e386dd1c361a6c6ad86cd0682182c44144c1873a0b3c2608551099913062b3839d059e1304266c91f06760ecc1bc8f8b113913061e283c7033e1d0c3c2855909de0f045f044b789522012255c413101112a627785170826245a23dc11d02911196089871688c7155c40c429185223ad2209c39d08810a4620984ef0a2a146c148839d0882245c222880888c31a7c3d9444587820f1c2a981111e7a446a148c413073a145427782910882219c21b883c88830f1c1e186ad1f42158c3cb443f8e7e45e221cc7232231104e7ed829110ae104c4168437875a06da209c19d0aae238c2a9829110ae0f1c1e281cf103222cc47390e90ac63dda1f7c3c707861ab426643db8676167a148c55705210f660cf83c7078a14c439681c4879b0dbc1dec0cd038e3e0c39586a70fce44cc1c1c3f51d4e43da1b7c3f517e90a461488e3886570dbc13d429189de145428d8291101215941e383c30d5a0dbc26342918a2a0a443c3832b09de1594192836f9bf61f948f8432b922e0cac2a889068523145427787e30e4e1d4c3c9836f0a92149c19289170aa620f40d0838311ce0e6c19d81c7213e3fac5e688cf05220de445c8299113d0e0e1e086ed1dbe37e45eb8d1486df14542b3879309de067c1e383c5064a245c3a6832b89de0f041e384b3020e04447fb883c864b0f1c1e1813909910c7e03f833302fd0c561c18e5a861312dc29484ba85ff0b5c7d7830906823d9217ec25906c20b741408ddd008e00a217dc3ab041e0a7c064836d065a42ba012cdbb1b6e009217bc2d723610b9e12282959bfa205a149c3c5078e1cfa144c3ab200909ee294852704f31ab42634275a0c606aa136c3950ab639fa04dc5570dc101ee03d809a825b01148c0812c84d715b40f581cc84bb0e946119009041e0db435390b3053d09162a68688846f04045b84235872206f2119c3671bc108c624d9020845b08b4118893702322682118c10f0226287a116ca07130e04445b7401b803622a2115c01b116908a600d88dc844f006c1e642218036241210fc01b0ded082600d87f8802b006c00a41578036055a103c01b04b9080600d887c83e7006c43c41eb803621d20a4c01b0291079e00d828883bb006c43441db803621820e9c01b10b9065600d85ae830b006c42c40dd803603720bcc01b0c8505d600d865c82df006c320416d8036209a0a2c01b105d04d600d813481f3006c2da4029803600a2078c31f0db9026e5fe8c7a810b140c81e407b84ca2ff4232402f8bca00ba02acdb71b76159c02a81c480d31ab4000405f826e443202ec51b1c7101567d68c2480a70ebc8ce404f83e63e6a018c6ad1f4213fc7bc402d84a201041264001806234dc0168d1300021064695403584e645c2019d215039900062e08d2b000234ec01a8cf10066338c0188d370bca01740168d130cee1f746e48c83194a09f47494001806234dc01a8cf10bca01740168d130b7619d430686290f721edc6528dff1dd234746958e3b00021d3c2f4403580ba013c0188d37005a344c6028069006a17742f18d1d087a34ac699808500a634ec230807b19c608e478c85d901f1014e0188d37009e00d42f18d1d087a34cc01880531a6d00d60188d37040e00d402e804f005a344c0188d370b76183479f87b71c8634ac23087dd1a76320c02a843d1a3a18fc6528f0d1d2609f46714055805a344c02e80311a6e00d42dd860d1a561f7464187b91bfe34cc35f8d4303ba05146714035806234dc0168d13006a00e401d8c831962338c11c8f5f0d72350c69d80550c49017602f805d1885017e01882371a6d01760188d3701e2017469d805f19e208740188d37180a0104392827b04ea08d41888d0280bf00c41138d3680bb08740188d37005a344c11b8227046208d46218cf119c6340c02a8c8301d214ac65287ad1a7d01561de8d43009e00c469b8c0504f20a5469f80551a3a10f40ba40559a5600c469b802d07de344a027c5c1005a344c0188d370b76017c68e804f00aa1ee47a28d2a80ab00b4689809b00aa33c4034805d1d8e32c402780311a6e16ec2438dff0e6212bc6a1816d1a06063c1de895b03d6338a0b6c069005a344c0188d370b7630141198ce31a8e01042ec82011e32099c2fd8d3f0d9e19cc31c8d3a80bb0154678805f1a3a00c469b85e3005a344c11c8ce3101634ec11e805c809f00c469b804f01e3) (ReplayFast.packedGroup 6 0xe08d8003000e23b4064880d1236142c22240c98006001c47680c90ace158c436892121560adc45f40c981920cb4001800711da0a4c08d40c98006001c476811b0192221c19c829385261d442cf42938006046c0ce83c7078a0a4a064c003019222fc0018007056e23b2149c7430aa6246a064c003000e23b408d837b0756083c08088d101920cc4436913d2336194484c40c9841e000c00388ed02360dec85780c905ae130a003c0031236000c08d83c1078e154c003880d0222040446890690e3e1e2428584b2800f046c2a98003033a001c4368e3d124213d425b40078006046c2a980070e3641a4468834d1fc622fc0ce83c7078a159c3a087e7013e3fb4375892a800f000c08d819d000e21b41928e3d12410776251908482370a4c001811b1236142c40681dd10da20fc7fb900d020e234434f841307820f1c0038f6a83bb0a4c001883f0236246c28584f5101a24847fb814d024604740ee4007833e001a195c08d052e021c01442938526046c28188388527046c195811b08f2104c08d83cf04420f041e18ff71bde057408e82930396028c01480711a0d0a4e2af84ef0962067c1d183d9052604dc3f18727184a3fac82c86a70ca20334220d01d09090f3e08d83950ab613bc1e083c31bde40341fa8441096235e425183cf1a0d11062af819f07460f6414981370fc6433c274422184423df422081b88993172c2e4881c89830ff4272432b8a220caa258c50310c511e627c847886eb0f1c1e2819f1eee0dd223cc503122d0dd61d1837488eb239c27888e288d31f8c1c1c6e50dce1a9c32883828657140c4024221809a37143ed881c823711a42af8221023611d47fb855f020e0cac20984c12056218a195c3c1078e0caa23ac3c1078e3fdc083832b122d11a6110811b08d111be1fe8ed888d3000c4908ff7000640ac436810712360f041e38469082612ca234c567033e0f1c1e2878508261d0a220cbd710390d661bb869f08ea0eca0e6c571097e0ea46f78ff700360732114c15f02a61fba110c003107e0d64001883f0abe0f1c1e28479023612c441e411b8452046c40a88eb0441046e11484410382046a220c229000620fc1acc54b107108a62348413000624341ac855b00060f041e28ee31bf2246c08384c9015e1e2c114877f092a11bc49586330881132600183c1078e041c259891a88d308842348ff70aba0f041e383c3020e048c08e8413120612cc3c28791099204dc1e383c503ba217c0cf874288d315741e083c5092615342348dee89870cc44684469815e11a2209c0030826246c2a8890c88831bac7e344138a9611020e4c3af01ba0722195c54b065612ca1acc41311d908861ac8003101a08842a5880489830f1c1e28479833e3c0a1f1c3ad1f310d661f1813906b211e4209813710ae12ae1d68f1088d311a42bb4479827211e2234cd4908d111e609b907110c50f8e1ac83e307860f1c2ae84c91bf61ea42bd84418a9a240a21ac69b07df1ab427543e386b2000c48d435980060d6441f83e307cf0e542ad88910372013439e83e70ba620721f1c4bd00060f0428f8d0a86b30f8c25e835887c7152c25b435980060f041e18bf917e610d45f7432b8f0e3912148c113095508a61e083c7078a0f8a001cfef0dda000a110c4b706b2110208dc815033e12da001c00302361fec1108f8910ad088600183a30985046e001811b11ce08a4416819d0442154c08883c10522236c27983c709661e14192c3c7078a158c3a142298442046c00188e70522236c27983c1078e08a419287930f0e11e425943258236000c473856304420a4446d84f3078e0f0c19284c910ae04dc2b688b6845315641108003020e044c7d888c68443046c48b8221052223e443183a30451088619584fd0982046c31e8221026e20f41f78dfb0fca073c874882489fb000c47144eb866e1b22261c11b11ce0a4411488da8983046c2b18567107a0884433432b8006238c1dd84c1098606741e184eb09fa12dc195885e89d70a4426188f4899b181436344c3833a046c2aa8917099a0a441e383c50ac612dc261873f09fa04dc3f1863d23e2216a266c11b00060a4446d88e709fa12da261c3c7078a158c3ca83ee8983046c48b44b7878e0f0c1e285630d5a3b2a003c3c7078a001a08dcfdb02350f8e2a8846907c612ca254c09d0c4230fa08dc5690aae163408d80030522236c37488f3091a237a08dc11b0006238c14888db09de0f041e383c3078a40ac42b819f1fea23cc2b3860508561dcc3a184798aa2237a08dc56902350e362ab86ed0b15000e254847900060e7411489070ad20e3408d44b1a0562052254c2cf095111d623a830889571a7c18444a98006244c3748fd4871b13bc0018517071911e6148800311e90e361c68800885f0e4c10f438d9206111441a437587b2130c612422989fa1102111c3910f9a02f40dd80bf0451046e2ab85888007046c00185571cd5046e1118375059e046c48f437582360b3c148850711fd088e00182cf05220f041e383c50236247c4398551033e159c3a1871b0f0a12c434d8223108a41a470988d5114e16846854223878215441e383c5033e1d0c3c290db0965046e0018fa2800f159c3a140038006001c27785171f12104c433400981021c5a003c003073a13bc16783c1078e001c43987ef10c63e2c37484450676)) (q (ReplayFast.packedGroup 6 0x114451b8c2109860cb41988393043e2e02228c3af004617940db845115350ebe1678202836f0ebc0db45558aaa1eda1acc3310a0e0f4c1ac420384062a042f284518b12130a101c1cf0bc9008e0118bbb02022dfc5ce8203208a28d211dc71d0ea6427a101c023173a187c11d8a9904060b0c59342038ab60e54080864b0dc20adc5ad8203025508ee0e782b716b5050e197850b02260d62056c23b054100ce4d78be48047114430f8143004600cc30085950b8609143d382c30e3a2ad44f740338c7e02b4019854d0b870b0c58d40338cc60b0c1648b1b14b22aa424991bb019a4052011c61f08a2050c011864b07260a8c15b85f703022d3a011c0230c96198c31b82c90066124c24b868515ae18645d240338cc60964019855f0afa1e948cb85c280470e4c15b85fb169e09143d88759213e2cd41a180228287050c228855f0c8209144d481e1176919061ce87a50f6236dc3ac84770d4e02b416182c912de2aa42d683ab06ba2bfa0a1c4510c3e1904325839302860a8e09582591bba198c0238e6907560a8a0a1c143092626a451484718a2211c20a1c6010bce1e9c3d8871d0eb2050c0578ab50bed190630f864b103a11440ae851f0c8204ac331900723223ce2320c6410c8614446904643856e25fa320c493056e2d3a2f3c2450afe14444d44143a13e0adc2fd8143050511465c8861f08a2179c50b84930abe091417390210f4a1e9c5b38b0b1b761c741c78bd921860d54083834305ae30cc89083010d42081c0f786411502419c02a82191681190616b83430f1e40a40a583ad1b462fa22f3cb910bce2c2c12287a51b7636dc3208a81055a41647f58b41019a194480a82bf159919065c885e70c7f156c1ca90732051179e1ca864b103a09143d28dbb1b6e11d4540905922ae419c7f58c25019a04dc5a086510d4e16c48b482590f7911465c884511616091415f8acd0f4a187c2f3866307822a0407190148bcf02b4228c55f1332187c3258451142e153c2888df70af62d9c3d387a90e3a1c545cb8111035a399c05790c71599114630f864b103a06841c98451025609646ee83ab0532011c2ec8f391c4205d48c84451972209143d487a51b76187c4cc85110c96207434d8b4120ce2a042f38b67172e26641f3851f08a1179e1c985e70bf5114637c8715066e044c86886cd02fe2e24301807708a118f605f80288c73126c3124589a326162231bc54b0a9a2ed223acff7024611d46f746298a062c82001c13d1d12000a30fc61f098518963778d2c8a4f1bbc293461f8c3e2e741678bc68c3f17942c4861f059e13f45de854d1c0619448c8461f8b1217945cf855f0936187c50b81cf0a9e2a042be83c10f49187e2f28259072606842ad8b91048a1e948cb8a81075e1bbc7e380f10c9a038c42046018a9e153451445e98c9a191407c45e7868207bc16b8c2708163ea4873825b024200a2261c5e90bcd02b626180ac8b13162456682cd173d17ee2fd8acd056e2ada2fdc2c905662d022fbca17056e27fa298c53115520b1c5714531859a0afc59441e78a6228da0a1c1ef1669037606e8ab7059a2d7206ec2bb05662b8a056caf1056e2c2a019c3af04b20e442df8033039203740f380ad1b7d00ce0a1811d006517a616182c7173d179e58582cf165117962f28b41059e2d722f2c2b705762e7a2efc9011b761e942b08bc88bb7031c2ca8c848b8f151c34b84a68b87464452345c18c2a0cac81b45bf872244422dec3db0ae112de51b84b7139516d61d491aa8b5f140c5e145978a463abc81245958b2a02e405b89ee8b2b2c6c05a8a288b1b158437d89008b17126c8624589859e0b24571422383de36ba005c5590445000e001800a8ae3000c2cb455580061bc21edc0030de90c3e38e875307b509961d3838504b20c3c6f4407b80f60992298c2c713dd14ae124809c8a4f14445f244fd8936124c5de44eb8abe15f43d3871d09e6225c27544f3970240cc51b44eb93fe40cc59a41b18362126c59441b195e2225c59440f7836203a407b91ba89870b0c8e244b789363042258d0bd0f4909ae2ac8c31037601141d6826b01461ed223ccff7003637ba17ec17905f911d605e847a88d30e941a291aa888b156c65e4413875215cc1278dbe87b30cec09243cf8dd63bd21e3c6db0c96444c35081d3040e183c34043c58afa1ec43ac909e8407377402385d92326080a1e1c2d7068242ba1e0cdbb1b6e0dd610782e4864b0e8c8e3811b05b50a4e65b8e1c84530cfc8a6411b8d4e04dc2db40c98dd63c12003c4ef0881000e06480070006157c08d854f078e0f14818819d1e0613bc39387e308f238f42588feb20b2455c612865105250326192811b0006153c1e383c520621e9c8f1880901920e8c1d087ef045207443fb40c9864a046c001854f078e0f140ce855f1e0614343ff90310f4e478c0648808864b000c2af811b0a9e0f1c1e2819d0a223c0a064c4ef08d1001e001855f0236153c1e383c5033a3c0c06480070a221fea064c0c9000e000c2af811b0a9e0f1c1e29031033a3c0c27787270fc6215c7f5837520b2455c612865111ce0a4e06681370d4e1102064c0030abe046c2a783c7078a40c43d3857d033a3c0c27787e3000e125c46d909711660e841c18474800f000c2af811b0a9e0f1c1e29031033a3c0c3a987e306f60e7423b86bd0765) (ReplayFast.packedGroup 6 0xe60df83f50802006c0978575097a08d43778cb31a3e0fb43b4876d1bfe3a2401c8c4500ae3a3c0778cd28073100422184471a2a34e4696803909262f2a077c575037e08d4377801b04ce10040978cb307ea347c1f6876903da351416c8487205613bc2b7813709b205840ac800104ee34e42238d2d188a124c24d80ef03862a4a13bc5a50aea1bbc6038267095e34f42f486d705be1a3c22e86bb005234141898353233a024471a827701e912be69684930936164a1f6c4bd07d60fb42f580610ce907b66ff8731095e07b468a8f5919c91afe4aa8505152d08d600d857520560b643778d352366470c11a849309362ee428289ac837f15d4292801b025e2ea46908cab045a1404287893b13160b9c4d34123872200a40908123037d1ae65d48d208d330e440dd46978ac22f6a344c7d509d91916322859b10391a0615b82cf130511ee1fa847a8cf30b3c15b8a6c8cef140c59f46758002136466946718936124c5ca465d8a6a3cd2105c6b10d5e082a321c50316b1190624b91e089cb1f54272463f807e06e231ec5e9103918e676484e48c3f0b7419046199d361102272c4e509da13bc2fdc6a7199d17de76484ec8bcf054c2d845e5848a46d460f45e189463a12237c7b10eb2458a11ac56f0abe380c8dd857d0f4a19440668e250a8212120a4cbcf07ea10b2090c0bd0c7903ee32686a4817f192c6ee401b81f606842378121017e006c2a5854d05320adc5a6401ba1fe0e8c2b085750036406c2bd82db1c5e471c06687a50d4e194409b8ed91d36052200dc39109de04a40a485350f4a08d40dd8e19133e0fd41b7801b085902fe05f854b0a9a2dcc84f82b70ea238445a640bf8ade0e8c2b08575017e04a42bd82db238e1e9435381371c4a138e74d84ec825315bc27784e31c4a0fd43d2812889e709641d5917108cf0b748ce412188de03ec1d1857509e643fc8d991f305b638bc8e3903d0d4e194409b80cd1db23a6c1fe83f50242025c23344f3a3e613ca271c56f09ca3a1c27144f3874615d48d980bf0b860b6c71791c7207a1e943538651026e03342b78ed91d363892237d00d0b7e0e4407d85610bc213cc2a4854b0a9a08d40dd8b73017a04741bb8331213e00a489e875102a219446dd8db720b2309406686a708dd13ce07d85e10b7e0e8c7fb8def023a02f4014815107fa10b4277901b05b613cc71741498ade158471287830a6a12941fe81488bc316fc1d191f31fee37bc08e80bd005205441fe842d09de0b6c717903d09e71a9c32880cd1db110b627486a71f06033486641219a6a0dbc5e740bf872214d42528235037602fc098410587a610b207dd02b020a068407d84f321fe470c25d8c1f0f521c542f0833b1fee37bc14c8107024202f48df817f005207bc1a0821300ee092a2f0c1a105320adc4a344f381f60e748e184bb183e38bc3d886510eb2427c15b82c90bca297a07dc1a1129629f42a686890a221ea438a80fb21fe3fdc6f78299020e048405e8a611cce00a48858a4102c2084c3538341064d03ee53e854d0d121ea437c87150f4e1e1c4a58511092612f453783371fee041c733817d02fe434403c8def015e3fdc083894b14de0cdc2888a7f22e21a7c14880fb09e61b3436481410cd6178476d87e08bcb464451f45c38abe09142bd8b8f0a0a2652082c575020a19ac31c45af8a0629fa25dc54b0a9a2a32082c1050b5e170c80685bf14e629e453a854d0d12140c3d38ccf0f0e1a9c7fb8def0c96041c08e80bd103a00a434d84bb07a629c41fcc51907f1170e08285af201a29ba2d7c5af213e1d5c3c68d87048a2a322d7c55f14fe29f42a585030d3e24942498ff70f4e041c3c384bb07a629ec28c8d208b2b085c0c2841089fb0ff427444f38a9615d42af86ef1f9a3f1c3d386331fcd13ae28c802904563ffa23dc0ab02a241ea0a4c029017a08d2082c5bf204e0d9c0e5814d01b2052423d8104803b0e4400e44b78362008c1dcc3a50e41079e2818b548363008c37686eb03622f1c25b82c7164d06c625b802301ba06c437581e707722ca42af85af20450ee61c48347074a153c24d855f112e40842be8af10f4a1ea46f386f911d6296466a82d70771079e37581e68363037401186eb096e079c2a784eb165225bc0d8849b10662bfc1668db3155113ae275849b1de6363a275c55f204112de01186ed096e1bac5e384eb1bd20d141668ae0896f008c275883700461bb437584eb1b6237a41a284fd01ba13cc01184eb01ba073c25b44eb80461bb437580dd09d62f1c15d8b5a89d747fc3758db10b2a13ac24d89b70f922e022caca3713fe24f4469849b0b2912de3758601096d13ce2f387a70e3a13cc4c682e7135113ce41984f3059a2b022cace2d240516261cf80d3010913ae2a784eb136e225c4bf453183de375c14186cf21110e367fb809f0ad606341c643b995fe2c8455483350a063fa206ec55b0342008c1c48df91fee037437588c11fe239840528647074a388475883b881bb03742c485308b17480c71688d281bb1624011815d1fee06841c480dd074e37a412c830d06e6040c0c2458988d2008a006c019001a04c22b9ce2b063d13f62c584fd178d130e66a87a488a30ea4771815d0329080e4d78bc1136906562b98f490329008e0118ff504050ebe34f86cc843f0dc41004203840617941d78bbd073a))))) (q (q (q (ReplayFast.packedGroup 6 0x9341288041012d005e12c801680a3014486e8364844f194485841cb8a9a072a112c6af2329086e264861a83fb149435c415784fe0a0405386d30a8d03be7e3855b01dd03d66338cd702ce330a077c0f10bd102661d28e20801f001400783b8812b034406783da802f085c00b83cb06e501c62088217044d01be10c853e80db09641c2822c801f003c00280499bd20e9c12c838521be4674710830d06220b740c287f50cce076c2f481fc802f0b7c10c82fc801f0014375815700e2005c0028049001e01941fa856f070a38f404785191ca639cc87c80ab04fe3e74117834d1bca13a41b383dd0d9e0c12007c071009201940ab80952056003a024c15700e201bc002801708020fd4066809901de086c02484ef2056124c24d80f717722a4c2a591b68093475c860804900da173475940ef987608946754099897a03bc68b85ed19d501be2b7902b00dd01c600286eb000a005c1fa815709021464038809900ce43f4065409987ea3aa427e4071870a03d41fa87d51d5215bc1774017800a1bac5d48157000a1bac310856f002e164c815806f0436475c61d8d230b0239cc20a80711a2d01be17a87ad00de02aa00bc005070a055c318809d019600f404c801700ce01ac29b90cd08fa460a2c9d0ed1c7a02722c0cab115aa439452145798d7600022b9ce751fed15160f890e282af00140ab8385225514fe35883268a5b102c6eb425589460952177c4dd0906224417785ef089913f62b784dd09061f5427686b105dd13761fa853680b7056402d44818ade120c2408ea708b63f4212ac6af04a904a61288129049512fe869917082af0d140024049897e475c051815700924302116cdf5045a0a02267c2592126026402090e2890f0db412d91e8883b069439a43eb98fe43c2177c62d0cd10a1651e8897149501b6739806d09f908ae869800f026107e614285d504fd03de24d849316a503be24d849315b502b608985050ae615e200dc429083a3132002c1f901de001400d80f70cc6301c05640f781ee006c16c902b0456124c5c78b3d0b1229f2115c0ef1a5907e607780f70ce234b20e5c491112d03be2678f09000a006c0fc864b01be059407b838b05b208ac28c818f030e062c320852d0a7e13740e590ed213a32ac6668d091a2e348c07e84071d2e03ba115cf0903f203dc1158bcf0c8234820fcc01b000a3c2407b91b30a8a0b643358267097a037c1fa864b05de124c59e85c30f4a1e9c6dd871d205624040fc42ef880234846928d170886111c6848d230b76178c1f587690ede121c3dd85930c1a01ec10e90d883f329fc4e1894b241629f2056c64b04b20e2c799828105de1a0c63f81f90159133e0028f090716133a26ec3fd09b9072e81381cb06ce429c180422b800a051c00d856f01be0fd4047822b0112192c40d845d05de12022a2c38b01be027432581ef218e00f4736453f871640e2296c3df0bae168226ec099193a00f47f041bf859e0adc1648aba81ef03dc002838b037e133e05f864b20be0a620dfc57501ee0014377906481ef40ac0df854f01ee00141c582b714ce0b2451e82d7068207bc7a683010d36041c6d2871f0e3a1e243d38f8f091314b449243079526226c53242a38a06269a0dfc01b20560b6424487a51b6e0c1c1fa84cf05460fd42b7855f073a06fc37344cf8aea006c2528624860f006c81584890f561de43d28db71b7600146c4830717ee0a62183cf9f1b1215bc16c857508ee0adc4fd89bf13fa27e42c091bb07a604dc06684e51a420fa474d842b06861aec1838cf4895f0adc50144a58936124c516448980360b6400d8e190926361c513447b8a0604921e2c55f078911ce2a780f6885b29fc537906913850fb62a7854b14290c4e2af865e82932e1c508906916c104a62e7861a80a70964029401f856e2d62002c01b20560b64002801f07ea0a8c0a483130abe15ec3d287a71b761c74094431387ea0b642b7839d1c5e06fe32890f70156164424185410a8a01b431c41498036001400f83f5054640ac0df814885470e4c325866302563774241822d808e39a20a4d1b30b5e13bc2b7831317c605220dfc4ef05b20fd42af839d07061f9c395878d0bca14fc5fa413389de0fd48e1856107360ef45fa401f803640ac1c980050c960b6400f8bcf0c8215fc3d287a71b761c741518129825211cc4e1906713ed04a653790671659007e00d8393000a192c00f842d054615fc3d3871d0fe20adc59890b513e9007e094801b20560e4c002864b0ade13bc83683ed0cc604ac6ee80471cd2030c150801f08ba443c0998489037e064a094c5750036149411691b3000a192c1c98575003640ac292822d23860b6409484a507da198c0958ddd008e16a2239c817239204645c7442d8926125c50e8b6d0662009a1f6c2d920da14342af857d0f4e1c7415b8b4722be205c59743138a3211ea13bc4930b1906fe26e81be845b04bc6568d21092e08b211ac0430fb507b623984ce807300e40f6840722c107b668d8421187100e66838d0d082a30da002c039000a14640f6404d808601340c940058072059425e81ed08020fd478481531a3e334c216800500c21c320fec1fd050107b65d481c39e1234b20dfc2d9037e14042af857d0f4a1e9c38e8e25151a29fc85a89c8837f157c2be87a51c4a271453882e7150d03be2af8ded0cb5) (q (ReplayFast.packedGroup 6 0x804269821e84030ee40eece9b00bd009e122800f000a1e9c38e81dd20ba009a0eec00503e61e946db8feb0ca230943538dbb22ae04dc82c80cd1bc608641d58575096245bc1ba826102da07740b7867b0a6a14cc32e84ed0a4a10ec34241f3a0ba0012098c41d026106f60d0839507560b5c1b9825f1ca2156c10c8217040205b40de81f30c8e0bfa252c1710f4905de3d2857502e336dc61286a71fd619446dd9157026e4164066861900bd05ae1bd817702d62f3438d817111c905de6d2837b02d605dc5e644138abe104a013cf6f0676009a209c54d082511e62b0854d04e1104e70e86bf0af5009e288855f0a9a15ec3d387b10e3a1d647b7839d0766009c1bc89bc86eb1e946db8dbb06ea0d4a18ac013005108be7fb838703420e9418a841d22e1074e2b7822f0d1e151c1e281d307f614ea183c55f17a21b8a120d1130d42074c34341fd94960afc52e40ad93a227b405689e4800b09048e681fd0482104c07b800f15da00142ba855f0afa40843d289fb039a36ec6db830720b2455c6128feb019a04dc3538651090a11e474d901c8827157c0fe800f04822bb44bd80050aea1444811857b13f61e941c3902b14ca017c74d855b0dd60ee436f42a38a9e12942c58a2c848307f40078241055a152c58c424183fa003c2718005054625ac1d08241127242fc209894c8483157c80b902320421c6c277824089c707f4156855f001e14442bd87a51b76148c8158a54896f3d5c57d41e183c237f4336436f96623d5c4fd4007a3b6001a113c2270abe0dba245c5110a0625b223ec5550c19110664280b923dd0ef61fa805e855f26f4527883312890a3e693828f19d507f61578415000a07f437582af0aea248a1dcc56f00be38941fd84a302dd07f61578415055e15d40fe436f89de470c1b783a307790abe24982af11c20012157c493055e15341fa855f0afa1e9402f800f088211f453642af801e0ee428882ae80bf36dc6dd856f2032455c02f8c2488fb153423c82c7149911e62af857d0f4a36ec2b79019240e455c02fc54100bd11062a6800f112e16341568a5c877315342af857d0f4e1c740078005039a122c22083b908f20b1c23e448b8a9a0e848858e310d4e19440d183f50ade42c487b85910a82057c2fb42938a9a157c2be87a70e3a120444b8a4d052626fa240ca5d1c26273a23ec9e3035a2bba23cc0b70172278a220ca0320462bd220ac5110a1a3f72157c2af0a0625f2157c50313660abc4b642418482267a17ec1690f4105ae2a7816a85df0bbc17e401d869e00721ecc4f112310a462858290862b0e9418a43c78ab2017205fc393017d0d7600784b6845b09645f5413387560d72082c39b18b1037e1c9864b0dc1001608280df0882001424b82b7168d001606f8441078e40ac1ec822d0266152c8e682ab000a2c62116c4bb0abe08b41bc800514a90f7623889c687b30e641cd8a64878f037c220897b001e0aac4b542419b6e0e0a099c39d0266089a116c51107b1058e2a7837b0249001e2b087e30e4e1e9c6128feb22ae41642bd86a70ca204dc066800681bf11f406f8b3d132a29f40b18b850a1e47cc1d08575221638bc81e822d238d05ee2b7868882c705ec23e80df132a14448f9816282f7037c23e899514fa284c2a7817a81bf1534082848b08fa037c53d8b3b0746264c2ba851107ba40f48e3910b045b194406681370d4e0c4a06fc54d08fa120428880df08fa1534240816382c60e8c113416387ea15bc53083a122160f743538651216243dc2a0847909d9037e2a68105091611f412080df02c6264c2ba85111245058e082824108fa122c2a680df0abe12040b1817b8746144411341638a9a270c2888df70af629bc3d383c70e3a058a06fc57501be29ec59d8993073e14441ee82db207a471c32886a7019a04dc11640df8abe120428880df07420e8c53040df87ea15bc2bd8e2f05b61e943d387a90ca21a9c6dd871d0e2a42c487a80cd0a82071c2768a7f1386105409b811102f6037a240c97712960e848d98227a07a38bc066822688fb11042af89950a22003c58390231426093c60b4441892604121eec5111c5d0f161c7816d0db909063388104844715342a58bb882c7384c528410582c6473408241c58a9e15344fd4105820a07141cd8240838b04140b1902b128e0e741ee8379000a2932082c16320562cf453083a30a9a48144bb855f0afa1eac3bc87a51b76071409b86a71c62194434b80cd167e3b641f483f5020a2cea0b1c22320560f1425d8511004a058a1e2c58d07890f561eb83d50b790f1681582b1800a46f2111c41108fa40ac158822286271104858852485630e64120c5610afa1e946dd81c5026e46ec06685750ade380c18984e50ca21a9c30c4223929a15347018313112e0f1432886a712aa252415582b1128a250c325834104461a1c3428e990482037a23ed02b0abe26544a5856f0a9a0e84718857d0d2e19443d280cd21623be48528e2488bf24944d3441593863d5c53744118a9a152c4d343dd8a220cec8fe43b992c6384c498436782222d921b2c4e309cd0bf617e8b45058e2ba217ec2bb055a2c3a17acb95058e2c1a131c45f04c50bbe16782b705862bd20dec1f3037103ce0798c34809708140258047037100d600783950ab600d40de42dd807a18fa117c56f1efd08b629284408083) (ReplayFast.packedGroup 6 0x289c8118b18845f27ec8118aec84530cfc1c480150452121c18882cd1565089e16e87a51b6e234c3d3871d09f6157c1b783f10ca20b340718e09045e408c80a89da839b28b42a7890b0f4e1c747ab8b79145a242c3d28db7045243a45a94171800a058400a8bbd01ba28a4300855f0a2237dc2bd8b750f4a36dc4698229169d046e0b0811b02e200540e68227002a07cc16e87a50f5236dc37c88d314ca0e242348e63148a0cb415741cda11e2a4a0b8c11b02c200540028a8f177a144431b80050abe00542bd90eb0f4a19546dd8db704e62d3a08dc161002a046c0b881cd03e60b743d287a71b6e1c74469825d045229920b8ca93145a153c0f9411b802a157c0028601151e046c5144161800a00540b08171050a18dc27d854b0aea0f3c1f3851f23e60cec3fe839d0fca1f9c0188dfb0f1a180c13d8f8507d210342248ba2850b05c40028637044f423c25d417182c2089c0b88161000a0372113c55f072a00540028285044e0b743d28db70f220c041e786ad21d22e3c7e190cb16790c0616e87a51b6e07cc53e86eb067e43a47768a64850b00540028301060a0b743d38787002a001418283cf16c60a145c74301872a156c18084fb03e60b7453e8a730f521bac37c84350db90c061ca8b910dd646a2138c7e51bf63742113cdb11721058616c8161002a001411381711451089e238816185b205820f0c3010e35058600a8161061a089c16e87a51b6e09c487482d7167a1e3c0f04271800a09c2113c2dd0f4e1c748b5822714250c360b08015000a0c168b58b9082c30c1400a8161039b153c84789c682c30c1427d8005002a15d40b081f303990c16002855f002a18045148b91000a0054547811b874614446fb82db238e046c5ba43018f22374217fc10f224d0bf633185a883cb079463a42dd8aba247214fc34122050a6e53682c514990a4e1aa8bd8806715d401942858d3e2e820fec25f040106e616b834103de0c044878f4c832b0db41b1830482e313ec3568cce82b30eb40364015800a005401184fb0aea124c28f8d2080db156c0ae81951fed0056036855b08a20052056c29b063e174200ac293015a001406e854d03e609143d28db721d205c42af83a507e219440ac8177041e0f2414f82a104be39c400a81b882b307f4163815882e305c41638a6c815b0a4c12287a51b6e124c2a6800501ba43a47fb815d000a03740f98387074a11a40568a6d059a0a12149c00501ba09c627d857502c31bac5f240ad84b201c420e818480db124c0b0827100da0a4c1c480c7075202b416e82bf058e3ee44f042dd8a9a157c27d857b0f4a36dc4f9889713c6038c4f182cd07e202944e840ad8dd632d42a683890dd645b42af8f0501590a4e2a6855f09f60a4c2bd4271892601b40e7806d02c20b742a6838505fe0c3444b827113ea0cfc613848705fa0c46298834a84e3157c27d85770f521be43d28db704e10c362af84fb0aee1e946db90e914050bfe2af84fb0a9a0a4c2bb42fd859a274a16ed16b00d90a4e3d28db70f4e1c741724161800a0b72036c55f0a9a001416e84fb03e615ec3d3871d00da031c22084930dd60584149406d800a0b7414383850a9a157c27d857b0f4e1c743d28db703e60bf4248889705fe37a412c805101320c34188806d0fea199c2f442ff8a9a157c2bd87a70e3a26fc05b81ad14cd0bf64e782e597b20d547d042dd83620d742ed42af8d5a354a139c3871eea11a42ba8feb05ca086428f85110cde19cc6988ee51a5d09c635683f1066e19cc8d641f782ba15ca0f9c3a3182505c68748a4c824b1ab48854005804e05c40028995001e0b0c4b54005800a003c0fb812482d70de41bb8afa824b05ac0138125001e0b0c4f54125804e05ac0028125039e003c1618a5482d705c40078027000a2c1c509854f202e1c743d381cf03e629f2092c37b0a9e15841cd816b0af6049417e91c6844f3d5c5b141e194262c1c5c7855f03c1088e1bc837b13d507ce2b08270839b0f7453e41718446009c0f989ad0aea157c007896b0936408449c81cd129a05c41394223800a073c00781f3004e088c54982c714a9088e0f985110446126c1574223855e2ea41118226855f15d4252857e84e71e942af802708bd09861d386eb1c09089e1d1822684bb271c7ab8a72845f12dc4f54225893a1d0a013c005039e009a0bbc34504b9009e0138177044a252c00782c3128908960028177004e157c00789450926408449783870ab6311c12f822e806b00d46234177892605da10fc56f06c907de1ca855b0387311c12f8def04e60684100917082ef15842a68575094a15f2020c6cf1a51009e013804108f2104a020c0410926009c0e1404183ee0b1c0fb8005001e009c3d3871d02ee05841d3855f0f4a36dc020815883ef001400780270f4e1c740bb816114ba0afc2348a4a82c3124c24081611b660b1c157416182b2384c15f89ba82b30b3451d4041868a083c12e822502b201040c282dd049607dc0fa804a8083083c8d38beb043e3a64358820f17d60a848b285b31d7e058426c84e10ba61124020421f903a0dc40b680f90992403a052c651202900d60538484804f0914013800f000a00d40f9824f0ab60e546f78c47014a2fac8dc4035806a009a100c3ab1cb500d63d28dbb1b6e30943538feb0ca2455c09b855b001e093c0028575006a))) (q (q (ReplayFast.packedGroup 6 0x16dc35386b10dca410c1aa8651035e041c6ab869b02da133422d90f714c5007600e81e70cee140c007824281ff140c533401d824a00740b1831101fe40340e2424385862bba07fc24307360e3c2b083110af61e9c38e900d01fe0c7c1d440ff87360c7c2b0857b0f4e1c7480d839b238e01643d2831102ca27fc578837b156a09a407f4243968223a43d283d9167d058e5308a69073a0c7c2a58a66803b0074188812502c60c44121900d001e11cc16189e28487158480689f7001e408c5744163828e29841c78a67073a152c2af8d8705b638bc3d386a70ca20b5c1a181530e3a0c9c80689bf02c6369419c8107147a30cc890831b04260854350802902de098c07c41e789f2079a00ec12506220e6400e8242875327fc1d48da5069e07bc0838f00875327fc55b833902c50a6e4778c18803b0c4414d8b4508e6280c16482c305ae2aec00e8af48537008c24d81e8848729845368a6909f240344df854f18321e9c38e8da5156a0b2c08380af147a090c14d4399801e0bba188c3a91b620c421bac4c30af50c460028375023625fc8e68310824b23ac09242938e3a1e9c8f14125824a0ea41cc8125000a046c4bd897f0a9a124c2ae84f90aee1e943d3833f1b6e1c742da8fa1052624c21d4c11b12e90e66092818106eb046c4bb436fa0ee475a092c8eb02490dae2a7831e824b04940c0811b06de157c0368005127224f42a6849321d20dac5e8436f8236157c00289950046153424984f917a243a2092c11b0abe0014092835d135225bc2499020824b13e42a78124860f13e4356830686db13e4092436b8a2213e449e43698a2239e21b2ce1312dd07c627c8503145d060615b818105862b9c1ae84f90d5a333c2a68b3083030adc0c0835d03e240340e2831083e306041ae84f9001e046c0f8897b0a9a333a0c0c181201a0b0c08d896283030ec48ea82c303022bb2188d1e306221e921a5c399063d0c8624d8493135900ce3778032863f478c8a187a4862336dc3fe430da1463352184c30900370c3400d82ae861b105c211842518a10c268d78c5e860b1ad4000428f82ca0a3a181c36906da0d2419043018dd6392a17fc3a30d5a0efa16ed00b0b3d0ad62838b8a847708ec8344171874636ec6db910882c3043c0be816102e10aa628583ae80630cf4303803084bb13fc12e416182c21c42151c38902750a3e27f820283b30cc40ec40c586760312142c4f71b15012e1ca855b1f96012a13dcf5b04b6047a136c519089509763568f7b21d103fe0cf8db70e96309435480fe824f1bbc12e411f823e049c014425d9f8e3da4730424383de0d3c29642419bb21f4a113c5192295089624f84f508c1076619c8ac283af075c0ec874a80af18141e9850708d61df43c08db70eee1e246128feb085610cc18486ab0d52194c02b869d07e615c210fc3410605081e2a88156840315444f4410384b20e9c8ce8def02ba3fdc0818595024107c6356897e83ab159c0cf82251c490096012871a812343a404841cd86c619220abc49f087d002e0ab8ff50015055e0ab800b039a45ac4a986eb0db6192c0ea8241131d075637586db0d3626c465e85490a6a111449f864b05c241a408c871b0e3e36ec3c4868b22ae16942e581371ba6081c4da868d043d0736005815720ba25c40ab800b13021bac1c4916d0552257a0abc1571336002c3319145025602fc86f804704e616a20abc99b056e2602028c7e91f75002e00589ab02ae07340ea898100a207c40e7895283e30e9c12c8101131e45bc6dc871b102e24fc04cc259071209cc04c8219042e04842f48df483ab002c15d89b8839b002c4dc82c712e1055e78a800b9fb6002c061c0c3133a0b0c4b940d5875609b2061c2cf058e259a048d15720b203f406a80028017002c048899d056e260a048c00b044d022e28a90c080c708540b6400b8016018c4b082c91339018e0058063132a0b244ae406380c601a60d0829909e5002e028808b135a26741c9839d04b202446108941001601a2048c33104022642045c08b00160b3c8c9894a8117018c167899480d3464c4aa40639fde018c2ab84630362022c0fc80910c3a17c4034409180c6022c20085571c7210ec24a821d0516345c1b5820f19d5022e04581cd0c0e1254691408b80a209641c985570ad638e40ea80c3011602441fb85e907563882048c44d0122090c0ab408b811610f4107825081170144226808b0122055c13e866504e600a20abc05104b20e4c70b91831cd21f540ab40c380a209ec1c986e11f3637740f781f10d4a030c053868e83f30e4c32685cb0dc107561c99115112207e20e6c2cf12b1018e12e8285091a073410e86051a460a8c2fa85f30bba17c42f78ceb1a2e0004147806303aa1cec35683f2855f35ac6c6841f18c10a8e1c9861b1e9e193404d428593260ae44bc425d892a09743028d230c4209ec756919084f70e4c326804e84e709641d5846684bb0b3c4c9422f981608fc6254229926a265c08c8984839b07344ab82cb12ed089e15d868112ed073615c82b512b105c617f8f5682c314a437e411b800a046c0b085750a4d01b61d4806c823705c408d83a902c201b400a81cd09f6157c11385290a9e0a8c4fd849b0d5a15fc3d287912196132a113c015039a13ec1c4855f05ba1e946db879111a6089c6138229045e1ab40e881371ba2) (ReplayFast.packedGroup 6 0x33400381810ac20e6c0e38dbb0ea20b0c075418191d60aaa075d16313c9039e7f5865105f5023e475800701ce066c2a7808f14a22c1c57b856109260602047c8eb01ce066c0638007047a158405a902118de190424980eb16c6024c0478ac903fe079211ec00714de0b9c53e419b81ce279c0638a13092602e463e40e791d6001c0738473058629541738a4e81cf23ac06382ab07360b0c4f5854d092609dc1228e030d2e278c0cd80e70ca20a8411e84b085570b0c4de4295859e27ca130cf3b0045095e198847a84870e6c2374227844e2c248348af6844f384c18d8b8f02322d8a0f8c3770abe0e7440841c5938641a453f4197997e0ba46c94191940e409457c4181852a15f20a3c3a113d1047e76b82c080df41a438e87a70a061224230403386924022013d02b0045001e1708027000e0494037811f003a00548068033139101be08f82e1004e007400a8147201a01bc2a583ed055627b20a7c0d32209051e1708027071e047c00384bd002a40341a681f106020b5c1d2813b028e15242a581c522b6277434d86ad19aa181c3e786c6828f0b8400383a505ae12f40f88015069a15741ba411f8a9e0b84013800706da0072037c2e1004e001c00e839f063d00ae16b8c22804f0054806802b028e073c00a8027032229441ce8243063e01bc52c4027839e00ac0a38a5d0abe073c015814714ae0e3c00a8263124a1e943d48db70df20d0c08f8c330d36009c52c87fd1fc62942013c3ab04ae179c0138a3a828f00ac0c0814709f218a20a3c02b0302089c1c78015028e0b5c1a1814f023e069c0a98197005107f60b18b0a83030c5401589ed0a9600541d182db063e1a9c2f389ee8057073c0158243030207f488e81cf002a06444e18ccf057a1a9c19f41fd8302073c015824303fa09840e781fd073a46d470982f90e3636dc35e847684c3073c037855f0af61e9c38e8e13073a0c7c547406f802a0e3c1a1811f18661a8416b91211e02053c1d5815300de0f2c42941fd802a06442d780150322157c2bd87a70e3a384c53e4181839e00ac0c089cf03fa0b144e14181839e00ac1308365058a06021b2c2610762073c0158243071e00542ba86ef05ae0d0c1d5811f1866448435083650432301c4294365802a0b5c1a183ab0bf60c8a130c1cf0056005413081cf0056090c2af857b0f4e1c747098015039e3f8c53e43158746153c18a801483230e3c1a68190862b0b6c8e386a7026e16c2015c3c300550bde1d1838284af083c841402b802a00ac1c782d70686095a113c503044d09867f185ae84af047c8a94095812a095a0cdc2c905862742015c02b06860052015c0150056066c1c7811e83fb3f8c00a41918dd63bb208fc2d7029e069c08f402b83fa00542ba83ab05ae053c1c781a7023e0bdc350819102a614742008de505ae00540a781a7023e44dc01591211e020eac14581650aea0f2c42985dd04321bbc6228d050f3a33ca0fec575002a0b5c0a7838f034e047c0c882f71e0244840a986a11e2e14741d583cb22aa214a0d3c1a703f9065e28c808f032d08fe2818b8e837b140c58440c9800233342628d16802b005400782e101920a642ba851f135e2fea00ac01502360b840648315000a26bc1308365047e10441ce816d037a0e6671782db207a45f48e3416d800a05b41cbc4bb063d098600289af05c2032400a8261047f0c5411f4365862a252c4cc83a305610cfe09989ba802b00146d88014847f046c11f855f0af6046c3d287a71b6e1c7419f91f10697001407f836512790cfe4a6892f1c26251211fc54f0a9a24e2117cc0b045e08fc2028c5a864b0b0c556431b8702153c0d741f583ea4564205431585c2073c064431189e2269a064c11b0622001c02b812501920e9419f82d7062a33543d283d921ca26ca18ac955093613e48fb90d48623015c003811b062210441a5431180ae046c092894b000e0e7c158c99504d3153418f41df94fe00ce2a5836c804f181c89240158aea00ca003c0070192015c00380270c5e03fc00a81cb136d009e00381df0c5e009a0efc007000a0c040ef42278a1a2c4a0efc227000a015c80681df0a9e152c8728a3283bf003c2b0858903be28cc2cb8b24844f001c02b8125000a0c042af8a9311a61f9c3c68925151906062818a96800f001c01140ff823626a2003c18100ae09a407f91f3000a0ac41ae82270a0628540038b08844f0e7c2b08147207a471c2bd80cd026e1e9402f82271c5e0ff41fd865118560b5c1a1845b08ba0c52158d1f30b122e3a134c1250561098e2818a568487153c2a589c883cf126c2be41c58a9e152c519416d8236254207fd00d0009015e00e805715ce0d74092801d14be23ec5984057803a049452f856100ae27d4812871d0f4e03fa02bc01d024a297c599854b00ae058e47791e280af00741618b2d06223fdc0838b330a06152c6f780af071222ac0928a5f166a0e8c71782db207a19443538153185e033476c86eb07ea2ce459880f7165e18d402b40ff924a2cca00ec311024a007407f816306021584806864309f2140c1ae89fd04622bba0b1d00d038a0c9207fc0ff02c629a42ae900d137e153c1a691e30f4a1e9c3c8871d063e0e5c1aa81af14ce041c7fe8d57026e1a842db85ff2205058e1808a670a9640344df8a6d0abe24943d287a70f52054c6db871d0df2)) (q (ReplayFast.packedGroup 6 0x7484b829b14f20b3c216408f80de00145048a0f019e05b4002806f003a023c81789c0811f0014037854b0936003c4f282c3140a157c2be87ab0ef21e9c38e87a5003a0ef402f819107d2400c04789d482db01bc00289330abe28242a58a0f093615f43d28dbb1416134407789c0819f01bc0028a09003a0014037854b141e126c1559097019e2702037c1bd003a41740b6806f0abe05e41ae8181038a157c00e85750916071c8128231205e1c6c1de86be838b3bcc118912c837b05b40c0806f236626bc239902b238505b60b6806e830305e4155806f000a0da20bcc4f900dd05b627c82aa81bf147c656406f800a0b642af857b0f4e1c7406f8f3b000a0b642af857b0f4e1c7403780df82360014155835d069501be06f823f000a0b642af857b0f4a36dc077811b000a47c403740df800a0b642af857b0f4e1c743d28db70236007415e909723e20712002c11b000903561618964800b035406f800501ba04961ce80151e760c7c2a6898881ab049406a80f7a0ba007206ac0df132a124c2a6800501ba005409283950ab60074183865101ee035400e4163839e2522092c00501ba037c0ff83950ab6068400e83ab024a26b44ce86ad03d215344aa830702c619440e6824f03e20002092c01d039e04920b1c1a50342057413281c8824b001406e80df03fe04940f482c70581049600e83ab000a037406f825903d2252c4a680990a9a45cc18340ef839e007206fc01d00aa156c1c881a101de04ac06f80bf0bb202f400b40ef81de0072091c3910342048a00bc259075638840ba8016824723f4331801784b20eac7108deb0432005c0bc828081df015447e855b04b215d41d581a5023e048c2cc80e101de01c4377411f91fa156c12c839103420eac0d28e21233a048c0ed821701c208ca07bc64b01be09648c887bc80af0cdc868401d80ae03dc00e88eb0301015e08d801d00da00741628057003a049407b824281ff0cdc12e40f78236047c07b83a1003a04940b182e706d603fa0b1c93b0a960c7c002893c823f23ac00e40f7803a01b400e82c5024a001401183a11e760ac202bc00501b9007607b811f003a015408d8946803b03dc08f8057003a0d7479d8a61088a26fc1738276823f03dc08f83a102d9047e07b805507420e5c1ae40f781ee058c0c085df023e03fa0c0c11b00ae25ec173893082c703dc16c805502c60d7208fc11b037a177c18890be81ef001406e83a3029e473418f401d81ee001400e8a6d07422a6c1348a92803b007415581ca803b157c07b84bb03ce1e946db811f1136007208fc1811ee2299453382e7137e156c79d811f23a2298216dc4f906b903de16d80f7000a0ba40f48b4e85d3015c00282e711f603744ff42db800a034c2ef90e51f061ab45de42c588ea015208fc54b023e2492160c05512890af649a881713290016002800f00a90aae1ae805480df24bc037894e8553472c58342a7877a1c6a13bc225169909ce114825706cd098e08c8cac84af043c0898a14848b152c50441cb800a046c4bf89b7039603fa121cf3b12ed02162af854f010908fe8ff8054847b0d0c2174227866e0aa204cc1a1013103be1c880ee83ff0c8400540ff800a03fa0fec553222d077e2b18ffc803713bc00d41c7882a453a0dec411001506960d2827280a7068c029416b80ae2cda00ec2e10039046e0b2811a824f0e4c8c540ef834203ba086d06f19b902566dd819f0746416404a874a811f126c280808e81d70cd48e040d1870e3b0a067c56111ed02966c789c0811f020c3048430810b45bc60d4055862e0154475808514a21584583854d000e2bdc58481bd0d3e023c24982771f9a2ba43d287a90df20e8c1cc820f00be2a8c1fa833523822c12047c055010a23ac5288b070a9a07f2042c05511d647cc04284ef23a62f3c2d78561047e124c052857c810b03ac00388eb011e01548f9816b07ce049c0b284bd0abe021428c857b0f4a36dc17b851903fe46e2052c7a51b6e0bda042c57b0f4e1e946dd808514fe09dc15f8b3f02e22b2a042c49301721e1c0e380850d3e043485c83d707a623648ab9059019e0344001408584ee015c04282bf074638bc06680a51579071e5378a7b0d3e0f4c85c410d8d3e12840868f8e82d701548f988eb02d615ec3d28db7004603ac00381c7024e47c40b5857b0f521be40118a6f14fe1a7c0ef8a610d5a41443648335148107c618e82a6838f47cc0b5857b0f4e1e1c3d28db7004647c45378a7b038e29fa075c05511d629f42b08b8f124a1e9c3c3808f072a156c02a8b8f000e2d8c34f91f31fee37bc6238107023a029c07584b4838f1a7c8a4416b8aba1584540405582d607c42b0854d00aa090c5e940558a9a07c41cd85610586001c24982770afa015c3d282c915420d24107805482d707c4161800702d62bec58c854b038d07c616188eb14aa1534131800703e2293a0ffc0931ec107963bd87870a5d071e1cd856104ad049e04780070aea049a0cdc6270cb211643e340eb893a127c0da856f0045023e04780eb033623ac11e80cd000e089c87d871a810b2d941d18084833703ac04788eb1386033482c8dbb0f4a091450940eb81d611cc47591bd058623ac1678a5d0336125c5299051059228ea0cdc8eb058603ac0038a4f0abe153c2be87a70e3a41a452b418194f2234c02b40eb811e) (ReplayFast.packedGroup 6 0x76400a8331058609ec15b816b041e0eac06b8db90555007600e8085019d007600a831d05360cb4190801d01af0eac107814b2336459418182df01ae3f4c2e08174803b00740f9808504ca0a942b381710e360c7a190c31d05360074042826506420c74475829a864306440f982a520ce1c9c38e831fa0d201ba00ec01b05c2007218ec33b066e0214132425d86c243ca09ac25d026a29e418d83bb16d50c6e12e813514f20c6c7c4899086370c6c5c0831d1212283a18ec13514f210dc12e431b826a40ac53c431582ca06a48c24135826a3f6c12e4005800a4242188c0051ced076600281d8801700140054237800a08da184c005076d04fe002813e860f001429c4301800a254a17ec00515e50bee0028a6a85f300144c042f7800a249a174c00517590b9e0028bb685cb001454a42db800a26c216cc00516ad0b160028bb08583001451a42bd800a2f1a15ac00515110ac600289cc855f001454842ab800a29da152c00515050a760028a9c853700144cd4293800a2e4a146c005171509ee0028b0084ef00145bb426d800a263a134c00516fd09960028b6884bb00145c1424d800a26e2122c005127d090e00289a2847f001452d4233800a2c72118c005161908be0028b2a843700145914219800a257a10bc005158508360028ab8841700145554207800a2922100c005159d07fe00289f083e7001450c41f1800a288a0f4c0051455079e0028a0c83bb001451841d3800a2b720e5c00513bd07260028ad8838b001457241bd800a2b4a0dac00516a106ce0028a00833f00145ad4199800a2d7a0c8c005168506160028bbe8303001451c4179800a2f120b6c0051765058e0028ba682c300145b84151800a2d220a3c005162905161c0828c826b2dac15b8b3905920b0c5629193160504a62ab8f90809b01341f041258ace0f32051c0a32305047e2ac8dcb0035047619b816081ef159409c84f7077e083435b88c881e704a431040ef83de0e2c6eb827b1e01029e0798c78812701ac1ff404b9ce618c201ac4ad0b4e000200dc00f01ba400400d80bf001e03740d0855b1bde132402580351cc216942cd80a7043500d600780dd003613240258ead017e37bc1ca855b049e00d2025c01b09920e542ad800f01ba14640258e610b4a166c08e404b801e037428c801b09921bbc33f860f1b4e207407c84a30d1a3a1200dcff7009606240c68093044202fc1a4801a814f230412780a703a5012e05f804b01ee02fc02580ee823b04d42f086a48127003c06e85191fee047c05f804b001e037408e809301ef033c09080f719b504766f7815d1fee047427580a70a32156c0d0819909be113a08fc189230d046e00282b51731006e08d801b023d0486002907c823f00141618b14823700145cc8b8b10262b3a00dc3090036046c157841b1ae9046e2138c3c820300145b4869f173103de0028b0d1fb22da2077c0e1041e0932070c00520f10356002919e81a3001489f40cf800a07645b48335159d02fe1378018811300148464019811205142df8019017e061405f8259011205141d59146817f0224322800f01ba145c0a281510ab20e447c587cd112213042a083fd1f1a0f1c10584c91cf60a94032853d045e0d248ef40898112048c04486ef1f8e193408f4089800a02fc7fb811d1bde048408383e7001e037423a909101120adc5a4816b16a20d645ab408987fa022413640bf800a2da45cc869f17262d0c7fb811d1bde0484083800f01ba11d454180d3000a0ff402f8f830f0a1a9c5ff83f9171502ee34a86610d65003e05f8def01763fdc08e8395001e0eac2ac84bd034207346238e21014e129c5f840bf8176003c0a2821707560964070829c817709bc002800f1e2a3fdc0ae811d05f9023e107916680a30e74028400f811e3fcc05f800f011e3fec05d8def1fee04745968a5f033e2ccc1ce8563097a1ab400086930ad606d45988453040d02ee05d80bf9f12023a05dc08f1ff6003c0a78ff5057629e2052c0051b8d023e007808f010a05aa047c8eb001e4034002814f14ed0216002810080df00145cc4055800a2dea00ec005201a2da2007c8eb001d00560028f14801f3cec00780d1001e0054376838c802b00147fb8107002a2d4453587df16ad00560028ff7020e0e8400a8a9104022a5200ac005231e0e847fb81070402001415d8bc4801f003c7fa80051fee041c5418b930fbe2e62007cff7020e003c53e8a7f14c215440a3400f8746003c8728b3d04022cfa007cb9504022e6a003c3ef0f9e1f446db87471f8a1b92002c005002a001c11e801c800b001407b800e800b01540378005023603544c2405586ba0014037811b024a2612002c0050a9e0aac149801d00aa003c05f80af000a153c04282aa800b01548ff800500de28141ce82ab048a0c7a042c0bb063d003e2af806f011e003c0428b7d04620b6c57e408580de141427882ab06ba26441188964801f023c0378005010a033c0b180ef025e15d40528a75149e06cc007851e82c7033c0028085025e023c2a7855f0af61e9403781f306ba408c57e8aff036615d40ee40cf810a023c2a7855f00de00744c8849b04620b3c4b289851822058a042c08f0a9e157c2bd801d00aa096406783a7010a0074155806f039e1e946db87a70e3a0b9453940cf80de023c2a7855f0af60aac3d3871d000a)))) (q (q (q (ReplayFast.packedGroup 6 0xa3200cc019012a0b8411b4095803205840b1809501220a3403682b50c6a051c8728151074a02646dc40958032058c335813f092a0ba434f80418082349200cc0911faa1bb400c82bb167500662ac83950376041c7ea80910dda2e140db8a7b07462e1c2a880191ff62d8408589e9171100667ea86ed003215641ca81c280d3069c8d04019803201a2048c09106f604541bb8379022e0ec408f810501220dec08a81a106ee0de416782b70129041608b8f8b0dd22be44b4833b0f31025658b831b05322d2a048c2cf073a02540bc8a8b0ace0adc5d78b4b0122269419d850b10de0ecc0828051227a04543a88755026e1a9c3288dbb0e2a4124066916915aa436c7334091822e0ec408f8090812b045c21b81a3022e025406381811bb61ba46424095822e045416783b11f160c8414a8299012907c616b81ef1f4a07ec1ac41799fea045e11b81791e76045a0bcc237076202140bc801b04860e742d687511b6e36ec19f82b520ce455c82c8feb184a054409b80cd0ca21a9c8b481bd013a01fc1a98c3482f3045411b8179213d075e1d8801482f31d4c38e906905d1045e81582c48217145c7ef8b8716c2236428b8569022a052438d871f0f1201666dd905922ae01646db81190d3e15442b383a31c4a0754372849d08ae115435586a9122a12e41ea86bd05a637ca050c2bf037902561bd8bd90e3a1d4c16782c3213e058418d8f8b15f1000e6db8dbb06f641648ab8c251fd6439402c80fd0d52194c00183db0129024608a856706f606740b2839d0762154c11d81790b3e43bc16e88a1020a44f43a882a90d5a1aa408b810b1b7636dc0eb802320b215a428b81d500b2028431383db0122025616a809482f304542a9832d02f21c6c55a81811f160b3c05b832082f342f40bc419983320914136811905b5066618882e703cd060615487c082f30ec415b8151059e0a541618f8b15d504560f88181138a06643768a11022a089c5038f3b213e28843a8851702f1089e08a8181138a07c40cc86e9144a1bb45088343044e0f0c15c89f8844f07c40cc86e9144a1bb450889d90c420ce48f34115830227140f881990ace1ba451286ed142224dc15c89f9022a1d446dd8db72092455c7f58fbb019a04dc32886a722d20b2c4ec4115830227140f881990dd228943768a11057227e41d185ad059604520cccfef03e106060f883bb1422060437482cf144906060f8856d0fd505e60f885691f2638920bbc5630d5a0cec0284115940e0f0c4ec40199ff60062047c3ab011d0426166805680070454084810f000503062a980c082e3072c15981b282db05b4132837b03cd05b61bb837f03e5048613282c304f5034609080d0817307e405c823281d708fc03681fe80af04fc3778057049a03ac137818081d705dc14e8085026a03ac83382270e4d03ae0cc8177053a021409a816d217a1c6c0b84057810a05b409a813f066e05e4075811300ae0c540c0417782ee23ac1264177845e40ac0bb422f80da00520e2c337026905de0c08085026a0af40bb8337026e021409a837f050a05e20bbc22f038a060400a8085026a0af40bb82270fc505de2b190e902ee06620f5c1eb0c3e00a2117c181010a04d4087816502da0874199807f055905b600a8347068a09340e2816d027d089e38e8171a0d205e20b6c17901d7021409a8113010a04d434f86ef02e209342858e670e221c4c38c871d0fae41a41f780eb030203740b6806d077a0a720b8c085026a0cd411783a1044e05c40c042278dde021409a819d06fe08948d2906903620d6c38d8e3d074a089a117c6ef010a04d419a8199074e05c40c0819d06fe08948d2906903620d6c1ab871b1c7a089e1a3830d053905c604280bf057e08ba02bc1c500da0a742b38085026a0bdc1d290030332034c2918f831f021c9c39486ab0d52195c3c387150df2015c1268e0702e1015e1488057044e16ec23e4249849218821acc2531f66092a19ec59d100d086619e8337066a086219ec217067a09b20eec69f03b90d3608c806e817302e405a81e88553099c0fc80b5143909ce0fc82a9016a284a12bc27304ae281218ec135021e0c721a5c3df1c36221207dc2bb059e2cfa078c6dd0dbe03c407d433f84860584197828c863f05ac15b826485cf044402a41f9816e02e40ff41c98392154c17341c986f642d40d7827702320b9a0c2c1cb016e07220b3c341243d050e66c8c6d02ce331a04dc55703f101f62eb809a801300245ca8fdb030900261908a2d063e002c0c28bb9072a09ac549856700120cfc09a4009873a142c19d811306ee427c34f8f970286002438b87550d5601fc03e86f91be21b3219fc321145a06141ca82b716a615640d08331834e0a646234321873a0c7c005886f17710c3e187911a863f0c7c7f98184863f2e5418f813505860adc58f823d16a50c7e170831f030a3fcc5ca431f826a06141d8811f145a427c3a9871d20d22ee218ec135022628ca0dcc38b0371047627f811c8607155c45d429596960adc5c642718ac609c47dd41ff863a07fc18f830305290c7e37689e6863b3fbc0ff41258a2a0492015c34100550c0e7fa81fe85bf046416c42ad994e30d4707904e83b313fc1f74175857605c6156822e829713d416d40d7875a07ac78840cf844a01ba00ec01d063a033c198808504d9033e00e832d010a) (ReplayFast.packedGroup 6 0x20e128825300ea055a02dc037006600741a490e0806f020c1a1808300b6047c01b803323ae36ac3184087837a30fa041c05b023e145c01b803309de021c0468083188102360468087004602ec0548f8b01760b3c05983b513c102ee56583b513ad021e043808d01761a7c56540bb81523e2c34f80b281530b0c0ff823b154d023655e82cf058604d47c58aa0810f0b2416682bf010e1a7c57b8f8b0269021e15f82c901663e2c584405b803a021400d80370066016c6208d01010606340e982172332072a02dc1010592074c34f8216806f00dc18380d1010a096402d806187261b3c3de405b824e04fa01bc05b006e155c7c58393020a09643de90df0d9e0eac0784037847a3e2c0824033806e00cc03081051f162a7a030c0370066062402dcff501d900de019826301a100ce05480bb003a12f410e818f030e062c0b28cc9194e03f402d80330d6213543578cf7002a01840b7813d19fe1c2c38787310e7638dc673823919b600dc3d14033811a021c019832701c2022411c83930c96206c14040bb8a3a02a60548517023e023404380cb0ad602ec2fc8edc81773b5472b40a98a2e021c0c7818711d602a406d832a811f023c01980bb1845039634a86b28153434c82680e5015211740ba8ff50ad60bbc2ab85c7233905d6072845d015239cc1af8ff505de09fc11c856b064e18ec194847e829b286c15d89f6820b06fc08240898112015c15d81908217015c0ba82c705f903b607682c9059a0afc58740ed81da0b1c1678aa281db0c9456840b381660b3c1648ade81672e6c1668aca8163000c0eb808504ee0ec41ce80b103d2060400585ad06121d446dd902b02460abc83381b48163021413b909f0ea61c740e4400381da002c0018233213e0b2457d810b154a3e24159400396320ec411980ed0016047c0ff8553044622643a887531b6e1c747df9069156a06bc58d8afb016602c408385690a2e000c52a814d0fe6064c1a7811a800736dc7df82b7184a3fac00181d50d56066a076cb19073a0cec437850b03fe0f9c07682ad15f608cc164810b154a06dc159c3c314a903b6119807701020acc3f3872b021603b40db905914a90ace1198fbf01162c6a156c37708c909d61bd8274855315640078f9501b9045e08b8a7f1fb60b92153c3412111045e08b8ff505c9045e1678a968033024400c81170ee90a764e180b714f9046e08d818f1d69080626e8e38820b080408282bb155d08060828ad0823723ac08d405180a2099208dc343068e080408d82c904c9046e1a183470236006c14e81f3054a0a9c0678022854f0d0c1a3801b03e601bc1539068853b0d0c1a382c90403006c10b82010395098681582608403080414ac23b03a5046e1a3811b04020b0c1058263860e06261c983ab099d046e1a183470036063c0c482c904ca07cc08d826300dd0a360f980cf04c901462b186ad00a100662198018850b107c00c426f88420062041c083003109a6247801884af144c00c424d89320062121c41b003108de20c8018845f109400c4229881e0062113c40d003107ee204801883d7101c00c41e5880600620f0c4290031073621380188387108c00c41bd8c1600620ddc6050031069e1d681ea81df0d3c077419d84b2073204cc099045106061d8801a814302841e24179860602120b1c0a10cf5040e0d08102807f15643b8803f0f35058620b801882af385401c41518a12006201ac0350cf9052612c8385074e0dca0a3c4af143502060408018822f15440f2411584fa193a085c2c323b1041616482cd05662d12021c04300f90296123862080fb1f6c03e83e48143155c0424055858e0b341054053810a014c1aa83a307420aac0b5902b03a209a409b85630d5a016402a4053814202140d48165014a0aac1c480530dd645b410b902b04d213fc3568105057e09ea082c6eb0db60664097851f0b4a3b046624053810a0294155902b04d2158c7d084ff0d5a1f8c3f2871d1bf603340b580e303a21b6409b8053099609ec2949016819b0aec02b40a5814a0a1c05040a581420214052816b2006042410b40a1810a0994164821702420284066866323210336042831e814302140eb82648133059412b405f873a017a04ac1e71e7607ca01cc44d00720062048c3d30031017e2b186ad09fe3f5a02cc1e12231001e19b84ff0d5a158c0034019812a0244146855700b200647358a7a80b30254048828d003229ec7c48521012a024400c902b14f500660488095051a155c7e08091003202545ee8099171204545c3828d171a439459d80590a2e264c0d6871b1b7636dc02f90591fd6135426b82cd019a19448b48ac680b302540488019022a2e348728b3b17ba02645c48b870aa6016480b8149035a2c1411e899280b3024404a8b85003204545c690e516760a342b488d90e361c7c6dd8e2500be1e2482c854309b601640668b610786179c14c809d2081026604a8091013213bc5c3849f003204542a986ad0746159c0488095051a06748f88f8302ae1f9406684531bf6131c1f48e568133024404a8eb5051902567ed80951e0a025418b8243003204540b0810f071245b40b181bd013a02dc03f8c29185a462423640958dd6015c1c4813b059a06f200cc099012200645c68ff5012902667ed809581220a341c3801900ae02540a386eb22da028204ac091088a)) (q (ReplayFast.packedGroup 6 0x142c08982150d623eac46440898dda1bac02b806d0111031610c833705564394801816a8183155c374858680df030459f806f1f160aec5cd40c1839e045c0378f8b1736439459f80c1132e0e8c8478b97024a464c0dd8081095103060378f8b1736439459f80c10e36047c50a823d16ca205c5c740c19b6e47c45cb80b18252020a02dc3490235014631080050c4500360068014803b1bb408f401b9ff602fa007c01b001e005200dc8eb010a01b409781992056033c06f400fa2d600360068085001e020c136801d04ca0344815802300a20354091831e801f006c006800f02b2003200dc2610019003e02d8026801b0214006801d0106005c0cc812f194e0d4c007839d0036045c18080c10555006e12090b5028a02c2007c26500de0a9483485670e3636ec1e08523032100360078023003603a403782a505360e8c2b38ff703ee040400e91a10a1603140068fd70516034c353822b02f63a6c64f40e980363fdc8d080c5056e0032062c3950ab62222007c0e9001e03e47fb81071e760aac062826c81f301bc15282ff053503a6146816d003a3cec02840cf851e052c10140b98f5e0014756409b8baa0452010c021002d014e12680e8800b00140678d2c800b033c2e785cd0b92185430b800500a602e4264809b018e043403d80e08173185c30a85cb000a033c90080538dde132429291ff018e02e463e40059d6a033c2e785c90b96185430b8163099233740028017001604bc0e3819700a503ce0758d08817b02f463140f1989235440fd8d54817b02f46b740ef83da1482076c0ed18ae31247928c6281db07ec05e86d11aa903ae61d81fb1a2d033e30a8617019e03a6134800881c730dc1148d0681c3000c58340cf8c2e0932019c095006630dc11b8c3e8067073401940bd83f6090c6c140339a1a090c0194047808e361463281fb1ae102a631080288077337481a803b1899011e0238d650452314a023c243008d02560198c3a811b36840e68d9480c301846bd8d95048631aa030c0611ae608bc62a406182c20a1463340559a5a090c622404b9a2a34b40f28d1e805b345469c82371a5900a606780291a1a079468d4029846e089c6834021821e014a00bc017010a0084158902b012a0b02010c017004207fc0f982b70366464c16481ca8043005c16181f2802f005c158828700ae0084872808d036500861438108802f005c0e582cd02e2012c7068056802f23ac122902b05820d1400b81b301c607441078db51b662fac0ad815505421a9c0f3825f0052194401685630c061b8c3f284ff066e0bca00bd15120560b042b188eb048a1bac02b8f710fca1be404281e703ba0762006c0850ab60e5440e8fc70d36003400b80210dd600747fb81070176015406a839d07661d446db82c301ce08fa02ac3ab003a0684152826504620df41e0874505d60b440ce837280430084027c057002e00341638057035203ac8018054802f00347e3810b0dd60382006c81d072a156c04281a104ce02fc0278cbd003a37bc0ae8ff71cde02f400580b1002e05ac17d819106ee2f34401875100460ef416c800d0a4a43c405440178256176400b404f8042021405f881d0d36013c0b582fb05f2423c19b85670746067c16c86450b4a044c285866911923f5c09b86a7097e0c4a027cfc7103a0e540d0837104b202141d3814900c21a4402781db042203e206dc2cd05760b1c10382fb045a03aa068c05303cd033e68b8d0903d6348a065c25907560a6409840b181620a4a054c081015102ee0768ff501a102ce28a8200815305440488c4e8107020c002c005011f47fc47580570113042c1638055200608fa041c2870009012e0ff82bf03950016042804b00360c7c0028083069a07ca041c005010a006c025831f056e0b7c0d9400580960c1c1a488eb010a006c00f8dc301c2022404182b7036600141c9864b003a43e464c80e904e9020e152819101a60e4c3258dc30692007487c8c98809700744758085003605b4041804b054a01bc080826520d2046438d871f0e920bb40f1801502560f04068404b8106021402582c9052a085a025c2cf00ae0b0c0418085003e370c14b804b024208ec10d404b84b2012c1164083810a006c00f81f3059e0b0c164805703fe072c12c8beb1b860694025c3930c96082200fc01f006f146c28c80370096008c0428095003e146c28c80370096008c042816d003a014400f851b0a3200dc02580230106016c16782c900ae089482881d28107021418f805b056e06cc11282d880b7033c0f9404b803e146401b851b23fe0a1c09f805703620b1c10d81ff010a089413d401f803e012c8ff805b011e015c02a83510106054c3ec408f850e007a046c1cb20060ac2041c0570216083c02a405b8a3a012e7f9801e806f003c06e40339a4609bc684401f80b6145c01b80330692007c041404798ba0794632401f80b600cc01b801f009623ac023811f23ae447c31840478c2a0d24107824b008e3e2c1024047808e475a025c6110692145c08f88eb009602340478133041e060c760824b032a0dbc5f5408da3ae33ec318404ba08e08f407782130095007e01b8033003e0d3c04681f105dd007e019803700b6047c28b8023003e02361a4820f206e03cc2f885ef0511007e00f82cf0119007e09a8147044a007c5cd408d857603ec59682250299) (ReplayFast.packedGroup 6 0x96036809d187d005606d80a10726009402980170352070401b800b0102005461d802107d6010c03d8054804b005c050808f003e020c005803500ae012484780cb00160444025800901920094861404b835243940258b4e81972d5487280ca806b01bc01a802281831c6c85a82cf0011028601b801706f60e6c1d8800b0676308484a886f0012008c06282b900a602848c98b4c813f0304078409b80b6027a01dc09b0076120a060c2cf01d9012e24a804a817f02fc060403b817e00ea029c0bf00a503c605f814c81df02fc0e240c3817e030a076c0bf028d03ae05f831c81d302fc17740e3817e19e2028c0bf00a1037e05f8b9a81ab02fc59240d1817e28ca065c0bf1785032605f8b5c810b02fc04240bd817e2a1205cc0bf168902ae05f8134815302fc58740a7817e286a052c0bf1405028e05f89ce801302fc0044095817e025400440a18102027461d409585762cf2049c4ef011d017e19d805e81230244684408d83de087a019c0bf0065022605f861c810b037451b4075817e2782038c0bf15a1016e02d852a80db02fc310401d803a037a027c32f05590036027800d00e20bd2006ca1300da068c01b800b02f203545b1835f06c60e4c0878b07018e09cc0a2871f0e2a01d400684ef066e05fc03b80a7012a31ca03ac0d507260bd2027c037001629f41d180751cc22074010908f009d01d653e805580aa2d8c509837f006e002c53e8017066e423c011808f019a2e3c27780811aed018605f82f5006e07bc0308283025a059a030c1ef00c2015453e86cf00e70e3c1538c2680c3015453e80bf071e05e407486a3184e0b5c1a0862b1f52193c050825b042a07d40d34055971e02fc1d1805501a2018202ac055142600dc0058069a11e0372030c00921ca2cf401b800b010206ec1e184a880ab00dc0d4800b022203f417f8023002e0e3c05f80830696014c01980411955013e06880228097002c05b8111192604b466140458746034201ac565027213fc088855301ee0d540268d8b0d6e0162017c49f09ee12ca016c02f006a002c017804519a6013c025802d00d60c2c75e8d0502d232ca022ce4d005f011402a8c450c0609bc0e68d73003e00ba02ac06118da388c02a8c5480c334b40308e2304863452030c243008a007c044802f801638a4017404580c2388c02280691b3208bc636406983c2070c633404580c2388c0468c6a807f0c5c005403d808a01a406590748023004401e803e809b10e40fe4047822604644974041a2ba3aea01bc01f01f900d60398035016201d4194805b064d00d605f804100a200dc18b84e9006a008a020c037009a00a201bc037008e010201bc037010a0c5c05f8e2700a2014c0494041806e00a401b8085031e02fc029804080e7005c02e404199f2389c19485791a4500ce03980410065026e2f98005817e001204ac2f1025d01ce03980f28127021401181870191022662a81cd1af901ce07181e5048630e2032ccab02e633e2023c4431c9901062f98004807717bc002402f80ee03d40e68142804300bc3ed8071004203f40298f43007601cc04a403b805e008407e8f4300e2014c3ed80390172305400286210bea099c2d1821d0d9e011c02087390e6200ec04d91d6808303c405e80ed0da23132017c071004203f43198053005e01cc2fe80ee805f03f4010807100a600bc0208235013a00a42e48623182a00142fa82490daa3a642a2404181d6386c684402f830e386c04a8d0900e603aa010c0711c3600bc0108c15005100860178021090602e40144021805e02a4017802104fa475c052802880431b54133821d008203f401080651d7a1a64051802f011200a470b80b90156303413f404180a600bc01c80050bea17743b380f10d9e011c5f3803b8076404c66e402f805e0fec2f9805301fa18cc70d85211a46010404a818f23c900be07e8089004200bc36a809281df01041828d228127024c08081a1049e311c0778d4c8203014c00280c71a4631f40dd81f90011024e0298005010a024c080402f80a6099c00286330d9e17a412a802f012633747ac8094805f010469185b904aa01d40498ceb005e30ea080ce1b012903f600b808e81f70f2471f40f98ac643546128fbb14c100660dd801881832c3c05a8a1a801b0304006401d803a0032074ce010019037e154800c816702cc00640db9fb6003201fc03f0019010e021800c80fb01f400640d59f4e0032069ce5700190346092800c8117022c006405d80ba0032067c26b00190336231800c818b206400640bf9fea0032047ce39001902262c1800c810b145c00640838a2a0032038c6e9001901b62b6800c80af1bb4006404f8b1e0032010c5850019006e2ac800c802f155c00640159d060032007c00d0036002a002c621000a186a006c00f050e0032007c015011e002c00a8017001e015a00bc04f010a034400b837f004201b202bc057071204ec166820680db01b409f86ef07120e9400b8057059a0b1c15d813b030a083410581ab04b24632036c13f0dde013e1c391a9009e040c044404f8dda01b402780710dd61bb408540719fee021405f822a809f1bb4375806d00e2033402740718dda020c367808900161bb43758057010a01b416682bb019e031403840cf80da06a406d40718746159c376808500e205ac106908f068a06c412a82d90c7a))) (q (q (ReplayFast.packedGroup 5 0xdec1bf8355002a008c00481a916c600c40308ac88027003c08b800f0012005401184ff022208941678a6f0d5a004c09b801d22321c6c38f8db70e2a03e4733802b1481007600780150046089400482cf14de0b5c1c781110aa60d541c080311f6e2944520869b0119004e35685631ba201646fd83551ff1000600a80231212005401180090352004c61d8495171e1ab41128b6300020cf42f880610111004e0028017002610ec047401380fe004c0048ac9092a02dc0d48165003a2b2a009c0050c260094069845d0025009601080d90027008400a80230d5a158c00481a902ca000435980e50b56035c255813706320474009812f16c612540324021801e00240d4816514fa0a7408b8495003b31f400dc111025a32aa002c009049a020461d816500120054040809d03520fac0128247000a008401b8283000500160128037000a000a00ad02b001e002406680810352059408b8111002a093461d4015801e0fac0208c71059e0a72001c1a9016e02d4001827280230b3c1638b08800b00142fa805100da00b462280fb00ce016c12383ad064643c412e4009802a037c00887130e3a0022008c01501be004438f8009a4160022008c00f002a037c088850b1cce01c400880bd0aa61e2400d81b9004607bc0d18393075a0b5c0af829f00e642a4031401b801e1e243a4801501be0444285801104ce03bc055817f02fa0dfc8d282250d3e0a4403c82d305da05047a080ac802b0cec1ce8c2100110046008830f05860352008c00f017a037c054838100220b8c09b81d101d1004606f81110a1606a405f81ad0e3e1c5473380710e361e446db832d01de0b5c008802303be43a409b8c230171004600780bd0b8a083c074400f802a0044007908f0036031406e400f802a007406d800f0185004600a801d0016004400ac033002a423c06d8022802b01140198029002a020401a802500ae026c6224035804a0934711803501220b3c5094035859e2852019c015005200fc07e801f059e24d2014c0150052002c18b801d0162008c019814f014900ce18b80b1004600740538f3b01560f0c1648074805300540b28029006a00ec0228081054600ca01dd08f010900d601a908f004500d6053839b02ca033412b808101a2013c05582b7014a0f0c019c03500e900a600d8011018a01a2008c1650066004404b8e5d00d60e5403e803b005100ce1108032806b02740368086804b06ec1268d22802b005401a81a9018e010c18b800b010200dc05b80b500120aec0dd8aed20060092021c0e90176010c1bd80c11b6e039a021c1a9018e09cc01bc05318f900d606680db002e008c847805d0015) (ReplayFast.packedGroup 4 0x26007800707ce000c08b839d0d3e142c02780770102022c02f8022800f003c001811714de1a7c0898a7d017a12541ca81a10a1605946f78ff7015e00f41158a6101fe037405980810031000e0ac8017000e024c0048003018a008a003c001142a142c00380268013095c013800387c60cec001817d059e03aa003c00102ca285450280990ac61ab419b869f000e0d547eb4005859e028a001c92d0e21000600481a90002031c0018005092a31f2002c005171e00040708381000a005401181a9009a1a6c0064005802a24240114001802a008c484800100ee005401184ff001206a40b2806f0222001401280b7092a482c38f87150f1205fc0fe86c118fa04b46604005802a008c03782250042068c0028b6305320252002c001000a111c00480b7092a00ac63e4001802a008c00e81770002007400981a3002a008c00d80b70021006e00080090052125400d8c7c8057005401184ff03520594037812d2449006e0d48165003601ba014c001004b007400981a3002a008c008c06f044a44645b1871b053236dc8748b3c800300740008015004613fc00885530222127c88c871b0e3e1e443c4802f07a200e41f4856304f100460088008803b00240d4801d016e125401280c718f9009600a8023003a0dec1aa8fa10fc61c74905806e803b)) (q (ReplayFast.packedGroup 2 0x40d08003071e005c002800706622982003c00f057602f2002c00f01c600040d08003071e005c1984001801e000400289c3039e027a002c001000a0b3c0684005800a40ac01186ad07c609c2002c00f00020012001c00f000205940018117000e271c09780a3138212540238caa800f001c00482cf0155) (ReplayFast.packedGroup 0 0x1fa007c00580db00060e3c00080cf001e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26125 : (runProg 6 (evenMask 217) (s26125,get4 s26125 0) p26125).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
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
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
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
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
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
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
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
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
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
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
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
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4287 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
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
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  intro h8 h16 h24 h60 h63 h64 h80 h88 h91 h102 h103 h104 h106 h124 h126 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u27 := (R u91 Z1360 91)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s26125 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4087 u102 102),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z932,Z5110,Z932,Z932⟩,⟨Z1818,(R (R Z6334 u16 16) u80 80),Z1818,Z1818⟩,(R u113 Z2617 113)⟩,⟨⟨(R u8 Z159 8),(R Z4278 u102 102),(R u8 Z159 8),(R u8 Z159 8)⟩,⟨(R Z1143 u88 88),Z5262,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R (R u103 Z2025 103) u104 104),(R (R Z6943 u16 16) u80 80),(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,(R Z2887 u104 104)⟩,⟨⟨(R u65 Z434 65),Z4576,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1354,Z5438,Z1354,Z1354⟩,⟨Z2253,(R (R Z7441 u16 16) u80 80),Z2253,Z2253⟩,Z3352⟩,⟨⟨Z593,Z4974,Z593,Z593⟩,⟨(R u29 Z1508 29),Z5639,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R (R Z2461 u16 16) u64 64),(R Z7771 u104 104),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,Z3674⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4132,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z992,Z5151,Z992,Z992⟩,⟨Z1834,(R Z6602 u104 104),Z1834,Z1834⟩,(R Z2679 u124 124)⟩,⟨⟨(R u1 Z195 1),Z4350,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1197 u88 88),Z5314,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u45 Z2090 45),(R (R Z7078 u16 16) u80 80),(R u45 Z2090 45),(R u45 Z2090 45)⟩,(R u126 Z2979 126)⟩,⟨⟨Z491,Z4675,Z491,Z491⟩,⟨(R u91 Z1407 91),(R Z5488 u106 106),(R u91 Z1407 91),(R u91 Z1407 91)⟩,⟨(R (R Z2292 u106 106) u124 124),(R (R (R Z7461 u16 16) u80 80) u104 104),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,Z3455⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z5014 u106 106),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5743,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u113 Z2510 113),(R Z7822 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4172,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1025,Z5197,Z1025,Z1025⟩,⟨Z1858,(R (R Z6790 u16 16) u80 80),Z1858,Z1858⟩,(R u126 Z2762 126)⟩,⟨⟨(R Z294 u72 72),Z4404,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u24 Z1214 24),Z5346,(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨Z2198,(R Z7266 u104 104),Z2198,Z2198⟩,(R u60 Z3067 60)⟩,⟨⟨(R Z538 u27 27),Z4917,(R Z538 u27 27),(R Z538 u27 27)⟩,⟨(R u91 Z1441 91),Z5536,(R u91 Z1441 91),(R u91 Z1441 91)⟩,⟨(R u109 Z2322 109),(R (R (R Z7485 u16 16) u64 64) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3555⟩,⟨⟨Z724,Z5060,Z724,Z724⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5838 u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u49 Z2529 49),Z3816⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4220 u102 102),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u93 Z1083 93),Z5224,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1936,(R Z6857 u104 104),Z1936,Z1936⟩,Z2820⟩,⟨⟨(R u103 Z345 103),(R Z4520 u102 102),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1307,Z5403,Z1307,Z1307⟩,⟨Z2235,(R (R Z7408 u16 16) u80 80),Z2235,Z2235⟩,(R u126 (R Z3209 u125 125) 126)⟩,⟨⟨(R u91 Z558 91),Z4948,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u93 Z1485 93),Z5598,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2386 45),Z7734,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3635⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5084,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1760 u102 102) u106 106),(R (R Z6174 u16 16) u80 80),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,(R u49 Z2577 49),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4099,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z958 u27 27),(R Z5120 u106 106),(R Z958 u27 27),(R Z958 u27 27)⟩,⟨Z1822,Z6350,Z1822,Z1822⟩,Z2647⟩,⟨⟨Z176,Z4296,Z176,Z176⟩,⟨(R Z1147 u88 88),Z5272,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u103 Z2029 103),(R Z7001 u104 104),(R u103 Z2029 103),(R u103 Z2029 103)⟩,(R (R Z2891 u88 88) u104 104)⟩,⟨⟨Z465,(R Z4600 u102 102),Z465,Z465⟩,⟨Z1358,(R Z5457 u106 106),Z1358,Z1358⟩,⟨Z2257,(R (R (R Z7445 u16 16) u80 80) u104 104),Z2257,Z2257⟩,Z3422⟩,⟨⟨Z605,(R Z4982 u102 102),Z605,Z605⟩,⟨(R u126 (R u93 Z1530 93) 126),Z5711,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R (R Z2483 u80 80) u104 104),Z7776,(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4138,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z997,(R Z5159 u102 102),Z997,Z997⟩,⟨Z1838,(R Z6730 u64 64),Z1838,Z1838⟩,(R u113 Z2708 113)⟩,⟨⟨(R u65 Z232 65),Z4356,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u24 Z1202 24),Z5321,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2150,(R (R Z7192 u16 16) u80 80),Z2150,Z2150⟩,(R u63 (R u60 Z3000 60) 63)⟩,⟨⟨Z502,Z4694,Z502,Z502⟩,⟨(R u91 Z1411 91),Z5495,(R u91 Z1411 91),(R u91 Z1411 91)⟩,⟨(R u45 Z2298 45),(R (R (R Z7465 u16 16) u80 80) u104 104),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3463⟩,⟨⟨Z671,(R Z5023 u102 102),Z671,Z671⟩,⟨(R u93 Z1582 93),(R Z5757 u102 102),(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u113 Z2514 113),Z3760⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4192,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1035,Z5203,Z1035,Z1035⟩,⟨(R Z1865 u104 104),(R Z6810 u104 104),(R Z1865 u104 104),(R Z1865 u104 104)⟩,Z2773⟩,⟨⟨(R Z298 u102 102),Z4428,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u24 (R u8 Z1218 8) 24),(R Z5364 u102 102),(R u24 (R u8 Z1218 8) 24),(R u24 (R u8 Z1218 8) 24)⟩,⟨Z2211,(R (R Z7296 u16 16) u80 80),Z2211,Z2211⟩,(R (R u60 Z3075 60) u64 64)⟩,⟨⟨Z543,Z4924,Z543,Z543⟩,⟨(R u91 Z1447 91),Z5546,(R u91 Z1447 91),(R u91 Z1447 91)⟩,⟨Z2329,Z7516,Z2329,Z2329⟩,Z3566⟩,⟨⟨(R Z771 u80 80),(R Z5066 u106 106),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5970 u16 16) u80 80),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u113 Z2549 113),Z3825⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4232,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u24 Z1098 24),Z5229,(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨Z1946,Z6863,Z1946,Z1946⟩,(R Z2835 u127 127)⟩,⟨⟨(R u24 (R u8 Z356 8) 24),Z4532,(R u24 (R u8 Z356 8) 24),(R u24 (R u8 Z356 8) 24)⟩,⟨Z1327,Z5420,Z1327,Z1327⟩,⟨Z2239,(R (R Z7413 u16 16) u80 80),Z2239,Z2239⟩,(R u126 Z3304 126)⟩,⟨⟨Z568,Z4956,Z568,Z568⟩,⟨(R u93 Z1490 93),Z5603,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2409 109),(R Z7741 u104 104),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3644⟩,⟨⟨Z906,Z5092,Z906,Z906⟩,⟨Z1765,(R (R Z6294 u16 16) u80 80),Z1765,Z1765⟩,(R u49 Z2588 49),Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4108,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z969,Z5138,Z969,Z969⟩,⟨Z1826,Z6414,Z1826,Z1826⟩,Z2661⟩,⟨⟨Z183,Z4320,Z183,Z183⟩,⟨(R u24 Z1158 24),(R Z5280 u102 102),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z2044,(R Z7012 u104 104),Z2044,Z2044⟩,(R u113 Z2928 113)⟩,⟨⟨Z472,(R Z4606 u102 102),Z472,Z472⟩,⟨(R u91 Z1391 91),(R Z5464 u102 102),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u60 Z2261 60),(R (R Z7450 u16 16) u80 80),(R u60 Z2261 60),(R u60 Z2261 60)⟩,Z3432⟩,⟨⟨(R Z612 u80 80),Z4987,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1534 93),(R Z5719 u102 102),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R (R Z2487 u80 80) u104 104),(R Z7799 u104 104),(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4150,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u24 Z1002 24),(R Z5173 u106 106),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1843,Z6770,Z1843,Z1843⟩,(R Z2731 u125 125)⟩,⟨⟨(R u8 Z249 8),Z4378,(R u8 Z249 8),(R u8 Z249 8)⟩,⟨(R u24 Z1206 24),Z5330,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z2157,(R (R Z7200 u16 16) u80 80),Z2157,Z2157⟩,(R u91 Z3045 91)⟩,⟨⟨(R Z509 u106 106),Z4907,(R Z509 u106 106),(R Z509 u106 106)⟩,⟨(R u60 Z1426 60),(R Z5512 u102 102),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R (R u45 Z2312 45) u61 61),(R (R Z7469 u16 16) u80 80),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,Z3489⟩,⟨⟨(R Z695 u16 16),(R Z5037 u106 106),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1606,Z5774,Z1606,Z1606⟩,(R u113 Z2518 113),Z3764⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4202,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1040 u88 88),Z5211,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R Z1870 u104 104),Z6842,(R Z1870 u104 104),(R Z1870 u104 104)⟩,Z2787⟩,⟨⟨(R u8 Z305 8),Z4451,(R u8 Z305 8),(R u8 Z305 8)⟩,⟨Z1254,Z5369,Z1254,Z1254⟩,⟨Z2220,(R (R Z7305 u16 16) u80 80),Z2220,Z2220⟩,(R u126 Z3196 126)⟩,⟨⟨Z547,Z4931,Z547,Z547⟩,⟨Z1456,(R Z5554 u102 102),Z1456,Z1456⟩,⟨(R u45 Z2334 45),(R Z7589 u104 104),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3614⟩,⟨⟨Z776,Z5073,Z776,Z776⟩,⟨Z1712,(R Z5998 u104 104),Z1712,Z1712⟩,(R u113 Z2553 113),Z3859⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4238,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1114,Z5237,Z1114,Z1114⟩,⟨Z1950,(R (R Z6902 u16 16) u80 80),Z1950,Z1950⟩,Z2846⟩,⟨⟨(R u24 (R u8 Z363 8) 24),Z4538,(R u24 (R u8 Z363 8) 24),(R u24 (R u8 Z363 8) 24)⟩,⟨Z1336,Z5425,Z1336,Z1336⟩,⟨Z2243,(R (R Z7421 u16 16) u80 80),Z2243,Z2243⟩,Z3318⟩,⟨⟨Z575,Z4961,Z575,Z575⟩,⟨(R u93 Z1496 93),Z5612,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2421 109),(R Z7745 u104 104),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3651⟩,⟨⟨Z921,Z5097,Z921,Z921⟩,⟨Z1789,(R (R Z6310 u16 16) u80 80),Z1789,Z1789⟩,(R u113 Z2603 113),Z4056⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4126,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u91 Z980 91),Z5143,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1830,Z6534,Z1830,Z1830⟩,Z2673⟩,⟨⟨(R Z190 u72 72),(R Z4333 u102 102),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1192,Z5298,Z1192,Z1192⟩,⟨(R u8 Z2049 8),(R (R Z7071 u16 16) u80 80),(R u8 Z2049 8),(R u8 Z2049 8)⟩,(R Z2942 u125 125)⟩,⟨⟨Z478,(R Z4652 u106 106),Z478,Z478⟩,⟨(R u91 Z1396 91),(R (R Z5474 u102 102) u106 106),(R u91 Z1396 91),(R u91 Z1396 91)⟩,⟨Z2277,(R (R Z7454 u16 16) u80 80),Z2277,Z2277⟩,Z3439⟩,⟨⟨(R Z616 u80 80),Z5006,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u29 Z1555 29),(R Z5733 u106 106),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2506 113),(R (R Z7807 u64 64) u104 104),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4163 u106 106),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1018,Z5183,Z1018,Z1018⟩,⟨Z1848,(R (R Z6784 u16 16) u80 80),Z1848,Z1848⟩,(R Z2756 u62 62)⟩,⟨⟨(R u8 Z263 8),Z4399,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨(R u24 Z1210 24),Z5335,(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨Z2161,Z7221,Z2161,Z2161⟩,(R u60 Z3060 60)⟩,⟨⟨Z519,(R Z4912 u102 102),Z519,Z519⟩,⟨(R u60 Z1431 60),Z5517,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u109 Z2317 109),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3500⟩,⟨⟨(R Z719 u80 80),Z5047,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R Z1655 u80 80),(R (R Z5798 u102 102) u106 106),(R Z1655 u80 80),(R Z1655 u80 80)⟩,(R u49 Z2524 49),Z3794⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4212,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u93 Z1070 93),Z5216,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1894 u39 39),Z6849,(R Z1894 u39 39),(R Z1894 u39 39)⟩,(R Z2810 u39 39)⟩,⟨⟨(R u103 Z341 103),Z4513,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u93 Z1286 93),(R Z5385 u102 102),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2225,(R Z7387 u64 64),Z2225,Z2225⟩,(R u126 Z3202 126)⟩,⟨⟨(R u91 Z554 91),Z4941,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u29 Z1475 29),(R Z5568 u106 106),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2359 109),(R Z7607 u104 104),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3619⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5078,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1734,Z6130,Z1734,Z1734⟩,(R u113 Z2557 113),Z3866⟩⟩,⟨⟨⟨(R u8 Z146 8),Z4256,(R u8 Z146 8),(R u8 Z146 8)⟩,⟨Z1138,Z5243,Z1138,Z1138⟩,⟨(R u103 Z2021 103),(R (R Z6935 u16 16) u80 80),(R u103 Z2021 103),(R u103 Z2021 103)⟩,Z2867⟩,⟨⟨(R u24 (R u8 Z372 8) 24),(R Z4563 u106 106),(R u24 (R u8 Z372 8) 24),(R u24 (R u8 Z372 8) 24)⟩,⟨Z1347,Z5433,Z1347,Z1347⟩,⟨(R u60 Z2248 60),(R (R (R Z7436 u16 16) u80 80) u104 104),(R u60 Z2248 60),(R u60 Z2248 60)⟩,Z3333⟩,⟨⟨Z585,Z4969,Z585,Z585⟩,⟨(R u29 Z1502 29),(R Z5621 u102 102),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R Z2457 u16 16),Z7750,(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3656⟩,⟨⟨Z926,Z5105,Z926,Z926⟩,⟨Z1800,(R (R Z6321 u16 16) u80 80),Z1800,Z1800⟩,(R u113 Z2613 113),Z4068⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4088 u102 102),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z933,Z5111,Z933,Z933⟩,⟨Z1819,(R (R Z6338 u16 16) u80 80),Z1819,Z1819⟩,Z2628⟩,⟨⟨(R u8 Z160 8),(R Z4287 u106 106),(R u8 Z160 8),(R u8 Z160 8)⟩,⟨(R Z1144 u88 88),Z5263,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R (R u103 Z2026 103) u104 104),(R (R Z6944 u16 16) u80 80),(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,(R Z2888 u88 88)⟩,⟨⟨(R u65 Z440 65),(R (R Z4595 u102 102) u106 106),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1355,Z5439,Z1355,Z1355⟩,⟨(R u60 Z2254 60),(R (R Z7442 u16 16) u80 80),(R u60 Z2254 60),(R u60 Z2254 60)⟩,Z3357⟩,⟨⟨Z595,Z4975,Z595,Z595⟩,⟨(R u93 Z1527 93),Z5643,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2467,(R Z7772 u104 104),Z2467,Z2467⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4134,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u24 Z994 24),Z5152,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z1835,(R Z6614 u104 104),Z1835,Z1835⟩,(R Z2680 u124 124)⟩,⟨⟨(R u65 Z221 65),Z4352,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1198 u88 88),Z5316,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u109 Z2121 109),(R (R Z7079 u16 16) u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u126 Z2990 126)⟩,⟨⟨Z496,Z4676,Z496,Z496⟩,⟨(R u91 Z1408 91),(R Z5489 u106 106),(R u91 Z1408 91),(R u91 Z1408 91)⟩,⟨(R Z2293 u124 124),(R (R (R Z7462 u16 16) u80 80) u104 104),(R Z2293 u124 124),(R Z2293 u124 124)⟩,Z3458⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5016,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u63 (R u29 Z1569 29) 63),(R (R Z5754 u102 102) u106 106),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,(R u113 Z2511 113),Z3756⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4174,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1029,Z5198,Z1029,Z1029⟩,⟨Z1859,(R (R Z6791 u16 16) u80 80),Z1859,Z1859⟩,Z2764⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z4406,(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨(R u24 (R u8 Z1215 8) 24),Z5347,(R u24 (R u8 Z1215 8) 24),(R u24 (R u8 Z1215 8) 24)⟩,⟨Z2199,(R (R Z7271 u64 64) u104 104),Z2199,Z2199⟩,(R u60 Z3068 60)⟩,⟨⟨Z539,Z4921,Z539,Z539⟩,⟨(R u91 Z1442 91),Z5537,(R u91 Z1442 91),(R u91 Z1442 91)⟩,⟨(R u109 Z2324 109),(R (R Z7486 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3560⟩,⟨⟨(R Z746 u16 16),Z5062,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5839 u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u49 Z2530 49),Z3821⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4227 u106 106),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u93 Z1088 93),Z5225,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1937,(R Z6859 u104 104),Z1937,Z1937⟩,(R u103 Z2823 103)⟩,⟨⟨(R u103 Z346 103),(R Z4527 u106 106),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1309,Z5404,Z1309,Z1309⟩,⟨Z2236,(R (R Z7409 u16 16) u80 80),Z2236,Z2236⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨Z560,Z4952,Z560,Z560⟩,⟨(R u93 Z1486 93),(R Z5599 u102 102),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u63 (R u45 Z2394 45) 63),Z7735,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,Z3639⟩,⟨⟨Z883,Z5088,Z883,Z883⟩,⟨(R Z1761 u102 102),(R Z6202 u104 104),(R Z1761 u102 102),(R Z1761 u102 102)⟩,(R u49 Z2578 49),Z3882⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4100,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z959,Z5121,Z959,Z959⟩,⟨Z1823,Z6362,Z1823,Z1823⟩,(R u60 Z2648 60)⟩,⟨⟨Z177,Z4314,Z177,Z177⟩,⟨Z1148,Z5273,Z1148,Z1148⟩,⟨Z2041,(R Z7009 u104 104),Z2041,Z2041⟩,(R (R Z2892 u88 88) u104 104)⟩,⟨⟨Z466,(R Z4602 u102 102),Z466,Z466⟩,⟨Z1359,Z5458,Z1359,Z1359⟩,⟨(R u60 Z2258 60),(R (R Z7446 u16 16) u80 80),(R u60 Z2258 60),(R u60 Z2258 60)⟩,Z3424⟩,⟨⟨Z606,(R Z4984 u106 106),Z606,Z606⟩,⟨(R u93 Z1531 93),Z5712,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R Z2484 u80 80),(R Z7781 u64 64),(R Z2484 u80 80),(R Z2484 u80 80)⟩,Z3712⟩⟩,⟨⟨⟨Z35,Z4146,Z35,Z35⟩,⟨Z998,(R Z5160 u102 102),Z998,Z998⟩,⟨Z1839,(R (R Z6733 u16 16) u80 80),Z1839,Z1839⟩,(R u113 Z2714 113)⟩,⟨⟨(R u65 Z233 65),Z4369,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u24 Z1203 24),Z5322,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2151,(R (R (R Z7194 u16 16) u80 80) u104 104),Z2151,Z2151⟩,(R u63 (R u60 Z3004 60) 63)⟩,⟨⟨Z506,Z4695,Z506,Z506⟩,⟨(R u91 Z1412 91),Z5499,(R u91 Z1412 91),(R u91 Z1412 91)⟩,⟨(R u45 Z2299 45),(R (R (R Z7466 u16 16) u80 80) u104 104),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3465⟩,⟨⟨(R Z692 u16 16),(R Z5024 u102 102),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 (R u91 Z1590 91) 93),(R Z5768 u106 106),(R u93 (R u91 Z1590 91) 93),(R u93 (R u91 Z1590 91) 93)⟩,(R u113 Z2515 113),Z3761⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4194,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1036 u88 88),Z5204,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R Z1866 u104 104),Z6839,(R Z1866 u104 104),(R Z1866 u104 104)⟩,(R u126 Z2775 126)⟩,⟨⟨(R (R Z299 u72 72) u102 102),Z4431,(R (R Z299 u72 72) u102 102),(R (R Z299 u72 72) u102 102)⟩,⟨(R u24 Z1219 24),(R Z5366 u106 106),(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨Z2212,(R (R Z7298 u16 16) u80 80),Z2212,Z2212⟩,(R (R u60 Z3077 60) u64 64)⟩,⟨⟨(R u91 Z544 91),Z4926,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1450,Z5547,Z1450,Z1450⟩,⟨(R u45 Z2330 45),Z7522,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3589⟩,⟨⟨(R Z772 u80 80),Z5067,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5974,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u113 Z2550 113),Z3830⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4234,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u24 Z1107 24),Z5230,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1947,(R Z6868 u64 64),Z1947,Z1947⟩,Z2840⟩,⟨⟨(R u8 Z357 8),Z4534,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1330,Z5421,Z1330,Z1330⟩,⟨Z2240,(R (R (R Z7415 u16 16) u80 80) u104 104),Z2240,Z2240⟩,(R u126 Z3305 126)⟩,⟨⟨Z569,(R Z4957 u102 102),Z569,Z569⟩,⟨(R u93 Z1491 93),Z5604,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z7742 u104 104),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3645⟩,⟨⟨Z907,(R Z5093 u102 102),Z907,Z907⟩,⟨(R Z1786 u39 39),(R (R Z6298 u16 16) u80 80),(R Z1786 u39 39),(R Z1786 u39 39)⟩,(R u49 Z2589 49),Z4050⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4122,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u91 Z970 91),(R Z5139 u102 102),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1827,(R Z6418 u104 104),Z1827,Z1827⟩,Z2664⟩,⟨⟨Z187,Z4326,Z187,Z187⟩,⟨Z1186,(R Z5281 u102 102),Z1186,Z1186⟩,⟨(R u8 Z2045 8),(R (R Z7015 u64 64) u104 104),(R u8 Z2045 8),(R u8 Z2045 8)⟩,(R u113 Z2933 113)⟩,⟨⟨Z475,(R Z4607 u102 102),Z475,Z475⟩,⟨(R u91 Z1392 91),(R Z5466 u106 106),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u60 Z2262 60),(R (R Z7451 u16 16) u80 80),(R u60 Z2262 60),(R u60 Z2262 60)⟩,Z3433⟩,⟨⟨(R Z613 u80 80),Z5002,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u126 (R u93 Z1535 93) 126),(R Z5720 u102 102),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u49 Z2491 49),(R Z7800 u104 104),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3718⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4152,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1004,(R Z5174 u106 106),Z1004,Z1004⟩,⟨Z1844,(R (R Z6780 u16 16) u80 80),Z1844,Z1844⟩,Z2734⟩,⟨⟨(R u8 Z258 8),Z4379,(R u8 Z258 8),(R u8 Z258 8)⟩,⟨(R u24 (R u8 Z1207 8) 24),(R Z5331 u102 102),(R u24 (R u8 Z1207 8) 24),(R u24 (R u8 Z1207 8) 24)⟩,⟨Z2158,(R (R (R Z7201 u16 16) u64 64) u80 80),Z2158,Z2158⟩,(R (R Z3046 u124 124) u127 127)⟩,⟨⟨(R Z510 u106 106),Z4908,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1427,(R Z5514 u106 106),Z1427,Z1427⟩,⟨(R u109 Z2313 109),(R (R Z7472 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3495⟩,⟨⟨Z714,(R Z5038 u106 106),Z714,Z714⟩,⟨(R (R Z1629 u16 16) u64 64),Z5779,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,(R u113 Z2519 113),Z3765⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4204,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1041 u88 88),Z5212,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1871,Z6845,Z1871,Z1871⟩,(R u63 Z2789 63)⟩,⟨⟨(R u8 Z308 8),Z4452,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R u29 Z1260 29),Z5377,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2221,(R (R (R Z7306 u16 16) u64 64) u80 80),Z2221,Z2221⟩,(R u126 Z3198 126)⟩,⟨⟨(R u91 Z548 91),Z4932,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R Z1465 u124 124),(R Z5555 u102 102),(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u45 Z2336 45),Z7590,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3615⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5074,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1723,(R Z6026 u64 64),Z1723,Z1723⟩,(R u113 Z2554 113),Z3860⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4239,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1127,(R Z5238 u102 102),Z1127,Z1127⟩,⟨(R u103 Z2015 103),(R Z6916 u64 64),(R u103 Z2015 103),(R u103 Z2015 103)⟩,(R u24 Z2847 24)⟩,⟨⟨(R u24 (R u8 Z365 8) 24),Z4539,(R u24 (R u8 Z365 8) 24),(R u24 (R u8 Z365 8) 24)⟩,⟨Z1342,Z5426,Z1342,Z1342⟩,⟨Z2244,(R (R (R Z7422 u16 16) u64 64) u80 80),Z2244,Z2244⟩,Z3323⟩,⟨⟨Z579,Z4962,Z579,Z579⟩,⟨(R (R u93 Z1499 93) u125 125),(R (R Z5618 u102 102) u106 106),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R (R Z7747 u64 64) u104 104),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,Z3652⟩,⟨⟨Z922,Z5098,Z922,Z922⟩,⟨(R Z1791 u39 39),(R (R Z6313 u16 16) u80 80),(R Z1791 u39 39),(R Z1791 u39 39)⟩,(R u113 Z2604 113),Z4062⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4128,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z985,Z5144,Z985,Z985⟩,⟨Z1831,(R Z6538 u104 104),Z1831,Z1831⟩,(R Z2675 u124 124)⟩,⟨⟨Z191,(R Z4336 u102 102),Z191,Z191⟩,⟨Z1193,Z5299,Z1193,Z1193⟩,⟨(R u8 Z2050 8),(R (R Z7073 u16 16) u80 80),(R u8 Z2050 8),(R u8 Z2050 8)⟩,Z2946⟩,⟨⟨Z480,(R Z4655 u106 106),Z480,Z480⟩,⟨(R u91 Z1400 91),(R Z5475 u102 102),(R u91 Z1400 91),(R u91 Z1400 91)⟩,⟨Z2286,(R (R Z7455 u16 16) u80 80),Z2286,Z2286⟩,Z3451⟩,⟨⟨(R Z617 u80 80),Z5007,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u29 Z1556 29),(R Z5734 u106 106),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2507 113),(R Z7808 u104 104),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4166,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1019,Z5193,Z1019,Z1019⟩,⟨Z1852,(R (R (R Z6785 u16 16) u80 80) u104 104),Z1852,Z1852⟩,Z2757⟩,⟨⟨Z267,Z4400,Z267,Z267⟩,⟨(R u24 (R u8 Z1211 8) 24),Z5336,(R u24 (R u8 Z1211 8) 24),(R u24 (R u8 Z1211 8) 24)⟩,⟨Z2162,Z7224,Z2162,Z2162⟩,(R u60 Z3061 60)⟩,⟨⟨(R Z535 u27 27),(R Z4914 u106 106),(R Z535 u27 27),(R Z535 u27 27)⟩,⟨(R u60 Z1432 60),Z5532,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u109 Z2318 109),(R (R Z7481 u16 16) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3505⟩,⟨⟨(R Z720 u80 80),Z5057,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z5802 u102 102),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,(R u49 Z2525 49),Z3799⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4215,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u93 Z1076 93),Z5217,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6850,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,(R u103 Z2816 103)⟩,⟨⟨(R u103 Z342 103),Z4515,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u93 Z1287 93),(R Z5386 u102 102),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2229,(R (R Z7400 u16 16) u80 80),Z2229,Z2229⟩,(R u126 (R Z3206 u125 125) 126)⟩,⟨⟨(R u91 Z555 91),Z4942,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u29 Z1477 29),Z5572,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u126 (R u109 Z2365 109) 126),(R Z7696 u64 64),(R u126 (R u109 Z2365 109) 126),(R u126 (R u109 Z2365 109) 126)⟩,Z3620⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5079 u102 102),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1735,Z6134,Z1735,Z1735⟩,(R u113 Z2558 113),Z3868⟩⟩,⟨⟨⟨(R u8 Z148 8),Z4258,(R u8 Z148 8),(R u8 Z148 8)⟩,⟨Z1139,Z5258,Z1139,Z1139⟩,⟨(R u103 Z2022 103),(R (R Z6936 u16 16) u80 80),(R u103 Z2022 103),(R u103 Z2022 103)⟩,Z2868⟩,⟨⟨Z406,(R Z4564 u106 106),Z406,Z406⟩,⟨Z1348,(R Z5434 u102 102),Z1348,Z1348⟩,⟨Z2249,(R (R Z7437 u16 16) u80 80),Z2249,Z2249⟩,Z3339⟩,⟨⟨(R Z587 u16 16),(R Z4970 u102 102),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u29 Z1503 29),(R Z5633 u106 106),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z7753 u64 64),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3668⟩,⟨⟨Z927,(R Z5106 u102 102),Z927,Z927⟩,⟨(R u103 Z1808 103),(R (R Z6322 u16 16) u80 80),(R u103 Z1808 103),(R u103 Z1808 103)⟩,(R u113 Z2614 113),Z4079⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4095 u106 106),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z934,Z5116,Z934,Z934⟩,⟨Z1820,(R (R Z6342 u16 16) u80 80),Z1820,Z1820⟩,(R u60 Z2645 60)⟩,⟨⟨Z165,Z4292,Z165,Z165⟩,⟨(R Z1145 u88 88),Z5264,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R (R u103 Z2027 103) u104 104),(R (R (R Z6945 u16 16) u64 64) u80 80),(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,(R (R Z2889 u88 88) u104 104)⟩,⟨⟨Z455,(R (R Z4596 u102 102) u106 106),Z455,Z455⟩,⟨Z1356,Z5454,Z1356,Z1356⟩,⟨Z2255,(R (R (R Z7443 u16 16) u64 64) u80 80),Z2255,Z2255⟩,Z3359⟩,⟨⟨Z599,Z4980,Z599,Z599⟩,⟨(R u93 Z1528 93),(R Z5708 u102 102),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2473,(R Z7773 u104 104),Z2473,Z2473⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4135,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u24 Z995 24),Z5153,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1836,(R (R Z6626 u64 64) u104 104),Z1836,Z1836⟩,(R u49 Z2682 49)⟩,⟨⟨(R u65 Z226 65),Z4354,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1199 u88 88),(R Z5318 u102 102),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u109 Z2122 109),(R (R Z7080 u16 16) u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R (R Z2996 u106 106) u124 124)⟩,⟨⟨Z497,Z4680,Z497,Z497⟩,⟨(R u91 Z1409 91),(R Z5490 u106 106),(R u91 Z1409 91),(R u91 Z1409 91)⟩,⟨(R (R Z2294 u106 106) u124 124),(R (R (R Z7463 u16 16) u80 80) u104 104),(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,Z3460⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5017,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 (R u91 Z1580 91) 93),(R Z5755 u102 102),(R u93 (R u91 Z1580 91) 93),(R u93 (R u91 Z1580 91) 93)⟩,(R u113 Z2512 113),Z3758⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4175,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1030,(R Z5199 u102 102),Z1030,Z1030⟩,⟨Z1860,(R (R (R Z6792 u16 16) u64 64) u80 80),Z1860,Z1860⟩,(R u126 Z2769 126)⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z4426,(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨(R u24 Z1216 24),Z5348,(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨Z2209,Z7276,Z2209,Z2209⟩,(R u60 Z3072 60)⟩,⟨⟨(R u91 Z541 91),Z4922,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1444 91),Z5538,(R u91 Z1444 91),(R u91 Z1444 91)⟩,⟨(R u109 Z2326 109),(R (R (R Z7487 u16 16) u64 64) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3563⟩,⟨⟨(R Z747 u16 16),Z5063,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5843 u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u49 Z2531 49),Z3823⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4228 u106 106),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1091,(R Z5226 u102 102),Z1091,Z1091⟩,⟨Z1940,(R Z6860 u104 104),Z1940,Z1940⟩,(R u103 Z2829 103)⟩,⟨⟨(R Z347 u72 72),(R Z4528 u106 106),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1321,Z5408,Z1321,Z1321⟩,⟨Z2237,(R (R (R Z7410 u16 16) u64 64) u80 80),Z2237,Z2237⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨Z565,Z4953,Z565,Z565⟩,⟨(R u93 Z1487 93),(R Z5601 u106 106),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2395 45),Z7738,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3641⟩,⟨⟨Z894,Z5089,Z894,Z894⟩,⟨(R Z1762 u106 106),Z6210,(R Z1762 u106 106),(R Z1762 u106 106)⟩,(R u49 Z2579 49),Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4103,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z960 u27 27),Z5122,(R Z960 u27 27),(R Z960 u27 27)⟩,⟨Z1824,Z6378,Z1824,Z1824⟩,Z2651⟩,⟨⟨Z181,Z4316,Z181,Z181⟩,⟨(R u24 Z1154 24),(R (R Z5278 u102 102) u106 106),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z2042,(R Z7010 u104 104),Z2042,Z2042⟩,(R u113 Z2921 113)⟩,⟨⟨Z469,(R Z4603 u102 102),Z469,Z469⟩,⟨(R u91 Z1388 91),Z5459,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u60 Z2259 60),(R (R Z7447 u16 16) u80 80),(R u60 Z2259 60),(R u60 Z2259 60)⟩,Z3427⟩,⟨⟨Z607,Z4985,Z607,Z607⟩,⟨(R u93 Z1532 93),Z5713,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R (R Z2485 u80 80) u104 104),(R Z7797 u104 104),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,Z3713⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4147,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u24 Z1000 24),(R Z5161 u102 102),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1840,(R Z6763 u64 64),Z1840,Z1840⟩,(R u113 Z2719 113)⟩,⟨⟨Z244,Z4370,Z244,Z244⟩,⟨(R u24 (R u8 Z1204 8) 24),Z5323,(R u24 (R u8 Z1204 8) 24),(R u24 (R u8 Z1204 8) 24)⟩,⟨Z2152,(R (R Z7195 u16 16) u80 80),Z2152,Z2152⟩,(R u63 (R u60 Z3005 60) 63)⟩,⟨⟨(R Z507 u106 106),Z4696,(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1413,Z5510,Z1413,Z1413⟩,⟨(R u45 Z2302 45),(R (R (R (R Z7467 u16 16) u64 64) u80 80) u104 104),(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3467⟩,⟨⟨(R Z693 u16 16),(R Z5025 u102 102),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 (R u91 Z1591 91) 93),(R Z5769 u106 106),(R u93 (R u91 Z1591 91) 93),(R u93 (R u91 Z1591 91) 93)⟩,(R u113 Z2516 113),Z3762⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4195,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1037 u88 88),Z5208,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R Z1867 u104 104),(R Z6840 u104 104),(R Z1867 u104 104),(R Z1867 u104 104)⟩,(R u126 Z2778 126)⟩,⟨⟨Z300,(R Z4443 u106 106),Z300,Z300⟩,⟨(R u24 (R u8 Z1220 8) 24),Z5367,(R u24 (R u8 Z1220 8) 24),(R u24 (R u8 Z1220 8) 24)⟩,⟨Z2215,(R (R (R Z7299 u16 16) u80 80) u104 104),Z2215,Z2215⟩,(R (R u60 Z3078 60) u64 64)⟩,⟨⟨Z545,(R Z4928 u102 102),Z545,Z545⟩,⟨Z1451,(R (R Z5552 u102 102) u106 106),Z1451,Z1451⟩,⟨(R u45 Z2331 45),Z7524,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3595⟩,⟨⟨(R Z773 u80 80),Z5068,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5978,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u113 Z2551 113),Z3854⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4235,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u24 Z1108 24),Z5231,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1948,(R Z6873 u64 64),Z1948,Z1948⟩,Z2841⟩,⟨⟨(R u24 (R u8 Z359 8) 24),Z4535,(R u24 (R u8 Z359 8) 24),(R u24 (R u8 Z359 8) 24)⟩,⟨Z1333,(R Z5422 u102 102),Z1333,Z1333⟩,⟨Z2241,(R (R Z7417 u16 16) u80 80),Z2241,Z2241⟩,(R u126 Z3306 126)⟩,⟨⟨Z573,(R Z4959 u106 106),Z573,Z573⟩,⟨(R u93 Z1493 93),(R Z5608 u102 102),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2412 109),(R Z7743 u104 104),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3647⟩,⟨⟨Z908,(R Z5095 u106 106),Z908,Z908⟩,⟨(R Z1787 u39 39),(R (R Z6306 u16 16) u80 80),(R Z1787 u39 39),(R Z1787 u39 39)⟩,(R u49 Z2591 49),Z4051⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4123,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u91 Z971 91),(R Z5141 u106 106),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1828,Z6434,Z1828,Z1828⟩,Z2667⟩,⟨⟨(R Z188 u72 72),Z4328,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1187,(R Z5293 u106 106),Z1187,Z1187⟩,⟨(R u8 Z2046 8),(R (R Z7068 u16 16) u80 80),(R u8 Z2046 8),(R u8 Z2046 8)⟩,(R u113 Z2934 113)⟩,⟨⟨Z476,(R Z4608 u102 102),Z476,Z476⟩,⟨(R u91 Z1394 91),Z5468,(R u91 Z1394 91),(R u91 Z1394 91)⟩,⟨Z2273,(R (R (R Z7452 u16 16) u64 64) u80 80),Z2273,Z2273⟩,Z3434⟩,⟨⟨(R Z614 u80 80),(R Z5003 u102 102),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u126 (R u93 Z1536 93) 126),(R Z5721 u102 102),(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R u49 Z2500 49),(R (R Z7802 u64 64) u104 104),(R u49 Z2500 49),(R u49 Z2500 49)⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4155 u102 102),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u24 Z1007 24),Z5178,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1846,(R (R Z6782 u16 16) u80 80),Z1846,Z1846⟩,Z2750⟩,⟨⟨(R u8 Z261 8),Z4380,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨(R u24 Z1208 24),(R Z5333 u106 106),(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨Z2159,Z7209,Z2159,Z2159⟩,(R u60 Z3054 60)⟩,⟨⟨(R Z511 u106 106),Z4910,(R Z511 u106 106),(R Z511 u106 106)⟩,⟨(R u60 Z1428 60),Z5515,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u109 Z2314 109),(R (R (R Z7473 u16 16) u64 64) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3496⟩,⟨⟨Z715,Z5042,Z715,Z715⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R Z5796 u102 102) u106 106),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,(R u113 Z2521 113),Z3773⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4210,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u29 Z1044 29),(R Z5213 u102 102),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u45 Z1879 45),(R Z6847 u64 64),(R u45 Z1879 45),(R u45 Z1879 45)⟩,(R u63 Z2796 63)⟩,⟨⟨Z317,Z4455,Z317,Z317⟩,⟨(R Z1278 u27 27),Z5378,(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨Z2223,Z7323,Z2223,Z2223⟩,(R u126 Z3199 126)⟩,⟨⟨(R u91 Z550 91),Z4933,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u29 Z1468 29),(R Z5566 u106 106),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2338 45),(R Z7597 u104 104),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3616⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5075,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1729,(R (R Z6042 u16 16) u80 80),Z1729,Z1729⟩,(R u113 Z2555 113),Z3861⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4240,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1128,(R Z5240 u106 106),Z1128,Z1128⟩,⟨(R u103 Z2016 103),(R (R Z6932 u16 16) u80 80),(R u103 Z2016 103),(R u103 Z2016 103)⟩,(R u24 Z2853 24)⟩,⟨⟨(R u8 Z366 8),(R Z4555 u102 102),(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1344,Z5427,Z1344,Z1344⟩,⟨(R u60 Z2245 60),(R (R Z7434 u16 16) u80 80),(R u60 Z2245 60),(R u60 Z2245 60)⟩,Z3325⟩,⟨⟨Z580,Z4966,Z580,Z580⟩,⟨Z1500,(R Z5619 u102 102),Z1500,Z1500⟩,⟨Z2435,Z7748,Z2435,Z2435⟩,Z3653⟩,⟨⟨Z923,Z5102,Z923,Z923⟩,⟨(R u103 Z1796 103),(R (R Z6314 u16 16) u80 80),(R u103 Z1796 103),(R u103 Z1796 103)⟩,(R u113 Z2605 113),Z4064⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4130,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z989,(R Z5148 u102 102),Z989,Z989⟩,⟨Z1832,Z6542,Z1832,Z1832⟩,(R Z2676 u124 124)⟩,⟨⟨(R Z192 u72 72),(R Z4343 u106 106),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R Z1195 u88 88),Z5303,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2083,(R (R (R Z7074 u16 16) u80 80) u104 104),Z2083,Z2083⟩,(R u60 Z2960 60)⟩,⟨⟨Z486,(R Z4656 u106 106),Z486,Z486⟩,⟨(R u91 Z1401 91),(R Z5476 u102 102),(R u91 Z1401 91),(R u91 Z1401 91)⟩,⟨(R (R Z2289 u106 106) u124 124),(R (R Z7459 u16 16) u80 80),(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,Z3452⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5008,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u63 (R u29 Z1557 29) 63),Z5738,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u113 Z2508 113),(R Z7809 u104 104),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4167,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1023,Z5194,Z1023,Z1023⟩,⟨Z1853,(R (R Z6786 u16 16) u80 80),Z1853,Z1853⟩,(R Z2758 u62 62)⟩,⟨⟨Z281,Z4402,Z281,Z281⟩,⟨(R u24 Z1212 24),Z5341,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨Z2189,Z7244,Z2189,Z2189⟩,(R u60 Z3062 60)⟩,⟨⟨(R Z536 u27 27),Z4915,(R Z536 u27 27),(R Z536 u27 27)⟩,⟨(R u60 Z1433 60),(R Z5533 u102 102),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u109 Z2319 109),(R (R (R Z7482 u16 16) u64 64) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3506⟩,⟨⟨(R Z721 u80 80),Z5058,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z5803 u102 102),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,(R u49 Z2526 49),Z3811⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4216,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u93 Z1077 93),Z5218,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6853,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,Z2817⟩,⟨⟨Z343,Z4516,Z343,Z343⟩,⟨(R u93 (R u91 Z1292 91) 93),(R Z5398 u106 106),(R u93 (R u91 Z1292 91) 93),(R u93 (R u91 Z1292 91) 93)⟩,⟨Z2230,(R (R (R Z7403 u16 16) u80 80) u104 104),Z2230,Z2230⟩,(R u126 (R Z3207 u125 125) 126)⟩,⟨⟨Z556,(R Z4943 u102 102),Z556,Z556⟩,⟨(R (R u29 Z1483 29) u61 61),Z5573,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u45 Z2383 45),(R Z7707 u104 104),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3632⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5081 u106 106),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1736,(R Z6138 u104 104),Z1736,Z1736⟩,Z2575,Z3875⟩⟩,⟨⟨⟨(R u8 Z152 8),Z4264,(R u8 Z152 8),(R u8 Z152 8)⟩,⟨Z1140,(R Z5259 u102 102),Z1140,Z1140⟩,⟨(R u103 Z2023 103),(R (R (R Z6938 u16 16) u80 80) u104 104),(R u103 Z2023 103),(R u103 Z2023 103)⟩,Z2871⟩,⟨⟨(R u1 Z408 1),Z4568,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1349,(R Z5436 u106 106),Z1349,Z1349⟩,⟨(R u60 Z2250 60),(R (R Z7438 u16 16) u80 80),(R u60 Z2250 60),(R u60 Z2250 60)⟩,Z3341⟩,⟨⟨(R Z588 u16 16),(R Z4972 u106 106),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u29 Z1505 29),(R Z5634 u106 106),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z7758 u64 64),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3671⟩,⟨⟨Z928,(R Z5108 u106 106),Z928,Z928⟩,⟨(R u103 Z1809 103),(R (R Z6326 u16 16) u80 80),(R u103 Z1809 103),(R u103 Z1809 103)⟩,(R u113 Z2615 113),Z4080⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4096 u106 106),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z936,Z5117,Z936,Z936⟩,⟨Z1821,(R (R (R Z6346 u16 16) u64 64) u80 80),Z1821,Z1821⟩,(R u60 Z2646 60)⟩,⟨⟨Z175,Z4295,Z175,Z175⟩,⟨Z1146,(R Z5268 u102 102),Z1146,Z1146⟩,⟨(R (R u103 Z2028 103) u104 104),(R Z6963 u104 104),(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,(R (R Z2890 u88 88) u104 104)⟩,⟨⟨Z459,(R Z4599 u102 102),Z459,Z459⟩,⟨Z1357,(R Z5455 u102 102),Z1357,Z1357⟩,⟨(R u60 Z2256 60),(R (R Z7444 u16 16) u80 80),(R u60 Z2256 60),(R u60 Z2256 60)⟩,Z3413⟩,⟨⟨Z600,Z4981,Z600,Z600⟩,⟨(R u93 Z1529 93),(R Z5710 u106 106),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R Z2482 u104 104),(R (R Z7775 u64 64) u104 104),(R Z2482 u104 104),(R Z2482 u104 104)⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4136,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u24 Z996 24),(R (R Z5158 u102 102) u106 106),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1837,(R (R Z6716 u16 16) u80 80),Z1837,Z1837⟩,(R u49 Z2693 49)⟩,⟨⟨(R u65 Z227 65),Z4355,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1200,(R Z5320 u106 106),Z1200,Z1200⟩,⟨(R Z2133 u106 106),(R (R Z7191 u16 16) u80 80),(R Z2133 u106 106),(R Z2133 u106 106)⟩,Z2999⟩,⟨⟨Z499,Z4693,Z499,Z499⟩,⟨(R u91 Z1410 91),Z5494,(R u91 Z1410 91),(R u91 Z1410 91)⟩,⟨(R u45 Z2297 45),(R (R (R Z7464 u16 16) u80 80) u104 104),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3462⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5022 u102 102) u106 106),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1581 93),(R Z5756 u102 102),(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u113 Z2513 113),Z3759⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4176,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1031,Z5202,Z1031,Z1031⟩,⟨Z1864,Z6809,Z1864,Z1864⟩,(R u126 Z2771 126)⟩,⟨⟨(R (R Z297 u72 72) u102 102),Z4427,(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,⟨(R u24 (R u8 Z1217 8) 24),Z5363,(R u24 (R u8 Z1217 8) 24),(R u24 (R u8 Z1217 8) 24)⟩,⟨Z2210,(R Z7282 u64 64),Z2210,Z2210⟩,(R (R u60 Z3073 60) u64 64)⟩,⟨⟨Z542,Z4923,Z542,Z542⟩,⟨(R u91 Z1445 91),(R Z5542 u102 102),(R u91 Z1445 91),(R u91 Z1445 91)⟩,⟨(R (R u109 Z2328 109) u125 125),(R (R (R Z7488 u16 16) u64 64) u80 80),(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,Z3564⟩,⟨⟨(R Z748 u16 16),(R Z5064 u102 102),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5853,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u49 Z2532 49),Z3824⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4231,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1095,(R Z5228 u106 106),Z1095,Z1095⟩,⟨Z1943,(R (R Z6862 u64 64) u104 104),Z1943,Z1943⟩,(R u103 Z2832 103)⟩,⟨⟨(R u8 Z354 8),Z4531,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1322,Z5418,Z1322,Z1322⟩,⟨Z2238,(R (R Z7412 u16 16) u80 80),Z2238,Z2238⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨Z567,Z4955,Z567,Z567⟩,⟨(R u93 Z1489 93),Z5602,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u63 (R u45 Z2398 45) 63),(R Z7740 u64 64),(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,Z3642⟩,⟨⟨Z905,Z5091,Z905,Z905⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z6262 u104 104),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,(R u49 Z2587 49),Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4104,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u91 Z967 91),Z5123,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1825,(R Z6398 u64 64),Z1825,Z1825⟩,Z2660⟩,⟨⟨Z182,Z4318,Z182,Z182⟩,⟨(R u24 Z1155 24),(R Z5279 u102 102),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u8 Z2043 8),(R Z7011 u104 104),(R u8 Z2043 8),(R u8 Z2043 8)⟩,(R u113 Z2927 113)⟩,⟨⟨Z471,(R Z4604 u102 102),Z471,Z471⟩,⟨(R u91 Z1389 91),Z5460,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2260,(R (R Z7448 u16 16) u80 80),Z2260,Z2260⟩,Z3428⟩,⟨⟨Z611,Z4986,Z611,Z611⟩,⟨(R u126 (R u93 Z1533 93) 126),(R (R Z5718 u102 102) u106 106),(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R (R Z2486 u80 80) u104 104),(R Z7798 u104 104),(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,Z3715⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4148,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u24 Z1001 24),(R Z5172 u106 106),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1842,Z6766,Z1842,Z1842⟩,(R u113 Z2720 113)⟩,⟨⟨Z247,Z4372,Z247,Z247⟩,⟨(R u24 Z1205 24),Z5329,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z2156,(R (R Z7199 u16 16) u80 80),Z2156,Z2156⟩,(R u91 Z3041 91)⟩,⟨⟨(R Z508 u106 106),Z4904,(R Z508 u106 106),(R Z508 u106 106)⟩,⟨Z1425,Z5511,Z1425,Z1425⟩,⟨(R u45 Z2306 45),(R (R Z7468 u16 16) u80 80),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3488⟩,⟨⟨(R Z694 u16 16),(R Z5036 u106 106),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1593 93),(R Z5770 u106 106),(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u113 Z2517 113),Z3763⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4198,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1038 u88 88),Z5209,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R Z1869 u104 104),Z6841,(R Z1869 u104 104),(R Z1869 u104 104)⟩,(R Z2783 u102 102)⟩,⟨⟨(R u8 Z302 8),Z4447,(R u8 Z302 8),(R u8 Z302 8)⟩,⟨(R u24 (R u8 Z1221 8) 24),Z5368,(R u24 (R u8 Z1221 8) 24),(R u24 (R u8 Z1221 8) 24)⟩,⟨Z2217,(R (R Z7300 u16 16) u80 80),Z2217,Z2217⟩,(R u126 Z3195 126)⟩,⟨⟨(R u91 Z546 91),(R Z4930 u106 106),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1453,(R Z5553 u102 102),Z1453,Z1453⟩,⟨(R u45 Z2333 45),Z7532,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3613⟩,⟨⟨(R Z774 u80 80),Z5069,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5990,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u113 Z2552 113),Z3858⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4236,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u24 Z1111 24),Z5236,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1949,(R (R Z6886 u16 16) u80 80),Z1949,Z1949⟩,(R u24 Z2844 24)⟩,⟨⟨(R u8 Z360 8),Z4536,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1335,(R Z5424 u106 106),Z1335,Z1335⟩,⟨Z2242,(R (R Z7420 u16 16) u80 80),Z2242,Z2242⟩,(R (R Z3315 u124 124) u127 127)⟩,⟨⟨Z574,Z4960,Z574,Z574⟩,⟨(R u93 Z1494 93),(R Z5610 u106 106),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z7744 u104 104),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3649⟩,⟨⟨Z920,Z5096,Z920,Z920⟩,⟨(R Z1788 u39 39),(R (R Z6309 u16 16) u80 80),(R Z1788 u39 39),(R Z1788 u39 39)⟩,(R u113 Z2602 113),Z4055⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4124,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u91 Z979 91),Z5142,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1829,(R Z6502 u104 104),Z1829,Z1829⟩,Z2670⟩,⟨⟨(R Z189 u72 72),Z4332,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1190,(R Z5294 u106 106),Z1190,Z1190⟩,⟨(R u8 Z2048 8),(R (R Z7069 u16 16) u80 80),(R u8 Z2048 8),(R u8 Z2048 8)⟩,(R u113 Z2939 113)⟩,⟨⟨Z477,(R Z4651 u106 106),Z477,Z477⟩,⟨(R u91 Z1395 91),Z5469,(R u91 Z1395 91),(R u91 Z1395 91)⟩,⟨Z2275,(R (R (R Z7453 u16 16) u80 80) u104 104),Z2275,Z2275⟩,Z3437⟩,⟨⟨Z615,(R Z5005 u106 106),Z615,Z615⟩,⟨Z1553,(R Z5732 u106 106),Z1553,Z1553⟩,⟨(R u49 Z2505 49),(R Z7803 u104 104),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3722⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4156 u102 102),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u24 Z1008 24),Z5179,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1847,(R (R Z6783 u16 16) u80 80),Z1847,Z1847⟩,(R Z2755 u62 62)⟩,⟨⟨(R u8 Z262 8),(R Z4388 u102 102),(R u8 Z262 8),(R u8 Z262 8)⟩,⟨(R u24 (R u8 Z1209 8) 24),Z5334,(R u24 (R u8 Z1209 8) 24),(R u24 (R u8 Z1209 8) 24)⟩,⟨Z2160,Z7212,Z2160,Z2160⟩,(R u60 Z3056 60)⟩,⟨⟨Z512,Z4911,Z512,Z512⟩,⟨(R u60 Z1429 60),Z5516,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u109 Z2315 109),(R (R Z7477 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3498⟩,⟨⟨(R Z718 u80 80),Z5043,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R Z1654 u88 88),(R (R Z5797 u102 102) u106 106),(R Z1654 u88 88),(R Z1654 u88 88)⟩,(R u49 Z2523 49),Z3793⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4211,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1065,(R Z5215 u106 106),Z1065,Z1065⟩,⟨(R u45 Z1880 45),(R Z6848 u104 104),(R u45 Z1880 45),(R u45 Z1880 45)⟩,(R u63 Z2802 63)⟩,⟨⟨Z340,Z4456,Z340,Z340⟩,⟨(R u93 (R u91 Z1281 91) 93),(R Z5384 u102 102),(R u93 (R u91 Z1281 91) 93),(R u93 (R u91 Z1281 91) 93)⟩,⟨Z2224,(R (R Z7376 u64 64) u104 104),Z2224,Z2224⟩,(R u126 Z3201 126)⟩,⟨⟨Z551,Z4938,Z551,Z551⟩,⟨(R u29 Z1473 29),(R Z5567 u106 106),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u126 (R u109 Z2358 109) 126),(R Z7605 u104 104),(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩,Z3618⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5077,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1730,Z6118,Z1730,Z1730⟩,(R u113 Z2556 113),Z3864⟩⟩,⟨⟨⟨Z141,Z4254,Z141,Z141⟩,⟨Z1131,Z5242,Z1131,Z1131⟩,⟨(R u103 Z2019 103),(R (R Z6933 u16 16) u80 80),(R u103 Z2019 103),(R u103 Z2019 103)⟩,(R u24 Z2859 24)⟩,⟨⟨(R u24 (R u8 Z369 8) 24),(R Z4556 u102 102),(R u24 (R u8 Z369 8) 24),(R u24 (R u8 Z369 8) 24)⟩,⟨Z1345,Z5432,Z1345,Z1345⟩,⟨Z2246,(R (R Z7435 u16 16) u80 80),Z2246,Z2246⟩,Z3328⟩,⟨⟨Z581,Z4968,Z581,Z581⟩,⟨(R u29 Z1501 29),(R Z5620 u102 102),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R Z2456 u64 64),Z7749,(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3654⟩,⟨⟨Z925,Z5104,Z925,Z925⟩,⟨(R u103 Z1797 103),(R (R (R Z6318 u16 16) u80 80) u104 104),(R u103 Z1797 103),(R u103 Z1797 103)⟩,(R u113 Z2612 113),Z4067⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4131,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u24 Z990 24),(R Z5150 u106 106),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1833,(R Z6570 u104 104),Z1833,Z1833⟩,(R Z2678 u124 124)⟩,⟨⟨(R Z193 u72 72),Z4347,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R Z1196 u88 88),Z5313,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u45 Z2084 45),(R (R Z7075 u16 16) u80 80),(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u60 Z2962 60)⟩,⟨⟨Z488,(R Z4659 u106 106),Z488,Z488⟩,⟨(R u91 Z1404 91),(R Z5477 u102 102),(R u91 Z1404 91),(R u91 Z1404 91)⟩,⟨(R (R Z2291 u106 106) u124 124),(R (R (R Z7460 u16 16) u64 64) u80 80),(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,Z3454⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z5012 u102 102),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1567 29),Z5739,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2509 113),(R (R Z7811 u64 64) u104 104),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4171,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1024,Z5195,Z1024,Z1024⟩,⟨Z1854,(R (R Z6787 u16 16) u80 80),Z1854,Z1854⟩,(R Z2760 u62 62)⟩,⟨⟨Z290,Z4403,Z290,Z290⟩,⟨(R u24 (R u8 Z1213 8) 24),Z5342,(R u24 (R u8 Z1213 8) 24),(R u24 (R u8 Z1213 8) 24)⟩,⟨Z2197,(R Z7265 u104 104),Z2197,Z2197⟩,(R u60 Z3066 60)⟩,⟨⟨(R Z537 u27 27),Z4916,(R Z537 u27 27),(R Z537 u27 27)⟩,⟨(R u91 Z1440 91),(R Z5535 u106 106),(R u91 Z1440 91),(R u91 Z1440 91)⟩,⟨(R u109 Z2321 109),(R (R Z7484 u16 16) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3524⟩,⟨⟨Z722,Z5059,Z722,Z722⟩,⟨(R (R Z1658 u80 80) u88 88),(R Z5807 u102 102),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,(R u49 Z2528 49),Z3813⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4219 u102 102),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u93 Z1082 93),Z5222,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u109 Z1917 109),(R Z6856 u104 104),(R u109 Z1917 109),(R u109 Z1917 109)⟩,(R u103 Z2819 103)⟩,⟨⟨(R u103 Z344 103),(R Z4519 u102 102),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u93 (R u91 Z1293 91) 93),(R Z5399 u106 106),(R u93 (R u91 Z1293 91) 93),(R u93 (R u91 Z1293 91) 93)⟩,⟨Z2233,(R (R Z7404 u16 16) u80 80),Z2233,Z2233⟩,(R u126 (R Z3208 u125 125) 126)⟩,⟨⟨(R u91 Z557 91),Z4947,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u93 Z1484 93),Z5577,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u63 (R u45 Z2385 45) 63),(R Z7733 u104 104),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,Z3633⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5083,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1759 u102 102) u106 106),Z6154,(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,(R u49 Z2576 49),Z3880⟩⟩,⟨⟨⟨(R u8 Z158 8),Z4270,(R u8 Z158 8),(R u8 Z158 8)⟩,⟨(R Z1142 u88 88),(R Z5261 u106 106),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R (R u103 Z2024 103) u104 104),(R (R Z6941 u16 16) u80 80),(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,Z2877⟩,⟨⟨(R u1 Z420 1),Z4575,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1353,Z5437,Z1353,Z1353⟩,⟨(R u60 Z2252 60),(R (R Z7439 u16 16) u80 80),(R u60 Z2252 60),(R u60 Z2252 60)⟩,Z3351⟩,⟨⟨(R Z591 u16 16),Z4973,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u29 Z1506 29),Z5638,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z7769 u104 104),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3672⟩,⟨⟨Z930,Z5109,Z930,Z930⟩,⟨Z1815,(R (R Z6330 u16 16) u80 80),Z1815,Z1815⟩,(R u113 Z2616 113),Z4083⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26125 ok26125)
