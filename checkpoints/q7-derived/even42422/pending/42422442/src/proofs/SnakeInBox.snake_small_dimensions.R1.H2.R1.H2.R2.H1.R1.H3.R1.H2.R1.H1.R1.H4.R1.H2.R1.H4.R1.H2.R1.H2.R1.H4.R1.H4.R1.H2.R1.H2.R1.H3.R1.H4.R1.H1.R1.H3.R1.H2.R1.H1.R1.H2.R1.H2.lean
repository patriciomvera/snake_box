import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s39119 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309873) (lf 7305550241306580729868) (lf 57349)) (node (lf 26940786663461) (lf 7527046286976412385308) (lf 1108015258624950320) (lf 26940786663461)) (node (lf 127557845983430) (lf 1144008871808450604) (lf 127557845983430) (lf 127557845983430)) (node (lf 131957033582792) (lf 1130531058946473992) (lf 131957033582792) (lf 131957033582792))) (node (node (lf 9740205152082650513412) (lf 3162479) (lf 828744804337893390) (lf 9740205152082650513412)) (node (lf 855780147877691534) (lf 9298167905236374257692) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 134704738771155) (lf 918833285130879028) (lf 134704738771155) (lf 134704738771155)) (node (lf 1144045712696983726) (lf 891797948303196180) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 14161207443) (lf 138551552344104) (lf 1098979474081218580) (lf 14161207443)) (node (lf 101717107859607) (lf 1008893184392675358) (lf 101717107859607) (lf 101717107859607)) (node (lf 1827037) (lf 954873077803057216) (lf 1827037) (lf 1827037)) (node (lf 140204310421687) (lf 1130538757541249062) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 1286173) (lf 954875282128011340) (lf 1098968476816900132) (lf 1286173)) (node (lf 4362592287) (lf 954875276826345512) (lf 4362592287) (lf 4362592287)) (node (lf 1892581) (lf 8855401037858544992332) (lf 1892581) (lf 1892581)) (node (lf 925761) (lf 1108015261108060268) (lf 925761) (lf 925761)))) (node (node (node (lf 1335435) (lf 3408193) (lf 6125057699778824273932) (lf 1335435)) (node (lf 11745452171) (lf 810733699129049116) (lf 9002983994349209714758) (lf 11745452171)) (node (lf 130305886871693) (lf 8264952088618760306734) (lf 130305886871693) (lf 130305886871693)) (node (lf 68726792429613) (lf 1130494775330652172) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 42333143932939) (lf 3359103) (lf 8560036925811680657422) (lf 42333143932939)) (node (lf 11216124826914795126824) (lf 7527046288075924013086) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 103367511432038939215151126) (lf 954862082686828596) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7584161841) (lf 101165472858134) (lf 7584161841) (lf 7584161841))) (node (node (lf 117110136348821) (lf 918829992434565166) (lf 8560027923010472411158) (lf 117110136348821)) (node (lf 12416630964) (lf 9372026940224896368670) (lf 12416630964) (lf 12416630964)) (node (lf 6510321749) (lf 131948912164928) (lf 6510321749) (lf 6510321749)) (node (lf 974937) (lf 138005084799024) (lf 974937) (lf 974937))) (node (node (lf 10551816850382935736334) (lf 139651063988302) (lf 8781623046772594769956) (lf 10551816850382935736334)) (node (lf 1441187619047702576) (lf 1144031961552699432) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1876069) (lf 1080987063388209230) (lf 1876069) (lf 1876069)) (node (lf 3227913) (lf 8707529810309797806088) (lf 3227913) (lf 3227913)))) (node (node (node (lf 10000343173) (lf 3244369) (lf 891789696731316236) (lf 10000343173)) (node (lf 90673421238057828838834188) (lf 963856087936139292) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 6510207053) (lf 900815588220796974) (lf 6510207053) (lf 6510207053)) (node (lf 130307497500845) (lf 1130537656284774412) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 112711552835717) (lf 1134996726765027356) (lf 8707754993589701623822) (lf 112711552835717)) (node (lf 11363464594523139899412) (lf 810734798640676894) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 9076770979996205891734) (lf 100060793143350) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 9224480056519836713138) (lf 1130494776941264932) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 47830836371475) (lf 1008906383028650038) (lf 891813891356016662) (lf 47830836371475)) (node (lf 2056381) (lf 963865983540641832) (lf 2056381) (lf 2056381)) (node (lf 14832803997) (lf 1144046255204073536) (lf 14832803997) (lf 14832803997)) (node (lf 114852565098911132447113276) (lf 135252279255158) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1351843) (lf 1135030262339436640) (lf 1044936279760633894) (lf 1351843)) (node (lf 12027736550504451858438) (lf 8264952087519248678956) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 1892455) (lf 9298167937122211463254) (lf 1892455) (lf 1892455)) (node (lf 3375389) (lf 8707610875103090622472) (lf 3375389) (lf 3375389)))) (node (node (node (lf 4765048839) (lf 3539291) (lf 8560262104693537964044) (lf 4765048839)) (node (lf 26941189349391) (lf 8265060165114212745244) (lf 26941189349391) (lf 26941189349391)) (node (lf 5839151123) (lf 1135002771931119662) (lf 5839151123) (lf 5839151123)) (node (lf 110621361578709332567834702) (lf 1130531059349127182) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 96217938911371) (lf 95668450738216) (lf 747678905225494548) (lf 96217938911371)) (node (lf 9002857885867424759956) (lf 954849988058808350) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 729161) (lf 8855355989767643299894) (lf 729161) (lf 729161)) (node (lf 139104664330421) (lf 137999849750566) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1543675913) (lf 138551552344128) (lf 8781713111068560949270) (lf 1543675913)) (node (lf 8389140541) (lf 5235015720) (lf 8389140541) (lf 8389140541)) (node (lf 17114603743) (lf 9298122893429356281928) (lf 17114603743) (lf 17114603743)) (node (lf 1040509) (lf 1130537661385048152) (lf 1040509) (lf 1040509))) (node (node (lf 8412526040113556504708) (lf 9297870667660967264284) (lf 130854232637488) (lf 8412526040113556504708)) (node (lf 7047028807) (lf 7527172396562072010796) (lf 7047028807) (lf 7047028807)) (node (lf 16040911047) (lf 698139315229851656) (lf 16040911047) (lf 16040911047)) (node (lf 3326245) (lf 8560181037701221892104) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 155659) (lf 3424565) (lf 8781289767206029213708) (lf 155659)) (node (lf 57727649128487) (lf 8264916049926136627228) (lf 1071965575314260038) (lf 57727649128487)) (node (lf 127557845983368) (lf 8265105209906579554348) (lf 127557845983368) (lf 127557845983368)) (node (lf 16040960235) (lf 1130534357481406472) (lf 16040960235) (lf 16040960235))) (node (node (lf 1138699) (lf 3506547) (lf 738668407435853838) (lf 1138699)) (node (lf 1071961176664227982) (lf 9372080982320913285148) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1098999269854716114) (lf 1008905279020466228) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 62129856946225) (lf 1044920335634071572) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 46731190509587) (lf 810742501865848876) (lf 8707836061681529323540) (lf 46731190509587)) (node (lf 135801968418983) (lf 8265096195010743402526) (lf 135801968418983) (lf 135801968418983)) (node (lf 1810587) (lf 1135017065582231616) (lf 1810587) (lf 1810587)) (node (lf 140204310192311) (lf 16845832240) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 10478164980977407000588) (lf 1008918479804039244) (lf 1044936279626416164) (lf 10478164980977407000588)) (node (lf 8523341879) (lf 1135019264605519912) (lf 8523341879) (lf 8523341879)) (node (lf 1876131) (lf 9298167931624653324364) (lf 1876131) (lf 1876131)) (node (lf 3187075) (lf 1130537662861443182) (lf 3187075) (lf 3187075)))) (node (node (node (lf 7158066364012550996100) (lf 3178821) (lf 7969732107153134878732) (lf 7158066364012550996100)) (node (lf 26941055131685) (lf 8264952078723155656732) (lf 8781695132953935151192) (lf 26941055131685)) (node (lf 1062970472097464460) (lf 7896026214343152943150) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 132507057873101) (lf 138001058463756) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 9887797121270128132100) (lf 89620666974236) (lf 972855590743572494) (lf 9887797121270128132100)) (node (lf 7717969971) (lf 9297933719155262193694) (lf 7717969971) (lf 7717969971)) (node (lf 119311441748119) (lf 8265096207105371308084) (lf 119311441748119) (lf 119311441748119)) (node (lf 132507124990184) (lf 972859988789911574) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 954862087519248530) (lf 1008913530592428078) (lf 7305658333195195957270) (lf 954862087519248530)) (node (lf 516157) (lf 900814488306286632) (lf 516157) (lf 516157)) (node (lf 6241820749) (lf 1008922871206674496) (lf 6241820749) (lf 6241820749)) (node (lf 7852597337) (lf 138001998348358) (lf 7852597337) (lf 7852597337))) (node (node (lf 86441664369572064459407374) (lf 1080980471888609364) (lf 9076843009546522525732) (lf 86441664369572064459407374)) (node (lf 5704884297) (lf 1135039055815114792) (lf 5704884297) (lf 5704884297)) (node (lf 7047258149) (lf 1144046255204073550) (lf 7047258149) (lf 7047258149)) (node (lf 3178765) (lf 8707538817509052563464) (lf 3178765) (lf 3178765)))) (node (node (node (lf 11074183301) (lf 3391829) (lf 1071933684510490636) (lf 11074183301)) (node (lf 130303739125901) (lf 1144000075715313692) (lf 130303739125901) (lf 130303739125901)) (node (lf 7584096335) (lf 8855337970971087274030) (lf 7584096335) (lf 7584096335)) (node (lf 8855504637150434525356) (lf 698140415144149006) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 43432789794827) (lf 89620801191966) (lf 8781695092272004923406) (lf 43432789794827)) (node (lf 101716973740197) (lf 8855247890182446678046) (lf 101716973740197) (lf 101716973740197)) (node (lf 53332287348821) (lf 1080963973643763766) (lf 53332287348821) (lf 53332287348821)) (node (lf 7852679221) (lf 891802890870751259) (lf 7852679221) (lf 7852679221))) (node (node (lf 118208171532435) (lf 112163272884288) (lf 1098979474215436310) (lf 118208171532435)) (node (lf 2056383) (lf 1144009971319816232) (lf 2056383) (lf 2056383)) (node (lf 9298167940976408625308) (lf 8855355999663247949896) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 1139548161054572732) (lf 1062958374113345606) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 1351717) (lf 1135039058432458864) (lf 7969885243834116915238) (lf 1351717)) (node (lf 127008023044231) (lf 7527091331768779194412) (lf 127008023044231) (lf 127008023044231)) (node (lf 7047274535) (lf 9372081014206750490710) (lf 7047274535) (lf 7047274535)) (node (lf 3490077) (lf 972852292208689160) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13355786375) (lf 3195235) (lf 9076842996352382992396) (lf 13355786375)) (node (lf 25841409253391) (lf 954848888547295260) (lf 25841409253391) (lf 25841409253391)) (node (lf 16309215443) (lf 9298113871936450363438) (lf 16309215443) (lf 16309215443)) (node (lf 140203907735787) (lf 1130534357884059662) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1171597) (lf 109964249595944) (lf 9076545763175022510100) (lf 1171597)) (node (lf 1499191) (lf 1134993975837982750) (lf 1499191) (lf 1499191)) (node (lf 123709622493385) (lf 1135007169977630774) (lf 123709622493385) (lf 123709622493385)) (node (lf 1135041812513849524) (lf 1130512369261789222) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 153933104447496) (lf 918844288233209928) (lf 7305658340891777351716) (lf 153933104447496)) (node (lf 4094009373) (lf 131948912050216) (lf 4094009373) (lf 4094009373)) (node (lf 17114587295) (lf 9298239987019668127816) (lf 17114587295) (lf 17114587295)) (node (lf 1040497) (lf 1130533264412213352) (lf 1040497) (lf 1040497))) (node (node (lf 56628540203047) (lf 810733698323644444) (lf 1044943972181000240) (lf 56628540203047)) (node (lf 729161) (lf 8855337969871575646252) (lf 729161) (lf 729161)) (node (lf 15503777959) (lf 1130493675550572552) (lf 15503777959) (lf 15503777959)) (node (lf 3309863) (lf 9076689871766028861448) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1204357) (lf 3424567) (lf 7969660049559096819724) (lf 1204357)) (node (lf 57727112224777) (lf 783712101364776988) (lf 1108004267937939544) (lf 57727112224777)) (node (lf 13758980235) (lf 8855446056262632734764) (lf 13758980235) (lf 13758980235)) (node (lf 16040943787) (lf 1130538755527983112) (lf 16040943787) (lf 16040943787))) (node (node (lf 9597722763) (lf 3187075) (lf 8560027918612425900046) (lf 9597722763)) (node (lf 62125695688749) (lf 900806791724859422) (lf 62125695688749) (lf 62125695688749)) (node (lf 1098999269653364884) (lf 7527172400960118521908) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 7584210993) (lf 1071941933398343700) (lf 7584210993) (lf 7584210993))) (node (node (lf 5704687637) (lf 918841537910636588) (lf 9076843000750429503508) (lf 5704687637)) (node (lf 7010591510958326464662) (lf 8265105202209998159902) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1826971) (lf 963882476215304256) (lf 1826971) (lf 1826971)) (node (lf 1144050111280234678) (lf 138003205521456) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 10537312397) (lf 1135019269370642508) (lf 7969885242734605287460) (lf 10537312397)) (node (lf 12819292335) (lf 138546787237928) (lf 12819292335) (lf 12819292335)) (node (lf 1892515) (lf 9372081008709192351820) (lf 1892515) (lf 1892515)) (node (lf 3293443) (lf 6051171642093026263048) (lf 3293443) (lf 3293443)))) (node (node (node (lf 2483101701) (lf 3342661) (lf 9002749775282748817420) (lf 2483101701)) (node (lf 59926672416805) (lf 819740899323330588) (lf 9076861061328427384936) (lf 59926672416805)) (node (lf 5302214671) (lf 95662746632238) (lf 5302214671) (lf 5302214671)) (node (lf 139104396091621) (lf 1130522263121756172) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 13758472331) (lf 89620667170844) (lf 891813890819145742) (lf 13758472331)) (node (lf 12282388627) (lf 7379481342685233922078) (lf 12282388627) (lf 12282388627)) (node (lf 135804250415303) (lf 8855401024664405458996) (lf 135804250415303) (lf 135804250415303)) (node (lf 16175169768) (lf 1062934734277804054) (lf 16175169768) (lf 16175169768))) (node (node (lf 2080563219) (lf 98966985769012) (lf 101165136478230) (lf 2080563219)) (node (lf 516139) (lf 1008900880973791272) (lf 516139) (lf 516139)) (node (lf 6241755165) (lf 1008923970718318656) (lf 6241755165) (lf 6241755165)) (node (lf 1040507) (lf 127555697860712) (lf 1040507) (lf 1040507))) (node (node (lf 8191210140077751713934) (lf 1144030866671910996) (lf 891803990382477350) (lf 8191210140077751713934)) (node (lf 1459221260487163908) (lf 783720898397323308) (lf 1459221260487163908) (lf 1459221260487163908)) (node (lf 7852564517) (lf 9371909876321398472788) (lf 7852564517) (lf 7852564517)) (node (lf 3326221) (lf 8560027915313891016712) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1543577607) (lf 3359063) (lf 972878683977744396) (lf 1543577607)) (node (lf 846771849111306380) (lf 7896107269240841109532) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1513262256589733960) (lf 7822338317239982850094) (lf 1513262256589733960) (lf 1513262256589733960)) (node (lf 1957999) (lf 1130494775464869902) (lf 1957999) (lf 1957999))) (node (node (lf 9961593105863866925062) (lf 107212987547678) (lf 8559964871516177481748) (lf 9961593105863866925062)) (node (lf 103916265447573) (lf 7527091324072197799966) (lf 103916265447573) (lf 103916265447573)) (node (lf 6510288983) (lf 8265042165009354391606) (lf 6510288983) (lf 6510288983)) (node (lf 7852564533) (lf 972867689868099620) (lf 7852564533) (lf 7852564533))) (node (node (lf 118209782210711) (lf 116561319460928) (lf 8707754997987748134934) (lf 118209782210711)) (node (lf 1400987) (lf 1008905279020367912) (lf 1400987) (lf 1400987)) (node (lf 6510338079) (lf 1080973869248528456) (lf 6510338079) (lf 6510338079)) (node (lf 8523800687) (lf 1098987171132375110) (lf 8523800687) (lf 8523800687))) (node (node (lf 88255274414894044026257412) (lf 1144052856904466556) (lf 8560262118987189125158) (lf 88255274414894044026257412)) (node (lf 8486466154191170060422) (lf 918828887084367916) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7986798663) (lf 9372081028500401651824) (lf 7986798663) (lf 7986798663)) (node (lf 3440927) (lf 1098953083654111240) (lf 3440927) (lf 3440927)))) (node (node (node (lf 11208417415) (lf 3211625) (lf 6051198666989325418510) (lf 11208417415)) (node (lf 91277957943850287122169894) (lf 8265096193911231774748) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1744981) (lf 8855446057362144362542) (lf 1744981) (lf 1744981)) (node (lf 140203907735727) (lf 738675560972320788) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1204243) (lf 13086867496) (lf 1062930883168043028) (lf 1204243)) (node (lf 11437512784544503578646) (lf 9298059819944828796958) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 123159866687688) (lf 8855401025763917086774) (lf 123159866687688) (lf 123159866687688)) (node (lf 8523800691) (lf 1130531060959739942) (lf 8523800691) (lf 8523800691))) (node (node (lf 1269787) (lf 963880277192015907) (lf 8781397866791225835556) (lf 1269787)) (node (lf 12685058205) (lf 109956397858856) (lf 12685058205) (lf 12685058205)) (node (lf 15101321433) (lf 1080976068271784012) (lf 15101321433) (lf 15101321433)) (node (lf 8523620417) (lf 1130537662458789992) (lf 8523620417) (lf 8523620417))) (node (node (lf 88859811120685952352403462) (lf 85767141785628) (lf 1044953867785797680) (lf 88859811120685952352403462)) (node (lf 5973286921) (lf 7896125292435443646508) (lf 5973286921) (lf 5973286921)) (node (lf 7047028777) (lf 137997836484616) (lf 7047028777) (lf 7047028777)) (node (lf 3391789) (lf 8707908112678497615880) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1204359) (lf 3473723) (lf 7969669056758351577100) (lf 1204359)) (node (lf 3154485291) (lf 8264925057125391384604) (lf 1099009163311087726) (lf 3154485291)) (node (lf 893005) (lf 9372026947921477763116) (lf 893005) (lf 893005)) (node (lf 68726792478765) (lf 1130484879725854732) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 13624270987) (lf 3416479) (lf 9076536752677232869390) (lf 13624270987)) (node (lf 35737416605737) (lf 1144001175226744862) (lf 35737416605737) (lf 35737416605737)) (node (lf 48934106488855) (lf 7822338320538517733428) (lf 48934106488855) (lf 48934106488855)) (node (lf 925805) (lf 1107970730417373204) (lf 925805) (lf 925805))) (node (node (lf 117108525670547) (lf 1144008874291871788) (lf 738672805482364950) (lf 117108525670547)) (node (lf 9076653869361651826838) (lf 8855446048566051340318) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 2056395) (lf 1144026463994478656) (lf 2056395) (lf 2056395)) (node (lf 974965) (lf 138004547862576) (lf 974965) (lf 974965))) (node (node (lf 121506572181645) (lf 117660831105102) (lf 9002902910864219226148) (lf 121506572181645)) (node (lf 17114325167) (lf 1135023662652096552) (lf 17114325167) (lf 17114325167)) (node (lf 1990851) (lf 1008923970718318670) (lf 1990851) (lf 1990851)) (node (lf 3514795) (lf 8559928836122088685576) (lf 3514795) (lf 3514795)))) (node (node (node (lf 106501) (lf 3293511) (lf 7969741114352389636108) (lf 106501)) (node (lf 90671650296583557193433100) (lf 900805692213428252) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 7449731087) (lf 1080959575597252654) (lf 7449731087) (lf 7449731087)) (node (lf 139104396091565) (lf 1130533258238197772) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 11611119757) (lf 954852741669879836) (lf 1071957875914293262) (lf 11611119757)) (node (lf 1482805) (lf 8264925058224903012382) (lf 1482805) (lf 1482805)) (node (lf 135804116066455) (lf 9372026952319524274228) (lf 135804116066455) (lf 135804116066455)) (node (lf 16443662547) (lf 1098963531296833558) (lf 16443662547) (lf 16443662547))) (node (node (lf 5838725143) (lf 1135006073083625524) (lf 1062931982679670806) (lf 5838725143)) (node (lf 1564861) (lf 819750793317302312) (lf 1564861) (lf 1564861)) (node (lf 16980386013) (lf 1080987063388209216) (lf 16980386013) (lf 16980386013)) (node (lf 2056435) (lf 130854233006190) (lf 2056435) (lf 2056435))) (node (node (lf 1843357) (lf 1144031964036055126) (lf 1071947978161651750) (lf 1843357)) (node (lf 56630687948871) (lf 810742495222071340) (lf 56630687948871) (lf 56630687948871)) (node (lf 15638241445) (lf 9298239993616737894484) (lf 15638241445) (lf 15638241445)) (node (lf 3326223) (lf 828753600028393480) (lf 3326223) (lf 3326223)))) (node (node (node (lf 2617368583) (lf 3359067) (lf 7969885229540465754124) (lf 2617368583)) (node (lf 8707709974640019669132) (lf 9371846795140289593372) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1513271053890715720) (lf 9371864819434403758126) (lf 1513271053890715720) (lf 1513271053890715720)) (node (lf 69826438324303) (lf 891797947900542990) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 11745222795) (lf 1134996726899245086) (lf 828752501322055700) (lf 11745222795)) (node (lf 103915996881045) (lf 9371765731446508404766) (lf 103915996881045) (lf 103915996881045)) (node (lf 6510288981) (lf 918834384776822838) (lf 6510288981) (lf 6510288981)) (node (lf 139104664576181) (lf 1071946881670430756) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 963870386419851410) (lf 123158389325888) (lf 8707836062781040951318) (lf 963870386419851410)) (node (lf 1548349) (lf 963870381587218472) (lf 1548349) (lf 1548349)) (node (lf 8523604047) (lf 8855392028460266979400) (lf 8523604047) (lf 8523604047)) (node (lf 1148555360443678910) (lf 1130531064315183192) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 810742502000967812) (lf 7379409283991684235292) (lf 108863999754288) (lf 810742502000967812)) (node (lf 5973286983) (lf 1008900880973955116) (lf 5973286983) (lf 5973286983)) (node (lf 16577798375) (lf 118757658681432) (lf 16577798375) (lf 16577798375)) (node (lf 3178789) (lf 1062950676256882696) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1122313) (lf 3195245) (lf 8781316789903305113614) (lf 1122313)) (node (lf 131403384971407) (lf 8265105201110486532124) (lf 131403384971407) (lf 131403384971407)) (node (lf 5973385237) (lf 9372080992216517935150) (lf 5973385237) (lf 5973385237)) (node (lf 9372026984762366017710) (lf 101165002088468) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 10134659219) (lf 123158389325864) (lf 972878684514615316) (lf 10134659219)) (node (lf 135802102669491) (lf 7896125284738862252062) (lf 135802102669491) (lf 135802102669491)) (node (lf 1007709) (lf 9298239977124063477814) (lf 1007709) (lf 1007709)) (node (lf 7986667575) (lf 1130534359494672422) (lf 7986667575) (lf 7986667575))) (node (node (lf 1286299) (lf 1144024269602144328) (lf 972867685371478052) (lf 1286299)) (node (lf 16980091037) (lf 1080973869248479272) (lf 16980091037) (lf 16980091037)) (node (lf 876645) (lf 8265096220299510841420) (lf 876645) (lf 876645)) (node (lf 8389533793) (lf 1130534364192292972) (lf 8389533793) (lf 8389533793))) (node (node (lf 1035927981531652258) (lf 6641602571436743295004) (lf 1062977062656868400) (lf 1035927981531652258)) (node (lf 128107668906183) (lf 9371864818334892130348) (lf 128107668906183) (lf 128107668906183)) (node (lf 1080992019110461640) (lf 1130512367248523272) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3506479) (lf 6051171644292049518604) (lf 3506479) (lf 3506479)))))) (node (node (node (node (node (lf 90117) (lf 3326257) (lf 7969633027961332547596) (lf 90117)) (node (lf 22542605918217) (lf 774704903049543708) (lf 972886383511928902) (lf 22542605918217)) (node (lf 118760746303624) (lf 8265096202707324796972) (lf 118760746303624) (lf 118760746303624)) (node (lf 131957033566408) (lf 1062934733338279944) (lf 131957033566408) (lf 131957033566408))) (node (node (lf 13490004103) (lf 3244399) (lf 7969669057857863204878) (lf 13490004103)) (node (lf 1071961176664260774) (lf 9371954881531346681884) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 134704470319253) (lf 98961281515572) (lf 134704470319253) (lf 134704470319253)) (node (lf 1974385) (lf 1130512368053829652) (lf 1974385) (lf 1974385))) (node (node (lf 7748434236364146507923) (lf 139648916504616) (lf 7969885233938512265236) (lf 7748434236364146507923)) (node (lf 135802102669479) (lf 1080950779504345118) (lf 135802102669479) (lf 135802102669479)) (node (lf 1810643) (lf 963880277192015936) (lf 1810643) (lf 1810643)) (node (lf 135805995245751) (lf 12348424219) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 33537050976269) (lf 954875284275494988) (lf 1107975676205858852) (lf 33537050976269)) (node (lf 8523358271) (lf 963882476215304232) (lf 8523358271) (lf 8523358271)) (node (lf 1925349) (lf 9298122895628379537484) (lf 1925349) (lf 1925349)) (node (lf 794689) (lf 1108015258960576620) (lf 794689) (lf 794689)))) (node (node (node (lf 1597579) (lf 3440961) (lf 738667307924226060) (lf 1597579)) (node (lf 15772016811) (lf 7379508363183486566428) (lf 9003056051943247773766) (lf 15772016811)) (node (lf 129757137707210) (lf 819750793988456494) (lf 129757137707210) (lf 129757137707210)) (node (lf 68726792233005) (lf 85221546786828) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 24740957888517) (lf 3383707) (lf 8707610878401625505806) (lf 24740957888517)) (node (lf 11216124835161333678124) (lf 7822194193255813709854) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 103367511432038939215052822) (lf 1008905279020580916) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 925745) (lf 101165137092630) (lf 925745) (lf 925745))) (node (node (lf 117110136283269) (lf 918841538044854318) (lf 8707601875600417259542) (lf 117110136283269)) (node (lf 12416630964) (lf 9372080983420424912926) (lf 12416630964) (lf 12416630964)) (node (lf 6510321741) (lf 138546787237952) (lf 6510321741) (lf 6510321741)) (node (lf 7986815065) (lf 135250333057072) (lf 7986815065) (lf 7986815065))) (node (node (lf 10551960965571011592206) (lf 1008922875703066708) (lf 9076770951952484466724) (lf 10551960965571011592206)) (node (lf 1630403) (lf 1080987063388209192) (lf 1630403) (lf 1630403)) (node (lf 7315726437) (lf 1135030259721961550) (lf 7315726437) (lf 7315726437)) (node (lf 3293449) (lf 6124994647185017716744) (lf 3293449) (lf 3293449)))) (node (node (node (lf 11074084997) (lf 3293521) (lf 972854491231944716) (lf 11074084997)) (node (lf 90673421238059478307602444) (lf 1008892084880932892) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 7583948877) (lf 7822320302841473335342) (lf 7583948877) (lf 7583948877)) (node (lf 139104127393965) (lf 1107970729880502284) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 7527046286980775231620) (lf 1135014318951071772) (lf 8560262105793049591822) (lf 7527046286980775231620)) (node (lf 11363716799950764785700) (lf 810734799580200990) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 9076798002144061472918) (lf 954863182198341686) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2007157) (lf 90170355744804) (lf 2007157) (lf 2007157))) (node (node (lf 47832446984211) (lf 1008913531129298998) (lf 972878684648833046) (lf 47832446984211)) (node (lf 1564851) (lf 1008901980485435432) (lf 1564851) (lf 1564851)) (node (lf 16980353229) (lf 1144052852273938496) (lf 16980353229) (lf 16980353229)) (node (lf 139104664527037) (lf 972886381565771846) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1368227) (lf 1135030264486920288) (lf 1062950678270148646) (lf 1368227)) (node (lf 127008023060679) (lf 9371756731943835041836) (lf 127008023060679) (lf 127008023060679)) (node (lf 7449944167) (lf 9371954913417183887446) (lf 7449944167) (lf 7449944167)) (node (lf 3391773) (lf 9002758780282980319240) (lf 3391773) (lf 3391773)))) (node (node (node (lf 9597689991) (lf 3318163) (lf 8707836057283482812428) (lf 9597689991)) (node (lf 26941189316623) (lf 8855355975473992138780) (lf 26941189316623) (lf 26941189316623)) (node (lf 14430150867) (lf 1144009971320078382) (lf 14430150867) (lf 14430150867)) (node (lf 110620845065368920025317422) (lf 1062934733740933134) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 96217938911367) (lf 107214061027368) (lf 828753600833699860) (lf 96217938911367)) (node (lf 9002839869819446395028) (lf 963857187447767070) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 123709622509781) (lf 9298077847537477845046) (lf 123709622509781) (lf 123709622509781)) (node (lf 134705544077493) (lf 101166211096614) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 5972877333) (lf 139648916504640) (lf 9076861016248450646038) (lf 5972877333)) (node (lf 4094074925) (lf 116553870213160) (lf 4094074925) (lf 4094074925)) (node (lf 15101321375) (lf 9371909869724328706120) (lf 15101321375) (lf 15101321375)) (node (lf 8523849841) (lf 1108004263508508699) (lf 8523849841) (lf 8523849841))) (node (node (lf 1368103) (lf 9371657643955939688476) (lf 134152767569968) (lf 1368103)) (node (lf 4899528713) (lf 900814488709169196) (lf 4899528713) (lf 4899528713)) (node (lf 16040911015) (lf 1130484879457419272) (lf 16040911015) (lf 16040911015)) (node (lf 3162407) (lf 8707754990291166740488) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 9518673074317735018500) (lf 3506485) (lf 6051198665889813790732) (lf 9518673074317735018500)) (node (lf 57727112241161) (lf 8855211860285916020764) (lf 1044953873154637912) (lf 57727112241161)) (node (lf 1663051) (lf 8855401020266358947884) (lf 1663051) (lf 1663051)) (node (lf 15906726091) (lf 1098963530357309448) (lf 15906726091) (lf 15906726091))) (node (node (lf 1006739467) (lf 3252619) (lf 828752500919402510) (lf 1006739467)) (node (lf 8781505959233624260750) (lf 774706000279437342) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 990910679573217428) (lf 1080962874132135988) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 7584211049) (lf 1130531059751780372) (lf 7584211049) (lf 7584211049))) (node (node (lf 1946329093) (lf 94568939257900) (lf 9002983966861419020308) (lf 1946329093)) (node (lf 135801968418967) (lf 8855392005370522796062) (lf 135801968418967) (lf 135801968418967)) (node (lf 1827027) (lf 1144024264971190336) (lf 1827027) (lf 1827027)) (node (lf 135805189939383) (lf 108862053597232) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 10478164998020038606868) (lf 1080976068271767587) (lf 1062950678135930916) (lf 10478164998020038606868)) (node (lf 4228243487) (lf 1144026463994478632) (lf 4228243487) (lf 4228243487)) (node (lf 1925351) (lf 9371954907919625748556) (lf 1925351) (lf 1925351)) (node (lf 3195139) (lf 1108016360619688046) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1089541) (lf 3195205) (lf 8560027917512914272268) (lf 1089541)) (node (lf 24741897609229) (lf 8855247889082935050268) (lf 9076861052532334362712) (lf 24741897609229)) (node (lf 1062970472097464460) (lf 8264961095818015064110) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 132507057873069) (lf 891797947766325260) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 9887797121271134789636) (lf 774708756574732316) (lf 1044913185855242254) (lf 9887797121271134789636)) (node (lf 12282405043) (lf 9371720695450234617886) (lf 12282405043) (lf 12282405043)) (node (lf 122610110881991) (lf 8855392017465150701620) (lf 122610110881991) (lf 122610110881991)) (node (lf 132507124990184) (lf 972859991139221526) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 954862087049461892) (lf 1135002774548742190) (lf 7969741119849947774998) (lf 954862087049461892)) (node (lf 499763) (lf 918828887084204072) (lf 499763) (lf 499763)) (node (lf 8389369941) (lf 1080980466318344256) (lf 8389369941) (lf 8389369941)) (node (lf 860249) (lf 118759605100632) (lf 860249) (lf 860249))) (node (node (lf 10671546511) (lf 1135023665269669972) (lf 9076861023945032040484) (lf 10671546511)) (node (lf 1459221260487196744) (lf 1144046255204073512) (lf 1459221260487196744) (lf 1459221260487196744)) (node (lf 893029) (lf 1144052852273938510) (lf 893029) (lf 893029)) (node (lf 3195149) (lf 738665108900970504) (lf 3195149) (lf 3195149)))) (node (node (node (lf 738671712145571973) (lf 3424597) (lf 1098955282677366796) (lf 738671712145571973)) (node (lf 103915460010125) (lf 7527172387765978988572) (lf 103915460010125) (lf 103915460010125)) (node (lf 7583932489) (lf 9298059828740921819182) (lf 7583932489) (lf 7583932489)) (node (lf 9298240007368015970476) (lf 738675560569667598) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 43433863667727) (lf 89620801388574) (lf 9076861011850404134926) (lf 43433863667727)) (node (lf 99517816152213) (lf 9371756724247253647390) (lf 99517816152213) (lf 99517816152213)) (node (lf 5973401685) (lf 1135007169977516086) (lf 5973401685) (lf 5973401685)) (node (lf 68727329415253) (lf 891802896575283236) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 118209782145171) (lf 10939383872) (lf 1107986673470193686) (lf 118209782145171)) (node (lf 1466539) (lf 900818886352863272) (lf 1466539) (lf 1466539)) (node (lf 1826911) (lf 9298077857433082495048) (lf 1826911) (lf 1826911)) (node (lf 1139548160517701820) (lf 1130533262130511942) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 29140078370853) (lf 1144046257687216240) (lf 8560181054193896308774) (lf 29140078370853)) (node (lf 1035945575462789314) (lf 819749695416352812) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7986864231) (lf 9298240000213807661152) (lf 7986864231) (lf 7986864231)) (node (lf 3522845) (lf 1044909887320358920) (lf 3522845) (lf 3522845)))) (node (node (node (lf 10134610055) (lf 3309923) (lf 9003074034455920082956) (lf 10134610055)) (node (lf 34637770711055) (lf 1080949679992717340) (lf 34637770711055) (lf 34637770711055)) (node (lf 14430134419) (lf 8265105211006091182126) (lf 14430134419) (lf 14430134419)) (node (lf 132507192090799) (lf 1130537656418992142) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1171593) (lf 112155286634531) (lf 101165002260500) (lf 1171593)) (node (lf 30239992635415) (lf 1144001175226941470) (lf 30239992635415) (lf 30239992635415)) (node (lf 1008925627905638600) (lf 8265096208204882935862) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 1103514964915290292) (lf 972868789379727398) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 153937533648916) (lf 109956397858851) (lf 7969741127546529169444) (lf 153937533648916)) (node (lf 8389107757) (lf 138546787123240) (lf 8389107757) (lf 8389107757)) (node (lf 1144037465621446814) (lf 9372026963314640552008) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 1040481) (lf 1071984265065775208) (lf 1040481) (lf 1040481))) (node (node (lf 88858040197222780681601030) (lf 85766202261532) (lf 1062958370958917680) (lf 88858040197222780681601030)) (node (lf 860233) (lf 9371846803936382615596) (lf 860233) (lf 860233)) (node (lf 9076870068535266164902) (lf 747682759421771784) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3326247) (lf 8560262102494514708488) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1335429) (lf 3359035) (lf 6051207673089068548108) (lf 1335429)) (node (lf 57727649128457) (lf 7379481341585722294300) (lf 1071984267011932264) (lf 57727649128457)) (node (lf 15772246155) (lf 9298167914032467279916) (lf 15772246155) (lf 15772246155)) (node (lf 9224444023324234301610) (lf 698136016963354636) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 11476770955) (lf 3219847) (lf 8707601871202370748430) (lf 11476770955)) (node (lf 35737416622121) (lf 918821190502776862) (lf 35737416622121) (lf 35737416622121)) (node (lf 1098999269854716052) (lf 7822320306140008218676) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 7584210993) (lf 1130534358286712852) (lf 7584210993) (lf 7584210993))) (node (node (lf 46731190509573) (lf 1008900885470511148) (lf 9003074038853966594068) (lf 46731190509573)) (node (lf 9076653869361651925158) (lf 8855401012569777553438) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1728715) (lf 1008918473160097856) (lf 1728715) (lf 1728715)) (node (lf 1112522164304265398) (lf 127553751547952) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 12684861589) (lf 1144026466477916236) (lf 8560181053094384680996) (lf 12684861589)) (node (lf 12819292319) (lf 139646433083432) (lf 12819292319) (lf 12819292319)) (node (lf 1990891) (lf 1080980466318344270) (lf 1990891) (lf 1990891)) (node (lf 3326211) (lf 6124958618387998687240) (lf 3326211) (lf 3326211)))) (node (node (node (lf 73733) (lf 3162439) (lf 9076536751577721241612) (lf 73733)) (node (lf 33538393350157) (lf 7822239228152575868956) (lf 9076870070726705397868) (lf 33538393350157)) (node (lf 7449731143) (lf 954858784151830574) (lf 7449731143) (lf 7449731143)) (node (lf 132507057823949) (lf 1044920335097200652) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 10537246853) (lf 107212853215260) (lf 972878684111962126) (lf 10537246853)) (node (lf 16308953267) (lf 7527055295275178770462) (lf 16308953267) (lf 16308953267)) (node (lf 119311441649815) (lf 8855446060660679245876) (lf 119311441649815) (lf 119311441649815)) (node (lf 7986913395) (lf 1130533258909286422) (lf 7986913395) (lf 7986913395))) (node (node (lf 3691175955) (lf 954862087988478004) (lf 891795194289455126) (lf 3691175955)) (node (lf 417835) (lf 1080958476085461032) (lf 417835) (lf 417835)) (node (lf 8389369885) (lf 1080981565829988416) (lf 8389369885) (lf 8389369885)) (node (lf 1007731) (lf 138004280049768) (lf 1007731) (lf 1007731))) (node (node (lf 1302685) (lf 1008923977362178134) (lf 972868784883105830) (lf 1302685)) (node (lf 1459221260487196676) (lf 8264925065921484406828) (lf 1459221260487196676) (lf 1459221260487196676)) (node (lf 827429) (lf 8855446078252865290324) (lf 827429) (lf 827429)) (node (lf 3162383) (lf 8707601867903835865096) (lf 3162383) (lf 3162383)))) (node (node (node (lf 2617319431) (lf 3408215) (lf 1044936278015803404) (lf 2617319431)) (node (lf 1062952877763674276) (lf 8265042150715703230492) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1513271052682756168) (lf 7896125293534955274286) (lf 1513271052682756168) (lf 1513271052682756168)) (node (lf 69826572574799) (lf 85221681004558) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 9961593105864873598986) (lf 1008895937332641822) (lf 8781325800401094754324) (lf 9961593105864873598986)) (node (lf 101716973625493) (lf 8264961087021922041886) (lf 101716973625493) (lf 101716973625493)) (node (lf 5973401673) (lf 8855337975369133785142) (lf 5973401673) (lf 5973401673)) (node (lf 7852433461) (lf 1044925283906158628) (lf 7852433461) (lf 7852433461))) (node (node (lf 118209782145159) (lf 117658683621440) (lf 8781541974282720559126) (lf 118209782145159)) (node (lf 2056363) (lf 1080962874132037672) (lf 2056363) (lf 2056363)) (node (lf 6376054863) (lf 1135017065582280776) (lf 6376054863) (lf 6376054863)) (node (lf 115457101795695841518534718) (lf 1130537660177088582) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 99517413499013) (lf 711654505716105244) (lf 8707836071577133973542) (lf 99517413499013)) (node (lf 1035945575395639430) (lf 94563235004460) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7986798631) (lf 85221278965768) (lf 7986798631) (lf 7986798631)) (node (lf 3473695) (lf 891813890416492552) (lf 3473695) (lf 3473695)))) (node (node (node (lf 13355901063) (lf 3228009) (lf 666610813397794830) (lf 13355901063)) (node (lf 91277957943850287122169870) (lf 8855392004271011168284) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 7852433491) (lf 9298167915131978907694) (lf 7852433491) (lf 7852433491)) (node (lf 140203773485231) (lf 747682760227078164) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1543675923) (lf 116561319460904) (lf 1071938082557001748) (lf 1543675923)) (node (lf 11437512780695877238806) (lf 9371846796239801221150) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 123159866671304) (lf 8855446061760190873654) (lf 123159866671304) (lf 123159866671304)) (node (lf 7986896951) (lf 1062940781927301158) (lf 7986896951) (lf 7986896951))) (node (node (lf 237595) (lf 1008916280780783688) (lf 9002758795676143108132) (lf 237595)) (node (lf 16980091061) (lf 954873077803057192) (lf 16980091061) (lf 16980091061)) (node (lf 15101305049) (lf 1135019264605536332) (lf 15101305049) (lf 15101305049)) (node (lf 1024113) (lf 1108013062084804712) (lf 1024113) (lf 1024113))) (node (node (lf 100617059360903) (lf 954848888546983964) (lf 1062968266563715120) (lf 100617059360903)) (node (lf 7047028745) (lf 8265060173910305767468) (lf 7047028745) (lf 7047028745)) (node (lf 108807456308923179341512744) (lf 101165472743432) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3457325) (lf 9076861008551869251592) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1335431) (lf 3506491) (lf 8559964867118130970636) (lf 1335431)) (node (lf 11745468587) (lf 8855220867485170778140) (lf 8560262136579375169606) (lf 11745468587)) (node (lf 630797) (lf 9372080991117006307372) (lf 630797) (lf 630797)) (node (lf 68727060930637) (lf 698140415009931276) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 7453250302387237781643) (lf 3441021) (lf 747675606690611214) (lf 7453250302387237781643)) (node (lf 62125695672361) (lf 6420241643651337650206) (lf 62125695672361) (lf 62125695672361)) (node (lf 47834326425623) (lf 7896125296833490157620) (lf 47834326425623) (lf 47834326425623)) (node (lf 7584194609) (lf 738675561106538518) (lf 7584194609) (lf 7584194609))) (node (node (lf 117110136283283) (lf 1144021519279570988) (lf 828752501456273430) (lf 117110136283283)) (node (lf 9076653868811560468630) (lf 9298167906335885885470) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1663131) (lf 116553870327872) (lf 1663131) (lf 1663131)) (node (lf 7986913385) (lf 130852286480432) (lf 7986913385) (lf 7986913385))) (node (node (lf 8117414155484147122316) (lf 123158389325902) (lf 9076689887159191650340) (lf 8117414155484147122316)) (node (lf 17114325151) (lf 1008923970718318632) (lf 17114325151) (lf 17114325151)) (node (lf 1990819) (lf 1080981565829988430) (lf 1990819) (lf 1990819)) (node (lf 3383707) (lf 8707502788712033533960) (lf 3383707) (lf 3383707)))) (node (node (node (lf 172037) (lf 3342663) (lf 8560036924712169029644) (lf 172037)) (node (lf 90673421238059478307651620) (lf 918820090991345692) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 43435743043599) (lf 1135002771931004974) (lf 43435743043599) (lf 43435743043599)) (node (lf 132507057627309) (lf 1071941932861472780) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 13758603405) (lf 1008895937198424092) (lf 1098979473678565390) (lf 13758603405)) (node (lf 29140480991253) (lf 8855220868584682405918) (lf 29140480991253) (lf 29140480991253)) (node (lf 9076798002144061571270) (lf 9372080995515052818484) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16443662515) (lf 1107970730551590934) (lf 16443662515) (lf 16443662515))) (node (node (lf 5838659591) (lf 1144013272338382900) (lf 1071939182068629526) (lf 5838659591)) (node (lf 1548467) (lf 900815587817930792) (lf 1548467) (lf 1548467)) (node (lf 15101304989) (lf 1135030259721961536) (lf 15101304989) (lf 15101304989)) (node (lf 2056427) (lf 138004682702958) (lf 2056427) (lf 2056427))) (node (node (lf 15033680028) (lf 1080987063388209187) (lf 1098969576328527910) (lf 15033680028)) (node (lf 12027736550504854519879) (lf 7379508371979579588652) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 16443613413) (lf 9372026969911710318676) (lf 16443613413) (lf 16443613413)) (node (lf 3375385) (lf 7305658325498614562824) (lf 3375385) (lf 3375385)))) (node (node (node (lf 4764852231) (lf 3391835) (lf 8560181039900245147660) (lf 4764852231)) (node (lf 1062952877763625100) (lf 918820091125661724) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1728595) (lf 954858784151945262) (lf 1728595) (lf 1728595)) (node (lf 61030076637231) (lf 1130512367651176462) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 10671480967) (lf 1144003926154002462) (lf 7305649324896429572116) (lf 10671480967)) (node (lf 134702322458773) (lf 900806791725056030) (lf 134702322458773) (lf 134702322458773)) (node (lf 5973385289) (lf 7822338321638029361206) (lf 5973385289) (lf 5973385289)) (node (lf 134706483601589) (lf 1098968479434702884) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 963870385950048390) (lf 131952334995520) (lf 9002983967960930648086) (lf 963870385950048390)) (node (lf 4362575925) (lf 1008906378532012072) (lf 4362575925) (lf 4362575925)) (node (lf 6375989279) (lf 9298113886230101524552) (lf 6375989279) (lf 6375989279)) (node (lf 1148555360443547838) (lf 1062968269717995608) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 1026919682631049378) (lf 7822131141761518780444) (lf 118759604551728) (lf 1026919682631049378)) (node (lf 7047028807) (lf 1080958476085624876) (lf 7047028807) (lf 7047028807)) (node (lf 15638257863) (lf 698134917183275016) (lf 15638257863) (lf 15638257863)) (node (lf 3195173) (lf 1071957875511640072) (lf 3195173) (lf 3195173)))) (node (node (node (lf 2751537159) (lf 3244397) (lf 9002677718788222386190) (lf 2751537159)) (node (lf 131404458746023) (lf 8855401011470265925660) (lf 131404458746023) (lf 131404458746023)) (node (lf 6241820693) (lf 8264961099116549947444) (lf 6241820693) (lf 6241820693)) (node (lf 1080995317913796782) (lf 101165472841748) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 12013707411) (lf 131948911853603) (lf 1044936278552674324) (lf 12013707411)) (node (lf 105015777091751) (lf 8855355976573503766558) (lf 105015777091751) (lf 105015777091751)) (node (lf 1007711) (lf 9372080996614564446262) (lf 1007711) (lf 1007711)) (node (lf 69826975260727) (lf 1098969578946330662) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 1302683) (lf 112161125417036) (lf 1044925280483147812) (lf 1302683)) (node (lf 1564735) (lf 1135017065582231592) (lf 1564735) (lf 1564735)) (node (lf 876647) (lf 8855392030659290234956) (lf 876647) (lf 876647)) (node (lf 8389533761) (lf 1099008061853302892) (lf 8389533761) (lf 8389533761))) (node (node (lf 1035923583015338118) (lf 6715389547731715719196) (lf 1071984262045827120) (lf 1035923583015338118)) (node (lf 119310502125705) (lf 954857684640317484) (lf 119310502125705) (lf 119310502125705)) (node (lf 131957033582820) (lf 972862740790706184) (lf 131957033582820) (lf 131957033582820)) (node (lf 3178801) (lf 6124958620587021942796) (lf 3178801) (lf 3178801)))))) (node (node (node (node (node (lf 155653) (lf 3375413) (lf 8559928838321111941132) (lf 155653)) (node (lf 57727112241189) (lf 7822194192156302082076) (lf 1044943977549987910) (lf 57727112241189)) (node (lf 127556839325832) (lf 9298113870836938735660) (lf 127556839325832) (lf 127556839325832)) (node (lf 1925227) (lf 1130533257969762312) (lf 1925227) (lf 1925227))) (node (node (lf 13490004101) (lf 3309935) (lf 8707538820807587446798) (lf 13490004101)) (node (lf 1071952929991475342) (lf 9298239962830412316700) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 134705007239381) (lf 954862082686713908) (lf 134705007239381) (lf 134705007239381)) (node (lf 62129856946281) (lf 972862741596012564) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1220629) (lf 139651063988264) (lf 8560181044298291658772) (lf 1220629)) (node (lf 135802102669463) (lf 1134993975838097438) (lf 135802102669463) (lf 135802102669463)) (node (lf 1810635) (lf 1008916274136809536) (lf 1810635) (lf 1810635)) (node (lf 140204310323415) (lf 12349300784) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 51129237020685) (lf 963882483530252364) (lf 891813892295540772) (lf 51129237020685)) (node (lf 4228309039) (lf 1008918473160097832) (lf 4228309039) (lf 4228309039)) (node (lf 1990885) (lf 9371909871923351961676) (lf 1990885) (lf 1990885)) (node (lf 7584096321) (lf 1130538762238869612) (lf 7584096321) (lf 7584096321)))) (node (node (node (lf 1335443) (lf 3473729) (lf 828752500785184780) (lf 1335443)) (node (lf 8633859947400709554314) (lf 7527082315773431414812) (lf 9076843028238220197958) (lf 8633859947400709554314)) (node (lf 120960038027404) (lf 7379517380278345973806) (lf 120960038027404) (lf 120960038027404)) (node (lf 110016382146554406048989228) (lf 137998104920076) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 42334217805837) (lf 3408255) (lf 101164599607310) (lf 42334217805837)) (node (lf 1466419) (lf 8264916051025648255006) (lf 1466419) (lf 1466419)) (node (lf 119311441748167) (lf 1080962874132250676) (lf 119311441748167) (lf 119311441748167)) (node (lf 132507192107241) (lf 891797948437413910) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 810733704834072708) (lf 107214061289518) (lf 747680004737122326) (lf 810733704834072708)) (node (lf 1515702) (lf 783720896249823272) (lf 1515702) (lf 1515702)) (node (lf 8389402717) (lf 139646433083456) (lf 8389402717) (lf 8389402717)) (node (lf 958569) (lf 138005219033136) (lf 958569) (lf 958569))) (node (node (lf 10551960982613777399830) (lf 1008922877850550356) (lf 8781695104366632828964) (lf 10551960982613777399830)) (node (lf 1663171) (lf 1135030259721961512) (lf 1663171) (lf 1663171)) (node (lf 7852597349) (lf 1144037459110920270) (lf 7852597349) (lf 7852597349)) (node (lf 3326217) (lf 828744803935240200) (lf 3326217) (lf 3326217)))) (node (node (node (lf 10000375941) (lf 3342673) (lf 1044912086343614476) (lf 10000375941)) (node (lf 95119232770189) (lf 1080949679992602652) (lf 95119232770189) (lf 95119232770189)) (node (lf 6510207049) (lf 7896107279136445759534) (lf 6510207049) (lf 6510207049)) (node (lf 9298240007368016167116) (lf 1130538755796418572) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 1171471) (lf 1144003926019784732) (lf 8781623034677966864398) (lf 1171471)) (node (lf 11363716799950764785684) (lf 7822230222052832739358) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 9076798001593970114710) (lf 963870381587300406) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8389566579) (lf 137999715532836) (lf 8389566579) (lf 8389566579))) (node (node (lf 47832447049751) (lf 109955995140131) (lf 1062950677196406806) (lf 47832447049751)) (node (lf 1564843) (lf 1080959575597105192) (lf 1564843) (lf 1564843)) (node (lf 14832738461) (lf 918844280381472840) (lf 14832738461) (lf 14832738461)) (node (lf 1139548161054703836) (lf 1044943975603830854) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1400995) (lf 1144037461594194016) (lf 1071957877524906022) (lf 1400995)) (node (lf 118210990497927) (lf 819749694476828716) (lf 118210990497927) (lf 118210990497927)) (node (lf 7986815079) (lf 9298239994716249522262) (lf 7986815079) (lf 7986815079)) (node (lf 3440925) (lf 101164196954120) (lf 3440925) (lf 3440925)))) (node (node (node (lf 10134560903) (lf 3514795) (lf 8707908114877520871436) (lf 10134560903)) (node (lf 61026184060967) (lf 9298077833243826683932) (lf 61026184060967) (lf 61026184060967)) (node (lf 16309199059) (lf 8265096203806836424750) (lf 16309199059) (lf 16309199059)) (node (lf 110621361578709332567638062) (lf 1130533258372415502) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 783713206178758790) (lf 10939269160) (lf 8560036929110215540756) (lf 783713206178758790)) (node (lf 9002857884217955877012) (lf 1008893184392560670) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 119311441764553) (lf 954863182198456374) (lf 119311441764553) (lf 119311441764553)) (node (lf 1135041812513980628) (lf 138001058676774) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 5972877321) (lf 139651063988288) (lf 747687701318516772) (lf 5972877321)) (node (lf 4094074909) (lf 117653516058664) (lf 4094074909) (lf 4094074909)) (node (lf 17114587351) (lf 9298167929425630068808) (lf 17114587351) (lf 17114587351)) (node (lf 8523849825) (lf 1130538760896692312) (lf 8523849825) (lf 8523849825))) (node (node (lf 30239724216359) (lf 774704900767809564) (lf 135252279214128) (lf 30239724216359)) (node (lf 57730333745223) (lf 7822320301741961707564) (lf 57730333745223) (lf 57730333745223)) (node (lf 16577781959) (lf 698140414741495816) (lf 16577781959) (lf 16577781959)) (node (lf 3211559) (lf 8781541966586139164680) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1106053) (lf 3359031) (lf 666609713886167052) (lf 1106053)) (node (lf 26940786647049) (lf 9297933718055750565916) (lf 1062968271664152664) (lf 26940786647049)) (node (lf 5302231115) (lf 9298122878036193493036) (lf 5302231115) (lf 5302231115)) (node (lf 15906726059) (lf 1130537656016338952) (lf 15906726059) (lf 15906726059))) (node (node (lf 5033271307) (lf 3424633) (lf 7305649321597894688782) (lf 5033271307)) (node (lf 26941189365801) (lf 783713199668396062) (lf 26941189365801) (lf 26941189365801)) (node (lf 9003002018649834406036) (lf 1135006070465888308) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 62129856913457) (lf 1062934734143586324) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 3557007381) (lf 107213926957100) (lf 8781695095570539806740) (lf 3557007381)) (node (lf 135802505322663) (lf 9298113863140357341214) (lf 135802505322663) (lf 135802505322663)) (node (lf 1827019) (lf 112155421147200) (lf 1827019) (lf 1827019)) (node (lf 1144050111280365782) (lf 138001997414448) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 10478164998020038606860) (lf 1080976073842098252) (lf 1071957877390688292) (lf 10478164998020038606860)) (node (lf 8523341871) (lf 117653516173352) (lf 8523341871) (lf 8523341871)) (node (lf 1990887) (lf 9298239989218691383372) (lf 1990887) (lf 1990887)) (node (lf 3219847) (lf 1130538762373087342) (lf 3219847) (lf 3219847)))) (node (node (node (lf 872488965) (lf 3227973) (lf 8707601870102859120652) (lf 872488965)) (node (lf 59926403964941) (lf 819740898383806492) (lf 9076870059731589120088) (lf 59926403964941)) (node (lf 129757137707148) (lf 900815587818078254) (lf 129757137707148) (lf 129757137707148)) (node (lf 139104127639757) (lf 1130512367516958732) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 10537246859) (lf 783715955829489692) (lf 1062927584633159694) (lf 10537246859)) (node (lf 12148170899) (lf 6715398556030482104350) (lf 12148170899) (lf 12148170899)) (node (lf 135804653084887) (lf 9298113875234985246772) (lf 135804653084887) (lf 135804653084887)) (node (lf 16175186156) (lf 1044920335768289302) (lf 16175186156) (lf 16175186156))) (node (node (lf 954862087519248516) (lf 1135014320159031342) (lf 8560036930209727168534) (lf 954862087519248516)) (node (lf 499755) (lf 94563234840616) (lf 499755) (lf 499755)) (node (lf 6241820701) (lf 1135023662652096576) (lf 6241820701) (lf 6241820701)) (node (lf 1693418338862825560) (lf 138003206307928) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 14966579351) (lf 1135023667417153620) (lf 9076870031144286797860) (lf 14966579351)) (node (lf 1459212463857270788) (lf 1144052852273938472) (lf 1459212463857270788) (lf 1459212463857270788)) (node (lf 7315693605) (lf 8265105231896812109908) (lf 7315693605) (lf 7315693605)) (node (lf 3244301) (lf 828752500516749320) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1105927) (lf 3473749) (lf 1107962482066325516) (lf 1105927)) (node (lf 130304812884133) (lf 900805692616146972) (lf 130304812884133) (lf 130304812884133)) (node (lf 7584096333) (lf 9371846805035894243374) (lf 7584096333) (lf 7584096333)) (node (lf 9298226494919463764140) (lf 1130493675953225742) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 9961448981879698046982) (lf 107212987432990) (lf 6124994653782087483412) (lf 9961448981879698046982)) (node (lf 134702322573477) (lf 819741997895434270) (lf 134702322573477) (lf 134702322573477)) (node (lf 5973401685) (lf 1144014369366474806) (lf 5973401685) (lf 5973401685)) (node (lf 8389566549) (lf 891802894427799588) (lf 8389566549) (lf 8389566549))) (node (node (lf 100615985488007) (lf 13086867520) (lf 7969885235038023893014) (lf 100615985488007)) (node (lf 1466523) (lf 918833285130780712) (lf 1466523) (lf 1466523)) (node (lf 6510338135) (lf 9371864833728054919240) (lf 6510338135) (lf 6510338135)) (node (lf 9335178535360133824700) (lf 1071965573368102982) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 88255274378863047984037892) (lf 1144046259834699888) (lf 8707755006783841157158) (lf 88255274378863047984037892)) (node (lf 963880284776317062) (lf 8264961094718503436332) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7449927751) (lf 9372026976508780085344) (lf 7449927751) (lf 7449927751)) (node (lf 3359007) (lf 1062924286098276360) (lf 3359007) (lf 3359007)))) (node (node (node (lf 11208351879) (lf 3342691) (lf 9076861010750892507148) (lf 11208351879)) (node (lf 61026049777679) (lf 1134992876326469660) (lf 61026049777679) (lf 61026049777679)) (node (lf 16309182611) (lf 8855401021365870575662) (lf 16309182611) (lf 16309182611)) (node (lf 140203907735783) (lf 1107970730014720014) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1155209) (lf 112161125400616) (lf 972858889278455828) (lf 1155209)) (node (lf 65424633159703) (lf 900806792127774750) (lf 65424633159703) (lf 65424633159703)) (node (lf 123159866687700) (lf 8855392018564662329398) (lf 123159866687700) (lf 123159866687700)) (node (lf 1135041811574325428) (lf 1130522264866586662) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 153937533648904) (lf 109962102161480) (lf 8560036937906308562980) (lf 153937533648904)) (node (lf 8389107741) (lf 139646432968744) (lf 8389107741) (lf 8389107741)) (node (lf 1843297) (lf 9372081006510169096264) (lf 1843297) (lf 1843297)) (node (lf 1040449) (lf 1130534363923857512) (lf 1040449) (lf 1040449))) (node (node (lf 88859811084653856798556166) (lf 900805692213231644) (lf 1071965570347876400) (lf 88859811084653856798556166)) (node (lf 598025) (lf 918828887218683948) (lf 598025) (lf 598025)) (node (lf 1908841) (lf 1130494775062216712) (lf 1908841) (lf 1908841)) (node (lf 3457321) (lf 8707836055084459556872) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 1597573) (lf 3391803) (lf 675616913140924428) (lf 1597573)) (node (lf 10920940892388331929608) (lf 783712102304301084) (lf 1108013064030961768) (lf 10920940892388331929608)) (node (lf 1053954476615417994) (lf 9371954890327439704108) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1941613) (lf 1130481581190922252) (lf 1941613) (lf 1941613))) (node (node (lf 13624254603) (lf 3375485) (lf 8781388847497343172622) (lf 13624254603)) (node (lf 62125695688745) (lf 1008893184392364062) (lf 62125695688745) (lf 62125695688745)) (node (lf 1761367) (lf 8855337974269622157364) (lf 1761367) (lf 1761367)) (node (lf 7584194665) (lf 1098963531162615828) (lf 7584194665) (lf 7584194665))) (node (node (lf 46732801187861) (lf 1008913530458210348) (lf 9076861015148939018260) (lf 46732801187861)) (node (lf 9076653869361651925142) (lf 9298122870339612098590) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 2056403) (lf 1080976068271767616) (lf 2056403) (lf 2056403)) (node (lf 1144050110474928310) (lf 138004279394352) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 12684861581) (lf 1144026468625399884) (lf 8707755005684329529380) (lf 12684861581)) (node (lf 17114325175) (lf 1008922871206674472) (lf 17114325175) (lf 17114325175)) (node (lf 1925315) (lf 1135023662652096590) (lf 1925315) (lf 1925315)) (node (lf 3350935) (lf 639585917098639368) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1409392645) (lf 3211591) (lf 747674507178983436) (lf 1409392645)) (node (lf 59926672416781) (lf 8264961085922410414108) (lf 9076897092324469669996) (lf 59926672416781)) (node (lf 5302181903) (lf 963865983540789294) (lf 5302181903) (lf 5302181903)) (node (lf 132507057823917) (lf 1130531059214909452) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 11610988677) (lf 918841536836894748) (lf 1044936278150021134) (lf 11610988677)) (node (lf 16308920467) (lf 783713201815928862) (lf 16308920467) (lf 16308920467)) (node (lf 135804250415255) (lf 9298167918430513791028) (lf 135804250415255) (lf 135804250415255)) (node (lf 111830139851395719213236274) (lf 1071941933532561430) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 5838659603) (lf 1008905283517022260) (lf 972859988790083606) (lf 5838659603)) (node (lf 1007659) (lf 1135001672419213352) (lf 1007659) (lf 1007659)) (node (lf 15101305045) (lf 1135024762163740736) (lf 15101305045) (lf 15101305045)) (node (lf 2072827) (lf 129754721378412) (lf 2072827) (lf 2072827))) (node (node (lf 15100797085) (lf 1080981571400237142) (lf 1044926379994775590) (lf 15100797085)) (node (lf 1630279) (lf 8855220876281263800364) (lf 1630279) (lf 1630279)) (node (lf 15906709733) (lf 9298167936022699835476) (lf 15906709733) (lf 15906709733)) (node (lf 3211535) (lf 9002749773083725561864) (lf 3211535) (lf 3211535)))) (node (node (node (lf 4764803079) (lf 3424599) (lf 1062950676525318156) (lf 4764803079)) (node (lf 1062944631225090188) (lf 8855337961075482624028) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1513271053890732108) (lf 8855355985369596788782) (lf 1513271053890732108) (lf 1513271053890732108)) (node (lf 69826572574767) (lf 137998239137806) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 9961593105864873598982) (lf 1008913529518686238) (lf 6125057704176870785044) (lf 9961593105864873598982)) (node (lf 134702591025317) (lf 8855256897381701435422) (lf 134702591025317) (lf 134702591025317)) (node (lf 729175) (lf 9298059833138968330294) (lf 729175) (lf 729175)) (node (lf 68727329169461) (lf 1130531060825522212) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 819742003734659206) (lf 117660831105088) (lf 9076689879462610255894) (lf 819742003734659206)) (node (lf 2056347) (lf 1135006070465789992) (lf 2056347) (lf 2056347)) (node (lf 8523604055) (lf 1144024264971239496) (lf 8523604055) (lf 8523604055)) (node (lf 140204310388927) (lf 1107994370387132486) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 125906229502117) (lf 6346391615862070296604) (lf 8781623047872106397734) (lf 125906229502117)) (node (lf 1646665) (lf 954857684640202796) (lf 1646665) (lf 1646665)) (node (lf 6912794663) (lf 10402881584) (lf 6912794663) (lf 6912794663)) (node (lf 3490079) (lf 972878683709308936) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13356032135) (lf 3309929) (lf 828743704826249230) (lf 13356032135)) (node (lf 91277957943849737030778894) (lf 9298113862040845713436) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 5704933397) (lf 9371954891426951331886) (lf 5704933397) (lf 5704933397)) (node (lf 140203773452463) (lf 1130494775867523092) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 3422724115) (lf 117658683621416) (lf 1098959680723877908) (lf 3422724115)) (node (lf 11437512784544503480342) (lf 918821190637289502) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 778333) (lf 9298167919530025418806) (lf 778333) (lf 778333)) (node (lf 8523800663) (lf 1130533259983028262) (lf 8523800663) (lf 8523800663))) (node (node (lf 253979) (lf 1080973874818842696) (lf 101166076002340) (lf 253979)) (node (lf 12684992669) (lf 963880277192015912) (lf 12684992669) (lf 12684992669)) (node (lf 123709958095064) (lf 1144026463994495052) (lf 123709958095064) (lf 123709958095064)) (node (lf 1024097) (lf 1130538761970434152) (lf 1024097) (lf 1024097))) (node (node (lf 127005875364007) (lf 1080949679992406044) (lf 1071975465952673840) (lf 127005875364007)) (node (lf 7047159881) (lf 8855355984270085161004) (lf 7047159881) (lf 7047159881)) (node (lf 132506789404873) (lf 138001058430984) (lf 132506789404873) (lf 132506789404873)) (node (lf 3359023) (lf 5460875833932270125068) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1597575) (lf 3350935) (lf 8707538819708075819020) (lf 1597575)) (node (lf 11611234443) (lf 9297942725255005323292) (lf 8707836089169320017990) (lf 11611234443)) (node (lf 7315496973) (lf 810743594733699118) (lf 7315496973) (lf 7315496973)) (node (lf 68727060930605) (lf 738675560435449868) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1155085) (lf 3506557) (lf 828753600431046670) (lf 1155085)) (node (lf 62126769446957) (lf 774706001621647390) (lf 62126769446957) (lf 62126769446957)) (node (lf 65426780905495) (lf 8265060178308352278580) (lf 65426780905495) (lf 65426780905495)) (node (lf 925801) (lf 747682760361295894) (lf 925801) (lf 925801))) (node (node (lf 99516339626117) (lf 95668450885678) (lf 7305649325995941199894) (lf 99516339626117)) (node (lf 12416630964) (lf 9371954882630858309662) (lf 12416630964) (lf 12416630964)) (node (lf 9224371956932425629850) (lf 117653516173376) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 7986913369) (lf 138004682096688) (lf 7986913369) (lf 7986913369))) (node (node (lf 1302559) (lf 131954482479182) (lf 8560262117887677497380) (lf 1302559)) (node (lf 4362592305) (lf 1080981565829988392) (lf 4362592305) (lf 4362592305)) (node (lf 1597603) (lf 1135024762163740750) (lf 1597603) (lf 1597603)) (node (lf 3178761) (lf 828743704423596040) (lf 3178761) (lf 3178761)))) (node (node (node (lf 303109) (lf 3178833) (lf 8707610877302113878028) (lf 303109)) (node (lf 90673421184014633310388236) (lf 85767141982236) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 61028197523471) (lf 1144009971319963694) (lf 61028197523471) (lf 61028197523471)) (node (lf 139104127590605) (lf 1130534357749841932) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 13758734477) (lf 1008913529384468508) (lf 7969885230639977381902) (lf 13758734477)) (node (lf 64324987412517) (lf 9297942726354516951070) (lf 64324987412517) (lf 64324987412517)) (node (lf 8191327264458147414166) (lf 900819985864589366) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16577880275) (lf 1130538756467507222) (lf 16577880275) (lf 16577880275))) (node (node (lf 5838921751) (lf 100066497396790) (lf 1098960780235505686) (lf 5838921751)) (node (lf 1548459) (lf 918829986595848232) (lf 1548459) (lf 1548459)) (node (lf 14832804045) (lf 1144037459110920256) (lf 14832804045) (lf 14832804045)) (node (lf 2072701) (lf 138005085356148) (lf 2072701) (lf 2072701))) (node (node (lf 303139) (lf 1080987066810892384) (lf 891813892429758502) (lf 303139)) (node (lf 12027664488512367419398) (lf 7527082324569524437036) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 15906676901) (lf 9372081013107238862932) (lf 15906676901) (lf 15906676901)) (node (lf 3408153) (lf 7969741112153366380552) (lf 3408153) (lf 3408153)))) (node (node (node (lf 2617434119) (lf 3440987) (lf 8707754992490189996044) (lf 2617434119)) (node (lf 1433647) (lf 7822338307344378200092) (lf 1433647) (lf 1433647)) (node (lf 5839167571) (lf 963865983540903982) (lf 5839167571) (lf 5839167571)) (node (lf 61029808201775) (lf 972862741193359374) (lf 61029808201775) (lf 61029808201775))) (node (node (lf 11745222791) (lf 1144021518340046878) (lf 8560027921910960783380) (lf 11745222791)) (node (lf 6936804533563976614036) (lf 918821190502973470) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 729173) (lf 7896125297933001785398) (lf 729173) (lf 729173)) (node (lf 139104664461525) (lf 1107975678689460260) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 963870386419851398) (lf 131954482479168) (lf 8707908120375079010326) (lf 963870386419851398)) (node (lf 4362575917) (lf 109955995140136) (lf 4362575917) (lf 4362575917)) (node (lf 8523603999) (lf 9371900862525073948744) (lf 8523603999) (lf 8523603999)) (node (lf 1148555359906676926) (lf 1130533263338471512) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 1026915284114751620) (lf 8264852999531353325596) (lf 127555697705008) (lf 1026915284114751620)) (node (lf 4899528713) (lf 1135001672419377196) (lf 4899528713) (lf 4899528713)) (node (lf 15638257831) (lf 1130480481410842632) (lf 15638257831) (lf 15638257831)) (node (lf 3227941) (lf 1098979473275912200) (lf 3227941) (lf 3227941)))) (node (node (node (lf 2751537157) (lf 3309933) (lf 6051207674188580175886) (lf 2751537157)) (node (lf 131403384938639) (lf 9371909845535072895004) (lf 131403384938639) (lf 131403384938639)) (node (lf 7852433429) (lf 8855256909476329340980) (lf 7852433429) (lf 7852433429)) (node (lf 1144046262788374702) (lf 101165002874900) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 14161191059) (lf 131952334995496) (lf 1062950677062189076) (lf 14161191059)) (node (lf 105015777091735) (lf 9298077834343338311710) (lf 105015777091735) (lf 105015777091735)) (node (lf 680011) (lf 918844280247222336) (lf 680011) (lf 680011)) (node (lf 69826975031351) (lf 1130537658029604902) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1269907) (lf 112163272900684) (lf 1062939679261065252) (lf 1269907)) (node (lf 4362592311) (lf 1144024264971190312) (lf 4362592311) (lf 4362592311)) (node (lf 843811) (lf 9371900864724097204300) (lf 843811) (lf 843811)) (node (lf 8389402689) (lf 1130537662727225452) (lf 8389402689) (lf 8389402689))) (node (node (lf 1035927981061849222) (lf 774704902110019612) (lf 1099005860212703280) (lf 1035927981061849222)) (node (lf 128106595147913) (lf 1008900880974069804) (lf 128106595147913) (lf 128106595147913)) (node (lf 1080992019110461640) (lf 1130522262853320712) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3211569) (lf 639588116121894924) (lf 3211569) (lf 3211569)))))) (node (node (node (node (node (lf 90119) (lf 3391797) (lf 8707502790911056789516) (lf 90119)) (node (lf 26940786663433) (lf 7895981168451274506268) (lf 1062958376059502662) (lf 26940786663433)) (node (lf 1044953874296258696) (lf 9371900847131911159852) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 7449976939) (lf 1071941932593037320) (lf 7449976939) (lf 7449976939))) (node (node (lf 109960357789828) (lf 3482023) (lf 6125057700878335901710) (lf 109960357789828)) (node (lf 1071961176664260750) (lf 9372026939125384740892) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 134704738771093) (lf 963869282075672628) (lf 134704738771093) (lf 134704738771093)) (node (lf 7584211053) (lf 972858891627593748) (lf 7584211053) (lf 7584211053))) (node (node (lf 1946329107) (lf 783720904101576748) (lf 9002902902068126203924) (lf 1946329107)) (node (lf 100617327796375) (lf 1144001175227056158) (lf 100617327796375) (lf 100617327796375)) (node (lf 2056413) (lf 1080973869248479296) (lf 2056413) (lf 2056413)) (node (lf 140204310323383) (lf 12349038640) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 10478020865789331144716) (lf 1008918477656555596) (lf 972878685588357156) (lf 10478020865789331144716)) (node (lf 4228309023) (lf 1080976068271767592) (lf 4228309023) (lf 4228309023)) (node (lf 1876163) (lf 8855446073854818779212) (lf 1876163) (lf 1876163)) (node (lf 3162371) (lf 1099009161364930670) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1597587) (lf 3547567) (lf 7305649320498383061004) (lf 1597587)) (node (lf 1417261) (lf 810733700068573212) (lf 9076861042636729712710) (lf 1417261)) (node (lf 129756131049612) (lf 819750794927980590) (lf 129756131049612) (lf 129756131049612)) (node (lf 139104396091627) (lf 101165472776204) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 9887797112474035109892) (lf 3506559) (lf 891790796242944014) (lf 9887797112474035109892)) (node (lf 3691421747) (lf 8855211861385427648542) (lf 3691421747) (lf 3691421747)) (node (lf 135804250415315) (lf 1144013269854961716) (lf 135804250415315) (lf 135804250415315)) (node (lf 132507124990184) (lf 1130512368188047382) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 954848892909928580) (lf 1008901984982138926) (lf 828753600967917590) (lf 954848892909928580)) (node (lf 1515700) (lf 94562295316520) (lf 1515700) (lf 1515700)) (node (lf 6510321693) (lf 963886874261880896) (lf 6510321693) (lf 6510321693)) (node (lf 958553) (lf 108864000450630) (lf 958553) (lf 958553))) (node (node (lf 10551960982613777399822) (lf 1080980469741125716) (lf 9003056033251550101540) (lf 10551960982613777399822)) (node (lf 1728707) (lf 1144037459110920232) (lf 1728707) (lf 1728707)) (node (lf 860261) (lf 1135039055815114830) (lf 860261) (lf 860261)) (node (lf 3457291) (lf 7305586267904576503816) (lf 3457291) (lf 3457291)))) (node (node (node (lf 11074117765) (lf 3375445) (lf 1062926485121531916) (lf 11074117765)) (node (lf 130303739125925) (lf 1134992876326354972) (lf 130303739125925) (lf 130303739125925)) (node (lf 7583948873) (lf 8265042160611307880494) (lf 7583948873) (lf 7583948873)) (node (lf 9298240007368016167084) (lf 698139315632504846) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 25840603750411) (lf 1144021518205829148) (lf 9002983963562884136974) (lf 25840603750411)) (node (lf 11363716799950764670996) (lf 8264952079822667284510) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 1777753) (lf 1008906378532094006) (lf 1777753) (lf 1777753)) (node (lf 7852679253) (lf 101166076878884) (lf 7852679253) (lf 7852679253))) (node (node (lf 100615985488019) (lf 109964249595968) (lf 1071957876451164182) (lf 100615985488019)) (node (lf 1564827) (lf 1135002771930857512) (lf 1564827) (lf 1564827)) (node (lf 16980353181) (lf 7822338331533634011208) (lf 16980353181) (lf 16980353181)) (node (lf 1139548161054703804) (lf 1130531063107223622) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 1466531) (lf 1144037463741677664) (lf 1098979475289178150) (lf 1466531)) (node (lf 127007083520135) (lf 7379517379178834346028) (lf 127007083520135) (lf 127007083520135)) (node (lf 7047274567) (lf 9372026971011221946454) (lf 7047274567) (lf 7047274567)) (node (lf 3473693) (lf 891787497708060680) (lf 3473693) (lf 3473693)))) (node (node (node (lf 11208302727) (lf 3162467) (lf 8781695091172493295628) (lf 11208302727)) (node (lf 61026184060943) (lf 9371864809538799108124) (lf 61026184060943) (lf 61026184060943)) (node (lf 14295916691) (lf 8855392014166615818286) (lf 14295916691) (lf 14295916691)) (node (lf 110621361578709332299202606) (lf 1071941932995690510) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 9597722761) (lf 109955994943523) (lf 8781397857995132813332) (lf 9597722761)) (node (lf 9002857885867424645268) (lf 1080950779504230430) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 123709622509769) (lf 1008906378532208694) (lf 123709622509769) (lf 123709622509769)) (node (lf 1135041812513980596) (lf 891803996086911014) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 5972860937) (lf 918844280247222307) (lf 828753601907441700) (lf 5972860937)) (node (lf 8389107765) (lf 123151745286184) (lf 8389107765) (lf 8389107765)) (node (lf 14967038111) (lf 9371954905720602493000) (lf 14967038111) (lf 14967038111)) (node (lf 8523849793) (lf 1062977065811017832) (lf 8523849793) (lf 8523849793))) (node (node (lf 30239724199943) (lf 783712100156768284) (lf 972886377069330480) (lf 30239724199943)) (node (lf 57729259986953) (lf 7896107278036934131756) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577781927) (lf 738675560167014408) (lf 16577781927) (lf 16577781927)) (node (lf 3227943) (lf 9002902895471056437256) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1138821) (lf 3408183) (lf 828743704692031500) (lf 1138821)) (node (lf 57727649128485) (lf 9371720694350722990108) (lf 1098997068683182168) (lf 57727649128485)) (node (lf 15772262603) (lf 9371909854331165917228) (lf 15772262603) (lf 15772262603)) (node (lf 16040943819) (lf 1107970729612066824) (lf 16040943819) (lf 16040943819))) (node (node (lf 80396297311661228071944203) (lf 3449251) (lf 7969732108252646506510) (lf 80396297311661228071944203)) (node (lf 35737416622125) (lf 86865713889310) (lf 35737416622125) (lf 35737416622125)) (node (lf 1098997070630109332) (lf 1144013269854847028) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 925807) (lf 1130533258775068692) (lf 925807) (lf 925807))) (node (node (lf 5704491029) (lf 918828892922937388) (lf 9003056024455457079316) (lf 5704491029)) (node (lf 135801968320663) (lf 9371900839435329765406) (lf 135801968320663) (lf 135801968320663)) (node (lf 2056415) (lf 954875276826345536) (lf 2056415) (lf 2056415)) (node (lf 1144050111280365750) (lf 118757658394672) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 85837127663780156267462668) (lf 1135019267223158860) (lf 1107986674409717796) (lf 85837127663780156267462668)) (node (lf 8523341855) (lf 131948912164904) (lf 8523341855) (lf 8523341855)) (node (lf 1892547) (lf 9372026965513663807564) (lf 1892547) (lf 1892547)) (node (lf 3227907) (lf 1130538762775740532) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1409359877) (lf 3293509) (lf 8781388846397831544844) (lf 1409359877)) (node (lf 26941055082509) (lf 7527091322972686172188) (lf 8781713156148537688168) (lf 26941055082509)) (node (lf 5302214727) (lf 918829986595995694) (lf 5302214727) (lf 5302214727)) (node (lf 139104127639725) (lf 972862741059141644) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 11610988683) (lf 810737553593761820) (lf 1071934784022118414) (lf 11610988683)) (node (lf 16308936883) (lf 783713200876404766) (lf 16308936883) (lf 16308936883)) (node (lf 122610110881943) (lf 8265105214304626065460) (lf 122610110881943) (lf 122610110881943)) (node (lf 16175186152) (lf 1130531059885998102) (lf 16175186152) (lf 16175186152))) (node (node (lf 1237015) (lf 1144009973803499566) (lf 8707610882799672016918) (lf 1237015)) (node (lf 516147) (lf 954857684640038952) (lf 516147) (lf 516147)) (node (lf 8389369933) (lf 1144030862041055296) (lf 8389369933) (lf 8389369933)) (node (lf 1024123) (lf 127555698122856) (lf 1024123) (lf 1024123))) (node (node (lf 105014031999119) (lf 1144030864524427348) (lf 101166210220070) (lf 105014031999119)) (node (lf 1459221259950292996) (lf 7527055302971760164908) (lf 1459221259950292996) (lf 1459221259950292996)) (node (lf 958565) (lf 8855401042256591503444) (lf 958565) (lf 958565)) (node (lf 3293453) (lf 7305649318299359805448) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1006706695) (lf 3539285) (lf 891813890684928012) (lf 1006706695)) (node (lf 130303739076749) (lf 7822320292945868685340) (lf 130303739076749) (lf 130303739076749)) (node (lf 12396716473472877428808) (lf 918829986730311726) (lf 12396716473472877428808) (lf 12396716473472877428808)) (node (lf 9298240007367613317292) (lf 747682759824424974) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 9961593097067773902854) (lf 918841536971112478) (lf 828744804740546580) (lf 9961593097067773902854)) (node (lf 103916265447589) (lf 7379517371482252951582) (lf 103916265447589) (lf 103916265447589)) (node (lf 6510288983) (lf 900819986267308086) (lf 6510288983) (lf 6510288983)) (node (lf 8389566517) (lf 1130512369127571492) (lf 8389566517) (lf 8389566517))) (node (node (lf 118208171532423) (lf 116559171977280) (lf 8560181045397803286550) (lf 118208171532423)) (node (lf 2056371) (lf 954862082686615592) (lf 2056371) (lf 2056371)) (node (lf 6510338127) (lf 963880277192065096) (lf 6510338127) (lf 6510338127)) (node (lf 2089087) (lf 1130534361642156102) (lf 2089087) (lf 2089087))) (node (node (lf 88255274414891845003001860) (lf 1144052854756982908) (lf 9076689888258703278118) (lf 88255274414891845003001860)) (node (lf 1035937878814244998) (lf 900814488306450476) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7449927719) (lf 9372081019704308629600) (lf 7449927719) (lf 7449927719)) (node (lf 3408159) (lf 1071931485487235080) (lf 3408159) (lf 3408159)))) (node (node (node (lf 13355835527) (lf 3178857) (lf 5534689832924518449166) (lf 13355835527)) (node (lf 91276186993368266130636814) (lf 1144000075715428380) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 8929188018558074372242) (lf 9371909855430677545006) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 132507192058031) (lf 698140415546802196) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 9530605704) (lf 112163272884264) (lf 1044916484390125588) (lf 9530605704)) (node (lf 11437260579116744491030) (lf 8855337962174994251806) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 119311374647496) (lf 8265105215404137693238) (lf 119311374647496) (lf 119311374647496)) (node (lf 2023543) (lf 1044926383417786406) (lf 2023543) (lf 2023543))) (node (node (lf 153937533632520) (lf 109964249645128) (lf 8707610890496253411364) (lf 153937533632520)) (node (lf 12685058221) (lf 918844280247222312) (lf 12685058221) (lf 12685058221)) (node (lf 794713) (lf 954875276826361932) (lf 794713) (lf 794713)) (node (lf 8523751489) (lf 1099005862830047336) (lf 8523751489) (lf 8523751489))) (node (node (lf 88859811120682653817520134) (lf 918820090991149084) (lf 1107994367903711280) (lf 88859811120682653817520134)) (node (lf 7047159881) (lf 7822338316140471222316) (lf 7047159881) (lf 7047159881)) (node (lf 7584161833) (lf 85221278351368) (lf 7584161833) (lf 7584161833)) (node (lf 3375405) (lf 9002983960264349253640) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 1138823) (lf 3440955) (lf 828744804203675660) (lf 1138823)) (node (lf 1400875) (lf 7822203199355556839452) (lf 1108015263054217324) (lf 1400875)) (node (lf 1679437) (lf 9298239971626505338924) (lf 1679437) (lf 1679437)) (node (lf 68727060930667) (lf 698139315498287116) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 11476787339) (lf 3391869) (lf 9002749776382260445198) (lf 11476787339)) (node (lf 62126769446959) (lf 1080950779504033822) (lf 62126769446959) (lf 62126769446959)) (node (lf 65426915254343) (lf 9371846808334429126708) (lf 65426915254343) (lf 65426915254343)) (node (lf 62129722695729) (lf 1130537656821645332) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 99516339626131) (lf 1135001675037114412) (lf 6125057705276382412822) (lf 99516339626131)) (node (lf 9076626847213796245654) (lf 9371909846634584522782) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1728667) (lf 1135019264605519936) (lf 1728667) (lf 1728667)) (node (lf 9372058511608756486326) (lf 129752774836272) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 14832345229) (lf 116561319460942) (lf 8781541981979301953572) (lf 14832345229)) (node (lf 12819226783) (lf 1080980466318344232) (lf 12819226783) (lf 12819226783)) (node (lf 1925283) (lf 1144030862041055310) (lf 1925283) (lf 1925283)) (node (lf 3449251) (lf 828740405888663560) (lf 3449251) (lf 3449251)))) (node (node (node (lf 2483134469) (lf 3227975) (lf 828753600296828940) (lf 2483134469)) (node (lf 59926403915789) (lf 8855256896282189807644) (lf 59926403915789) (lf 59926403915789)) (node (lf 6375989263) (lf 1008901980485582894) (lf 6375989263) (lf 6375989263)) (node (lf 139104396091597) (lf 1062934733606715404) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 13758472325) (lf 107212853329948) (lf 1062950676659535886) (lf 13758472325)) (node (lf 8929043885775664726162) (lf 7822203200455068467230) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 135804116164759) (lf 9371954894725486215220) (lf 135804116164759) (lf 135804116164759)) (node (lf 16577896691) (lf 1130534358420930582) (lf 16577896691) (lf 16577896691))) (node (node (lf 3691241495) (lf 1008913530995081268) (lf 1044917583901753366) (lf 3691241495)) (node (lf 94905178124558540946620442) (lf 1144008871808172072) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 15101305037) (lf 1144031961552699456) (lf 15101305037) (lf 15101305037)) (node (lf 2089211) (lf 138004548485228) (lf 2089211) (lf 2089211))) (node (node (lf 1843359) (lf 1135024764781297750) (lf 1062940778772693030) (lf 1843359)) (node (lf 47834058006599) (lf 9297942734051098345516) (lf 47834058006599) (lf 47834058006599)) (node (lf 16443580645) (lf 9371954912317672259668) (lf 16443580645) (lf 16443580645)) (node (lf 3244303) (lf 747672308155727880) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1543626759) (lf 3539287) (lf 1107986672799105036) (lf 1543626759)) (node (lf 1062952877763674252) (lf 9298059818845317169180) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1513271053890732104) (lf 9298077843139431333934) (lf 1513271053890732104) (lf 1513271053890732104)) (node (lf 62129856700463) (lf 101165472792590) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 10671480971) (lf 1080971123556745246) (lf 738671705970737172) (lf 10671480971)) (node (lf 134702591025301) (lf 9297978755151535980574) (lf 134702591025301) (lf 134702591025301)) (node (lf 6510288981) (lf 9371846809433940754486) (lf 6510288981) (lf 6510288981)) (node (lf 139104664576213) (lf 1062939682415673380) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 963857191810515078) (lf 123156241842240) (lf 8560262110191096102934) (lf 963857191810515078)) (node (lf 9224227824150015983770) (lf 900819985864507432) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6376054815) (lf 8265096218100487585864) (lf 6376054815) (lf 6376054815)) (node (lf 1148555360443678942) (lf 1130538759688732742) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 125906229436549) (lf 711654507326717980) (lf 9076861025044543668262) (lf 125906229436549)) (node (lf 598087) (lf 963864884029161516) (lf 598087) (lf 598087)) (node (lf 16040927463) (lf 108862054031430) (lf 16040927463) (lf 16040927463)) (node (lf 3522847) (lf 1044936277747367944) (lf 3522847) (lf 3522847)))) (node (node (node (lf 7305658333200028598407) (lf 3342697) (lf 8559955861018387841038) (lf 7305658333200028598407)) (node (lf 131403384971431) (lf 9371900838335818137628) (lf 131403384971431) (lf 131403384971431)) (node (lf 7852466261) (lf 9298239972726016966702) (lf 7852466261) (lf 7852466261)) (node (lf 1144046262788374758) (lf 85222083657748) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 5570207763) (lf 123156241842216) (lf 891813891221798932) (lf 5570207763)) (node (lf 101717107957927) (lf 7822338308443889827870) (lf 101717107957927) (lf 101717107957927)) (node (lf 761939) (lf 9371954895824997842998) (lf 761939) (lf 761939)) (node (lf 8523800631) (lf 1071947981182058534) (lf 8523800631) (lf 8523800631))) (node (node (lf 221195) (lf 1135017070347386952) (lf 891802890870849572) (lf 221195)) (node (lf 16980091053) (lf 1008916274136809512) (lf 16980091053) (lf 16980091053)) (node (lf 843877) (lf 7896161338824648720460) (lf 843877) (lf 843877)) (node (lf 1024065) (lf 1071986464089030764) (lf 1024065) (lf 1024065))) (node (node (lf 127005338427527) (lf 1144000075715117084) (lf 1098997064119550000) (lf 127005338427527)) (node (lf 7047028745) (lf 9298077842039919706156) (lf 7047028745) (lf 7047028745)) (node (lf 132506789388489) (lf 891797947497889800) (lf 132506789388489) (lf 132506789388489)) (node (lf 3457327) (lf 5534662810227242549260) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1204363) (lf 3375425) (lf 9076473701182937939980) (lf 1204363)) (node (lf 15772000427) (lf 9371729701549977747484) (lf 8781623065464292442182) (lf 15772000427)) (node (lf 7315496973) (lf 7379508373079091216430) (lf 7315496973) (lf 7315496973)) (node (lf 62129722466349) (lf 747682759690207244) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 24740957888523) (lf 3539325) (lf 7969741115451901263886) (lf 24740957888523)) (node (lf 62126769446953) (lf 7379472335485979164702) (lf 62126769446953) (lf 62126769446953)) (node (lf 103366625961301253300994070) (lf 9371864822732938641460) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 7584161841) (lf 85222217875478) (lf 7584161841) (lf 7584161841))) (node (node (lf 117108525670533) (lf 107214061174830) (lf 7969732112650693017622) (lf 117108525670533)) (node (lf 12416630964) (lf 9298239963929923944478) (lf 12416630964) (lf 12416630964)) (node (lf 1810525) (lf 123151745400896) (lf 1810525) (lf 1810525)) (node (lf 974953) (lf 134150821412912) (lf 974953) (lf 974953))) (node (node (lf 34636696838159) (lf 138551552344142) (lf 8707836070477622345764) (lf 34636696838159)) (node (lf 4362575921) (lf 1135024762163740712) (lf 4362575921) (lf 4362575921)) (node (lf 8929278100447367282850) (lf 1144031961552699470) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3211529) (lf 7305577260705321746440) (lf 3211529) (lf 3211529)))) (node (node (node (lf 9463472261) (lf 3211601) (lf 101164465389580) (lf 9463472261)) (node (lf 90673421238059478307651596) (lf 954848888547180572) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 5302231113) (lf 7527172397661583638574) (lf 5302231113) (lf 5302231113)) (node (lf 139104127590573) (lf 1098963530625744908) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 95118293049477) (lf 1080971123422527516) (lf 8560181040999756775438) (lf 95118293049477)) (node (lf 64324987297813) (lf 9371729702649489375262) (lf 64324987297813) (lf 64324987297813)) (node (lf 9076798002144061571222) (lf 918834384642506806) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16577880243) (lf 747687708499165220) (lf 16577880243) (lf 16577880243))) (node (node (lf 30238650327059) (lf 900819991971561526) (lf 1107967979624464406) (lf 30238650327059)) (node (lf 1548443) (lf 95662746484776) (lf 1548443) (lf 1548443)) (node (lf 16980353237) (lf 1135039055815114816) (lf 16980353237) (lf 16980353237)) (node (lf 8389566573) (lf 135252279517302) (lf 8389566573) (lf 8389566573))) (node (node (lf 319523) (lf 1080987068958376032) (lf 972878685722574886) (lf 319523)) (node (lf 12027736546106405347334) (lf 7822230229749414133804) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 16443547813) (lf 8855446079352376918102) (lf 16443547813) (lf 16443547813)) (node (lf 3424537) (lf 8560036922513145774088) (lf 3424537) (lf 3424537)))) (node (node (node (lf 4764917767) (lf 3490139) (lf 8781541968785162420236) (lf 4764917767)) (node (lf 26941189349415) (lf 7896125283639350624284) (lf 26941189349415) (lf 26941189349415)) (node (lf 7718215763) (lf 1080959575597367342) (lf 7718215763) (lf 7718215763)) (node (lf 69826438094895) (lf 1044920335231418382) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 11745353871) (lf 94568939094056) (lf 9076536755975767752724) (lf 11745353871)) (node (lf 9002857885867424759972) (lf 86866653610014) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 794713) (lf 8265060179407863906358) (lf 794713) (lf 794713)) (node (lf 139104664461493) (lf 91269867372582) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 7896026205551422750854) (lf 138549404860480) (lf 8781695096670051434518) (lf 7896026205551422750854)) (node (lf 4362575901) (lf 112155286831144) (lf 4362575901) (lf 4362575901)) (node (lf 15101321431) (lf 8855401035659521736776) (lf 15101321431) (lf 15101321431)) (node (lf 9408965512754617893054) (lf 1071975468972752984) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1026919682161262724) (lf 8855148809891132719132) (lf 129754720993328) (lf 1026919682161262724)) (node (lf 5973286983) (lf 1144008871808335916) (lf 5973286983) (lf 5973286983)) (node (lf 16577847527) (lf 698136016694919176) (lf 16577847527) (lf 16577847527)) (node (lf 3309861) (lf 7969885227341442498568) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4899282953) (lf 3342701) (lf 675618012652552206) (lf 4899282953)) (node (lf 131404458745999) (lf 8855446047466539712540) (lf 131404458745999) (lf 131404458745999)) (node (lf 102762974726248130400632852) (lf 900818886352961588) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1144046262788341934) (lf 138001058529300) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 12013723795) (lf 138549404860456) (lf 1071957876316946452) (lf 12013723795)) (node (lf 135802505339063) (lf 9371864810638310735902) (lf 135802505339063) (lf 135802505339063)) (node (lf 104576584825608356753915930) (lf 109956397858880) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 140204310421719) (lf 1107976778201088038) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 1269899) (lf 954875276826345507) (lf 1071946878650023972) (lf 1269899)) (node (lf 4362592303) (lf 112155421147176) (lf 4362592303) (lf 4362592303)) (node (lf 13060808272824844976162) (lf 8265105227498765598796) (lf 13060808272824844976162) (lf 13060808272824844976162)) (node (lf 925793) (lf 1108015258624950299) (lf 925793) (lf 925793))) (node (node (lf 8486322024707295297670) (lf 7379472334386467536924) (lf 1099008059235991600) (lf 8486322024707295297670)) (node (lf 128107668906121) (lf 1135001672419491884) (lf 128107668906121) (lf 128107668906121)) (node (lf 128108541542600) (lf 1044920334828765192) (lf 128108541542600) (lf 128108541542600)) (node (lf 3244337) (lf 828740406157099020) (lf 3244337) (lf 3244337)))))))
set_option maxRecDepth 524288 in
private def p39119 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4ede43a87a390c61e8c04053b580ea4a1a43bc7a510ee17ca9d9c8770f4920063d182a110c62002996c07326590f3e2ed83a307aa0f3a43cc89310f14ec60ce81568f6722443d948839116220a9d7c2350b56107c9c047e38fc60a829d6c25d05414eae0df936b03da0ba412e8155003e03929d4c041010d204e4518813066d4e9e1ea80868f171cfc5fb403581e600d43c55361837e081c9b053a5810217543d287a3103a218c41d87e9078204f49b553a38d6e1c329d0c43d272a4e729cfc5b50c121a94324539d8b9a10f41df539b8b2619ea9ccc3a30bb60ff41e74493838649d2247c48f0a06124a99ac49502b11e2e2ea8061037e022c13193350f261e443c5881d10c6224c41d87e90f6a0f040f8814501994e5e1df939581a21edc41b53938b0619ea9c8c5d90bf54e3e1a58280a5eb17ec2cf82230cd60a1a3f1d2f50fc54e3619e8280a71712d49c4c30502b14e1e16b84870dd54e1616b8326a7070c1419253818c0e1892996c5db07460fe4996537f8b1e1644014535385da4cf49b58839a6a620e295ec3a30bb20fe495e430d8d760d5a184c309061a0d5a9bec6a526ed21a644988690afd4dee3048648a6f30c0c0fe53778c1219ea9bac6a50bae19ea9b9c6a50cf54d6e9ad87e2a6e31f0c3e7536f84460d5a97dd2fb10554db62ed83a307f20f3a9b5c1bf0baa07ba9b4c5dd25894d9e23883b0a6cb17749b1c1c303f94d8613181eca6bf06fc2ea81ef07820ba424a8712a6bb0974072535b91221e740198080a6b320e49a981eca6af174424b83c0a6ab49dc41a535390c61fa29a8c50d08454d3e2c98680a69b12bc254851ca6974bb4437534984ca07b29a3c5930dc9130e2d7847707611306260850b09854d1603a929aa687118c25f534188f20ec299fc2ed264d4cf62e8933b893a0f020d6c1ad26354ce643187a2863301940434317862e0d0c18c53378b6e17fa99ac0570116002a993c1bf264d4cce0df826303da4cc6066932f8fce1ede44587b6a65b12cc1e8532b802200340aa5329801a055a993c5c900ba07ba1e5c3a307950b9e03783ce85c70b9c19d82e2a4eb01d493a532589620f2a0aec5070a020e543ad415982ba00640ac46ed8382011c0ec46e981f20492327c6ed0b0a1ba2325c64f0b06192a3f9c8870fe54c8e36786d31a594c8610c827285f30bfc17c8356a63f0e44188531d8b3600a298dc0f902ad21de40e8876839b06f401b823703994c6607c812aa62f182432647158d6e1baa388c7110b1a1c520ffc5e703fd20464478810a62b1bd467b5313860a12f2988c4650d814c3e0e2821d005120ce02a8832a61b006c2cf530b8baa0efa984c06107814c1e1558356a60b070c2f1859ea60719fc3ce5301820212a423752ff8bc6019c0fd52fd81021f6e3ed92fb91261e7a3ffc88b0ffd4be62f981ed25ef19fc437484390c6210a97ac8910ff54bce976883c90670efc040883311221e72425c88f10954bc62cf87390d7a1472977c5d70bf522360de926d03a11e5e3cb888ca5db224441952eb8a12146c21252e9837a0732973c2810cf54b8639c92e0a5cb169c1f583aea5c71eb43ee52e18d72147296fc6e10e914b7607c81268ebb15a41cd875ca5b714f421252d98e6e1594384875aa5af05d41c3813703494b560ba838b0196069a969c6dd0dae167a968c4a1259f49bc3e8474b8a861d2a094c7350e921d2c35b85bb0b3d002609480110259001600480050836029a966c1c1008616fc16a81de8f1b002c3c6878aa597183c20a43d380e60f4a3dfc88f0f7d0f4e1d184b90bca0f4a964c3990ebd4b1e2dc85fca58b070c18081fca58716a40e652c1872a1d6295fc48709d94af625883d0a5770acc1ab52b985560c4a95bc01f02ad1d7e39b875ea56b118c28e52b384360942440c89111014ac67348e670a3920be431882ea55f224c3ed52ad8d6e1c4a955c2b906414aa62ed92a68fc3012416d812a8f2b1e543f0409b82fe026a1e6c3a307994a9e1d183cea54b17842f48282a5370e8c94d52a38aa2156c5fe52a18e6e1d7294fc6090ced4a7639b81ff0bc6179c3af529b8bd20f3a94cc5e703f94a5e0e181fea52b03fc0aa529381f20552948c11f023200a2947c21b050d4a3629e848aa5171794944c3a307a54a1e1d185e907a54a160e185e903fd4a0e41687ad91161eb243dc88b10f54a0635b86e4a4ff14dc212527d8a7249ee1b992798e6a1d2a93bc893105549d62f481fca4e700042d5862524e30ebc43d888b1059214645188508fe322643f8526f8f2e2152936c82f10c61f7a935c809111e1f123acc7370eb149a6415889310e1499e2f791faa4cb1824323460384360a0a300c6010b02180a931c58d0b2619da930c5810b0619da92fc799113949762ef870ea4b70c6c1a5828aa4b307140e38356a4af086c12b525588221472929c8210f8722643e148079132201a928c3a5074e1472927c4cb08ba11fa926c45d0941492e1559246a4930d841af8a56a48f086c1b78356a48b05cc299818a8f371e6c42884a0a4870a9c17848678fb219fe44887e28cfb19f42c5867e8f131e24433857e8fef221c3fb47f591461fd2920c0f9005148fe231848c912f226444b523d903e1f3645187cca477229c3eac8650fa9228645188a08f930dbc12947998f321f2291cc40f084548de30983510a39) (ReplayFast.packedGroup 6 0x144c212541780724f042e393caa82b404c890911d2827171c21a805b00724f2c9e05411908220b291bd23700d222441f483eb2339503e8098499205150363508b78a81710e421a9196a80701a41e653ff80d222429f0c5690361496e2b085749d9f3b2c767851c830b0e4492d40f78f221fa2002c06506320044015803f0082001407b815702b60674174818503664ebc7fc90712112106c9e493d7210e4ef42ea93530bae4ffc99b90970b5e0ebc414867f03e20a4c14a93e0a7ff27b40f7810f0fca49dc1d653c9a6d2422a9ded3d7210e20e498585d5106e20ec42087eb08a60a540f853af886a016ca038ec9253217740fd825d01aa1ed43db9277106e0efc2bb85d120663b3620d83ae9d93016c21a90212802022c067896b8f6a1edc93b883709d70ebc2bb83be830b0c64008806502ae06740ad80f7000a2244020803f0056423481390db0116106c8bb81b7030617740fd825d030a0eb4414882d0f661eb406980a9087208d48cb9195086f16d4218c6a50bf90616238847909d646420c1d177211a409c04582e922d2461402c8263060a03348cd87b70ba6500a07bc065000a224418c8011246e4ef40ab40f587ae4232002c319002201949ff815702b60ba44b580050602422c21a9184800b0674020803f00560014848908d1ff2421c9e088290cfe4dac1049088800b10d4218843723263b24766902721b645a404593c1037e0164414882d0f0e1ecc3d680f701ea00140668185030609a413593c892d70c6401f93af005625ac8488ff908364f04526c82d1082114c350908892d7019418c801102b6055c0ce93ff007e4ebc020802b12d62dc40d98a4d281a0c048c2902521b2462402d940aa81b501402d9407204243548b6940b81164f0408394098f0e20a2a03c05b27ba20dc3db80cf01aa022c1319022a80b464c8b4820922ed500e3f381f0a803106c81053ff80ca0f329fed26927d14fee20d9024a6c30f5c9b053f9a7d2169c01d887124ee0ec2451c8a30b924fb49fbc67f27eb21bc9f453f38f9a06929f8d3e326154fbe2e383bea7db016413185c903d94fae4208456a7d3169c2f943d18bc20f429f3c3eb21214f962e386a1077e4f8e9798456a7c33fe48448d070d4a09548498235179d20e6985883926d54f7e21a82630116175499753c188364b929dec1b709e14ebe1eb8065079a4d861f59192a6bf175413192c3a5864c2a056c0ad00514d669ee85d504c64b0a931d2630e194d4e21a843321294cbe068932f03d94cce345826d25bf10e462f52c390761fac0f6529d8bc607ea91bc3e907ae4642451d1770d42464a44cc2e902b1224e2f483d09123176c1e8488f80c24d7a445c063254d222602c933290ab172442a48878b9a4d62436c1c3253921ae39d923690cb013c9de48638d124eba430c05326c1217e030935290b706f496148278e6a4b7a0c5c173031506860ba81a0834f05d40d347418e5e1d020e8c1bd03a1073e0de81ce831b05cc0c6418f82e6063a0c3c173030d06260b98188835305d40d441a582ea06920d1c175034507c60df81f083d706fc0f541ed837e07b23a9c7310ea520761f793c08faf209c3eb47cb904e1f2a40cc86510311e4e40e87929007207440147b9903a1ee23d8c81d0f611e9640e87a48f23218c3c847af90c61eba047c887011d1fb644387ec9013223c40448179132205a3c7c8990f1d206e451881a901b228c4064841911621023d5c8930f551e1e44887868d6b222435a457f90da15fa42cc86b0afd13fe43084fe9037216427f481990be13fa40bc85b09fd0cde40d8336902b205c19b47a790320cda3c7c815066d023e3d3808e80171e3c00547878f0e002a3c8c79100151e4e3c9800aa7bb17540308435077d4f6e2f083caa73b016c9ce536b80c24daa173c3a305cd4bfe0e192fea6231ce498841cd8b5a0732980c3a726014c2e030930aa5970e94965474b8e6a1d2a96ac55b25a94f662ee92c6820705f408146c18e721b02112c1c504491d5e39b87568eb71cdc3ad41fb838607ea0fcc1c303f110561d28414833705e40cd41e1838207820efc1c103bd076e0e081da83bb07040ee46138e76184a3a4c7350e911d1e39a87468e8b1cd43a243d187460f4215bc1c7056d11be1d3846e83b307040ec41b182f606c23a6c7350e994a660389298a6d301c49b452d9872a4b623aec7370eb94a1603a9284a7af016c0309086a7ab0d2c1a28312a7a71ecc414425b8af2198a12ac255067a096a9e4c4ff066e4f2442f53c180764f0242ac20910a94f4603493cf8bc24a9a9e6c6090c894f2e9aa83bea4970e4492553c990ca206a0fec06703864bfc2f1827704f607f29e3c2b902554be603393788fd720743f541fd83fa4bde17b835690ab06fc132868d25f120ae97b85f288f700ec3f287eb11262074415883b075e0ec41e083bf08f611d42a9840d09fe2154250529983860c3c94c534ba69617ca9e2c3030649064e0e183030bce07e2096c2d1032604b29bcc1c326f14c962f29324a78701d49534849913221229e0c5a72681494e92983a0a55b179c18192ac83df06fc0f75359837e4e74136935883ff01c40e1830f03fd4efe0c88124a4eb070c93a5349837e4d2242ec4ff10ab2154447885ca4eb0c0493a53bd8b924d829ddc06f25114ee62d385c30d1a17ca9bcc5e726f1)) (q (ReplayFast.packedGroup 6 0x14764908d0baa4f5c84483d50d461cac84890d526a615bca1d9093083216ac22c883f107a49dc97683ab09960f0286ac56f27e140862ef92629d9342241ea83fd2122172407ac2090d424fa443892771112033e0768ff8818f00141ea80c7086a016c07a9165019e45ac1ff916d0b8e3b241df40cf81ea4594063805b086a00141ea80cf222e12641de8ec9906a20dc3d587b7108203b48109401011600e422980a905220342067c3d500ca03b4810805b086a500401c8ec9033a4c6c86a8479019e0eb42be93ca913315bc22b40f5818e016c00283d527ba20ec3f585d51132098c0f88435106e1edc06a8137018e016c00283d527ba20ec3f585d51132098c21a88370f6e034404580f527e92266063800507aa22641ff917927ba20d493b843522d24a0e0769022a2d300e420d941709ae0eb244cc00507aa031c9ee88370f6e016c21a889904c6425c06882090116436e076902a913300141ea80c700b610d49de40f591320352063c00507aa031c8b2916907fa01a407a916d01da1a84a00902108a6228ea088888830716ac0458039046a04fe0549283075d031e0028083018e228c1ff919122ee098c02c81bf07aa03b4813808b0072106c0c1911d0d4615bc22c883f107a49dc3c687b30cfe0ebc0668577027e07c20c1d027083600e4045818321b611e41d688290f661e1c9aa80cc83074c6c07c819d0306056a997c26300b25112451d17707aa464ca0288a2818f01641ea83fb07fa03b40639029233a45e49d8808b0b92082499740c780d2510c06385c904122f8a063c26300b2031c8159445811600e420d80d10f6a1ecc93b87ab107a0ebc05484530aee0a6c99754438e5645eaa20c19d287f15b40dd543da4c24bba44cc19d113207c2a1dc5d70b6a1a942fd54358b6a17ea9d8d19100d24ec2a0fc41925c9505e98592f308a1505623c83aca80f0ba495553f78a6e15d29f5c39506ad4f9e29c8744a7a7178494453b188724a242f091a0a6b30b5c24440cf8116106c06788290759033e3d98787019e4d5607893b0a2e314d4245509780b24d625f1d3ed0d424fda4b5c1910011050629b842281eb10e494485e122e1031e21c92890bc24692002c00501ea031c0338893028241f4846805f010e00ac01f80411ff241c420d896b2122177499b908b212e4be42d7847d21320ecc9aa933c92d7017ca0e849d21324de48454141818e019c44981410bba25ac21a918525f24cdca0f496b800a03d4063806711260504043802b007e17740fd825d11ce01045b8896b0bfe16d412a8be3053233fa86ec0d127a60eb24b5c0572046435c045841b266e03448c087b508fa16bc93b83b291cf4474809843500b6022c20d84d992d603420a0c0c700ce224c07a80050282015c043802b007e0104473843512e24fac97c84d927ce40ac8d4841b267a1a8c979845289b313648ce816321b913662e386a1077e20d441b92771082115c2d388890762136481453eba312505c8124971a2f6505c81148e780ae464c81390db1112106c04580f3105220b43d987870f5a25c447380a9027203341469176a783046c08153bda2f6171c07683bf204620d48ccd277111300e49e0414180ce224c043803f2829031e07a800511124ffc063907d210e4234844814126a603b47fc841b2332423c30084f10d4a15cc8498255085a08d45f051998baa017424c83c1106e2104300868309be11620a0c0c7211222249ff908d210e001483e80f5261620dc4208b7101da3fe420d93bd08a604f414f8d02818f03d40029199018e445c8b280ed2042022c02d843527d5031e8cc8435000a03d49ee883510761faca1a80ed280e353c2ea81bf00b605040a281f104c6031c81180390f1950e62d783b0a86b4f7441b87b700b610d488c826301a2022c9fac0ed2025466600280f511124ffc88e916922ee015c0df826327ea502c2eb943501da4644813808b266e466401c84c3286720a4a16c7b30f0e04c406653f591124ffc8b4917704c6001488e805701ea50d40769191204e022c20d80d10f6620f42b78450a7d7500401c86a31d92114c0988139107e25c43c6535f827a04e4567488981ea0014444907d210e42448448209280642345ba9361093206dc278908ea2434bb49fa488981ea0014a01912101da4d7c21a919322d245dc81394050b92022c5ba813911114d7e890805716e250149af916d22ca171c35083bf106e2104a008452a6bf015c9af93dd280e20ec09b81390fd607c4131917b283a408a9f3c5c70d420efc27888370ada4faa890d11d086a44829b0cb7502722a4291bc26303d903d691b93e727fe03d291bd23700ce224c9b085dd266e50b497c83d7283f466438c919aa6c348dc033889326c148de91b8005280650cca0f83d7286950de19c831a8017002c068543580ae03b48b49177204e098c351808b09e218042b6857308361154a0585d70d4a4cdc12a91950e8a466421682350f15115622a80d0a867500c9b0535f8b9217548c9532f84c64cba422c5d70bfd1ee62ec85fe88ab11543dc8844a243445c02c911d22424464104935ea86330940a28c44a85f11e49fc542d87ae4612a15c50b0ae950a62ec93a2a84f0ac40815425a312459c1049174a84711f46a354218aee0ebaa0fc3d72239002e3db800aa83b00e42e393c126aa0f02a0dc48b2833) (q (ReplayFast.packedGroup 6 0x466e09f8ff3233646ac1069200a33704fc7f99217233646968eb82072401466e900813f1fe6084c91885b926d2077c8b182d321bb058488a5031859e40c209fc0ed027d423635083e10be504fe836813f240242348cd90dd010e0f541fd83ff244e48c435085c700094376846906d2402010c8d5825521b9466e900804d00d2019c031922723ae4f7c865508da40241b484691630072106c8cd80eb2196022c02b91a500d2019c91391d707ae10d499751a5a11a458c83692012752021c88a804301e646ac0de822f0f0e1ea4054519b827e48041ea83fb07fe489c918805f0d420824a0091d7086610d40339233018e432a846d06d242e04fc9008065211a0f541fd83ff244e48c42e3841b11121a8441680051082082422991d7086610d41809233019e432a846d06d24020c6402191ab04aa423486ec22f0836109c59550dba6960efa819c037045e4ba2473c3ff00860c6244cc4b32805130e2df81de87cb00f44738870827f3e147c0922b027e46ac02183e500d2436c91884c323ae124c81985e903f6492c44c81dca067436c918813f2356010c91581df113316fc86e44c387ca466c86d92312066226426151a18a0212fa8cdc3e500d204fc8d591698086021a86fc36f24ad436e5f183e4a13302f4213503387ca01a41ea903307ea48aa1f2c0ed22d204fc8d580432132077c1b783e4a133466c09f91ab0b7e437a1f2d16924ae48ac913919b24620f9486d813f2356010c90091a323ae468484c51a380ce021a8d0c20904c62cea8cdd22724560f7c84c813f235616e486d922701da10d4900906d01164e544229232a2d3489c09f91ab008648ac90080eb01da432c836805b07be10d48b49231232f16e40ee51698d42501286fd231245643763949234a1b7489c041813f2356010c7c28f810802404c2dc91d703be485c1ea813f235648ac96682d3246a44542d7803b268220a497693dd213303ac8655095a55e21c42f95093886a4f9209fc03d0b6648ac90080eb01da432c83683e9045e106c045813ea11f20c43ca81cea05f08bc817508d841e08049189071a3ae4da490b5033a55248c2817c20f07de40ba818c24b03b122661ea920107fa48c41048898a05f16cc974926d0761404e2ee85b920174d8c0fd81df24960772726c34504ad2f8e0349398949b010c0ec48e7a55e073a44cc5c901ce41b434e80048987130c86584d924011ede01e83b1039e11c49e344d98b922f8a261c209240110b62e4820b03d9109e2138505085903d62ea806104ca10cc96140d380765052067c27d0bc64a5a063c27d253900169fe88888007000c063800507aa424c84680d320fa017c067908f01ea4be484c933d106e2104261909526a6226484444c39c9a392c0fe816320e20b4419343ab833a06ea07ac0032115033e00280c70006424c84680d320fa017c1ea83ff2122422c97c9099093a507406740d38006031c9e48003018e424c846800501a6423c94c90990e464242069c06707aa0ffc84880d326a6178c9b183012115034e0768ff9083629344444003818e03d403380ed0bba07ec12e800507fa0ffc1ea83ab086a016c06980032052022c20d803909b1000e03385dd03f60974076843500b6239ca079013077a20d441b92770f6e03440b180032016130c81893852049239e02d8435011600e406888e70f6e126441b83bc91331a4c44c40d38756016c21a80c701ea019c07685dd03f6097400283ff07aa4da494c80d32052468c04585d1272d034e02d8435205e4c6c0ce80d3275e1edc01c883726ae40ca817d02500b610d4045803901a243743db8479106e4d5c86f4971807211e486e43ab818e03d403380ed000a0ff41ea902708360eac4b8916887570ff4076902708360f541d58971a2ee060ca1d91948b971a8c22943ab80ce03b4813841b011617740fd825d232e0eac88e805701a21ecc41e84530d2645da1d5c0ed204e00e420d92992336172c8bb869308a620fc41e927711024fd41d740f5818e00141ea83ab086a016c86d92f901da03d48d4902b0ba2022c1df88370f6e034412e92ff234a099c8bd40f5875610d402d800507aa171c1df883710821edc41a927721b6031c07680f52342115c2b689710b4e13b4238902f25fe09740688003076140be21a805b0b8e0efc41a9277282640bc1d880032729468607693bc81eb10d402d83d50b8e0efc41b87b701da4be407a91ad01164e5406891a104ba4bfa8d6d0290e4640ca8d0d1ad0e46468207ac0f522f14ef635093b120464bfc045825d01a1024e124860d01254376045841b21b9436e00283d507564ef402d84352796436ca02c03908365006229883f107a49dc97684eaa79700141ea83ab277a1a8c8bd53bd80b610d42e383bf106e21049de93cb08a54fd62bc9116a79703b49fd53bd8d4245d29cac05b273a099c9ca53b18d421a2c8bf52638bce07ea1d5c0c7000a498c26383fb07564ec497c871f23354ec6002926307f64612931c0c724c64be4849919323221c8c8cd535585664c42931d09323090356111859e81a7035400380d2a2d34a1ca05511784ce198a86ac58b0c89424e0638067250d3b263088093812608921d5c3ab23260ffc8c843ab87f60ff48ce40f58e4645d497c9182818f031c84380051d9242342ea908907aa0eac84783ff01ea42421d5c0c7210e) (ReplayFast.packedGroup 6 0x4d02965d23724014b1602381dc8f6f44543db9231240203448eb813f1fe6082c01790cb009e4fb43f49339205f0fdc04047b7827e3fcc01780d123ae432c02787b72356080c99792270baa480491b87e92672404e1f180808f6f48042dc80890bae04fc7f9802f01a2475c865804f040e4cbc91385d510c217fc3f480fb87aa1e8a068c13f1fe603ec918921726d2458c86e80fb2462485c900813f1fe616c48d5820d01a116c6024944881a303ec91892172896034409f8ff32196013c2d887df267202041ea86008b63022406880fb2462485c3db92350b62512c09f8ff3219648040279033039e41b415c93df010206443cf800924ee4d9a4f8c5b925dd1ede2db92ee8dd307ec925936281f702242f180fb04f6485a07dc13f1fe603ec9ab430782c2458a13dc071258903ee4f8813f1fe6480410990cb0112178c0278f851f0203ec03880f903f64d8c13d8277060e0d5c37491ab006216a480980810f3e49dc95787b68dd3012416c81d906ea1ba207dc13f1fe600cc4f8813f1fe6432c0279201042602043cf92af205e46ac42d8227100241b4809927701f648d42d283af0f6e105c00f944ea05f27c409f8ff32196013c900821301021e7c93b916301f640bc91a85a50112178c02481d9076211c4004812b06ea00640fd819124ad40be91a85a5027e3fcc10982b9205e1e7c9579349039e4b2a9a4c13f1fe600c4965d1ab05a6485a817c13f1fe60204018929d235527c604485e3027e4d247f940fb81f60b5c90b40fba196480409691ab202603ec4f85013827e3fcc109804520da20041f987df2672436a4f8c13f1fe600c4095812508e2121c0c8922b205e41b2096c0490b7e0b6c0ef40fba2c604fc7f980890bc63e147c08011003203ec0fd936304f609dc18a8357025a121c0b2922a900316a48194197832e152224cc095259506562f686b081a31a0c8659201100248c424c9013235604fc7f9820d1f0a3e0490b80890bc612649b182f703f609ec13b83572896013c1f685b301021e7c93b92af07623b340e7847120da0ae40ca80d100124452068c13f1fe60fb40688115244e10d44f850139f0a3e0409f9013234b011c0774499a42e4da48b1813f1fe6013c0068075244e10d424c820d234a46aa24cc13f1fe60f8ca25808110661e7c3ce87a10aee49dc9768841077a115c24a84990ada48ac9b384eca89f064406151a9844e16840ee4801827e3fcc10986830112178c0278f851f02485c40081f909264d8c13d8277244e006400694512356513c1ab82c9056e16140ef4801a42e04fc7f982130d0602242f1804f1f0a3e0418082fb05ee458c8d4825d04ee07cc1ab88010056515c8d58047009241b488a808b07e6169c07980810f3e4ce43c688750afa17caa2bc02b027e3fcc10985a928a2489c95383d528ad200690b813f1fe6084c027944f244e4a9c1ea8801235600c42d4945781021e7ca2ad2af039e514e15c8326900304fc7f99031059e41b40ec90db044e2002a27c13f1fe6013ca2891ab2062513c83654518b8e0f9ca2851a985ee0bec04485e3027e3fcc02781fb002e003403a922707ce171c8d491ab28a300c49e5c5a910ed46a67c28f812796513c83690312351513e2e3813f1fe60f9c016944d886a20ca9e5c1d903ba0b3c2c1822506ad4f0e3088224a6930f541f393c3244d48ce2c985830dd542562d485c30d1a425481950db805a013c0404089a692436c8369233011248c42e1919b0d16001243bc87701014d260449231027e0fdc7f944ab8956129428e50db811248c409f8ff307ee436a88bc417075d436e86d919b027e3fcc07490cb009e020407490cb2466022491885c323361e7499c888110ea480434685f30af210e488b51ad827e3fcc0b093caa35309141ab50db827e00cc7f9507185a604923d9c5c30d1610cc86d4089827e3fcc044922707c648cc04492270b9a04fc7f9919b006646b2044c13f1fe60224028805320e2458a044c089265e4452068c13f1fe600bc2ed85b3039e4d0415f922b246a0fe499b4089827e3fcc9ef8033240248cc044806f233604fc7f980810f3e1e7493b867f0cce475c3d980d120d91ece3d980491d9a46aa3d9cf851f023b3480991aa8ccf173c9a440d181d20226900919b246604fc7f990cb009e099c90b944b289a19fc97687b30cce475c2ee843901a20224045906d2352489c03a849303f60bec143821b289e064402280c3082e1a4c9ef808108a621043d0544fa196485c09f8ff324664804a26867f0cce475c9b49356a89b485ca25813f1fe6013c8cd879d27be0202a25c13f1fe600ac018802f23564454a24c5b9288f0b4c0ef51a9a3524e72333c5cf10c11996332857b0ccd51161f19226a88701cc9545417882e50562d983aea78f173c01693c69d9b16cc76654138b9a00b48d6540f881e184aa05c2ab06294ff61d893f590621e9404053df827e0fb47f953cb8356458a9e4c5cf00a64f1e13693bd81024ebe98181eca73317348d6c4331065466e8cd91ad246204fc7f99201040e08348eb921723564da40249357a1ba458a9a9c5db26970fe42ff532f827e3fcc0b0816722c64cb491551a5827e3fcc7c28f810b72077c94e9163234a4b0e0389012a53b04fc7f98161242e0b4c88a51ad827e46b47f952978bd207ea8d6c213240146a609f83e31fe5)))) (q (q (ReplayFast.packedGroup 6 0x145c7278265256153760bf817b01c9536e0728e5292230cfc1a882570a3614244888f171c46536c2148ec3046e107448754db867e0d4412b94d982fa05fca6c535d9c3e08041048e1d232e38ca488d35d067e0d4412b817d02fe2444118823529b238729dec17f02f6039412e93bca9b307740e085870051244619f835104ae4d74284851b08561064487c17d02fe243c4888028a9af535c100820d1bd5535e75f82071bcd5356a6a820f04123afaa6aced304023bba9aec17d02fe4d74014833f06a2095c0e08ed71c6e08bc28d85090856106c487535d867e0d4412b94d51de638dc0bf817b07463d2401c85d500c2535c76b822f0b660804974935d0fb1535e2c381dca6bb19fc91b81ed26ba398aa6ac51b02fa14240bf81c30052161c21594d51c6e535c0ee8ed6a9af08bc20d8910a9ab142428d842b29aa142428d842b0462106448854d58b0e535411a841f122153560ee8e1ca9a708c470e54d1808601246ed8e1707e64fe423e8e3f0b7e533c71341a38272068a413c53f06e6209aa67c2d503b55336052818ca99719bc95354c98c5218cc2cf54c79022208aa62c73b2987183c28e54c1838a070c14054bf8a4e4e6aa5ec149029e00a2a5dc221050d52e61d28422a96f18c4313859ea96b1b6436f859ea96716342c086ea8487102420185db251108f6121832d047952c61eb83ed1fa552be11882c6a95b182c20a54ab86f21d22a54c4990a3951fe2a3947e847f0d74147823ea94f01bc26242898aca1d6a142c289068a0a1211fc219047d529631b84229037117440d54a38ce2526a9ead3d5050552862dc81e0a93f1bd4a3e549d8ac2526e1cc92a084e7032c32f8272a933179c0fc549788d6040aa4ac503097d48ee2ae838f0dfa48eaa49c36303960b1aa48c5bd03b91fbe2dd87ef0c91523e11482c0a91b0c040389292a47705143a9923b03511fe63fc8272a91716f40ed54898f1e203c17747f98faa1fe2a43c1e504dd497ea40925f031d52162df85bd0e99520e3138128a903188c2978740a8ff0de493c547d88ba132c250537b8b764dea98fc1f3263d21663c88858a8f71c0438394798c6a51de315859ea8c314e41bb8561072a49e43ad92a10c5e5182a34c37728d151d605a80af005151ce2868428913b102c212481990322272a38c5ed0e5951be29c8748a8db0e1c2ab81450df206a4178946b90221f42a34c5392889519e2f181f8a8cb19c41cc828328c701b414354618bbe04a2a2fc203236951760f980dd0501516e3e5884ea8b3156c06581a8a8af0944a27c5bd03bd512e23184bca89301b401454458c7249e2a1cc63b017a095a9ffc2d70c9d4fb62ef870ca7bf17941e553aba5c21baa9cdc10d03154d5e17292cb8696094a94ec6231509490640c88a6a46b120428e5231876e128a915c13d05e1489e08a818ea42f037c14352018bba07e28ebc5bf03b546b620a851ca3571f0c3de519b809207628b1c5b903b544560658b44a1bb01cc1e64fa3a1ba4454030805f1f45445686e8fbb00ba3e9a86ec05100a60154894506d8b7240ce02181dc9fe70ff49ff4f8580d649027c1c5d503d93dfe97e90328fc34f0c1ab40cf80da033a3dbc4870fc11e9e09e936a860f00c497e8800827f014404041018b92014c216810103dd0226044920082030a9c1c282730fee1e9a044d3df027e3fcc04487b7018e475c029919b020246ac01880810f3e4abc183906d10cb16cc819447b8b9216a435085f286470e6c2b4875a860f03a43db41af8ac21d6a0ccc06f279d0406044813f1fe6219408083d5279e5112080c86501121edc06391d72336040491385e1279e4a240d79115025a48d47bf92310b4a0c1c25984e522c60664414867f264e0ba490b929d0645066609f8ff3006602247c28f8111120ebc8368417093212ac90b819905a60022183c1af222a04b491a8f7f26ae48c20d7c8650202489c04485e1251204fc7f98167245612cc183410190ca02243db80c723ae04fc7f98f83222a00bc90b8101035e458c23d82d5246a432c09f8ff30baa014c8cd87b7105219fc976936b07820ba424a91ad02bd11ee1939216835f04fc7f98f8321b9040690b813f1fe63e0c88a847b246216e404485d70f6e21940e08f851f0200440ef82c905aa0b3c1838027003e0404360859f0c220d5c13f81af01c9432e23e94389f0711ec9188f7f8092512490b447ba42e02243db80c723ae1754432813f1fe6014c8cd847b253a0b4c8b19115235a4eac09f8ff3005e02243db80c723ae014c8cd87a38f461fa223dc0890f6e031c8eb85d5027e3fcc029919b1efe3e0c96590cb222a059c19182e903de169c23d52cb827e4b2c7f94865827e3fcc3db806b22c6219491892cb82c24454865c12d0e4a48d2432c00d0b721edc0359163253a077a063c06d018d1ede09f8ff301a2475c3db886504064e6c02491aa90cb4f7c09f8ff32196013c01980810f3a19fc06891d72596485c9ef813f1fe6432c027803301021e7c95792770f6e03448eb85770b920ec491884710b6246ac0e782b900124804819819120d91fbe2c986ea84d716a401885c9009e1e7c3ce92af0cfe216c0e78865085a07bc153836304d209ac40987ef047d4e6e3db80d123ae04fc7f98203041646ac90b944924614d5e394922aa6930ae400453418b1a4e6a997c02f07e2) (q (ReplayFast.packedGroup 6 0x1549968f489007083443287df2672374c7b388031e9201548094dd3841a21943ef933907e6436c04090951cc6014c7bb94dd04fa3bca401c20d0d2f21943ef882f079e3b32151d4f517dd0236488833f06a2095c1518697011a374c04285170a120104245851b0856200c11a841f17de540474294cb279e3a02a80c17929eb043c5004dd3811a0cfc1a8825712220a8c34b8dd3100553be04580a8a997146c28483d908562f826e9cdfb046a0cfc1a882570a3614442848429083a15d42b78bf2811b0cfc1a8825712220a8c34b88030056146c28494cb085203bc11a841d02f62a840bc8a010d36374c0b8817f0b5653bc1ea83af105a1eb43ff80e5011a2fbc27481baa9df2f840cc83d71bed532e40185090a3610ac0208043046a16ac20f8dd71ce21a6c5fa808516562f8410083d71ce63a042f194cb03f5375e0428dd717c2010c0bc8a0100562cac086810f076620c43ca85f103a23b4a6ebc0430082375c2eb93369baf05e4500833f0a120d3428b82e509222ef408a8bee900700ac28d85091bb6010c020842b29a638744018e330bae375c20c94ef07fe4cdaa77ce170a12145c717848b08f22fba6ebce171c3a0cfc284834d0a2e38fc172849129dd21ae2db85f89007083c42d87df105e507a34bc2a31222375c4018e2b29ea38cc43582130d2e178401580491c2e0fcc2d1941f24ee21c42f981670b8a4a2471784b11c8553d61518dd7100638ac2f0891100561a6c20c85ab07da0ebc416884108b24a9c1fc856f1c5d21ae6eb869b00f2244401594d31c3a16b410695012a0d200e6eb82a3122200aca8488771c66175c40183e300560154040879f24ee00aca7a48039c6624440098015067e0d4412b8347040e083470f8e1d100607ec2dc886aaa1300ac1f19504aa0f534c9748e1caa0b01540bf817b01ca09f470f82070baa4ef243bc0550d2e168c10983e70b8e21daa81c3dd030554063ee87ff29ff0a8412e94dd01dd53f602985c9277953de1ea83f703323d126ebc51b0a1210a46eb8235067e0d4412b84190d361ac45fa54e5820e1e1a939c179021a28026ebcdd7046a01e419f835104ae146c284927329ae5392939c23512220cfc1a882570a36142428b80490b7210ac93994cf092253a41038e731df6107ca75c47d17dd53a620c8b2aa4e708d4771820729d1375e15187af110705fc0bd827d01c921ae2c992f48307107c0c147af80f203ba344c34d0a2e4de4a7542a39222004c00a833f06a2095c28d8511068e14241a6851710d6220c14192730546083410988030d123b647b587af1e71200e1a685171c3a38cc71387af8b7217749bc94f68d13142428d891106a20d1c4418283054610ac344828700560cfc12b823529fa53fc20c85dd046a05ec550817914021a240b885ab10c621f443f87af105e200c1d983af011a0f549538dd6a9ff107c3558bf4a9fb16ac431841f07ba49c2a7bc59f29d7533c36042a3a9ee376c11a8dd3067e0d4412b8911068e220c14394eb0d1200ac28d817102f214240bd842b0b56218c20f887d10fe280455087af105e200c1d9808d8a5a031412e80a905462fb4046838106be156c0d387cf0f86205c23a818aa9ef0d441a3888329e303ac14354ef88fa0afc5df54eb81d6381a939c35111060974488833f04ae49cc01594eb0d1253bc6ed804329a638742d582a125d24abc3fe54eb8a36142471d823529cb10aca74527386a20d1c4418283050e244419f82570a361424215825d005649cca75868929ee5394a7854fb86024caaa78c3dd29e153de040879f24ee53d2a75ce3b046a53a2939d4eb24e553d62d58419075d49ce028805502fa05eca7a927302aa53dca7cc3011e4d53de028927324ea53da939c6890c0e49cc70d54f78d12181c7139273846a107c93954f580a201547a68eb524ea3ce2a75c05507aa53c4a7794eb1e9953c61ea94eb1c5553be34494e5846a5392a75c5e905cd539615087fd10f2218aa71c17d02f605847638e9b06020552441c88329c653aca77833f06a2095ca7294d329e153ce1ee8ecaa9e305fc0bd8b2504ce039472554ef9bce535c10981fb0bba3b4aa75d4e3110653aca6b820d041e07ec2ee8dfea9d753ac19f835104ae220ca72860729a61a242d681cd0fba21ec20e8624a9d7538c19f835104ae244444194e529a6376c30386891c3a16b4015820d29d553b670b81611c35538e19f835104ae244444194e529a6538c70e94ed041e080471994d11c3d53b62d686890c0e00aca75d4eb25d1538e284851b122210ac19f835104ae220ca7294d329c653a2a75c7dd10f6106431254e3a9d6107c5d7826529c63afaa75c41f040216b402086890c0e00ac0bc8a010c4a21fc3ca94e303a2043473954e5a9a6146c2848e3b1db210ac20f8b2b041e0804a7254e9883e2caaa73c0e52561220e488833f06a2095c28d8509008610ac4418e3b1c0e107c11a8b2b040e084ca72cef71ed653462ee81fa9107142428d842b1222010c19f835104ae181c34494e51bb6220c70f81fb0b821774719821329a1220e1038882a9cb05fc0bd8235083e2ebca7180e529bd538e5d78511068e07ec2f3875f17f2197c5f6488382fe05ec13285cf00a607b43f388830cc6039421c8e12a9a75384a698e36a9c308bc11a8ed6a9bf537c13382631ded537e28d85110a12) (ReplayFast.packedGroup 6 0x4d9e2e085c50b8e383c6fb935989624a229a4c20f10014ab625892aca677084c7218edd060e4254029804f1f163bfc4418e6c932701541e0480382fa05e402481268e2b182498241db840a3b0a09fc17d02f2142428b812726b20492025c04b027e1cac789405f8b761c52025c13f1e26388c0bd89930096200c78585c703b637bc0218ec307b608147828edf25f22224a7d8f2310523a7c976805f2675076e108820b1d863c1476f80491cee05eca7d81da9007012c4c9813f1e264d246f7821110063b0c0248e76a693012c4c98f0f027e3c4c02183fb1d86081494d8ede9007082c7828edf24ea076a025c13f1e260fac02545a182fa05ec2598156809704fc78989930b4e00ac711851b02f21424025804300823b0c73b84251112106c4188795039e04344f7404b827e3c4c4c985a70b4200ac7878def10060204782879f255e49dc015871f1e464d9c02580491cee432c78f86b705aa1baa025c02b02f23b0c9a4804aa6cf49dc01593669223074c128480382fa05ec02a805300a23c2c76f8e9f0966057c1808f048b43264c015813f1e26388c046817b0b4216f42dd94cb29b637bc02583f3100611c41d888310f4a3c14040805300a22442401cf131bde0fcc761817910061f7c9a4d349039d536e78f8ec3067e14241a68517008239dc24882e508fa0afc5a754cb9d863c7c10882051e0a37bc76f92f929954dfe1088f05288e3b0a98ec17d02fe166498e4993827e3c4c046835102fa0cfc0bf8993005207040e185890b2e09447618edf0b9208149bf54cb8e363c8a9bfce230a36142421283eb000a1a0c3244993827e3c4c711851b0a120e8c2128f0b07d6106c4b484050d3a2224416884108360fac0758453086a394a09fce23011a146c0be850902fe04fc4c9802907463c2c212841b07ae25a49bf8f0f07fe37bc02a94cb0d4a536c78d54cb9c46106c4c6878112914dfe26385110a1215d42b7898890d721ac3a44993867e0d440e082510b2e070c04685b51c46146c28883470a12109420d86490d4a3c6c14192a11242264c32f897a8d1305f40bf937e827f532c0098015011a388c975841b027e50ec78d86891e1e144428485750ade1a3c6c346899e363c3c19f8511068e14242ba92a10ade362c3a887611e46520c6c4413f827e1a2407754cb827e37bc711808d07da532c1fc8f0b00aa5396a6d943b1e35536e219868f2809532e09f808d0b6a03bc34485fe9d9b1d446a6468986a20d1c0bf817b0bae177414180e4827f023409f8ecd1e1e0ffc0218ec30b66010473b833f06a209442da8e2302f24bac20d868903964d4c78583d71496043ca46c5b50a12145c6a38c9109221b8499b93c78b161932766c0411cee388c2848517098e11e424592eb08360fa40428d46885711e45c0413f827e3c3c711842b1bde3b34939c1671ced3b361f8802b02f601247618ecd10621e94040816500a63c14488ce9f291a3b7a215c13f1e1e010473b84790a2e14242458e2325d6106c5c0413f9c460d441a3813f0bae17742ed8f1b1dbe0a0c785842b1bde0ffc975841b07ae2dba215c06102fe05ec1ee93c729b504fe015808d1c460d4419f842b008201246f782511d86222c78d83ed28263b347858831265a1e9409f8e9e911716d428d85090d4a18243c5c4250c9110ae015808d0b6a388c0bc8e7708561a94304843707aa0fe41ff8f0b25d637bc02580550836192404081d30f3e2d344f79277022a0eb2215ce771c463c6c3c580431bde0fb4a09842b1e151e2e02583ff011a1a5e2da85fe88574cb40edc1611d3d075e0be817b02ad02360468e231e2e244419f835104ae146c28485ab083e10ac34b82371d86010c0248def1cee075c0b38f0e83af012473b81790a12145c0eb81db0b7e3c7c248847d1932043452e41d7808637bc0eb878b07e60f7478993531e151e2e0248e77008637bc0158179075e20a43c5896716de292c03d809f29c91e2e0248e77008637bc0be817902f6058474f815709ce06ea34bc5090a3610ac0468e231e2e107c488833f06a2095c34b80491e0a1e2c73b82d524e62ef23c5ce770a12145c78f849129d51a5e284851b085602347118f17083e16ac488802b067e0d4412b8ec30d1237bc0258f050d2e0b5c3a6878b1e3d1a5e20f817b154216ac0bc800908e20ecc4188795039a01fc1018be11dbe523474f813902ca2fc42728f0e8d133b0c0bc8a010056010473b810d02f207443ef882f29ea0eca046c911067e0d4412b851b0a12023471b842b0d12380c02194d30d2e02147a4841b07ae2f8234bc08d12221a247018697010a4f3a34bc08d12221a2470180431dae38dc015888b25ea1a5c1f58f668d2f023448886891c06010c76b8e37111600ac34b488b86a20d1c100820f1de63d9c2ee81fb07fa222c14352f590ca3d6e3ef8803905e3b32344c08d067e0d4412b89111c6e00ac009801510063b5c02486891ece084c1f98f5b29964bd47bb54cba9ba09f4a7e8ef2a5eb1a34809c5c300093d6e046833f06a2095c4888015002600ac71b88031dae01243448f6707e6084c73190db1ba746643cf468990063b5c3448dd307aa0f749548f488d1316e428d8351068e081c7798f350bba07ec344859f0c26031c97a4dd390063b5c2dc8e8d1ba61e7c93b90cb1ef6533c79a4dd382ce05840408f5b1d62))) (q (ReplayFast.packedGroup 6 0x172c21983ad08e2043c401897f1ce6031c72344eb8a361424212896700960c1c069878b011a01540168a4b1eb621942758433086a50ec28d83510a220d1c284851702fe05ec14194e690cb01542da936921b61a0c3529405086621927adc5b100aa20c43d28081040e3d6c0be817b1ce605840b38e9d1dd64e2c0ab8eff092a17444c94f5b80aa16d49b48f5b0866436c352886590ca25fa7adc6a32801292e02a802d1496081c7718f5b107e404c41687ad29de395c0638f39291b1a4c2198452a02705f40bd83af075a15dc23889931006125473d815702c23a827add2770f560ebca7785771cae0efc06384331e71292e0bf817d038205e40408b2b13de23bc3cf802924ee01240e983ad1cf604545a64967805a012c046830701a61e2c2da851b0a12089c11789670f3e1e743d0927725da21045258425273e53640248f5b0d26114c2198f271d02533c8658f509eb725fc79c90cb299e3e1a525c51b0a22142428b8ecf1d8e0154525936926f23a6c99e8edc94970154a6b8a4a9117222c76c4a4b9d7e4f742ea93bd1c95259e025830701a61e2c4b3805500a601447738ea526d23c9a4b3c04b045e00b418380d30f16020410389671dce3b2c4c5cf2726d216c475281611d01259e025829b0532262c229883d25da0efc2e689669317012c14d82990866259e025822f044e0c1c069878b011a146c2848425273e259c4bfced91e7216c47484967844e00b40bc816112ce100c51d817d02f6027c0878107075a20a43c3897f1316139435281571d69259e08281791496043c086948c8f17146c0be81790a1205fc0bd8e331bfe3d1401683e300aa106c3c5822f1da6070421284051496259c4b4809f005201247448f5b0f3e020410381611dde50347974f5ba4ee1e3408483ac8f1738cc6ff8f4508360f8c28d817d02f214240bf878b1da60704212840514962f844b480290092074c744810d19211e2e20d805507c600b40bf817b041a504c0408f7f1ed61e7c2bb87ab29de397c9de80e504fa3bba069c04b060e1e2c6ff8e3302fe05f41d180d3038600a401588611da601247448f5b24ea3cba7adc1611d5921861f68f5b20251e2e95483f9086f14242888575085705e40bd81ba81a753d40698ddb10c2176c1d1851b02fa142428b817f29fa1e2c0e08029084a012421b841b1bc20fe46fd848b08551e2e046886129fa1a9430485b50a360d4419f850904a21e2aa7ed4f501a637ac0258351068e0a0c70382651bb6146c284842508362cf2a7ac0d31bd6376c430808d0b6a012c28d8351068e142428b94d71be616c49a984251bc2122c6fd841b08f250ec1418e0704ca3142069c08d10c216d402580d3040e535c77185b126a639cca75c1671dd5034e0258861011a034c70f805307da00cc040879d0cfe199ca1d8e3a879f0204981866681a721841e780d290cb058475a4437886e0232069c04b10c20234a1d802d074605f40bf8865038200a402494eb00a602043cf879d24ee19fc3338e910836034c9b68f5ea9d721940bf817d07460704014804925eb39cc0b081671d3a4cb47754865805a219497a8ebe90cb00b402980810f3e1e74957867f0cce219476c4e859d7e106c1178be090c30c1c0258e331bfe3bbc0298207005a106c1f680810f3e1e7493b867f075e15dc43081ed1d0a397aa6dc17d02f20124838540da9f63ab29b3ce1f1dee3b9c9ca8e4ea6b30a0ca6e533b841a3b1a971d2e30151436e2ee85fa90d70cfc284886aa12b00c40168e1ca02708344324e3f8cfe218472f4dd387b637da183c3eb060d200638f8e0e8fbb4ee47af430780964d9c109872b060e38bc35094db29ea38742d4803129d64ce443a85f30b8217149ac933a860f012c9b394fd0a3614241838425011a16f49b3804b1c7e084c3ee86090c92089c6e988010f421ffc34f94ff00953a1612e94dc9ba717b4204940c8fbb146c2848425009638fc2f686a10fba102420d8d488fbb012c9b386a121b50c1e02593670e560c1c84a8dd32a021a843ee4dd380964d9c10986a11ba6404c76c4dd380961cac7689367060e374c84a4307805a084c0bf817b0b8e015441983072826541a71fc04b26ce1cac0468e3f1d0a53f2a83c4351db2392c9de80e504fa3afa84ac2130a36144428485171d9e0c1c84a8053009e3d3477380c71cb153f610985ed0a361424212840508362dba742d367011a012c3958e3f0bda146c0be81790a12145c0bf83a329fa540476881c10052109420480490836122c7428a4b021e351aa80c213060e4254029804f1ebe3bac4418e5ca9fb0234025872b26ce38fc2f68dd30d5d46662c9864ca1b7084c86d919910e1436e9dc93e90b8217149ac8f8a9ba7084c6e98801805a436c040805300a2168474e88831c911f76109822f10020c1c3ee804f00a21ffc150825d0b4253747244e3f8d06084c71794db074653d470e85a9006253ac3cf933924ee4abc43a81cf08f6387c0e1868304260ae470e80310b520cfc28483b127724fa423886d31c7617042e28e3f0c124cec094864ea9d7020402894eaa9eb084ca6d83a302fa05fc0e080290092385c0b094eb8b42386aa6dce2b0b8e015401993b7a76e4fa2a65ce1d1c56514602a9450a72b022c21e9394a6cf376c3958dfb00961a7c444927710e24d9c9f482090e3e37ac6f993791c1d) (q (ReplayFast.packedGroup 6 0xd34192831b0bbe1a04380859f299216f431a8a4b0eee2cd40528b88964b01ac036801b003a0cfc1a38509069a1d241938325296a177c18d4a4ba99638ca4f7c04b040e084c7778e331ece01b403a8e5f2a063d124bdc04b001a25ec451898b80da03ba4bdc1cd009600348cb909512f6146c284842929d125ee71b88611dad24961f194128d23012c0268e1f0fc638ea0e6c04b001a37bc4928ddf00da262c19f83510d22095c4518e031bb608d40378df71bd601ac6f2817b1516465c6f381cd0fb219fc09b936a9147465ca6b46919bde228c4bd86911c0d25ee4c5804b124a27bc6ef48a39316012c4928ddf00de01b40358ddb1bde00344bd88a3149525ee2da8deb1bee37bc00683510a220d1ca6b81dd2876381c141826512f617643dc85fb07aa18e4950843318c64fc43b28c609497262c02589251bbe01b46f58def009a1f8c70389ef8bae27ba3f1c2650fc6199a218c5b50bae10c24f7c6a50c12037433d498b809624946ef806f1bee01b46f585d51bb637bc6ff82090d42262a4bdcde51bd637dc2888347069a145c707831b098a12741768c2892cf465ca6b8b249147089c4514925818a03ba490c5b50bf9228e11794911bcd096e0be8179005e42548388e16815738cc1ed8e2a809702ac1f5804b01561a84451817902f6106c444882d108250fc22c40ab811a13ac28d85090156070c212825b2876031c02588a306a205f419f817f083624841d18029008601041288ed31d1208bc2d98dd69243397c0be817f1e8a0f5c21a897d12ce3512451c25b011a228ca1d8e329147012c275825b018e384c05581c302fa05e40bf817b07d6228c0218029074638ac21a805b287e4f92451c3eb0d423874107803d0b4e389c9bc8e430b8a4fa4a2a887084b702ac2758351068e096c02186891241096e02580ab09d6249412d851b0a12070c212808d06a20cfc12888a312f617a404292a692f7146c284842512f62fb4596841b1c3a083c719497b8f16106c0428be1115b0f5c1f58f44914705f40bf80290b0e1654357864884b7089c12d88a307d638cc1178ed29147070c0be85110a2e05fc45188ad074617a4014802b008225ec1178ec724ea4de494492a707f612fa4bdc1791c3a38cc71d8e170b66083c35085c327f24ee423c88711c5e4abc1fd81cf022a27b2451c17d02fe0ed44518e1d1c661e2c10788f116e2259e0428028914708bc20d8ed31db2228ca464925815613ac1a883470bba2486a7881fa90cb10cc003c41b000d13ae43284ea915b146c28885090a2e38ac1178ece89d70d444b3804b011a0d1c140897b09d6537c44588ad120e4d243ef882f1111241e72f82631ddd22b675f82631c95222e304937489d725ec1a3835105020cfc4b3825102f213ac48388ad014a4bac49044eb809625ec1a383510502222c19f896704a202ac28d817d0a1205fc21289ef09d60f54014892529aa2c9411783eb1da5249628d85110a12145c49292a9149527be025897b068e0d44140888b067e259c12880ab0a3605f428885090a2e05fc21284eb005227bca6a8e8507fa292e5258ee69d0b535428d85110a12145c9548e851497080476749ef810a2cea4bdc34706a20a0444589670156012c7158e1f1c2638741008263074605f40bf892511c200a2492c51b0a1210940428b3f167610fc59e488b92ce012c1a8834710ca0a044458e1f1c263874100890f886a098c59f488b86a2219428d888b067e259c12880ab009614241eb84250836243c492822f010a2f82492cebf27ae392c2ea84350116098c9cb490f82fa05fc014890f12f608bc21a8e4a92470d441a39358911721942ca833f06a2259c128808d0b0e146c28484250c921a0c02583470502222c49194df273e53544928eef0b8e262e1f0800492cf02ac025808d0a360d440be83470a1205fc0e08043084a1a2401484eb10ca0a04445892329be4ddc34186a5124a3bbc72783e1086a016ca0249258baa098c1eb8e5f04120012491c41b1245222e70f8e1310d710d4131892490cb03ac055483587fe17fa275c3a30156012c715841b01d60e8c7738351068e0a0472c826312450c1e0e080430051096e02194d881a7081c2ea88328157096c01980ab0096034c183843f083638ac275878b906a38aa183c25b01a6219471583e300960c1c3c5886b0b9a38eca8280ee90d720cc103820d1c3e387471385b126d253b2432c41b0155096e055841b1bb502ae046804b060e034c3c580ab1bb650ec12d400787ae00e42299405107e001c3d580a884b737dc1eb803902fe05ec7038693086617349ca948d1bbe20fc41e80e524ee220412e825b075d172e2da85ca81570fb405545cb8c121a942eb886b0c8d02ae025808d060e034c3c585b5015638ac02a85cb040e387c86d80330d061a94a008835886638ea2e5c055009600cc040879f0f4249dc42083af291a15dc71d883309d710d4a828e128157012c016886112ce012c18380d30f16023428d8351067e144428485170156094476784eb29ae4cec9b493791d36131476e849d25d62fc2275d413111502ae4b3804b060e034c3c5851b0a121094055817f02fa07040bc84eb165627bc47780290092074c740810d169913ae103898b1dcd02ae4b3802d00960c1c069878b00aa13ac41a8837107649dc3d588410f4a53bc0558081040e) (ReplayFast.packedGroup 6 0x14240bf8423007a10a47a4843507ae094c78b80c310d60034701820d01a63cd44198ef30ba24de47c0442981a23b5c2d9803d0a12146c21181431cc6023471b833f02f205fc4358e0307da013c2148081060e1e7c1139277255e030c1d881cf008a11c415c8e8d21963dec93c864e90d70d4419f817902fe00fc12980c28853034476b820304223bcc7b38baf1e690c1e2d9803d25fa4ba2068c08d1c6e05f40bf81c1008e03447798307085200a41d18f4900c2175478b886b01ce380c0198207277921ae0468e3702fe011c0be84291e2e070401483a31e9203447798351068e398c140886a885310a47588bb11e2d10a62148f49060e0344779812f0286398c3488f16976310a47a4830701a23bcc03580651cc6380c10390968d230d441a380c5086a098c03b828101063102214c04d060e0344779808d1c6e011c28d81790a1205fc034806f1c06398c21180330186089c78b8263040e13640408f670f4216e42ed87ff05421a0c2fd43079bb60c1c0348690860f023471b8047038205f40bf8bb10051034606884291c06019c1838bb187461a461eb8f4888530fb4068c0d100da019c03a80711cc63ac478b84291c063cd42d881611d1910a67018f6704263d2421a840516e103460468e37008e07040be817f00520e8c7a481431cc610d44b7817f02fa07040468e37008e00a41d18f491cc610d40768f3526f203442149369080910a61d18f490a22145c2628eb1093a26620a1c08d01d238da046c09d1762398c7bb93750d22380c04682071e2d02363488e031762398c04e808d005a014c040879d25da19fc3cf81bf0a36142404e842902f205ec037806b1e923ac42ea936b078205140a18a9313a602843c653759de601b40254f778d22376e1f68e028d232ec4731809d0d210c1e0be817f060d2ec604e8ddb1c062ec421a8f4900d202325d8cf771de6031428d8509013a10a41a8833f02f20d1c12b8f170502098c50a8c4f014a2ec29aec41b07ae020c6a24f779bb6380c04e80670119376e062809d0f5d2ebe9b485dd0a22145c03a9379254e4a241fc84be921f080c1fb85c9279513ae275851b0a1202ac214868306a20cfc1a3804b04ae003402680ef0856020c03380690ada0a044878e231ca63c5c785841d086a0f5c6a2490f8a3614242148baf1c26387c715935d121d2ebe0bc8baf1cc63bcc7a4808b04c610d422a8bb1014a28525d7c41d046a2cac5e88293175d13ae27589ef81ba012a4bdc55d034d13ae0558351067e1a4412b84ea8d23018c04644eb89d6031c055869092cf01bca6e487787c653da348c04b039a003403783ed12ce388c71b8e2b0d22534c8cb825b10ee38ca4b3c51b0a1210a40e6804b001a0fb4341896712f6538411a91971de63d247b389ef0baa00124bdc3ed1e2e107411b8ec3232e375c2028b6e92cf146c2848429039a012c00683ed0d223c5c76f841d26ea2cac76191971bad1a460e6897b13de101459444eb81561a0c1a8833f1bb613ac12b86ab001a018c0379197039a1a449cb8f171de6259c7bb46919c46387c10394d30d214e5e20e939729a608dc76153978a361aac19f835104ae1424214897b17da3aec78d4967a9c209944b35395a8220eba9bac23704062caa9acc20b264d3b1e2d1820b0be5376e0bf817b114701b4072478b8eda2e9a055c0ab1d8e012c035806d068e0d343c583d51bb51e2e76380ab009601b40378063039a01ac00d800d003a031434188a3009601340bc817b037615b401980810f42210422b878b083611625f0c51115230d1c95048a3952214441a8834705061a0c19f85091bae48ec2fa92a111464d246a793590ec22f84691535985261dc478593f11dbd353e6a78d24a6933aec10384331dcd3aee2198f0a9a9f0a4c3c18f0b1dbe10cc9f848a382f205ec6a78c63143e30f455f855b06be0e040d387770f9a31e440f863911460e826a7c33f0a121db43b08c3b17c3189c3a494b5064d2bb60a28d4e952314441a8834705060d3428b817b0d5e16d43dc92a1063613145488be124762bb45588c25188a50c46a7c6fd1d752bb60bd865f19fe2bb46a78ccf0526051474f523b9e36081c77b4a9196762a445b88b7d16ae2dd432f923aa52f2dc459d80cb1521425672f83e11cb13d6e7ad9093887210d47a6507180ea4a5a809d379097d3d6e28d85110a12145c95884331cb13b1e0258ec700ce03ba763c0ef009601940558347069a020c6edc6af0b6a2c963dc831b064902ae3418351068e1824352804b009a02ac077842b00ca019c03480830ada0a045928ec71bb63d6c72f89071e8a2cfe21a8b3e9eb705ec7ad8e491cb20f849b04f5b82f638741f593611d49376e28885171bb53b1e284851729aa4b34a6d84911d0a38be7178ee704123d12742ce5f0412393a717ce1d086a05e44838e89142a043c62d4e1d87c2424a592cf131ca63b7c785843507c24fc2055c04b0c122c94025806b00de1824288851701ba02ac6edc4c50bbe0c94596d2d90d0102ae02586a500de01b403181cd1bae10140bc80dd006601ac00d801d0c120d1c1a680ab064a0c6c2ef86810e02167c2de8ddb13da2cb45ae4ddb87d653cc4308f129baf375c76f82131ddd375e103820b1e252f866268d0b05263b7c0f28cd6815705ec70d80ab26c12cb635286090d06012c00d801d068e))))) (q (q (q (ReplayFast.packedGroup 6 0x1ebc01989ed1e9a4ee443a9339010201340288ea529f205524f6cbaf00aa020499c88750b8e169c84647af975e3c2c78d85c713da3c2a1e7cbaf079e17243d78f0b1e3627b675d8033106521de029800d00564ef23d7c3cf04b60f9c7a68baf0a3614442848517212e03a495843e780a6169c42a43cf84b62ebc0468edf1dce3bdc346945103b63afa12dcbaf0096395c3d7806d04b63a6c1e78e1f1dce504c77b43cf975e012c3d7806d04b6395c74d83cf00661724025804d175e02043ce867f085a0f9c1328f0b0b4b3aec41943e7809601345d785c901021e7433f81ef05d24bb41a3806b0a223d3475a885f07823e2c24a92a10e210f3e025804d1e2638cc7778f6b005a0f3a12dc25b011a182402587af00d601b472b8baf10ee27bc1f38f451dde3ab442f84eb1ee50f9e3d78877009601345d7935b175e395c3d7825b10ee27bc0468609009601ac036937709d60f9c7738ea5267e3d521f3c04b0f5e01ac036804d175e16941f3802d01021e7497686a10f473a7c99e8f2284b70234304804b0f5e01ac0368e57009a1e8c4f680dd04b527b6341804b1cae006c00e8079175e02340bc94c90b3e16f431a84051d36292c4f68b29014a2dba3d1c683175e177c1f38f451c563b9c7528f55005a0fdc3d1933e87cf2ebc2d2802d07ce0f8c7778ead10be3dca1f3c5c107ce4eda2d2ce331c36387c72183e710bd096e025800d0b4a00b412d8e268b4b2ebc025804d1cae1ebc036806b1dc616941f18eef274a3ab22d2c58d011a1a0c304804b00d601b40268baf0a220d1c1f385c701021e7499c867f25da21d434083c10be61d6c2d286b71df63ae409e93269dc73d147158ee71d4a00b41fb80810f3a19fc99f8f550e4a1adc7a84ed7867e1424758c1290a220d1c3ad4ea18252191274dc3e307ee3d12731ce4b273a3b6221ec43d1065395e025807918c5375e2e7866703da09b47294d4f9dde4ee477b4c6380de03ba5d7c08d0156395c6eb8e6303b6012c03a898b8156395c73181db0096262c6eb806d00e20d4428883470a2e318c1098f451d5a397c74d8d4f03260a1c7b584c51ee6099c5d74e9b886a3d12631c0ab1cae375c73181db009601c46314e639cc63c4c1088ec29cc7084c1068ed29caf02ac01a81cd1bde37fc0ed820f1bcd353e0558dd70bc6262c13d8c63042608347568ed30b7a076c025800d03be0b4c0b08e8898c702ac74f8f1304223b0c2de81db009600349bf81611ced262e79782131e0902ae72b81db009600d40e680ab1316353a055cc630b6a395c0ed80ab2721318e74d8e5703b6012c00691970b6a077c00e8035039a07041a6851718c63c8c1038f3f1dfe0b542ee86c11cc53a6e01a8e5703b60734025807100e601aca1d807f2476012c0268e8d040e388c729826d01164e847854e8da6ce3b7a731c5b51cc5318e72b81db006a07341a3834d18c6177418d83251a9d318e63184369a9f3b8c1038f0498c7395c0ed804b001a465c2da81df003a00d40e683510a220d1c1a68e8d062a3a6c2fd943b0bfe1a0c14192a124760f541fc87512692353c6314e9b86a20d1c03681f928760a1a746c1c10b6a0d3428b82d50d82398ea3b85fa83b7011c0ed4e578b6a00d428883470a2e36a472b8df326d23794a1d8e0703264a8470787511d1a4d4c6fb84c51cc53a3670787211bf5395e01a8da91cae3b0c99d93690b6a14441a3943b03263b649508edd0ea23a349a987211da13a3676e8ed91d36146c28885090a2e13147678e63893a10cc6cf4e57841a3c14a1d8e3703270d441a3819328c64de271bc3470a2250ec9508f231c6e1c6478f4e379e464da42ee85b50bf64cdc3528f1b0ea238dc1fc87211e1d38de78d8f231d3e144428b8f0b098a3aec24e8d9e9b53535c76f8ec3040637ba435cd210eda36a2348c86b0d2237fa435c86b1dde080c769486b8416084475f46919bd608146f341db8b7a093c0ee4035806a01946ed40359cc600d471b81db1d1a0ffc9d4806300d203b44358e571dc63c9c1eb86909d1b01040ed8e85010e018c0348f2b1e0a395c7718f2707be1a42742c0831bb500d673181db164a3a141ff808700c6019c03480ed10d639ec72b8ee31e4e389c1eb80351d413a160ed8ea11cf6058c7954e639cc6076c7974e6383b638dc78282091dc538de0338dda9c5f039c02541db86a20d1c284851703b6376c031806700d201941408e9d1d3e392475282090402098c7568e9b287616c49668eb51cde3ae4248843d08fa316a701c3ff0975076e0ed8b25801a00fc025442b867e142432586490b761d22214c17d02fe16542cb802883b710ac0978347069a376c031806700d2076c2da8e0308520ffc5924429825e144428b84bd027e10a410080029c0750ec2da806900ce018c5d880830f71376e076804a976314440978517098a0d1c1a882811ca63c2c76f8f1b1e46424c1368baf893a31720edd4d51e26076c76f442b8b7a077c21581dc89d7177c33d442b849e012c16992cd0a12145c248842b010613aa215c86b009601a40338063085521ae28d8509084a012c03180691ca6388c785843526b910ae1a383510502012c0268e85085615b471744eb89d61802214ceeb02c639ca0f5d30303d5050e1ee83be81a305f40bf81c300ea00a2046c1431cc6034476b808d1c6e146c1a8833f02f2) (ReplayFast.packedGroup 6 0xcfc28486090d4a167c09486b70c8a191c78f8417044e093c2d78ec3075e49b497445a580360074019808d02023c2c1f1805500be16d45d7833f0a1210d404088330f3e15dc2e69277075e3c6c20b86090d4a3a8221ec1d7027e00cc06081011e160f8c02a8baf02fa05fc98e80810f3a19fc976888f1dbe070c01480e91ca610d447841d78066040478583e3175e3c8c2e881d704d7169478d41d7975e04047858055011a0f8c02f803302e2075c79185d10c121a9441984350cf609f472941d79e4617440be817b1dbe217c74f81d7092a0f040aa883b05d21fac9b541719e46174402a808110661e7421a92ed1ca601ac3d1413f80be02340808f0b07c60154a728e2282030fb4080806f074603040688edf00a6017c5d7808d027e3c3c1fc84311e364d6c6eb413f820201cc0b8410187460304068805f02fa05fc01483ed020204fa0b8c1651d3d04fe7828f0f027e49ca080cedf068e0d3495e932d07f23c8c18d8e9f05da24fa060c3ed001a040402f808d018205c478240c1820209ac785800d009600ac02f8baf011a3b7c0608f1b279203a472940c18bb60034060804a84d700340258101011a017c2da8baf00aa3c140b8826b1dbe3c6c49188871ca505c69bc8e368203003402f8351068e04042ee8171087a168614381fa88f71e7c3ce92af25da0efc2bb85cd25d23b6221ec00d085b03a4025417180be04042ee800d00960234060c5b50c121a94060410182e20404006804b011a017c2da8baf04d6003477383dd00563bdc49185cd087a393a0b8c101001a012c046805f0b6a2ebc1f6817104d7182435285d7018303043048013002a0cfc2848eb10ced05c60f1802b001a248c0b88e5901ea399a0b8c05301021e7433f92ed0cce4f747a64101801a012c02f810126da014c2ed8047008a00ac0468baf07da05c47388081060e1e7c3ce822724ee19fca0a8667082e4e7c748417187da014c023802b175e0234040879f0f3a49dc33f866702e24cbc1d78ed11ebe105c1838227273d05c60238baf011a15dc2d981ed1db2097400980150b6a0cfc28486090d4a19e475880c18c8a0304323410180be04040b8826b0326059c79541938a2e00340468511032509ae02f800d00960404046804502e2144428b8e7b03274da4a1d8193097e4a1a12dc00d255105c6006936c8203017c006804b008a4bd202fc3ed175e017c789803302e23bbc1358f4502021754029808110ee38fc3ce410180be05c4777805304b6023408081db1da509ae02f81711dde014c12d8f1300662ebc046817902fe09ac006806f0202397c0408ed30f3e1e7412792770cfe030c91b8417284109ae1d1805f04b605f40bf826b1da60f3e0e08047005109ae12d817100be3bbc5d78053006602043cf92af24ee16cc08083b1039e01140888e8882e3017c12d817b02e20e8c068826b1e5e0144a06426b80be096c0b883a301a2011c76985b3008a3a2403a8033175e02043cf9277255e09ac1d8417180662ebc046817902fe3d1402a81711da6093c02380c3082e02043cf9277075e03a42bb944d1cbd05c602a8101008a3a242d9805500662ebc046817b01021e7c3ce8f2f24ee4abc97683b12196073c2388f6f057216ec37586b71ee64cf4a0641018b6600cc5d7817902fe0204183879f044e49dc88b80c280bf0f3c12d8baf00661ebc0068045008e04040b886a100be220c2d3842d27724fa476c8e910b8a3e2c79c830308f620c43ca92ab039d11ee9dc90cb103a3e1c95687dc885b00340bd887110ea49dc957933907620204028826b1cde53ec73d426b93de538a02fc6a1001a011c0228baf00be05ec41892770f4a21c404093e9009e01442e28e491cda0c3c995405f8b4e1a845d783b100be1e7c040804f00a2137472485a11cb9017e2d383b1175e4abc02f8875267202040278e4b13de391a02fd2af0b4e0ec42388baf011a4fa42e2826b1ce23a640e782b90da6017c74a426b975e4fa42e293b9255e169c1d883a3011a432c4f78ed91dba3b6c30486b70b764c120b8c25b00661ebc0238045175e3b0c2d38e7701d2394c02780810f3e49dc95789ef0761040612d87af008a003401983cf175e0404040805300a239cc74e85a129d5040612d87af008e01140098033079e02745d7933910ea1f7c0b88053020105c699c88750f3e49dc1d18baf011a3b7c6a78e730d4218242f090cb27d23bec2e285bb1dfe1adc2cf41018b522ebc3cf92af039e216c1b1933910ea1e7433f817108f6243c2168dd50d16086413581008fbf3b0c75f85a70d4217242f947af84b600cc3d783cf074603445d789ed082e1e7c93b92e48f5f0f3c1d180d10066096c5d7817902fe030c11387af10b61f7c99c89ed8102014c02780e91c9d1ebe046817f02f2030c12783a301a22ebc7618ebf0d42014c2e493b6879f096c04683cf0c121ebc0198a4b175e27b43cf808100aa2ca602780e91cb127b65d7808d0a3605e428885090a2e05fc93b92af25ca105c0618227049e216c4f68ece9497011c0228baf02f6292c3cf808100aa014c0288ee71d4a53ec7934a4ba55e49dc5d785a7076227b47408ecb13df04440e747af975e023478580550b8e00cc040879f267249dc95788750f5e27bc2d385f30d0610aa4f7c41725c91ebe5d7808d044e093c42d8ec2879f2ebc0be817b079e)) (q (ReplayFast.packedGroup 6 0x10ae141828701225122214c36f25960b7a1fac53303190f7e321874a879f1dd46844307873219c43ac42f587364f82179c5bb0e29096e17a832f05e507b67c982011f210736844909b04063e520c9c17d02fe0f3a080c60901a7178433b40d1905607b2060c06b01c9017e0468351068e017c06080d31bde37ec0808ddf04b60f7c6fb85db07d203446f5828104c607340c98c40839b10e49be8e068327017c06080d307be37dc1a3810106a203441408def1bbe37ac1318193175e05ec0e68073078a379455a813918b907361a3835105020c1a0c9cdef1bbe37ac131834706a20a040e68dfb0a12145c0228de1091611e462d40d18182017c069825b07be37dc1d180d1032637ca1efc0d300be04046ef80c1175e10d46fd83df076a100c5b8425b81a6017c0808ddf018237ec6f78baf1bfe1a841fa825b1bee10d402d85c722420efa12dc0c100be034c6fd8dff07ea37bc0808ddf175e0e8c12d80d109b237aa12dcdfb1bfe0fd46f7800d0812136494d8dea83af0fbca17410180be10f4069c0d300c638ba069c0d31bb601a406083d707d23d0a069c0c1175e376c1a88511068e145c0bd80690106019c0328281097a2cec9b08e9f1d3a098c72440c18182034c0348dda8183023402f8baf01820f5406983f91bfe169c1d1810101a200ac0e680451bc2011c6f381d71c1616ec03a81c31bde1a840be9475016e096c70385c327724fe44388471255e073c15c86eb0b261abc215425b80be073406983a3175e030408080d1011a0f541fc8dff0b4e00ac0228de1008e379c0eb8e0b0b76182498286b7100104061fc8dff1bde1a841ea8deb0b9213649f48ddf10de01bc33f81010bc2259c944825d096607b402e8de4820301bc49140c180be073404680c103b6379a060c05f039a03a402f808d01a604046ff932d1bca37bc0e683a306a20d1c1a68ddf04b6172c70382870872099c954932500ea383c18d80c11bd5096e9968de500ae023401e85b307462ebc11380b525d203443ec8deb0cfe199c2188e0682030fac02f81cd01a602340808dff01d2096c6ef8def07460d441a380d11bd60a0413184311c0e10e4620410180be07346f780d307462ebc350810101a237ac07484d91bbd04062d3800d0af221c49dc85f31c0e17141e884b11c1d034e23d805f0852034c0e68dd30b4e37dc2e38def175e4234438886f25da04042bcd2af24ee169c0158045008e0ec46f089ef1bcd040602f81cd0af2013408083be8af315e4080c435020111ee23d8dda8af305f40bf896d12de00a223dc0d308522ebc1a8834702f6019c031828108f639641f5929688f72ebc21480d30af2018c2e3847b07c21a8407680051c2511ee5d7842901a60d1c033835100c60a040bd847a8af30d1c033835100c60a040bd8f0b1ca611ee1f0929681a7034c7a2805f1bfe3c4c5d78351068e376c033806308f642541408907167d10a6742842888f7019c0318eef212e397a214c0d30809075e86582bf211d04060748dde81a7017c5d7808d067e14441a3850901a60ffc6f78df703ae1a942fa92a11c0e040421981c311e22e4c3a887611c1e520c5c841d780be034c1ff8def011a2ebc21481010c12175c0eb805f07fe10f607481cc885302342da90da81a7034c300413f807a16cc97440d380be2ebc04683510a220d1c1a685170d4a4a8406985dd0bb20a0c09f804b039a018c03284c5063610a4a6f8bb11d3d10a60bd8a8d16922d045768b38827f034c2ee808d0d4a017c5d7813e860f05f40bf88e111c600a2135c0e70b4104fe09f80ed1bdd04fe07681019bee381c6f583d701e9034e34b808c80bf0fb402f40c185da309a02fc05f01a6023409f81db1d9603045d78b290201075e1a8834725cd040601880810f3e49dc0bc817f04d60c1a02fc13f01d20e8c06080d100be014c0278e4e80bf0d1c1d180c101a20d44140810102fe05f421e8029038210a409f805f011a176c5d7937303ad10f609f805f011a0e8c06080d102022ebc1a88179068e05fc026806f050210f4a6f81d7049e030c20b803301021e7c3ce92770cfe22041d7857703da393c77b85790d4610e4331443d8bb64df20ebc1d702f205fc76c8031060e0204113879f018649dca0b41d782f205fc34981d7044e030c20b843d26b6199a21ecebf00624fd4a0a41d78fc60c1c75f413f80f2012c6318baf0202034c02592eb009a006c00e808d00be16d403c8e2b005a02043ce867f01de01b477386671e9a182435285d7027d034e01980d2827f19dc09f864481a7075c0698055076a03045d7808d03b603a4040879d25da398c7ad8055175e02043cf927702f205fc23d826b844e505c06141d780be175c04686a50c12034c2da8351068e19ec07490db050105c600e930c827f182476b40d3811a017ca1d8055175e02043ce867f0f3e012c080805f0a361444284851701a604fc03881710aee15f42e68e3b25623ad47bf808b0f1a03cc4bf41718a3614442848517106610cc21a92b081a7012c03680d308660154040879d25da012c0368171078201ac33f8ef70f4e3ad20b8c5cd0baa3bda09fc3b51d1a537c7c140d381a620cc2e68ef6820303040808f0b07c6017c5d78033027e17640b88688827f04fc02f803302023c2c1f18baf03ae10f42d28e5300da3b7c2ea826b0036007404685b5175e) (q (ReplayFast.packedGroup 6 0x1b442bf53538bb6167a9a4c76d15053c7e30a87448f4f0e4c78f42bb9012205211cc2bb047103de03080f70f4d09e67aa87c4812f09e404b533f8f821f144098809291d08a61148336a67b0e041d0533b84a24c962de9324a67307cc140532f85620d5a996c21123b94c9602181dea63f1854358531d8b720952986c615084d2cee2ee8b3aa607531c1d052fd86ca14b408a818a90b70e1c42d52f58f8a202416052eb827a31aa178c1450aae0bc4a3581a4a5cf16dc3734217842e204a968d26b05894b2e12b8253257b011c26152b5808e011416e52b18dee1be46e148938ce6224a0a6c14d05e94ab63b68cf6a5570034093529b85c2012416f4f4d83223d3294bc55d071e0692943c3730dc214fc3a6497b871e25ea3d7c3d50f5d355e27084dd1aad49ce2c685faa4c30f0c203524d86fa0e82922c5b90b6e0b8a91dc13d026e2c4291bc5930b161c4a915c4e508c64a32323c5bb0c8d46ae2f38712a24301c41425117838a070c14150cb83e64c7c0358284a12f477c8ba8237207d42561b888e302423d32849c2dd1e920772847d26103b942362de8646a0631cec9b74fcb88c613947cac53d09113e2e2c586469f0f05340a3802896531ce45944f83808a011c1714e53850e0a042f193629c77394c71d8d3a9eef14f495a4097812e4f0a7a2cf451eed3e0692c8f7e9b5b13746d64f7f8a8e05e4a3f8e590c121d727bdc5430e9618b472c46c58d8a1e227bbcdcf0eda34ea7a2c7611e893dce37c922a9edf118c2484f6b88d614727b3cea30f1d20c60f188309ebf1f447aac7bf02d53d46082924e9313261c4c480289e9b3d2496282dc9e930b742df82e09e8b1ddc69e4869855621a278dc2191e353b1e2ab84cd1d8d3d0e96c8dbe9e7f14bc30d87409e731f5419b4f35914e1d4a797c041024d2166306864883d3150c31b874c83cf07a40f388589e5701ac0aa4f238ace06c2775ce571dd53c7e2b3815103613c6e32b87f89e2f1be422e84cb028a128271bce3704713a7e74f83149e271454283848a9caf1db472b4f0b8ad24942756c5d71d593c1637c845d0a2f155c28b4effa35605ba779c52d1de53b6e76d917b28be3f2a76dcedb041608448b24efb8bea1aaa77bc52d06be3bce087818a9ddf018c03382809dd73b7469c4ee786960b341294ee3848e0b7a72cc73506461d742b485df1cb13b7e1b782db049e066a76ec7691a793ad61b782c91d693b6e7d582051f6d3b66087924e9daf163c2ca86769d2b0dbc0e98e949da7005401381269da30dbc36f863f0e8d3b3e109820723813ae675c87d09d970db49224ec788ba145a75fc56529353aee15583109d731efc0b6496780ca259a75ac24706ad3ac603281549d5b17643af4ea583ca46ba750c34b04a13a7e2f3806d03f53a762fd92ef0bb21d6274dc46f0a390b2e16583569d3320343e04e95807e0942746c06724c53a2603393629ba70e646e94e85825e0bd273dc13705e1238e2a088e29cef157496b4e6d820a39b2729c7771ca5033e2b4839b019d392e7258cf49ce71c243af4e7186e6393a736c09d030d399e92981869ba719d43398dd29cc718ec12a4e5f8f022c6272ec63928fd396692881289c171e0463840cf9c16033c4784e578f023732729c7811b95393e31b874a9c972e940f28c729c93071c6eb4e4383ea180a71fc73b043e0d5a071c17d055a491a070c0e301c138ee3b98d38847f08fc71bc7f30f8d38ce8ef873f23c538be03881fa8a93152428e4e2b8dca0b82713c117023a00a2711c6e505c5387e2ad92d69c3714f42114e13a47a069a707c36f06960b2c1284e0b83fe21b403682f49c0f207c3e692d51b4137fe2c09392819f033c4368071036137ee09e816a9be702741fa4def86960cf41a880d49bd70d2c19e82de81c303840144de799de04e45694de5855e1b026f0c2df05c2377e02481dc9bb7244c48a859e937b26f44df859e9baf0ab40144dd58ef62e8a6e9c36f248e4964157859e9a9f14f441d84888ff34b541c587f898c7103468f4c4183b60b92447c707111d035692c80d506ad2ec61c0837d15a52d26023919696730dfc59c4b3f80da4de259dc06d26c52ce61be8c2a96530abc1ab4aed828a0682525c5850b021c4a4f7c35724b2087c2cf49ed83aa09524bfd23d074125b600f815a8d7b1af42cf496780c60bd249fc409080201a49444923812e0892487c1d304a9241e164835691e315a41cd875e91c704840cd48938cea167a447c7010b3d221e232848891070e040d348818ce6503a43bc579158d21a61c9835690c3087c309485f8fae10c242dc1450aae069241dc513084520ce0ee8043081120c632882708d971b2c434482b8436094a40ec66b0cde167a400c3d728091fae2e48ec68f670f843d947df8b8e4232002c3eb000913661f584d88fbb0f84a0e443d8a9a10f23ecc03110c1050e02a81428347155c0d1473386ca4e6a35ac059246d05de39986b4811f05dc04745c586d217121fac36d07e91ebe01e94148f4f01847c147a58b7e533a3d1c03b21951e56032931a8ea30daca4046898b72077a33cc0472061199e1d193248cc7151ca5545cb80ea224a2e2c5312999169629892532999168608f819a8afb15841ca875a8af319c43ae4517a5a20692264c3450672094a23dc5570272069221ec4c9249910c6206852909fd) (ReplayFast.packedGroup 6 0x108a753d53500c61f8c0328067003a0f5439d83530e720d241a781c105020fac1eb8e5b1dd23a9c7868f4704c616e43dc859f06363d5c2eb82ed2a363d3aa9ac3d522d103de0df80f6aa670d4c1a081d903be16f412b5531a9ce3b82a97cf8d0e363e22342c6070d0a1892a96c71b1c191f8e1f5952c8d1b1a3410480590fc554b69a983ed1c020f54a95c06922d14d4e0e085b926a51c5e39c87370bca1c5aa94c033283d539e39d87390746539aa93c7390e6e179c3864f01aa4e3bb49ee8efd2a4a1c6c78055258e721cdca92552787461cec28c83550a1e141c0e087231e024bc42df87291df954962f284b10e19423639d873501123914127908caa473d4c38d8f56aa431c6c79253dd8e721cd49ee53b38be64ecc93853dd85aa4f72a8fc5bd0d61547668387731a114d4e39d873907464d4a38bc4b10e2d437625990dcaa3710e461355198bc21a029dcc25d0d01034e39d87371dca17249dc93e91e761a0c06953958b8e17247744867883216ac9ca8458827f175410086b510ce04faa8bc23125d140a61189028a83314f4a0c849081a31724068426987020d6c15383a104d2207aa8ac10f04f23bca78dc0cb1e35374e39b8dd2aa2704dc7af92d6911b16cc44652bd85aa4af2a88c36f248e38fc33d544b891e118c3f384890a02512a3f3c06527511eb635a94ef0f5a1f9aa87c2e926d54c2605d8426a4e3014c103808090c71754984441f883e00e49388862aa1b0edc69141d1807a0742a85c1cb22e9542629a942b0911541e0768426911b22341d952ab80ce07ea7f7c01925553fb67f6873f1fdd541629b93510ae948fe29a84e3247d540e76593710349540639994ffa6e211eaa7ec3990eb153e62ed83caa81f18b4a0754f586ca062aa5fc38f0351520e37a84a29eff0de47bf4f178aae3c5a70ec05b1c39136610484d8a8030d7ca414aed870e2bb2440c223110147561b294bea22f0d4402f8615067e095a215d117085542a61eb94008b4b0da42d2509fa9ea1f3a7f5c3eb1fd509b6136909f218a0994854426da3aa09b48d954f786d20632a7ac7c329bd53ce19c8314a9070da4a4154ed802e003406154eb870211eaa74ce2b0629539e2f4859e87b70f6c7e954d9a9ba53647f554e586e61d32a71c34306720b7a07ec0fd024d536e0e094daa9c3151c3a64df59bea3c22a41c36d17b9238e1b888e2a783119c9e05431855e520a434c17b10d137d66fa82131e653b3e7679430a9bf0d7c0c654dd87e60f7490d54db838a094aa6cc3db1fbd535e3b58d0aa9ab16f432654d38c2a017a9a3c5bb268e1932a67c5b70b720b7aa66c5250a4234b2773c36f1dcd532e1b482990b49531e1b994b50e993f268bc91b304063f22767cecf298e08247dc54c79d9e3f5a74dc2ad1d3546662c291989d370d3c1578e9aa9570dc472482e105be0704713548d816e00a29e0c2ad27814f1e2de9032968f16049e34b35968e0a3c59a54838db64c4291ac48b05b61222242c4852469520617182e106de07724f7c36f13dd51de485828d123951ae3e185c4a8c70a4c76d535786de4d5aa0bc34306720b92545ca8b282d517e1af835d06c22832483c2cf120d4fae39b82ab27d55156a2a945f040a08447dc545f9f5a082c8b35455a31247041018fd6a8a3170c2f9544986960cf41725431a35e3f1410591dc9d77133c26b8d2680db01ac0368ebaa85f1f3496b542186e205e46ebd2591bae0d5a8eac26704c64752136c26d23e950762c685810dc9505e5478aaf051a2a7254dd043046e45e2545ca9b151a0a3c5454a9b85260a6454d4e2b85c21adc7a48e2a92db005c4b64269871605d41344f7b87363deaa0ac38307022c7299fc173022a4cfc97e5413871611ea138c28d04e103fe0bd80ff03614dee331937b28fd09c610c82708ddb522c3768426a81b14fc9698748a73b1354968c1391ebe11ea409c6d325a109a63e6880d1026068413482eea47704e47d24de7a476379a9b6d36d273939ee1c38e7aa4cb16d493253dd8b7e1b9a9bad3dd26ea32d29eec6cf27b903fe07f83568fc3007c15887e09f030e6c0bc873706f23e0241cc3d510710c2e182832081ff0c2c07f42b783be00642c282b68d7b494435e851ca7eb475ca4587449ef705ec39b92591ef503fe07f93f4a80b32a42668caea7eb1afc15b42f1870e0bc22d0c3650b41489e0e58b668b4314b491340bf8a820dd405f85a0a7e3066c0968250a7cb155422e84311a3d4d8e0869362a7c3159c9a153dd8d9a32a29ebc2a725a14f2e11582c084bf097c17752f18bca4bc29e4c111249d4f0e73b86f71cf71f444088e7aa77b08641b1878e9cf70a9c73d53b780f205b29a7c58d269d4e9627d92d6a743201c16242bd8fe21e3c15e823aa73b1aec449539b86ee0d5a6eacdd516cd4e5e20784eaa7270944304937f8b7a1912968c36525a24bf272cc39b0e6e05ec92c92790c5e39629bec53d09214dd63698db49bf70274128480b89aa37ea402c36502e6201440588130f3213e439942bb821a0d940b992f5058213e415d5373a4d61cca97ac365021a4bd4399536f820a0b02236c46d02054db62cc8027056d4d9e3b68c88a6c7044453843df86ee0f7a968c11525a14d8631b8744a6bb0df41c18cf6a6b704e40b54f1f8eda32da739c78119651b463618f1e8d930e54739457f8d92)))) (q (q (ReplayFast.packedGroup 6 0x4da474981611d6d1c3e70483b50e6e3db420285c7041635344c98f3b1df21bd43878f8c8f47106430a845304d6546c35586830fc61cec1a98739068207042dc906d0daa10d43d18e6888a709ac1da80632a361f8c39d87390a1e1cdc28a81c10d4e3de420c84531eda16e478e869b131a363c6a4859f0bb217747c68ef9040e1bd47048e031b01114e135951b0d4e3de420c83b50fc617b434a8d711a9210d42028e690086114c2c081dd06a60d043d1c0e704ad114e2f683b50fc6546c6a4840500c6143c28a8f1d04123cec77c827b25f2131475b8f8d093a3602135d51b08661e8c22988650d4e3da43458d712a360ed43d1843308a61f8c43286a71ed21a2c6a88405083638e43d9858106a60d243ff806704d51ece20d951b0d4e38e428385151e6e511c95e849111f63df423e8d928d4f1cec39a937e88a7546c1da87a308661f8c39d87390a0e1cd428a81c10d061a9c0ed85bd0c9a114ca3c896f12fa101420d8e29288e4b3424888fb1c8211f44cb44538866076ca8d873b0e6a16f4326822710e6018c229841b1c4a084c1048e291bba388496685e71c821c6c72244538866076ca8d873b0e6a16f4326822710e6169c3f187b3075e49dc2294873800e38d23d9c5bd03b600ec01c8e19288e38a2229c4330fc620fc22946a7aa361a9c3d1c4330e761ce439a8737038216e43d185b908661cec39a85dd0f66191443287ff86a60d2414187fe90cb10643438d708fff3bd478c869304ca317a3d9c7e30e6a1cdc2fa8d530ec235523d1c59f0de3267c3b089a08dab35c46a2897d0bea167a30bc99f0eca268207ac05b086a4fba031d51b0fc61cec39c87350e6e0704031803b01ea16ac36a85b908322dbc5c488ef11d62e2c1d7859f105217042eb85d90bea2e1c34386171f1a1bc43c446fb8e721cd437246d581ea018c01d81052a361f8c28385150daa16fc24886fb283e49a43d946fb9ee2106423e8b808dab03d42d580630076546c3f1873b0e721cd439b81c10daa1e8c20c8b8911de23ac5c583af170e185c2cf88290d0e170433f8f6d0f124c142ef8ef11eea1bec9b547a38daa03d4a8d84190d2a2e1a36ad31f01eb03d44318063020a03d478983b50fc61b542f6840116e611e423e8f608dab018c08280f51e26546c1da87e30ffe2d5c23e8b7311e6100c200886511d103d6031951b0fc603d436a87a30ffe2d5c2d7847d16e623cc4328f6911d239fa432c73b0e721cd40e081db0b7a38d42cf85f50c891ffe20d8b8108fa3df45a6943b1ee11e8ea8d80f50daa018c2e387a3083600145c086a108fa3c823d1c0632a3603d436a85c7020a1f8c1a08735069e2d5c3d1847d0e3620a45cc8b8127f24bb436786830d42110c5a7908d26160b843878ee08dab1ce439a85bf0dc903d603181052a361f8c283851509221b5407a84e509c62dbc5bb844116e103d63f1873701ea1ffc4328b7509d22e6c2208b8c90cb1cdc37a8b7d09d22e9c2208b928fff2e2c37a8b8281eb16fc3f1873b0e6a1ffc0ed86450c9a1a0c11380f51eea3914a1d88651f1903d639c87372852549c3868f151de2177c07a8f6c8fff1cdc7b4942901111b5623885c70d3a4fe2031d51b0fc6141c39b85150daa04b45a584710912018c01c841b16de23bc5c583ad09ca13a4414927717062e1433f88710dea21cc47387ff0b8e00142248b7e91cf1cec39c8735038216e42cf85d90bea19140444873825a1f8c3d987ff0b623a5a3ffc7371eea549c388950f1de1018e36a812d0a2a141c5a584892a361cd439b8063083224945c447b38b8e1a549f44063825a018c47384710fc61cec39b8e8f288e0b4c2c085bd23363da41138f190d421f7c438887324ee1ffc1d880010f663de49d686809d1f04b45ab80631e6e076c3928e3496af3df40ed8e4091cf169c2d78f7080c711c409683b50b623a5c0318e8f1cfe076c2d78f7c80c716c42dc87e30a1e0d2439b834f0a2a0ffc4738b7d27521ee42628063062a2dd40d88b5726be1bf475e4e7f8fc63a3c0ed8e7f1c093a5e39a841917121cfc79e4e7f80aa00cc9fe4de385a6378a5a5c6d51cfe2d2a474c5b90fc61cec39c81c11efa3c64474859f0bba175c77a80f51ef123a647488f307fe11dc7ae4e8f8b721f8c39d87351bba38e401986450d4a4e6471e4e7f8836106473f8e2903b63cda73fd44705a616f48cd8e39017200226f1d19b001202e4a994b4d9f1210cc5bf4b4baa361cd45c48737124b1d845c546d5aa3623ec49286d517021cd45c493dd0d9a3a5a492c5070a2a12449ee8e7e91f7106420d8e8f03b6386236ad51b0daa1ce439a86e5076a1f8c39d873906821cd41a781c11d2e0b845a581df002a010c023859f1bc6101470c89250bae3a4a36ac3410a0e1cd41a785150b7a16fc7a48e8f1d2e124420c8b8117121b545a646cb9c0a084c78c46598cb2194c47d86cb172d218e2df8ea68d8b16bc3878ef100c217540df85070e6a1cdc28a810508fa1e8c24888290cfe4bb4a9e88632616177c24a8f6d0e220ba40f8865f0cb61b146de470f8e721cdc2f383030e1d54f639c87370e1a1c3c24a830310c63bc2a9dc2071e292d2e5bd8b730daa2d2aa9cc73f1ee1511e0249446aa6f1c6c7538f60aa6b1c7c38c8f709d4f1ce439a812d1e261b923f1c3d71d4e1f8c1f68df8aa371464283842503b6) (q (ReplayFast.packedGroup 6 0x346002935307460004a8d87e30e72070401980d11ed216f4353826b28f2539c78a85c10bc23bc47b682650d890346000803300f200149a980d10812546c3f187370b4e4b9441492770cfe21c40038b8b03061a9c1aa868328a1060e00380050002060c77a85c900a607bc17486f70e2e02220c1c0050382539c2df8f7d0e36549404440d1aa361f8c5b78007800e00149a9800103823c5478c820b0b7a54c2003c00526a60e8c000951b0e72070410982071ed23bc4353826b0bd251e2002c00100f2546c00387e3000a3d1c20280d11e96076c7168f0d0836084c5b740d1800e00147a3800100f21014a8d87e3083220045b740058002001c019951b0fc607042dc80d11e9616ac20c83af105a21ec002822708a6060c7a744538d0e4e02002c00701a23d2c20c800100661f8c2d583af105216e439d87390382458c8cb80150b3e181c7a982d51e510006a8d80070fc61cec1a987390682070400085b926a637e4836800501a23d2c12b841903063d3c36a80e7083d060e39d87390bae167c39a87370f45034600393530b72546c3f1873b0e721cd439b81c103b61a9c30b8e2d1e9e106c3d1859f0bb217d47668f56800b001c00093531e1a546c341869b0d4e3d2a000c007000237e40038f4701a23d2c3f18f0d000a38b40c18ee909b2039c72d4183800e1f8c7a380d11e963c340028e2d2a36060c7a786ab01ce219420fc4391cb5060e0038f4701a2031c35887b2800b1a542d3841f030600147a780c71cb50346003951b03b61a9c7168f0d0d0600143878f28800b3ba49ca80048003546c0e0800108a6034470281db0b7a1a9c1aa8ddd29ce37c434185c3000a37b21aac3a32a361cec39c81c103b616f435394e70b3e1a0c2e085e11c7a3c7477c800584120012068c0d10746546c39c81c110c60d5439487231efa3e3c353826b0bca51e21aac3a30e7614641aa850f0a0e07047ae8f610b7a1c6c9788f6481a301a402180d088a700041d1951b0fc61cec1a987390692141c28a81c11ed238040ed85bd1c6a539c2cf8f1508363bc42f08f6d0506099461f83fb07863d646298f33099a4f742448c5080031f8c2298603000203ac73080ed1e2a060c71a40018086000403480d08003070400094e70b7e1f8c23b8f211f12031c735818301da390223bc00100d217a494484770e523cb223bc50f0a2a49d4809400188321a5402186150746546c3f1873b0e72141c28a81c10d0a17842cf85bf00023bf42d18eed091211dc3588d7a8b473bf403485070a2a0fec9d48e750922508a000c0690002082479087291e2203461fd8086800317242f086950b461cec39b85f310e249dca0f800127720342342cef91e3a1aac1048b868c07114c1d1873b0e7207047008e090bc2167c2df8e0d0e361ca470895251bf9114e3018df10c06106470086870ca21854a8d835306921ffc3558c55170e114c1418df500de4de49ee952d1c21180e34386510c2a546c3f186b30b46180c3558419083e35241fd845301ce1a1471885bf0e523902229cb870ca20d4c1a4828720e2315413384528c071f8ca8d86030b7e1a1c32886150a0e14543558f21083235241fd87891e21180e02186870ca21854a8d83490e6e0704a7381dd0d56180c20c8d8f18aa197c6b8468580860774113850f07460704283873b0a320d5497885a300d21064342887d105e2224a0f8e4500761c8ca9b8e1907f64ea2359c6870c2a106478a86512a361f8c28385150d5635241fd8f590d6616fc7b88789891211dc6bd46b38fc6546c6a4865106920704a7388331de2180c1328c548c0f17042eb85d90bba3d3c7ab8ee90c0e1acc0df87889003084c78647ff84ba09948388dec8e1f4be496695228d974bec93846c5840e014c9d7927084d71cec39a94d480c725843b08964800f018ca8d873b0e720704003826b0b72175c2cf8015232e185c1a983410e6a1cdc12b86c508321e8a362cf190d8a031c77a820701ce3812362c7350e6e399421a86f08c2f1cec39a86a50c8909ae13584190836185c7b481db1c69185e003826b0836018c39d87390e6a1cdc38786cb03b616f471286c51c2a4c1470e84350c2d1b2e135841900c63c6436582091e6e3bd497c92cd01121c6c7be426baa360ed43f1873504d61a9c3ff8f691e2a1a6c6c68d49080a3ccc96695388fff546c13586a7000e018c1da87e306a60d0439b87b30e1e027412b87ff0086423a3ffc6cb080a1a546a447b38e760d4c1a487370cee19f42f182808e1f018c06386c50e1e3b8410980e71bd91c3e031820b0412039c6f846c59c4a0824710426b8d62546c2de800700c609ac3d986c5041654ea362c7b300c61c3c10486c51c011ece77887251dfa4f7477246c580c61f8c1048f33259a511c7b895351d161b147ba470f9e2a37c43928f09259a3c822d8c05b086a2002229ce611caa0824728426b8e721cd439b87a30e29001e031951b0fc61cec39a81c104d6114c34185b11ef2076c2de864d1c7a089c78e841b000e10d4734870f1c121ecc7b682091e763be496692f92a5d1ece39c87350e6e1e8ca3c85f51a961d846a647a3932a1d844c8470f876a1ce428785150426081c7b68f3b1df24da42ee8b3f098a3adca3c8f8d093a26122d8c26b00c6546c3f185ab08321e8c7048033075e20a4976870f1e3a081c79d8ef90b62) (ReplayFast.packedGroup 6 0x13cca3f8639002a161c0f0891511f20c9c2cec1cb053245d228ac95910fa209c4d284dd002a009c011801d10562624417859d0eda271c7bf856511aa26cc276815702723aac28a47eb8a861faa446d2fd28b611fa43dc4db00fe05ba439d4eb02723d7a432c37f07060e0449489c70af2235242fc2190ff3032c3fc482b874a1514400c0bb084914562b2899b0b3226ca279c9bf0f0225621f9c671050d0f6e31c882a874f200442f83a70bda04141d183db134a044449b8371033603b4202897309e614521edc95910ca04141d385ed07460de4439819b01da10144b9832707b50e9e40083f3020a0e9c4d28111126e0dc4076819b10bf21ec4ac45998ab605d422e885f29d50e9e1f98105074e150424885870b3203b4446819b06f21b9a400c959117a043440089369187151405d819a87e70fcc47c44af8f0226f21f9c3a307e61a1c2018972895b0de40cd43f3895a0fcc25783d712e512be1d18404895b163c2c38027003a17fc25684af126e043408888bd134a13944d981b3064e23540ab923a895f041446e88bd12b2230c3bb89c310e620bc2b284ec895b12b425788c7117a23764008958918f161c2cc888d09da1b944178565118720cc4ac488d8dc221f2257c1610b0e163c2ff8027003a00542cc893703be1bac08684e5117a06cc19381572236083489844ad820a0e9c2568937021a044445e89a50a821242256c1050b0e005425682ab095e0b944ac81dd100222f405c819b10f7151c4324801820a20044398864895f0dcc43e44ad820a161c00a84ad06de0c940ee82e2895b0c942c7801d128605842c385ff020a009c2cc82e1095a13944d9815b0e261be48a544ad82c200744d2880108fa22f48a481b325290fce1d184ad07e6100a256c58f0b0e0e8c4b985ff00fe3f821f9c58f0b0e0e8c00e801507e63f4c7948f2723b2081c10691bd201646121f9c587074600742cc887b11aa12bc1f99379111a3e9c6fb8df9027226cc27284ad134a2004928847d117a151c3728fe6911b0e8c0b09129040e44ca1f9c87b095e0e8c1d383f3111a250c37c86f71366271c2b284c4911b0fcc43d84af11aa0f542c78587074622344d981390dea3e9c8a789c7006617ec341886722a250ec960488d820a0e8c1d384e5098a26944008501022222f449b83710336256405c8915053244cc0b08fc6895f009c00e815709ca12bc40088bd105e21f243dc88d07e6223443d89b30dea0c8c4e3488d82f6163c2cc887b09da1c3439b856924a214fc43ec9c30eee256243dc4e5100206cc45e43f38b1e0e8c7f4816122aa09ec8e7820723dd0f6e1f983da90e70e9c370853f092121963bb89c290c70a9c37c82f090ab46048b982071f6920ce3b689c6905f1cd40bc854724a1200608789a48f47043c4c1471b8efe257236ac441129919262c385990372192445986d50a7214d44b08ed312a21b9436684dd021e442a36ac1b90c920e9438d83a30f46100c076927f1292007402588b308ee259436a87cf0f86171448694690ec2258236ac1b90c9206dc466801d0e360e8c20180ed009611dc4b2838f129a15640d2847b025e1b544aa46498f4619242b085750a6a1c5c400877706be528c48089ad105e24b4779829324a520be1bd837f254219c449648018eee230a324c7a30ffe14e4a3486490fd620043b688c690031db4482891b11ba265414c83810b491ffe3b6877713a11fae1d294a48fc714c4a8047a38f46163c2c385fa8c9314e439a83a5074e19223efc9a10eda25323d9c1790a7611da3d1c3a308021c6a3c4c8bf0ede231a38dc6870e36251a3b2c55f09751c6e343871b0eda25e238dc6870ac215d429c877712ed1c5e29c925a8c9305ec324470f841e08048e846d587460e9c365c55f09791ad68f59177046e4102359c76512c11a9e2d695168d0f005400e93a70a291a1629c86598abe15d2324c5630a39185e07690588c0f08bc83143f187e25372301c5650a3914561f485148b4700f444643ef87de3f8228cc99d13421dbc4a6451587460fb41eb8fde8a1f14dca5c44898ae611de39b856124a1114e2b093f687cf0fdc2d38033075e4bec069435585f64bda1a7c5810b161922135c6b50af61892132c111021a27ca0f7cb4f021e27a20c1d36316a1034e027902e81a316a410787de80a749e4a3f85390375001e0c081ba800b10d42198e6880030014029849300ea17a49a9800100f20d241a78007268a4a2420484b309621394757831502c23a2c0248de2800f0704002805329ce16fc249800726a6000403c951b0fc61cd439b841901a23c840698df506065482069cb6f0e361024a928f2481a31064019869504262e2c5c4876510cd014e00387e3000200149a980530d2a54a493b88710fd63b841098f0101a5014e78a8ef1006616ac20c86cb075d001e002935300021f8c0688f690066169c0038ef51e32082c2e486a12765001e06881c10e721cec00283a3000e3de42f0859f0b7e3df49a98f690e3602249e28f36800f034400293531ed2169c3f187350e6e0704328868b0b86014c77a94e70b7e3df43948f5d000e1aac9f48b7917562ea443893b5171e139432c405381a200149a98f690b4e00043f1805310aa3c62068c0d1000a4d4c1d180012a361f8c39c81c103b616f4353826b28f2539c2f0841b1c6a38f471283e71c41))) (q (ReplayFast.packedGroup 6 0x25e638286ff0b3d018e10d806292ef086c94780638502495c031825092eb1374a8a49738aca1d5a4b7c38112d33d7c0d2496586e61d224b0c7cd25a925762b085390eb62544950488d8a5a0454446495982723b1a126c247049a0d5a3c2c5d90d7e167a054c23501511de64ac878516d21de45b547858f0a1df45d449599baa2e924aad3c7084d253647e876d0eee2eac5d483950ac215f429c92a112a20de44a689f492a3177c93c86090251253647e86f116664b645ce857d0e020e542b092a1129a0d744a88b45051e0e8440f87cd036e53ac54b49518bbe14e447e8673112606dc0948a9706e62d4c0868951013a02945c3863d084d2546a7f8186929b0e040db8a96929301bc1e649478c1217842cf49438e264fac38640958c16025420a4005800a3e1249bc005295524b600289ee92530014a634925800a392248fc0051bad246e0029420922b0014a06490d800a389a480c0051f0d224e002889281c3001407048f3800a374a06ac00501a9235e0028dee911f001444748b7800a51ea215c0050855064e00281928e2b001438a42f3800a0bca459c00528f12076002881c905f0014a5e47eb800a52da3efc00529911e8e00294b48f130014948471b800a51d2378c00528c11b56002930e8d8b00149694129800a04a22cfc0050b3d00a600280288d0f4a9c2c5841481eb0f849f180f48c9319248628435243d19262198439217903e607c93be8b2b1774744458f8002083c1048ec08b0f000410782131bd115ae9de88208a33083c1008ef0805b00b4362450f840208346f6448980023b8476282031be111de23b848918da194c63744898cbe195c6e344779b3e317432a8d9a885b16043864189821e0622036c0050722086c155924b01c605fc88b92b5005201b499c43a786da029492f43a586960cf416e423d839608f2132c00501625232056c005016602b20f7c26503dd0e8e14c829f17e9005675d801480c700142de8714804f004499440238ed61e0c68c401d8832106c83140159a5213346984005800a06dc3c44005800a1c6c1d386490ae615c423b4005800a005400e84e30d0e0e9a00ec6490f1100560118015003a15cc2b880630e6a4944216850f0fbd008e3248015874e06ec2b58014800b146400286d5074d0056417858e800b146424485950b0e0e9432485730ae211dc00a92510e6a1bc400280e90d5a235c212864c800b122400240158c9215cc2b88477004e00540dc81270a321a0c1d1801d00461e8c216850f134222dc4598997021e1faca348e471d02030c2d88e1691671d9c4cf47a3804e005409383a312a222cc4a6810f121a10cc7404477891211da28cc4890a321e2432485730ae211de54884768f131c6c1d34519804e00543d18649037215cc2b8812711e614643c48901021e1dbc4d445198746243448a92510a323a0248ac3a31d0614662198518921b122448648f3804e0054093848912a222cc479810f121b3a447499250920b0e5c90b4901821e26c247dc5610ead23e641384ec91e725744b2865312991c6e36a871a91df0e5495048eb81720942468c3691de51e8e3d183a6919b462c7ec820d23bd22fe1c7847a8fff1bd491647b3a84a22fc107820123811e8e3bf876b1399107e1a988ee800b001424483a3083e3d3a287c48907463d6a244c7a3074e06e424487b30f460e9c28787eb0a6e185402f847700c71ffc03148b5841a08041078fbe8f6722d445987a3074e12244688671123e25340db88cd25aa1f3c3e188f928d225846f987b291a322d44b2876111a2258245ac8b511a21ffa46bc6490ae603a400e804b24a20d041a9800104a123463d183a70c9215c42b98489003a0054011873528d24944061804a916b22d424487a3074e51a4324857308ee017c20c87771321233e8b39175040e3eb245fd1af040a477245ac7a3074e005401180c30f6522b620d90649067106c81e47b391d619223d1c6d509111dc6095819a8d6725fca7546878f061dac4b2458f8b1e27443be89648b1f1dc4359448991e63b5c3d9858f091222fc45a8443116d163e29b850f29a611da244c8331dae1ecc34384c7004e0074244858f09d2139c76981570ae611dc4568443119e1e8c4c281391cdd22b64cc899711a2253409c88e88b1f1a1c76b88330912163c223844b12f9163e3438ed7106612244b4844312dd12264c6848912ea235c2c78587074614d42fc88ad08ed235e1d489a88913235c3d98027003a13a42738ed31352055c4da810f027239bc24448339dae20cc34348f9916624342e2894891e71c6c1d348eb8ac21cdc00e804b11d520ce2b9883291df000412948eb8ae64942343c6870b1e161c1d185fb08011c6e3c1871a8d0f19241d386870efe25d2474c35f2a29239e155909291bb3bcc0878efe87e70e641f9483382f620ca36ac7830da923560889512918f0e2ca8046d58daa1fac3ba8960917b04f4a8a487d821a05aa36ac6d5129120ce39b8f0a905718dca3f45158a5a1b4c92744f386ee18e43a343a78a2a22f44ac882b074e0d7c00a802700460074279887d0fd62624298818b0f8620841d0883312520a4c47c486586ee5112419c9591066145445e895910560e9c1af8015004e008c00e84f310fa1fac4c4853103161f043e694a30af2159446a847b136520ae43284f28a2b145449b895910fa) (q (ReplayFast.packedGroup 6 0x16242ff83ff119d23663be85910b12071c0e088ed117224f42ff8e0909ce2fd419388d906e20b92472c8e521da23b48fb848f08fa24ac4a748e591ca23b439390f491db16442c4859b117224f470486e491cb1c9c2c885890b3622e449e8e090dca058c89e48e18abe4a2246fcb5312ad23264b186f512a521fe43f89b1138624ba43fc963071e0e3446589c312391df6472877d036e21fa454c10d21d51df647288c907021df447b88a906be21fc47e890316ea238446f828f0742169440f88ed0f9a393c5a694eb06e62d5c47a48f7837221fe3c188f68efb23fc472887f0efa06e447b487f91ca23fc457877d11ed1ec63d8887e92830dcc375493d9c06273c4af4931837222ba0afc8cb127a252c2c8801b004a0704944895302be05144a081cb1262209c4c6894e9283447421a907c922727144a044af8f06165c2c885890b3612ba45dc8bb122616944c3423f814a08fc2e24037811600da460c8c111612dc62c88589038607042fd8b709c7b1cdc1ca925893d327a44ad877312bd380e4e7876112c5270629a8e02926f1624009801b0b3600843728937138138e62c8893e970b0dbc9f549af929e1db44d749b588c6138c25f499b872e2e4a45cc99b1172255a467c1c30382233c5c289b49c6b01242474e3180be0d5a714d46729321d5a713c6af0c121ac2712c1d31249388e07980570f0d002e02b808b0015388615894969c330f8ca264e178a1a142c96d8e6d251914be297840d09fd385629f8e0c9c230de4a704e0d8b6e16d43a24e098ac214d42ff8e0389d215d2261c2d50985056e008800d02b537f602191a285ef0c0417b81029bf705f438d9116975b1dcc5b4477987221de410d83f3298225dc4a6c94d16da1ddc5d6494d8ec21db45b54779872253044bb8dfb0ef21e045d447799bf61dec4a687789bf72da43b98b6a92ef0e4410d828103e61cd41bb89770e3605f4997497786ee1cd41c8821b222e4aec4bb4df9a1f205847ea4df787220d2c15989929beb1554a41424d800209324c6c387131906262968188874f14c41d34515822a1452148c2911e3537ce00092c28f0b071c3c24a378d4a49924bec56712f926561cc899481f3011407c41d18b66074246bc55d297d10861a288d6883f261451b4095884202521a0c341083d37be0008ec09bd300046f44ded80023b526f1c0011d8937761b4933e857b0d8c15e41e7837e079a6ebc5b921b51f860be87e09bab071c9b64dd386ea4fc26aac3711e990d361a68e9a9aa70e1c9e14d4b80023ad2483c001120d35261bb8e5891af0d4c46b4d458aca4b24111897898df15944bc875a98bb0acc3604c5588ce122a629c37111852dd61bb8b74987f02f47314bf5929e257c2c481c30b3607041ff86e50d9a21525c9c73527352e1e1cc835691d70dd44754037806e4b8c9744b85838607045c1c8cf040208347dc4b798ed2258a5bac63929b5263e0e181c5131d0f6e1bb83da96e7494c0c64b71864a51525b7c699208d24be1c1837f125d23f63c088fc967f0e4418d48c58eda23124e5c76d0f02272a4dbc35f0a62062a4c7c399167d22be46c898f115e26dc4e0c589002600942cd81c1024e388a457c98f11b2162400980250b361b9c092923f136622ba4dbcb6f139d26aea4a8574931f23644e78939a5b20c92495c777135503d621a80f491b31ddc46c48af915e440246cc8d9127226dc46089c1021a21cc5b8491788ba223246cc9b7139e230448b836f12662364495898f13931f043e694ea931f263c298835f038a07046fd818c9257245c1b781c5038202f41284917939e245c4e489b711820d7c4f489a512560dfc5b949c9853a0a3c4e489a512552dce1d0881f0f9a53ac5b8c1b711b1273e3b68777139d2dbe29a84e324b5269e14783a0926705ec499498d826e26324c0c35f0b4a0e8441087c31dee269c727898096af16242cd89ad0dd52d4e489828f124d27163c1876d13892d362a1936096970a3c2d24b3f8ce20a0a548c55f09c615d24d6c4e31359268e3c189a293e704dc4ba49ef89aa21ca4e1c1c3038a0e5c4e149e98eee1e044e448c18eee23024e0c4d5136d24ce39b839b24b122e63c18777138122be45788b9126527463c18b38939b3ae494b494192ae1dac4b144ad8a8e12b2469c94111a6249c09b828f2261271e352917e8b1f1a0435645198386070428c8f151d8a08147704519838607042c785191da926ce4d989390da626aa4d9c6cf0d9a24ca42ac855136646ec1018fd09387037c14049bfa2d608248ce4971a316477c1179054915700940098125038625c40e588ab20ea43ac871813f21ed25c60e181c1211645d48c290d922ce40948c3843504c601644b849bd919e26d67e28203235d26ce10682011f8522e608688b88dfb1bf492149b187020e0c46d48bd899a22f24d6c5350cb122be0878111115d26a61f683d71f3d242629c93f70c6e51ca455c909021a22aa481c76d0f06240c47b89a58ac2528a4d0c5510aba156c6d2499f8eda24624cec3390621266e3c1877512bd184e313899b254214042869279067a184a4cdc339068a49e428286129333223c96049978e0a25ca4cac6710ebd264e14387150501264613c8eca931b132c78249898eee33224b0c9610f81088e111940e930b06e467989838f0633224bfc5b7250125f62358149097d) (ReplayFast.packedGroup 6 0x2cfa579c10d1ccd293e274840293d31db46e34185830a07d406a42398fe20d6c1bf821904724ef24e7c63f0c5e05524e5c7831a65271669b86f71989270e6e386f719e126fe3b98d3286130c2435f91aa93734b5468e49b58c3618745f849b389d2353a4d8c739257526be2cb832293470e1c09b899f821e540a4ccc4010bca24fa4c7c5330e65261e31d842693030e1492149799652250a4bbc55b1b310ace92b825100c60acc126425f8f9e1f443c7881104bd258e1bb871a92bf07944aec293235d256e73d92d692af0c9c18b49538bbe1cd42759511055648da0ecc1d923ae38d24a8c53d04ca506a49ac5e51269253e3be87a30975252e2b284630a7e1cd43a292790dba0ce419f87eb29864a824a3c5d90d5d24f62db86b0927717dc35849378a7e07043a24935a5120f4c03782f4926714fc3a48745067618f431685970f924c442cd4931860e19c43838701061a1ab2497c3950e021d7a495c4691bc924a615388128c2719a4309490191e2118c2b482f5120212fa493c0df05e903fe07f8322923b0dd405c819a9237159c25781b09233087c10e91ac922b1e243f589730732178433d49138a8e3dba486d47f0cc6189c0e0890b8cda265a481c56508c60e6c25788f103624f84480c4c509ca066247fc0db01ae00a247ec1e504b523de32f875291eb1b0ca3848ed8abe26d2472c6150d86384246fc35f24a61cca46dc347067e1c6a46cc3990e35234e29c8574919f1b4c44648cba8b63bca464c6f9070e051428b48c590ae1f5c45f48c1872a1c6a45dcf450f063d143ba876b1a851c3e38789be9173091448340e181c206c245bd2870dc23102459c2ab258a0b92458c7331d32490a457c62d02a922460378890915714e43a64497892e4502449c2210135223e024868890ff06dc5794835906a04340888a4e906b288c0878c92905f16ec3058154839f083c0e74013802625da40ec0131bf51fae0098c6e8fbf004c6a247c9802626623d1c013128d1e2600989788efb004c4a8471b80262572036c01300d902b600980ac84cb004c132400580260012378c01312511af600986bc8d8b004c48a46c1802624322cfc0131201166e009889281c3004c07045978026223a2c8c013116d162600988b28a33004c40e44af802620ba186c0130fd50be600987de85a3004c3d141c780261e220e2c0130e35070e00986f08383004c3624129802604a20aac0130b3d00a60098028806b09340ee4025861a1d22010c33b0e861b0200dce1b0a264a32009c01b0026071c3be85910b12070c0e281c10bf61ecc1938325139612bc1b993eb0a7249e401a8da88037006c010877d01da012c009895b038e16442c481c3038a07042fd8b7905a21eca010c021038607043be8da90026256c0e28b7105f20c9c1b793eb16f10086009877d0b2216240e181c10bf61eca009c1c7002600840aa8519036e009228cc1c51226255c26f91db1e1e0b46193832506e64faa012c1c716ea004c012891d1196055448580210e2e258c4a5815f8cbe217a012c77d0f92071c5ba8013121600840e181c5131e244c29c802482ab1df43e481c716ea004c48580210386071414682d1123a14e40db80258aea03ac2af82810722057a009c76d00421f240e3802506e60de45ba877d0386004c00d81c10f06021c19383d50f660ff407680eb115624d438b893a804b1e0c01081c7004a21fc1bf8717131e249a012c783038e393c0108b750b2e16442c4801b004a166c28c8717131e24cc1688ddb117605e441a8e3d063e05544694835838e008438b8b7505a2071441389a309ba476c9f583248a3300840e38b751226246429c81b70aea157c28c40218f92071c5ba87350efa070c00981c50036070401088350f660c9c192808706e61ac44348035123e4fac1bd891309ce22bc3b68519123122be0e38b750f92070c3be81c1106a1ecc1938827064a07141b986b1006a4fac48984c700f2242c0dc88b106d223744d748358b22162441a47c98efa233c0e38b7505f2070c0e0877d1b520714193832506e64fac4cf8013038e1cd45ba877d064e0dcc0e2801b038607046d48021123e0dec19293eb104e0be43418299122606e44c088c48a330d743be829911b61acc4dc42f9838607043be8da9038e1cd42c885890026071400d80211216233c1938325104e0dcc48f8869129e4fac17c839105fa232c26e891d051a3b6c28c89130bfe139c4648953027244fa28cc77d038607047e442d18efa244c4c788df0f0651da0f6c1ed040e083484341c7927a071c45c893112be070c3be81c10f6616442c485ff1c1223b45fa894f0d9a137490741c785a21df42c885890026071400d859b038e0704010893d0e6e22e44f4898f064a0c9c96c839512364a24457891d051a242c3e4898b12590b464608519064e0b44192893d0efa070c00d81c11c7a012c0768da8918314640e1877d03821ecc2c88589117224f47048013004a24dc09545198a321df42c885890386070445c893d11821ecc46c88ed1c1226cc8f148d98efa070c0e087b311da0b8a460c325060a15f228cc77d0b12070c00981c50036166c0e381c1004223643d98edb0a3201e445c893d0ac223940438325138215f438483950dca38e448d82e5098e2304457835911ba253a472c77d0382070c19387b291b3239446c877d0b22)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x24c47bf49b1872a05e439b8f7f1cba184c1bc947f0c621f863e4866d0fc21b1418689b11d92353c1124f7f888222da7bec13d02722b32762c13d1d893de63ba8d349eeb057449e85969ee31dac69b4f6f8ada22ea553caa705322a5a5fac61317ea18c493c4f6da46e53f24c0c96d05e914be09e898082430aac090852f11c5046e7b5811a85df0e14177492d89e6184c191875d0bbe0b421f9c7370732038c10d836f07e6519406c881d038a244448f411b8e6e0dbc434821d072a0aac0bd8e3f02360b9436d86e3125a165c33688f08237048c08d859f11fe0bd27b5c73706de21a410e8395055605ec71f81d503a6165c2cf88f11c120bd27b4c21f0b2d25e62ef89789ecb0d741ad8bc29ec30d2c19e82e0847b13449ad411f86c60a6c0e5823d04760274199811e847b0a6c11e4f5f888234727aec73319013bb63c18eec9eb70d741af8a009eb34edc0774f578f0629127a9c7831a413d3e3c18bda9e9b187c69f4f2d81ba3cb27a5c0ad1dc13d263b5878317bd3d1e5538623163d3d161c893069e7b19bc55f4f3b8ed63332322c3750172495c79b864483ef07dc1424f3786ea086c05c8e8a9c870e440bc8375043602e492b8e8b1362162428c8e42823f4dbc2564119823e0464799c0d901ba00a2159c39102f20dd410d80b905664a3a793c54728fe0d3c22649138e060c3437848b38e6a05e41bc839105560d5c11090310a8e07d40f986f105a23b8436086311165071e1bc85471226036406e80e9038e066a489c37912263c9c337866b0d893c9e1c88285297607cc0e34913895a244c71086d70dba3c9c0564f2d83e60a12794c0b919253c9e0f9851905093c961b0835f13c13c863c18ae69cdb1e0c7364f1d8ed611043c18d249e37004c0748c9284e30e140f282709e33187c94e4f13826e25a2788c12f2a293be6a1787c09cff0434a8942eb85d609d24f6c63513d938be2f18e2e9ceb03bc03b81c49c83186c30f8aa8897b12f425d4abf8bea1aba55acab50ca62afa175c2eb066d22de3c18e7e8a5f0dcc45b41ed8e5e14ba01ac5bd006907360f681cc8b5312cc72042d986ca39d2165c2d90595073e2d481ce8dfb0e2437e4e3b9cde38ea1b3c35b06cd324e1bb8c928dfb04f437e406d86de01b2559c37f07022aca778c37f07060e0455f4e6986fe0e0455d4e498c260dcc22682d10a061d1c318830d0f12379248dc36106be299208ec783023a3a242208e7e851317145e9411d823a0a243b58d18889b0dcc1688748851304742208ee4823b113422492d90ada0a247248add197e047426f81370fa21efc0b5891b1cd2343a48dc10f022228ec48d8c809c9315b414492d908822b7c26f8cc125ae04dc3e887bf02d6392468d8e69921a06ea724c10f022228f4641891b9cd2198a226c39b08923e0430987eb25b218c44a58ef5089a343c2208d1a889b11342208e48889b28f477c8cc08893112468a84411a411126224844d1a191c163ba8cca8d9302e4471454f843a087c20a411da5ae32fa08bc179072a1c242b286c90e6e0aac9f5811d022e544436a85e302a636b2144c54f0aa22b7a12cc3230dfe1c143ae839b02f60ddc48d8ef11a92273c3a382890a7e18449198e3f059a0962778c91b0736184c77884f30b7e1faa787c77517b9246e1cd80b5015e03a448d4f0d8eea34b2785c775148d3c2610f87ea9e0b1dac61e4f018efe30e277ec76b14913be64948c829deb0dcc36f8746990b043c6424ef19bf60952776c77f1a293ba632a8d209dcb1dac6924ee18d8212b20f0c1e10092011c25642b7856e394a480c1510e12240276bcec10d610e960218041074a3a5276ac56525b238a22c3c5871be13b4e334815483f307e4a3385dd0d513b3636a82508ee34224855820521350a2633e84eb0511130626084bb2656118c3b84ec7a4f21d1c29f94b29d8b0e1445846038e6e180a760c5b526393af61e185d909813ade28093509d6b0d2c08186d49c8b4ddc7224eaf8aca1b22753c09929593a6e10e809a9d3301042454e459c8a19ea62ec46918b912f60ff84bc9d2f0f1403b4e9384ae3a2c3224e218296388262ec70318b91c3e3879179236608148f84e519ca247da748c58121a93a3e3578e270d01161e2c38e009d17095c2de82509d131dd468b4e838eea2ba2740c6130f120554336897286cf0d9c1b28a469cff1dd46914e7b8eea30ea646c775191939d6153810d058939be3c1877f0eea34fa736c76b0efe3502735c565294520ee281883a9cd3184c48582d09ccf4cac96e4e658f1225ca731c6e31f29398623184bb00e64d0a72dc37d06fe309a72cc5430de139562cd87de8a4b14942938a468a43149c2908a3e9ca311f48764e41896239024cdc21b1335392651d8c81125232fa723c17d1ed5391610f8256970f1cdc10d8b869c8323c40cc82f49c7b18bc9198e109c7313ac9504e3582a6052c0144e09818e36b2701d323191a1b346424dfb873618ac31a87ea9bb7140c8d04dad85560c6a0b8c70b0e0605c223fc6cd08fd0b2e00082ca8ee3140c235877081c30e5c07046878d0e14726d4c01f08d646b26a7c00f025612b26a2c63f0dd5324e31c925698df0ac45c942ef83ca0bba620c4152755303e04a851c97eb165c1834b79803200340954b758dde256a5b8c4df1b592d5e28c86ac96a71db46074b3f83ea) (ReplayFast.packedGroup 6 0xa9c115488194c2327466f810d13620a9c440492b8642382c65748818456208238ac3730efa49e438a92b88fbf220449989370dba19d43e442398f8653dc0c384f904710af615e862d0c7a39543c482c18db224aa15ec54329ca220472c86df0cea1f7a115c8070f86062c0c382c1058a13e411b822b057925de2ab897691cb18b431e8596823f047c0e588e484ef0d5c13b831a9bab18f472c422982e60d74086822891cb23941634dcd899a5452479c81f09f650ba3f7c5010361166623d8e1e85171e0430885990f0233cc1be8c1106ba0a2c58c81b314fe17142d287c122d62034638832301be1bbc17a812f248632cc41389751b6518463b68dcc8b33395c14592d90f02304458c8dbf06ba06cc26a8a7f0a6217143e18821130231c406f82f5025e09e4a8a908a8517395c20b859905161e046088cf3196636842ad92d70f9e1f343e1881f211a17144c08dbf14fe31c475f86731e4d166672b828b0702105c96c8781182236846598dbf06ba0dcc413813909aa36cc276951512b216646ec8a7f0dde4fac793861125810a2e72b819d000e0a2c15c84170e6a23cc1cc8781083e29fc846817906f251fc33187ef1b7e0d3c2dd86d71d7e375406a49a78efa1d6a479c2b90f02304463889a711e5387e6778e1f1b3123ce0ba841f274a23ca705cc6b19de30240ac8de71d4615aa145c381051614c4a8083099e86395a145ce571c160e4420b82b90e6a4b643c08a7f1b7e05e42a3837928fe198c3f784d5069e16ec36b887301aa10842cd81052582066c18480e90515459e9c7831a83c30de42a3948503c1382e72b8e0b22ce45ae14b828f1821459e1c089b1103e1f3423d8f438f023d0a8aac85d14ba2b1a7c6c6390c262194279850122aa0b443368f8ca2ab0d7c65192d50f9a207c8058b509e2f3c5c9678aeca27f33dc9eb8db6927b24f43f54f7590ca14fc15c84f3246618e47ba513d8686264e1a582af132544764c68c0290ef21dc65b51098ce20c1c4a390e38c260c1ca51850102514356206881aa07b1db460a45a1852616827c6c6a90ead29c64ee8a3514e2263453c4f7f8c2624dc0e08631207a0c32724c9a725a9242e4858e4894bb184c7bf815d0e0e2972479cc71182232cc2b58cf28de3110c68f45a186be3e32114c531014a53dc3e288090f320a9c16082290b4910ae1bb821b04a6495c1cc873701c6075421586750ce623cc28486f08a2b1684a2d85148fdf51fc3f78662929f253c4cb509b8f1224aa847c29f052e2d0a846c98d10c6422e6d98827196541f68178db2a0c72f640528a42a07b165c9aa502f88ba132c46750138e621bd422e92410ea511fe22e847e9037154c40d44eba5421d6c9a085df09d61c4c25394c4a0230dcc38d46a98bb21aa279ccf3925a91a5e5a38696891b14d4246500b86fe3f4614983a09f9315841ca857d2542164438087070cd21ac476081549f871b343a04fbf8fae07b27dac5970af9172e36c830c8797172c1e54fa7a76a0a127cac3730e9249e436f86d90a320c3435785dd05093e3e29c844c9f1b494c97e4f079e0e15aa7c4ce0d0d6138de0528e370b8915ae1bf82a70ad626024b0c9610b89254e1cd875d064605ec76888f304b2254a77ac5970ebd3aa6147815e9d0f14c4a6f4c999dce4b2a637c09501dd1d361bb863f0b6e1d325fac3271e8a0c925f6c21b072231ba2e5c5e10b960a1406e83cc91f310242ed84028fc3003407246c5883640fa27fc42f1a9e10f408e856d1d123e0424d81591f0a134456884ff11f21536192914289ff10f46a7842f1d12126c7c0811d1f0a2b44362449ba8fe18c472e85470c260de40bc8737072a3dfc5fa87e0885f10f4776843d085e1e0c51d442f9a9e10f408e943f0eba19b4744842f09360dcc35f449b8a4e3e14268849b027a09e43c18c8089371e0c65f442f9d120474a1f8d4f064624d43ae86690cda149c0b9843d0ada3bd43808f851d522174186854d09a21f143e589370f7e13b40048c99220644240b58e87025e126c17a84ff01d243b42179011046a2fb2744c43d1d113e1e149930311f93aa63c18ea89f0b1e0c6884e898f063a2235fc3230d7e1c4a3cdc13904f309e439944f789ee1e6a568c13d02722b427bfc613089a3c762c08f1c9ebb0c049e04831872a1d7c418831a9deb184c3ae83230cda29763808597061a3bd2512cc99144a044452e4c99821a043c64c4f1d8cda1f22762d37111a13aae1c386f90a2d24b649687c09d533d7451d4d4f887a008a4d8c35b074110f63c1843c934f48f44c0c35d06fe269a496c85128f910f621e84488a47009c98c4279821a09e221ec11d1e3a10f47bf8f8106461bbc3ae866d0cd215e4291892d0e261afc1b98f5f088230c451e8c831d8a3302496c4df0e02165c18689371dea3d7c2208a3d1906346c22e88ce90bb1d743368669064618e4279892d126e1adc49e86ea85130a2451e46bf8eba19a42bc8323073605ec39b86b70d7e13cc1ab82251246260221ecf1d023a15b4a1f89b11ebe13447bf86130a8e51fc41388f9089a18c433687c902b23df47548eab1a9e15342918adf15c22b3437c840d08ba217421e4d4f9a9e11044c68d1a9a9f11046604abf8d82066a4d8c11d1e3a50fc7af89b11efe3df4362c15909a215b41bc86130642450c27684f10d8a19b455f49b19362)) (q (ReplayFast.packedGroup 6 0x71e19d899c83070da44f941498306001c0e3814903c22f645048bcd178206ec81e865b17fa3024114c13d0cb907860a48bc1038e28240c18bcd1252300a0a4c1c70306001c0a48c89145231ec0f08ca903761db40ce8a2918f60df41ae8cb710ee126c61086150c6e0a3c11f888083c30d744ba88d1026e1f0c3b6882110ee260461041498292071c521810d02e6060c66382a704820d8c003832103c215e406f83971a7a1cc41c486f705763c8c0979243101e08a453042bb998e34f437b83890e620a9c3888d3123ca1bf4114880e83c3290c66382a7186e08641c292270575052612081c70306001c190856b0eda16742bf80df0da20c3c0868173072e15e41be877d1e4604bc0a4814f066a078431b87de866b0a9c19a84f9100a22c438c82d88efb0a9c38892b11b863d0440582290f791b462bc93488aff0a9c368830f051e1db463a857f0cb64baa368c37d1432260440f880d1ee629e49a4865b8c260c8c4a586310f11167651a859d0af24ab22cecb3918560a3c2d28cdf0c6e126c956456b80124d8c73c8e7d0b3a0df4153856b0cb615e487593491bba1db46db465b943224a4632459d946a33ac40981150cb5126e30983230eba177c49b4241838e06ea114c363100e523c3c741e1950608a46c541c786f2071c0f08bd9000e1db48848c1483c3071c0c1800703662f345e08bd9154a05d43b68863182a24ac48692a31806137446a41c7830607841bc80070366071c884824106f20c840d99109093616746638d531a7916762ce878a8473251c18341c783060c840f081c7093605d411c8c3716ce0a34a85449b8fca2b9211cc59d0b4208e47838b5a838f060c6448b5118422b1c59c835d1fa2071c40f4241a6ce32da0e3c7cd25aa328a0c1c49b038e290c5ec8c8916ce001c0c189311a7a0e4408a81bb1a52037c3d38d310aaa1bd426a816b025e06c428682411a2613de31b8e1a8483290c5ec81151a5214fc08681cb06c6171483185310f8e1f1497a87f310120ccc12086d12925071e24d8bd919122d9c0e58007030624c40f083270efa071c41584f68efb34f41bc85471a621bd48c7866328521df435744f79a2634a408890d903224fea24dc007030624c481e8007030624c478f83270936001c0c189310f160a642ce9349233622a224dc007030624c40f083270f16167478f41838306126c5218bd919122d9c0e58c370432001c1938115037634a41c986e11a7a0e3427b82bb02a21e9c1528e9f06211b863098f1d1efd126e0c18bd9186e001c24d8d3d16ce0a340d98ae502be347a2d0c299051e2d0a11ccc210b3a2d0a0c1c76d0fe21b841938239000e184c78e8f7f0b420c8c380830d0b2e4b640c145a197822ecc5988a0918060dfc2d0418389da060c5a894050532476a0c1c4ed0d6200242fb91631aae16740c190f88fe306ec370c007093606cc3b686e08fcb2a542ce8ac68dc331d460a86e116391f7e13284268de3290c8318531031d13de6448a43021a0e341b18d310aaa1bd468f865f0ea622943e185c5030e1e4c689416b821a13dc0b5423998ea305469e828f06fe3d9465b80070de22c744c081b31e06208454185a50472362c3c9c09d0c6e109a378c007033a06ec24d8c75182a1b8669e82739c923692051c38d04e5001e00380a31a71196e5a882a716b5134e26992308457118c301400781462f6477580070cb60dcc7bd822a8cb7028c644832716ce0a6c0e585ef0cb5197608684d510161be42a984f784f213dc3dd41158da6045497e926b2925196e8ee916322e90a2e96b895b2a261f3c38e828a8c2323442e28d78858b1c848c1400781463b74051800717b1047e26a8b70800f047c00380a315ca331c1c38137058a30dc32d8d130a860af43088d308cb7028c378461189aa26349ce8eab1a52041422d86e109210b160518ae50522347a08fc007014608ac68f81bb15ca0a4461b82bd1a62135409c855b06e604844618d29020a11740b587bb0f9a21440d18435093d001e0518bd90456028c003811f19110a2e40382d8823f2b9466381bb054e0d8c1bc88c3020a347c2ad92d712b6544c3e788070e3a0b12003c0a31912001c0518ae50456290c96c8379118604141b18d31027213540b587bd0fe2201c08f8b668457028c09dc6f11a25028e3c0861101461e04608828b1b0e04ec679822b1632037c0d982f514fe04bc2bf8caf196515fe0b9837d06ba0a9c08683230dde490c458880f102213e43e18807102a4f2c0c3430f86fa0d741d08a61104108ae6d0855b073242346df8565057a1d6c5ba8cb282771e041458d87014604ec1878b1882771e041458d87014608ac7a189ef021e04ea115c7810516361c53f8379118604144f78f42827736cc09ac7df126618b431e86d70b361f22051c781014633cc6088c7122d60dfc1ae8c9d163206cc53f898110421f0c53088d12115028e72b87811bb22c64638916b18220a2c6c381b3195e29fc4c088210f8623446d989011b7e135441187970f7e207c3fa81730ad20ba410c837f06ba26ec659810d047221f46d0822b02de028c04f812f027604d415282f510621e343c980c50dde1f94990826f26b2196c32e857f0e5937663c08c1118e23276703898094c305cc64e488194c205cc440430f81be0bd41c98f7b06460cf41878280995f0dcc7bd4c9d821a) (q (ReplayFast.packedGroup 6 0xc261c086b285d715e445d42b784e60c8a14bc53311bd09ce383870105f2109a105c38b28b107e6105908682970fa47f54149867650da09dc06b256e030204bc00f0fc1012604280830051001e00383df0091018e90f91f5245238748624049800e0ddc39a8049012e05ec09d821b120a037c1cb899b1652018c14080e3016a07142f18071139e038464c850129c904ee0038097036601241bb87351da2209c0a4863910ba13cc4328ee70a06140415b814b064a07e409d8273052e0d1412b80af095e040c0e288ff01da1ab43588e9710890a5e0bd8b93052e087425742738e2213b408f827319de4c549084297820623fc0d8413b825a4b741298255068a04ea0a5c2b710d208740a58296856f02d44874297843a0e4c28085030b3e3ad406d81b082970e4c0968255016a167c0a542738e224ac4276811f2421052e15582d7024e502c0a5831082930124003809712a63baa09dc0e90361025e0038097043606ec05c85471ba6198a04bc097037504861a28f08812f025c19280070a8e219409d81211dd6001c04b8663009251fc2a38edf0c5e3b440a488eb22620d143f58158842f0d7c46e419b8bbe05520a4c0070c72025c09b819a812f01240038149012d052e00c926282931cd4009924b01ba207209dc149211e31c41498ba2812f025c09d81ba829330dc69c829516cd04ee0038e5d1dd5025e04b81ba822f142428889a717c1025e0248a5d000e0ddc05c84ad020a045c04b81219cbe2b9204bc09713de4e741c58c3681ff00340924049800e04840248f290376324c1ed80471e36086c0bd80df072e0adc4cd40499dd601240908399000e086c1bb87350376037c2b480fe8093048400380b9095a086c47580491e6e077a090c121029230dc689813b0296290c2988c89198e052c52180070c720a9c1c2837704e634f4398810d06ca05cc97a818b03921f0410b825284e7001c31c837710ba014a09dc13b02930524739814b1452308478f800710ba3e34563425981d2095a0cdccf319be110c67341498242001c19081491cba13cc43286c30a7e09643b6913f150505260908321000e05240cd8e571cbe352429f8259800e00249b181bb04b213b408f90f883370eac0a4c149000e02e425681050a8e06cc090832106ee066c14b8e5728fe198c3178483090e070436b89ef04e615944a742978c7e1b74708427398d636fc14b81591bce33bc6358ea304d1066ea3f8007024206cc05c84ad16f24a4c71e81050a8e0c841bb8e570cc652cc09493770eae25cc2a58de7012e4a244b784972295048600381210c72066c1398c371912344c57281b310ba290c69e8d1f06ca043429887330cbe15641c687c10f8a228440487530dea1c6469882c70f4e0724074825484e71db40cd8121000e09cc8aa8cb684e70484003863906ee13cc4328ec70a7e48cc2c78f75000d066e09083ab0297397400341218276048400381491cae1e047a18cb3163229fc6a4853f20f905260d98e5e8243048409dc13b1a7104861c081211cae1e047a18d8719661f8c53f4121800e02e4256810513de0c2204bcd991b7e110c6bf4007800e05241b98e4f012e2f640038149207a2974485815f104e2f34604911d1549025e0a480070242052c689815f104e34a426e8097198e066c0d98a4306d2043ca8a81490366290c1b486f10f821fd43cc8173000e057c69e83890e6209cc06280df1a3e30dc32f821905d509ce09781490366290c1b486f10f822284003815f1a7a1bdc1c48f23072e30dc68f855911ed066e69e8cc70dee34a426e85290e621c4469884ed0aaa04f422e8f6328fa214c6318816812f05244138d29000e057c69e83730e6a06cc4348a4302e60da408786f10f96066c04b8d3083371cc49f2415f94ba057a0a5c76d0295025e3d380df1246025c31386ac82970524413835d0242001c0a581b302be4d746db8cf71506126c1478c7501be0e5c4ba812f027a3c8c6e1415f86e61d74485866d0d7d052e0a4882706ba001c0d9839314ba2a0c6c58db70b8a25d43e1812f1042260463a80df0fde3e52090c19b0242331c572814b1a7a1bdc6898149026e39dc3e787d10f861efc4088797104e171412d8d2914861374331816d16ce1b0c105872c829705241b980071216209c6988d291e2e031468f80cb186e0c1c33890e30bce0a12090c19b15ca06ec0a481211a52151c0bc800714ba34f415583730e6a08e4698815f186e0e444598f45206208840a5831b0e16244a0a5c15302963d2a0afc0070292297469e8d1f02be0a345b34239871e1bd44ac419b8292001c19a819b0eda2ec41ae88270472277458e8b091216379c4ba4239847233dc54189f31b6d08e64858a710b324dc4308419b866a09cc3b68547176205241b9800709f2209c331947f0dbe1b64186851904722c7467b8db7026e13744d08969020a066c0748f9489f32ae463a8c2b1216209c635898d18c909ce3b68149000e209c33186df0db209cc7408de71762260440f87cd10a216645698b0116122c442a986f928f90cd60dd83350292198c36f86d90eda001c0a48a5d282a0d7458e8c75174e22cc28c8299050a0e844d080c51c25126e6c585a515050cd6003814914ba1db4139c27316390aee31b86131c9e24dc19c866d0d521d620f0c53f03c1090606c94ba83c31d1436e86d716ad) (ReplayFast.packedGroup 6 0x6b60d686bb2a26330235dd513130a0a445e244ff8b3a11261b1882b09fd0d8e737856d1176045c74480bb0366144411e83110f0614f41c5847b0f9e212409c8495191a3c3c10c836308924b6c28686bb072a09cc3ad46bb991a14f40ba81590e0a0c841538f668893323470194cd27923c321e7c783079d06b6a898c22822f1e0c37987f5100251fc33185bb06f20e6439b81b302f212542b6844907be230c31681170ad6133c95f8139100e04d42cb87c90dd62de43ad86bb035a09da403c1590642450a402c77f1a551126224880186f244223face6f0de6528c280850d100213fa379c56d1176353c2b6882b0ef9117e22f86f315750f6e24383da8fe330f40658d2488571cdc1cc855901c610ac79986150c7e44f402f9246892f135424b44838e9e120a269c55309a51fbe1c893d485d70bac71d47e586d238da23fc52b08fd1f863c18f0a83b348d40ec457f870a15fa3e3c52d1db11e9e319893a872f39c41cb478f8aaa527a3c5c58521351df67368eea8da30e043684559816a15623bac55112ed1d662c58f1c8e9705f45f6423d857208f2154c2b9055110f620b843c8e2b05f46d440258e72009237ec1cb230d1bce22f8ab48c0f181c54d82352051181e8cf860723e51bc6907847d21f11b9e2dd86e68c47188c7a646df86fe2af236ec29916891b461c7838b18791b1e153946c8d7f0a1c0fa84208d6726e461a438387062c1a354c39506350a261448d0c8d031c1c17c46758bca4eea32fc29913cd1976147829313c9152620a8548893f0df456b443b981626d4606419f833e10ec24f465b8d9a28fa31cc06b224107a60f4836f057208f410d856d0c720f7ca1c8e3a8c7313fc2ce45458e6e0e64071836f017a151488b8b868a8b0dbc10d80bd0442156412b8e8b0c7200a20f4c11709fe07a42a281171ce20ae411e856d1176528c286880083ef07d46d6411783ee3a240fb82b9047a0dcc6a7865b05560e6408b90311e4e10ba32dc1f71a9e047415c823d085e3c9c9bd8f6c83ef15b471d82b9047a0dcc3a585430c5a113411081e9017639b4770867501ba07da0f4c1e9287d088611080d9082202c404d463981ba264a308c3692a290fc62c085831ba90fbe91c867687b353641f883d907dd18369da8ece8bc703b44aa45a9850a0a042eb84208b3f364c0878a6a871303b421242d19e7a0be449d8b568447010c8d241e9871213fc15c823d0712037c2b682eb06e618dc0f486df0db2146411182850d56177416843898ada0e2471d4599a66207c22acc21b06de24421c4c1b3071210ba256cfbf041508f625682a909ca097c2b681bb0ab20e2c27f847b0fa21efc6298105047915662ac84fe895b39bc25683df0b3912b67378e6d04be15b40dd83730552097c0bc85470ad6198ca3f86df0db216641ca93eb0126183425687c905ae1c522ccc495104e198c1b981590b32167621e8eec8b33230c05d82db092a15b427684df0272166480c911f045e1dfc7a745998ada137c27691348ad71dfc79044bd851a217a22fc45f0cbe195c590445f960e195458142a98f060aa422f8f5e8553117c1548f8489434a1425e445f823a0aa63c182a908be1dd47388d34855315ac22f84e5055239c42b688bb0b321e0c73888b725aa1f3c3e184a08b330dbca1c80bd13da0482250ce711e161494a00818b020a128491587750b1f111468444a189423c2a2bfc219051a521a154ce710ada22ec96c87831ce21c1426f837107161544154456b88be097c2acce710a7b1e0c74144d78d02175c358445f89ca097c22f877f1395117e3bf8f210f0611242b68e3b071639b496c8cc9104e34ac26b845f148a0f7c7a98f4f1d8a4b5222fc55106e60474154c8c3026e04144b441778d8e117c37982a902ed139627287831839139627287831e0113962728e710a231e0c73d44e58f061392257c247048a109a12fc78304be12bc78044e5887a30ba257c4af04be1e0c60e815f1cf512be12f87831e09097e12f8783071a1e0c12f84af087a3202257c25f0f0612bc1cb8c8c895f097c3c18270871b1dfc64542718ed6323a130c7b3149a3b3a12fc25f0f0606cc2178261071a06cc188842e84c306cc217856d04c209c40a681b3085e12bc15bc14704ca0ada257c1b302be054426f856d0a4213b47859401116e1d7419186690cda165c25087c5109611142578d031a023424087847e895f17dc49f44a19de63c32130c1b3085e15b41308271995e38ea130c0cf036610bc2b4873702f6057c7858f0f0e0a1d741918527280219a433682710a7a098426f8a4b0e261af435b84af020a048c0c584a10f8a04bc7aa42718eba19440d98f0b0eea34b477987c10fea09c45b544af8a264df2130c56907361cdc0bd8f7704c2104420784e50b5212bc008800d016e048c3ef94190c661b6c41787891d5a19b42f544af895e128227cc92d1de5128617a849ba78223fa24bc13d0df21282243c65f1dd1120e37a89c487b7195c692425f9ede0dcc12f8d4e872f0c8c2a18b4d057618dc35b8f890dd5053606d814c871b02f41b783230eba177c722438986e6097a19ac09d084d051e0a393c082a30e6c3d38eaf0e12054470442618ad21cdc0bd8f770822103c2318e630f12240c730897d0246254212fcf7b1c9e39b20d0c175026e097c0d0826304c25222188c0bd130d)))) (q (q (ReplayFast.packedGroup 6 0x14f468b84531a860e3c25f85111a69150e3e8926f1be914f60c48d09087e348a293cd17004234ec25f84e31a5a06241d48d08897f008469d84bf0312342429385370042196469d45279a5a0ea468b44bf804226b469d4189804234ec25f84e70abe062227cc09b009112fe0108d3b097e34d42908ae90aae04e429384e91a5a117426381b91192291c665810f0afa13fc377832909f1149e0108d3b097e15840c4c1890aea008469f8d3b0a6e345c2218d22897f0cdc0c4c0211a76137c0108d3b031234b425f89ad1a69149628c828788420a1a25fc4bf1a860e3c288cd230ab6135409c847b0dea1f443ea926f114e37d4219875289a306e45234189804212fc6a181891a7608e469a855f09ce15d225fc021031234ec2b081b9134a291c2ba89c11876139c696838b1a6a043c27f41898042348c69d85370a7614d468b8a471a5a148457481891a6a13446a189a51876043c1c5851083130084691852115d2156c69d85351a5a14ec523810f0312350c4d292d91876332c1c584dd1e2506260108d3b0a76291c29a8d2d0a6e345c25f87c10836062225fc0210a422ba41c78d3b09ce348c2ad85010a061f344508e7725aa25ec94b8ccb1876031409783911e7a12fc37787030ea6194435782870bee1082290c021036e34ea28ac7d50aba3cd2288c0211a7614d469684ff8aae04e4266896889e700840dc8d3a89d704e46fa44e58b6a4f32268c0211a76134426fc1b715d1134622e85550e6205d41c784310fae11ea267cae90ec62b9a265c7390e760552260c35f061112b66b88d0d0ef635ca24fcadd0ef62bea245c35f24a63bda243c399035d111619c8e4c888325c41188235204910be010842e887b1db46e4442f800e22ea211c23d161d052e1f6814a878b00845ec922719110e5e1cb8b990d9e2d3a1cbc6cd0da62d521c6c0210eee31ca1bcc0210eee2c6a15ec77705790d9e3bb87730ec23502198c3310eee2eb219bc3370ed21db469f43379a861e046e8433197521e045b543178042331c4318ae4857b1db465d42b38ef61d9c59042a98ec22baa138c61d0c362f4212fc4cb08fd07a624381e8847b1dbc58541e99872194c61841cb8702127a0e4c3810dbd046648e8119056506b60ba84ac833f177418b41718a02142c447848a823b0d6c926402381d6000a010c7830ada008c45d877d039639c44158b4d04e23bf436191d50f8a202416c811d00423cea08ec0230ada1df445d851503950086011856d0efa22ec0e5882b1dfa39c413880211ee23b945a686c30a8618dc3e4800909be48cc2228e21111a535c22d8eb70846109c20880b704ca012471a83c5098a10142fb817080471e0c2b680231c76008408e81ad033e0e3415e82a8835b0084011811d25b206b40e4856b0aa21dfc26f8f571cfe260a0e4c1ad0ada008c71d819f0a860ae4010811d25b215940bd832307360c840e4894b0012137c33190f909d612d449341c98c7a18b43c441ad833e15b40118e3b07be0ae4010811d25b215940d9837928fe02ec2b588c30c7a18b42a88105122a1e243f584c10732131c0d6419f8046167208ec77f1a65008e3c180210392067c0118e6b1216097c2728c8315824b543e787c3023a0aec1ef882b0c6e2ee4510852109e5008e6438e710045072601081c90c2607a408e8e4f169a18dc19c893c83d3047415d83971056349c5718a4125fa24a43e08cc50f9a24c435941c9857200847bc8e6b25b2144438282a7070a072c0f4852506ce1f840b992f523aa07243e28799187e202478782d904321b0c70183371f961cbc2c788b683d3072c0108f7925b21c142b281b30a7a15444ad86ef0eb60ce4461856f020a544a0e5c0210239067e27f8f791cd60aa209ac2992996072c19887e4823b0474011c43d1a2100862b680230efa1dfc010802303d21e0c645411786da1cbc09c817308ba043c77995030f821f34428881b033e068a010c23d0046045c3bf856d1c7616747ab842f130604d47a9856d1c760e6426784411dda150c26889170d861d143a4863d11ca4b043ad859b0a160082268c7831009119e2218ade885f149c217423d8efe1e0c11e442f89a2151a11ec23d0de6008c08b856d1916291461c84d1085e149c463854715ce33243be817b0a86008c08b8a450ad20c8c3ae814d0e0e23948178745100a07043ef846729891fd619d94f28de7008c73743cf931233e2186c6d70619008e08b86f3004639c421740238f061bcc1e78117004610bc28ac53f0c6e1d1428a94d7247207042fa86b08ed7198c6424515888a3b92279c33529ed029637a86f91999008e37983cf022e125401185430c6e1d143618ebb0f923bf422e80a480471bcc1e78117092a3aec3e4845d1dfa008c7a484f30d86029644682708047045c1e78efd0f92008c052876b0a2a323a3e4c76b1a5d1bce2b683cf117508ee0e4930d04751aee9dd80ee8cc704340888a3e89ff1e0c646444985f21ab21e7c3cf022e51021e7c783022e13fc1e78449085d0f3e08b84ff0a4e133c29e842f0af21d7412f8669116e151c2228705079e1e9c4d74547827a09e227fc9d7085e0e5c3f044499ce20e5c15d8ac1205e2b821b1c9350645045e224856d0efa0d8c7c08117047a1124a3f866306f2151c24a856d09fe02ec461856b257e134409c8807072a23943ad850d0849) (q (ReplayFast.packedGroup 6 0x110c67f435186a22462209c7691a31026e10e80af0136104c74947df948a09a453d47539a2a1d4c4a884c712d225946bd84e31b02253c57d87df10e525964b487531dee1f043e6896f1b0253ac4b2496f92d20d7c3b68d8f0ea606dc96c8afb13e633824b4ca6303721d4a4a8c9510eda363a4b2c1b715f525463a989511af614d492d4951929e2bec4a8875325b206e46708a6312a70d7c4f949519b0209a439d894f15f627bc3efc7770fbe36324a7c1b70ea5252e1af8af2928f15841a2821b043e38e40d7473b84d2107c39d89470eda36ea4a3c47f127b043c4f7473b84d211fc1c0835f13de043c09c810d0eee018c6dc9011072a0e646768c670df23e1c5cb447f883e1cec0db8b0b13be1354436876d1dee043c2708b21205e1f141ca80631096404423f8b1e8e770604134c269083f001c71d42698e7609a420f893d0372277a49ec863131a018c0dc8367104e29ca134c73b0372277c3b68a8704d20d9a38dc063022229ca134c3950e36258c1ac826906120a644fa473b836e06cc39d4905800e241249dc16b09ea09e249ac46308d604aa0c2c391030924ce29c89648907001c3418e3a814b120c0528d3691e706dc00386f30ef6220246ac7810ed2342a436c35f12e92146003885c900b09a44ea81b7100909a64fe88d5140a201442884e3140621b4503411d826e0474479826891ab0e043b68a0f1266281c3bb8a0d09ba23543c08a0a91ab4b644fd890b13f2280c2ad88d490db0e04402813929d61f44937876d141e24cc50284e913fe134c37786f910d924ce4028959131a1bbc436c57d13f521464fe88510eee2832428c9fd100a1c5c3b68a0e8fff16047c547df821a209c03147d7a28a43f40b08fd88f933e948a18167219d0fbe94f83ee8de3280430e8a648b3b3904550861d15f9159e7a38afa8a93282c78c8a6289c304e409e8ad4896f13543ff44b5886a114206dc32301b61d720a7c2f90fbd036e19280da81bf21743bb885281b719a43c48671019e0e6c2b380db036212dc25a83d3029e1cdc0d9800702f6037c076854908021ac42de85bb0f661674a2587e70fae13843784549911616dc2fb84272896021c007854881bf19c4067839b0ace036c0d884b507a6100ca58859c81b70e6c2b380db01be03ac3e4886d1d5a0c8c192875d0cd21e242fb859d05ce52c23e4c39b0ace037c06d886d01d6001c1928ecf12610d5e1b78357123e389405a88508b3b22042ce87c912be23da498c807125b1ddc405492ba83a4cda493c77d03ca23aa434c69b0d261a849174867a2da081c7d8485186763a822c7c0070b1e24023c7c55b0349163e3bb88008a531df496a8782892f0fb443341f787221c2c0fb41b586e61d2436188691a4234ac68a8d330a52103422e85530b1e214424b8cc911823504398878f103604e40b98ae7036a29122c7c8470f8e163a434c4e71a5634541d48d068b1f06e4522406390d2018c0db8ac88adf155c09c899e80c7163c5158c8b070221a403184c70ade32c42ab813908f61f3c3e887c30f7e49bc77b8cab09d232543b68cb902da249c63e86f907c6128a493c8690afa1bbc2698ca48adf21a42c78a2b19160d7c4d68cab12ea1db409b8cb925b231f2031cc8b124e322c2c78a2b00c632ac77b87c10f9a53ac65892d918fa15bc96b406390d214d46458063124f1db465c4063a4b621a2010c02100c5168601085a0800f0084003492380424dd207ac02101e9219e0108866922f00846f349158042392a489c0211c391156010845492230084677490f80422eca486c02118e511460108450920b00846e5490380423622480c02115011166010845888af008422b48ff804231ea47bc02119a123ae0108cc6918b008467a48b780422c22459c0211a5122a60108db4914f008469848a580423702450c02115c9223e0108d3a911b008468948818042341243dc0211a7121de0108c8890d30084659485f804232d242ec0211825215e0108bf290a700845ec483180422e6a40bc02116a120560108b4290270084598480f80422d6a405c02116cd201e0108ba4900b008450448018042290a3f2c02114a51f860108a288faf00845ca47c980422dda227c021089d1e660108da28f07008468f477f804231aa3bec021186d1d4e0108d868e77008453f470580422c6a379c0211ac91b7e0108dce8c3700846b3459d8042311a2c7c021037232ca2b7c55b194915b671d949d066d01ce0398065080915ae2b5820f042237c22b5ce01041a3c522a8d0e5225a058c8e8453d9b621dbc69345278ae21472266c4cd11b9144626f85108a43002471084ee89a31db426843678eee1e04542433786ce0cda288ca4709e71d8452444df8eda1ddc54444d18eee35b225fc21b2726495a0c4c18909a20cda0c4c0211a7612fc26f8d3509c634b42798a47031223445ee83110a4d13ae007800d0ab203920c4c0211a7612fc26f8d3509c634b40c48d0909e6291c08787c50f7e21ec5b544d1804234ec0db8ae9097e137c69a84e31a5a131c96c8d231996156c1c38f13021e134226fc0211a76137c0c48d092a1a348c01081390a2234fc2ab84bf1a7613ac6a189a50a4230ec42b87d7041513ae25f84c7118a13aa288c5111a45148601084c71a76128c37786f50df2350c2be8cca8a2306242238d08897f00842908ae91a76) (ReplayFast.packedGroup 6 0x13446b6853909fa18dc4d68e71169a1ac4a59854489a31cf426846f38eda1bcc43f86448de719140db8645134a1e0457746df8eda1b7c5f589ff0c8a1db4a3487811ad51b7e32289a50dbe1e045f446df8eee19141cc8963134a1e046b446738c761ac2322c0070eee1bca30dc74f0eda1da44ff8bcf28d2341a2bcc2850d5e07d42a2ce0d0bfd14be64892fd1a8d13f66b184fd023a342c30d887f0eee27bc49e8d6d021a35744138c9689fb06e430d44fb91e6341a269c503285512fe2af89aa895b406c391901e893f04e409b8b58893706dc0034461a8d2001a215c3eb07ae4412206c41508de149a1f9cb7f17162cf45958b5f1d522a4a1dcd3e7000d057e5dd8b4b1921047651c83f30772295c3f28a390f0229544d2946914262014147840d06fa057c528890b144604740db89d882bf10341be87e50772295c51c878114aa51a440289a51426260440f880d0f9a1be442d852f13b2057c511440d8fca0ee452b8a390f022954a348805134a284c14792d914ba1b845288835001213bc26a90ec87e71db452c43b98eee28e21beccbd06fa1ddc66a437d997a23dc0db8acf06fa0ee46699469134a2f1c6128e49199d0ee63c08cbc86fb32f43b68cd686c336ec3b68d2a86b721a434e869923f10d663bb8d6886af1abc43d4333912a227440d43078e5e103440c875085b303a447142a7836e120c43d870901b5096e0d5849a83ab1ddc3be41cba8ae11120d0c63503aa1b8c9ab40e380de4f4a04dca0b00c501c639b83f30ab20e642a2842b01c63ccc94786730c8a01c404d81a1150a110c53241a187e6151421583990ab21cdc0718f33251e19cc322807106ce04663b98a44813728f4535877b14d901c6215854507e6046425681190ab21cdc1cc80e31e66086c140842b0a8a0dbc1f9809b01ee01c417a8359251e12fc04e8531034206245c881cb1b4e0d7c14f8b72834304641f98773033b1ddc69041198ab21cdc1cc80e31e66086c215854506de0fcc04d80f706b24a3c25f809d0232156c0ce81a108860fd43e087cd25ae26220d0c54504361cdc1cc842b06de0fcc2ac80e31e66026c07b8359251e12fc04e8119033a068465f855b1df20fd20d0c77b0ea5067608c855b0ab21cdc1cc80e31e66086c140842b0a8a0dbc1f9809b01ee01c417a83590312072c1af819d17123634671829f074250bc40f419d823210ac0c4855b0732086c2ac873701c63ccc2a2836f07e6026c07b8359251e12fc04e8e870f821f3422192d719f104662ac87370732038c799821b050210ac2a2836f07e6026c07b807105ea04640c48781163d04662ac87370732038c799821b050210ac2a2836f07e6026c07b807105ea127c1f9854506de10ac1cc85590e6e038c799821b0502026c07b807105ea110c4a88ae681ef20741ab40df86c20dac42940a3814621dc1af87e081470d6c1b28800805b001c447802d0e0a21ec05181b31202037c3b686de81bf0d7c46288a5027a0df419185790dde24347c38806814700b4382887b01b622ea047d37305b100b643d80df000e22ec00388c5026e06241be80a304ba0fcca518e6b060e046442e854b114a1bbc3cc829925ae13549ce88c905e21f4c3e884fd08c20ccc3df881124de05b412d84a309a600bc1dc80f7005a032404740a3800e06244868799100e0a4c05140df800e0624462837d033a21ec42f82a706b60c846a988630dbe22947358565121a04740d0828f09f6037c4ad81bb01721bbc38f89730eb63cc4445844490f724143bb887a941b4b64453498787d6261a4c1c98315a23372216c5850859282e36786d31b71035626580d4941316d43564a079bde378c1038de8936304340878cac922b14e400347f9804e021a220c441212d11f68ee91d901ea42921acc39128b90afe23e82bf045e168a196c39122cd04661c094a31cd60c1c28088a50dde0c244ac832b06be0d7445482f11202217408c88c481470e0448680cb25aa39243e987cd10ba1fdc40f89b1267a217c196835906be028c3fc826f12021b7c328891502f202e496093eb13da3da2502c62b1659280e20d8889282211624dac735136928063b48a488ed7410c80681632029198e3b5866314411c6e031810d0e351bde51986f714ed27fe2688d090ec2342a4feccd314aa341c6ac837d091527ee19287b2804b1d2493c80251a8922be31e88ae93f30fa41f5920a8d67157c3598ae28fe317bc33e81e921921da43f88aea93cf1da4575497186fe25c24f2c76f164527762fd88f90c0127563ab83369397340c51c85570272540a4ddc9bb171d27164d08a6a842310e47f241f983f23e648508203212107e60fc8f93040a3e420fcc21103f126ee88a8a96937323bc71449b58e6e0cda25ac3e30969269e09c8eb908f52686734835f0742207c41087cd0f863bdc5858c6725aa364a329c6530ea5267e0658a1087b7457c5f1915283d30f6c0f48d4092af0e542cb8dad12ad0b9617282ab064926761928b85064d266e1ca8ef492d30fac4b44993827229024c3c3d7229d261620d905493072b4409b8af892fb0c9416e49778836415a4b8c3811519195e39d8dae8cab0acc58f46538ca6316432b8d748ca719543298c4e92df1dcc3a9496987da0f5c7f049658ee62b9a4a8c7810eee2c7a4a7c66727b623ea1edc1e907b630f248ccd0719fa))) (q (ReplayFast.packedGroup 6 0x206404b8915022e1d34057800712c60f7c0dc946906ee1cd40748571024e445c93c862f082a1474970846f0dd6139c2538dad014226a40c6816107521a8c3a982cd0836407a1d4c3e322650b363a982cd021e0d82166c3a90ded06360c686a30ea60ea41b040af922a0ddc0bf80af043a09445c98749059a0092204c49b1032001ca34891506ee1cd41a38409013215c43a4851d25c211bc27384ab0c02045a204c49b103203940378409022e0d1c29386d9000e51a448a874d068e0f7c39a86010bf6139c2c5840c90370d8408787de8a4f001c48a81170e9a0f7c39a86eb24661ae420a85269033007c00c80e485b7144c20a810305b648ca406cfd9100343f40b3920c8fcb02d49598096881324541bb87488297052c20480a08fc343bc8709073266643ca3cdc71b0cc60a7c0f74793814218040a5444b88960282251c6a109451c2634e87088edf17bc384c6a323b91c1e34792128dbf043c69746b5951e2db411c8b628987130c34786a322fe1a2e7e782032371130e261866f8d1e1a8c8f0466b96ca1dbc5d046458f0228020e1c00728d2186c3228137027233c40e189e88c8b001ca348b1309c21db40e18b208c372b9c09c8d32814b029439d89c28af3195c695455d8da24b422a9c7530fbe14c44db818b0a8f2b9c6998329273914be7b0891e89fb1a6c20c875289a312cc08b44a38d164782235c51308d63a6c0144407a8fe13f2140d3b527760a021dbc3b70141101626a887c87b304340878bbe873343dc83a80f521f50d661ac83cc86fb193c0f7839722010d669e98efb25110bae7e9914102c243da148c6b50522409c118905c852308bc11a919484531ccc0868efe831b0f5c7e3407f80fe02820c3c40707b202820c1c1b7000e0baa0afcb49022d047620c8984822f10144b480a082170ea4050410786e22afa050c15f1102028468189ad02be34040c3811d045234241b68881020e0df44f984d0820f057c0508d0303064b6468540a182be2204268815f19fe154c0c18d0b110202841488417092a061c08e82291a1214cc2b084d5022e34040838c2d12324b541c588c70f9e272c63f88ef0f86041433485c51f6a06845e7410782be060c685888104522694a8e40a186fa057c37c84d501420d6456d40a182be061c08e82291a1214cc09e827918fe2644083810b05220db40c18d0b128a155c42d87cf0fa21f0c3df881124de17140c6816d09462f3c050805500e21e34616879f11fa0202148c15f19fa0a443e787d11022057c1148d09030e04743e1836d0a66063404e81831a1622043b98d07073213ee139857c8733057c44081831a162694616837d0df204f447e8b5c8523057c67f88810306342c14889a5036e30b496a8ada8523057ca8e8229830e04740af822919fa14c444081831a160a444138c7f0732131c2718d030a8e1e6c1be8adb0dc213ea148c15f1a0214bc1488c7e8a5f057c11488810306342c808839507360df456d898d1a06242c48c439982be22040c187171a150a460af81831a16061c08e8929205e0df496c8d028453057c44081831a161c5c0af8cff1102060c68588db0a7215840c3811d0522209c2718c7f1a0608a41be857d11de2394383883b298a24da148c15f1a02131c0c18d0b030e04741488c7f0732117468192d90a5d0e660c3811d02be0a444678c7e8523057c67f88810306342c1ef8bcf1ce240446838399073630b41488ada8a5f24a41be44fda4f600220c1c15f1102060c268c1b715b5060e0c184d106fa1d3c0af8d5309fa27fa0c1c15f110213441be8187023a34040c1861a89a31d3c4ff815f06b22b6c2ae8187023a134468181390dea08e426a816b1a0213f64138c7e89a3057c440835915b6157c26884e31a0214e40c3811d09fa21945e788d10f821f344bd852f185a032c67f452f86b2057c56d87cd12f60314440853910ca2f3c0c3811d16ba15e408a866f0cd63e3c63f44fd82be341c3a788d489a3057c469888086b3057c0db8880861f043403142bb821a4e720c3c15f037222020afc78109a20d643b6864502be061c6268d5d06fe06e4245811c830f057c3f084d10c8a1c2438b81b909de047496c835f06fa0e8441087c313fa242c36f88350b8a061c3c9852e82bf19143f084fd0e1213444d681b7037204741af83a1103e1f340af8d5f08f62bba0afc64503720474413835928d20aec370837d0dbe0c3c0af8c1e89fb191429c876d152213f23f0c4d10c8a1f840db81b9249226b43bb8af1061235823f0c7e10eee356a3f0c64503720474245870986fe1f82268c4d106b21c243bb8c4a8fc30d643228381036e2ac2384c2930eee2dea379c62b0cd21ab2268c3590eda191426894690de60df43848beb051e3132384c7170dc24b6427746f38c8a06dc1ac86df06ba0a3c55881b9023a27cc6218827135a307c4318c448dbf1914a3481b7153e06e408e835f13e62f9441389ad1776218c5f344d186b21db43228c491ad60a3c38b8be9036e06e426381c307be2bbc08e837d0ea604dc298886d04f235644138c9486b31e0432281b9023a13444d286f31aa2156c26883990c8a269436f8c9520220d6236fc4d1073219142b0875b0dde2694379810d12b627bc1be92d91abd13463b6864509a2353437983810dbe06e408e94cb16f913463b684d111aa35aa268c76d0c8a) (q (ReplayFast.packedGroup 6 0x17c40504281a54a0a021a8c35306a1036e0db80da835b156c0d6446f87d6280a236c033092d11aea4d89b881b314fc06c445f8d4a1392226c5930f1510ae48a844c884724cc0034277872209da206c5552025102626586bc87d31d8469243e38eda1ddc6c843db8eda1ddc63c43cb8eda1ddc6d543a98eee306a07fc01901fd054e1f480a081bb054c06e81f306590e6629488a086ef1684487829310250c3e04b8819024d0ab68ef869523b90a8626d80a0851704341c38137054213d414542a1811e09e438e88b084d749e44a0874480d701aca5341ab846216b413182a10ffa1fec43c867f04d503060d580c0849f16742b341c5911e22841fa81b5a6e214a203ac5e900ea23820b4c11703321aba092c5d70a7238342b884e90bf21a943a2893709025312032c0650ff1007e00f812480431da461e4011802200640434013838a3b32002c00500f2001c0dc94690042131c1ef824f002605a427188270fbe0c3c05a4169800e00841ef94690e6a0ddc48a800501da15c43a492790c5e093c009875301d606e40b48251008606d427787150f6e02840438069055906d69668915000e0fec2739325025a1f7c0da8399021e195a0b4c73506ee24540039469000a03b4010857107be1d2493c862f049e004c88b81b700f206e42a7894725c2273c1d484e702d10ea61a8821b0cfa153c3a980a109de1c5425584a70bd6019c36a8041055b10ac21f859e849f0ffc3004013800a0ddc48a80070e9203b4a348013128e0ab41284013849e001c00280eb28d219f400982cd864a1c22127c377122a001c01087490d860f7c2b8800501da445c07581b700f206e4a348735059a094410d854f128e12141e584e70c8a093c00381b907510f2e1bb8915000e00843a492790ae2001407691170e6a0f7c16682510a9e121497089cf06a251a44a3821b01d606dc0dc80a109de12ac25385eb00ce11ac020842b07531914087800728d21e043f88b62859b0ddc48a8749000a0ab6966870884ff128c38341578dbe292205ac7df0ea6018c2988eff29e9008600394690372001403c81b70e2e0f7c48a85750abe055c0b48645000e51a40dc800500f206dc38b83df06ee24543a486c30aea157c0ab816924f218fc07680eb0a1a3a6c269824f020a043c05a80210c0217eca1e90db2852020c02494b3050a2494081812f04fe14f415684b71a5d093e12784d502de1eec3de87cd10921f1c1668ae1117e34ba166c8730845093e3c081c38ed234da0b4c3611036154c3e287bf09ba05ba0abc007122a15d42af837724f218fc26983df0e2e001407681b700f206e4a348e99104e0c9c0ef82510436055c3ef875300c614c408694f50f8a1efc0e1816882af19f43374021800a03b41ef8377000e51a40028717016a01e40dc89150e6a00840978065063205640ab893f0802004c62a85e90bc2093c13f881b059a1fc435a866a859b206c156866b053e499a156c7810e7509fe0f4847708be53ac3e887bf09aa05b2127c7e1055a07a423b89ef08bd008688b822700420ed4a018069276a4f4c4cc8285049e1f8413f818d055b41e487384d9221909fe86890cd20de1a34869424f850a093c13f82ad20360f6c20d8652855b0a14156907f22764ccc89242ad8d421d4c20d84ac84ff44d4895908309b2455a127c28502c609b413f813908be2a341278aba84ff11dc5a08c6d049f17bc914402188020284215898702c627e41938325249619f401040b5816a0214021802704a20284a0186010fca086c21589870cfa058c010c18d004109263e48df902c605947ce40d98dae221a012c9dd0295001648a800502961d340039469004a176c2fd40af922a19640034025800a001ca3484030f25001648a800706ee1cd400280ef0ae249e43a486150c5e18fc04a805f090a1474970930102aa02940128e47015d00960039469000a24541bb927901de093c05a87490c2a017c2b88735012a12140dc851d01fa18fc97086eb0c5e05540129301014a092406c82dd133a19f41ef81b704fe130c33587810d6909fe48a8007036a1cec4f440d9855a0d34057c4ab1ce902962f485dd022d009631f8377002644f44be4005800a0ea416680af01ba207406c821b07be24541bb80b50ab23a2c92b862f18821d22002c005059a02bc06e881d01b2001c10d818300521d2c0528321004a056427384b304a752c40504025922a0ddc0748e8b0e92009423686ea814b02bc06e80d900521d2c00283a9059a2074003837711b2086c0c183df28d2245439a891f124a09fc129871502b20c944be82e10e220b5407482db0d1e1d4c052897685b73f6c8a3816121fd094e057874b059a036410d818307be001ca3483770b06162c31788ab04a6218416d81590bf61342002c3a9059a02bc06e881d01b2086c0c183df000e06e448a83770e6a002427589250052001407e851d082a182c45582db04a50ea62b88006804b0ddc1a182ad00490b3605780dd01b2001c1ef9469122a138c27483cb022e1d342fc858b082a15c440e891506ee1cd416640af800e02bc27184e91292245400380af06ee0ea440e81b70e6a039404c857105990ea648a81170e9a001c05784e928d217e42c583df06ee1cd400b841501d215c488b82cd890a1d220c6c45f027211da057c91506ee1d2424d8409015e039403788a30182) (ReplayFast.packedGroup 6 0x3bca159c2b313ca1952267c4cf15d514f677987c50977212c25d87c6887b1ddc21e45038f02279a25dc6c30845128e1f68ff088932e7c6c194cb18190f8e2c68581069e09aa1ecd4b3266d0eae1f1843f07950e361f6853c86f31cec5ce436398a2336c0f28b8086bb198c0048e0322010cce08e8752856f1524402861f0de109c60c4827117b618743118752851b128c3ad425f86be0d74402423b87b220120fdc41b03ed071629a85370296176c49585ff0b6a253403f81531fda07dc0e2876d021636f20e2c10b038907de1f181890ec234620e2c1890ec234ba0abc76102ad06d63b68dbc836307dc07241958a02140c98984ba831f0ddc3be8853051a202a0a8c75925821c04224414d813a071208dc6710e5e0ccc2808995125e1a0421340a38236028a0a3c3790eee0c24452411b830606ea051c3950b1e046c20f80a3037615a4003885f25b21d7419183630f3222942c586ef09aa24ec09781b101d603a4139890304be045a051c0a30b1e046c3bb88a110ee06d44c740a3883e163c299811b01461ddc43b898f0d9e1f143e58797113e4b641918741114e1bbc30a84d5032a1cb208dc41f0b1e046c0a381bb0eee0534003885d121a0a3c1bf85a50916240c15b88a8828f06ec08d858f000e500444788530efa08640a8818f028e05343ac875d06460d8c3c1858b0e0208ec0fd814f111907ee191825f022e10fc024880b03f6035c3d9938305e9097e2fb843e847716e4a8f418f914e135429988b309da043c12f86cd109a213c42583a70eb20c8c3f987cb11362234380818f0e820be404e82350476181a08dc0070b1e05cc1c6888f0e5e14cc1d588a102a23dac08d88a7187e22cc446825f108e43543c1438d800e0e342c7835f000e1ddc2e38705000e4b6445285c30611171e003837f023622a424585c3852624c2287c1751e711226503850f091116b61fd83f928a9168619c938c8b3b10cc21a90b88a7314e4446458b8cd226ba047c8770d9e023a2c1c69b08d9159e2e684330d260ed210dc39104363bba1bec00906f915666668761199514fe1eb8fe88a7b0f5c7f343e78b96108a1decfb50cd223ba18bc31710ed0d5e9ed8116858b346c0858d0c832f001474840fb8b6a541a073c03322f20b140738fab006645e48ba81652232059c86b80fb23020b5c18540fb80661c9c8bc40e781ce034c07580ed2112408c20d80fb06ae45dc1fe819686af016c21a8553077903ee06985b108de45dc1fe917a81cf125401140d38066054c8bc404f89a61b2a019c53d22f61a740738fab0b06034c273853d22f60d5c844804f01ea45dc2d38033276a3eac2c1853d22f6459476d85c901f50ed62ac83be86af159c29e846f22f503ee22c80fb10e9065e34e917a81cf14f48bd858301a6139c00180e72046064634e846e81a7034c29e917b032221c493b88890acd06460698191076a45dc29e917b0b4e160c0cb91830962038c9d8917f0b8611620cbc53d0e3e45ea069c1910b060ed48bb83fb1f5600cc29e917b0b4e378c761908907ce034c20b84190f3e001c077917d24ee0ec423884ed012a065c25541918b060ed48bb83fb1f5614f48bd8edb014a41c48ba827b22320d5c07781830376064429f4357818e4ec41ab43b58a7a0ed408b80230a7a0ed408b849522f6162c844805b0fba4a0a2c5c583092a14f48bd85c701ce408c44487dd1052018497691650776031c219917e8b0714f41f5917a8a7b150c7d583ff0a7a0f5c8bb456781d2408a2a9d2f308a1150e2a9853d22ee150c2da917d0d3211b22a1c3dd25de17ec8bf85c108661a3c2a14559906e210422745538a7a45dc341846d0aa645f42e689c68aab06447f745538d060f74236917d0d4a45fc2198543889e4bcc0a1453d87f22f8c29e453f82c2435a29ec3ed1f5514e615187770a7200144814539836e1ddc3c0875328d22bf43b68d91134a315c0dc891b1ae64b543e6881f20162e22151c8570372215c3c087531eb620143b6877717f22fdc4d2849b15422acc29c82a317de27bc4f98bf125b22f2229cc857135a209c5f882bb1779149e21c84330a86235a27acbdb0eda3062128c2ab06de445c10d855921be0e4401a8250835b04e40d644eb82b2009c98d88e689cb05040ed927e84bf043c12f40fda86203f417044db82a63f5207ec0fd1bc90a86150807f11b913462738684866b08f4585878115c108f619a8b0f09a22a8c11e8ae089a3136c570433595c20cd455188b728d2134226dc3350eda2c3a19ac8b7037226944ed8ab706fe0a3c26885a515ee39c431b8ac5066a252a268c777161908f645b84d128d208f2268c7671619132e241802c89871ddc450436b86da0dac40244b786ba0c220d4c8530efa22cc4508783114e1b34295817507161dd4065813908ba06a418387cf111a21247a888c2895b1d840c4419b8d6e066a222c34526761112251c9792541125e6d589a518c112061eb81532441072e1a28339039511de8f491cb0402464a1eac1530e1d02061ea808088b30f542f9445187aa114222bc3d508b1113e1ea845687630f541d843ad87aa0eb21d7c3d5075d0f061ea83c0877f0f541df43bb87aa0eea1dec3d50779111e1ea844e8143111c050443f887e02821f6c3ed01410fae1f580a087c30f8405043dd87ba02821ebc3d701410fde1fb80a086a7))))) (q (q (q (ReplayFast.packedGroup 6 0x2284059877d0716086404988770d9e042432887830732032c28787cf0fa61f4415288970fee1efc3a88275111a078c05d82730d522834097808f092a135409d8f588213023c450800703123abc45394130f9e225c0894093814605e400a88e302ba3b2404986ac8167028c1ca80150ce20904084887705560b644718285016635540f98f5d0051042600392d9114e19c442981890d9e0424089c75102a22232084c2b9011e228409c8557000e062406f889511361f3440481a5065e0f1416140db885e005407b808f000e22840518e430d9202e42a080bf015a24741c58105273a229c2b28eaf126a19b4502842701b503de341808f000e10bc00a87770e0a00b4051854125b222944f78105123a042206dc0b906ea0d4412b40d7811e046c47540cfa2220824874408f885e023c241887b054e044c0c180cf01ae036c07b8123064615a41cd8ead0e260abc36d8a4b02f6056c2ff84d523b608740c7824d044e08b4188920d0a72107482841238306056c26a812301d6052a0adc1130306229c488877f12be20c2091d1bf23b6482c859820904c6205207bc1130649035e089808f090621ec19281e5054e060c06d84f101ae074c042812302b6063c7e2913102c243aa06bc113090621ec06b80db09e2023c19281e5098e0a9c0d9858f0996060c12d82f5025e264408280f7031e465ca48807306b211f207bc113090621ec2b4839b064a0a9c39b817b03420c4411680ef12ce03da116c36f0736120c43d811302f6076c1228b29045a0554389866911e108b62fa866d06b503de1b780f70a5e153c24240d781ae0bd406d896c83cb044c19281e4843b023c241887b054e06cc2c7811309960b8c08281231322096c74241e5811e120c43d8113054e132c0c1875d064619a40f2943b043a10a40c78e32843b1b8c0cd41e58226060c06789fb022624b4265408f8226132c0c180070366163c29981e5015a24b4149808f11d5079610e8113063a132c0d9858f0a66060c00380ad1176033c8d7892703ca274446f88fe843b044c26581b30b1e060c40b880f102a0e1414b880a83cf513c34486b083ab1abc3d181168133154c1df40918132024493f41ad8d3a44da0d4c607003a0a8a0cfc5ff0f72067a0c0d2e70dce1ac20bbc53707fe15d4076850d24fd051e3bb8ce88257184c09441218272273208fc55b026e3ae496b411b826e2282089c42f0366028a056c1d51219027e31287b1015100560bb811b02560054089873d013e0a9c06f80a306e2047c05681a90242051a056c6710d563cb41b8817905560e54818867104821b040c089950a16140408380e9015a0bdc14241818b2e25fc2dc82e4823f027c09580a3023e13b41b882ab072a0054089873d054e476c09086710482432c27586c129d104861bb81a882371854090811b02ef027c153811309861ddc45988a7131a23aa08dc0150226037c04f82a701461ddc45088b3114e214c3c181750eea14ac22e86cd060e1d0444680bb02350486090812b06e20a9c04f8113002a1ddc0d4415da7d60dc4051412b8226027c153873d1246193c276811f0eee228445988a710ee04e4088915b0a46442a090c2a70375005604f82a7002a245c276811f02b2153200ac0a3002a04ac1138113013e0a9c1ba8e431186228445988a70f061df429c845d03590056051809f09da04ac089873d054e390c09088a1116600543c1877d01961b3486393ff216504ae3bb81128243390c09d8e431032025c05c837502f20e540958e0f170a27b471f821d1146255a089c0070d0600b408982a7013e048405188a511521c141c089ef12b20414377815d1239044e0898121800e223a089c09f000e22941538705021321440848299100d042625b8850813f1a0c04f92d90059027e3bb8e6b04ce027c2c78371054e2284459877d0a561b3408480b913da14a408986150241044e3e888110f9e225c3a0832b25b223ac09b82ef1015042642980df013e163c73588b30d9a14ac15388a10a521f3c44b87410ea21854984888c813f1bdc13382a709860604051853306da15943bb88eb0f060e1c36687070f9e1f4c3ea87c3112e1fdc0bb83f51d961d0404e810902261854a51877d0196027c429836f13da048204fc09f046a188430c822d03ce09ba383d4a30a511bde3bb88b28243048412b42678aca528c153873d1246193c96c832123c61bdc85d81d504c6099c8e3946724311bde04b881902563cac880914902c203ac7ee42a786461a0c0d982a70b1e028c016836d0eee22cc47588bd114d1bc622b86eba8220eba36fcb2b02162cba36bcbe302a60f5c90e46d5a18201648e6435b8d560d6c43d46cb8062083404046bd9f3a0f7487b4237846e0a8a34acfad07ba4612346c73f03111a1669080cb15cd1a062da85b7077119ae47d84871bfd194e3298db88cb34d147de42a385462f4232bc3d723d919561b38a448ca71ddc695464587ae0fb47f1463f87ae11da317cae3026e3312311c6af01c6045a30fc777162917e63b68db08be728f44cf89d685cb0b9419345f18be2271469045f1934220144ef8e49143517be3bb8a6d13c2392450e45eba82e36b22e5c3ed07d63f5a2e3c7730311170e5ed8b691a5629142d2c3690541162e3b689e2880b1db4591416b8272155c26a82bb021a10140b5832f0f7a1c649d04549a6e2) (ReplayFast.packedGroup 6 0x2a40648aac81bb02247e082ed0ba63e6c026811b1f9a028c00e826301ba02a406484d683c70fb470241a987d60f5c882415387d60f5c912413387da14fa098c6af066d03361938dad0649027e2f5832481231db46cf405982360aa40c44037887a12b469b401d87960fa40c4400b82a60074005805901d62f8c04f401d82a6052c00580eb07d6430a005c05900160e1c0349169003a054c00583b100b2078c27683d5006e03b4246400b80b22f8c1cc8059001603349638153003a0f5c0488201006e185a066c153003a078c062800b0bb6175c1cc828504da192462f869307ae487a00ec153003901660058792803b00741f58059268a474202cc01d07da2f8c32c40378b6608bc01b401d890a0e641c3800b07ae47249ec85dd234617f4490803f008216dc7608427003a0a4424786df07462f42005c1530a1613ec0d480ed0a02027c02c800b078a17b41eb84830bba09ec1cd409f87ae42f202cc153035203b428080cd013e022c02c40cd87ae416204fc1a9001600ac18c4059835203b4280839902a60f1434180590af615dc2ea85cf20b2487c20d86a50dae08d404f4059835203b4280839904c60164005850b09f6054c1e2868307ae416420d84550c921a9436b82350f5a080418c8043232102a6054813102661662054c1bf0f221e343f487b503e204dc066400b835203b428083990a1613ec0a983c50d060f5c85e9059229a022c01c841b00ae002c8818041234647240df826308aa192435286d7015250b43d4400b835203b4280815307ae416420d80390a1613ec85e83c5073217b400584830bba37f499b9191057e1202005c0f3011606a407685010732142c27d8153078a06fc1318e2300161ea432480a909e106a628583c5090a06a4a7c450b884a0fbc076848529f20f12280c3c5084a13ec07781a91fe513ee1e280eb090a06a444844f18d4a1b5a1d8c3eb076113b61f5919c878b0e1c0a581c580d213420d4c3c5043a06dc05785db0bfe054c2da85b9035203b40e243c5a5b20c945f183c489d71ddc63444e98eee06d2273cd750216365a0fcd4630d0a07e2272cc390dba2ed2271c827066d136e15982d92681135e56b876115b1134e3b48d24899f371458f887303110f360ae83cc8173052c0ae80b91292045a261c005122a045c26780ef02d2130a267c0f7000a53b4267811709a34f3c35744cf922a53b408b83e3254d132e19385ca8173001407b80ef29da086405c44c387c60b9a203c915080d12fe3d9837c892f0fac1eb9222806f106c01b448d87d641821c3c153070d0e660a98398884b0684212850d036d121e08d8064890b054c1f683d71fbd120e8e88be3239106a612a81a888c746dc1018fcc88a7115c226d4110f5d02ee05d820d04023f02217c00f0d0d05fe0d0817f24a9107e4a8896515d10fbe10e8240878b0fb426d43bd9d7a49821cdc15307350ec60a991f087370f5c901439987ae479a1c3c3d707d6486a048c3d72321001e048800682ef05dc00343859366001a1bbc66b000d0dd693e800686b713ec00341c5838a001a027c04f000d0d66272800686a30ef4003434f89a2001a197d171000d0cae24b800680eb01d40034125824a001a0a0c141000d0c7e2468006863b51bc00343179f6a001a189c4d3000d0bde25f800685eb253c00342f18d66001a177c8d3000d0b66243800685873f2400342b391f6001a153c8c1000d0a9692d8006852f23b400342759382001a0d7c1af000d09ce4d2800684df114c00342679212001a12dc717000d095ea848006849b54140034241a7ee001a116c57d000d08ae93f8006843b157c003421989c6001a105c4e9000d07962738006839714d400341bb8ac2001a0dcc563000d06de2ba8006836715cc00341a58a76001a0d0c537000d065e0cb834e831f001c47786091f69060691b875682f715c40034179a7763e9a0aec9ad000d056e21985cd0131054603085d503e1053600385370bae222c91c867a828b001c29b85d707dd048e3b28006823706dc0034113a1fa042608e8a2481ef06e400340df800e157c2f385e90989036e3bb8ad681af01a49e940cb8566133a05cc3cd022d02ce93683b0815b293c003409389ba3942047c5cf0866018404c4007800e107a035cb83137900b619d87f51c5e0c4a00ac7b3264a3b3a009d18b22460c0405d400781ae03dc43b80db016610bc338809328ce035c07b80b90d06024c01686cf01ee02cc21786710126202c4938783000e035c056808f1142032c18f80db28ce005436388a7238e42742b2846303021adc04b88190eb6079c19c806b0025036e04980f711d502e600380ad063e02e440540d781b602cc2178671012603dc04788a111d61df43c188530196035c10587d30fee15fc40540db816610bc33686690ce2005404980f711d6036c0aa86db2862113437788a7011e22843be878301962bb43e88811028a23f440540db885e0054364858f016619c407b808f000e05344f640bf83b62d2435840bb9f66081c8b740b3816610ba05cc18f1d4902ce0498325002a1ab430a805f0d5e16d407b808f0376150405980b9114e08ac4b9860b0f1102e6475808f11420c5c37c82f1054a4252059c015012603dc04780b90d9202fc37981cb062e1fac45340a389ae1ab2049c42f01b603dc003818901be1cbc42980a3011e)) (q (ReplayFast.packedGroup 6 0x67e1058071033a03b410c80770062010c08d848703f607c40118471043e078c0cf94530b4507c611382910b6a07c20f1c2190236082c0ce848701da01c403b821f033e0c9c0fd8031164a003420c841b046e38b40f185b50bba1ba40f8419f833a00c4021820b00e2086403b80ed090e067c76085b50522093e08e82a2843f0c9410f41fb8432082c4138e15064e4504827819f03f500c61058071033a086403b80ed090e046c0188827064e053c70a819f07ae087e8a0904f03f7106c4c14031833a082c038821900ee03b40bd8031049e07ec3dc85ff0bae1d5c10f41fb846a0b0c1f583d703f6416a127c6351dad08d6192814e8063082c03881f1033a086403b80310b6a08d411dc3d707d647a211ac219033a082c038808700ce00c4a48802303e216d403b8231047610fc11a423b97121ddc5af423597221ddc5b04231841e18fa018c07701da1ac48cb8023006208d411b8231054610fc5ff877717a508de1eb905c846b08bc20d82a2806308d4018841d046d08d61eb904083e307ac98b88450d6107ae35786970d5906760388219041606740f581f10f7217fc2eb82b3043f07dc21f801c83e3082c0f88051043205ec038819d03d616d42db80dd071a1cfc0c48253064e0c941d594a3045a4f140f993831d8203a49e08e7483e72cd41498299176d07c6105821900e253e40ce41eb904e385419385ff0bb6094a0f1c20b0b6a1ee42ff8b471d2a0e941a280cc80ef01a403b419d86ae1aba05ccb6502722a3a038c1e30f02082c10c80b903c60cc40f5832701ee046c3ef875306be10fc19b841f0702532c0ce8c171b8a01c4184829318ed078e05c83310172062410581e3089625ba0f1c20b00fe07ac19380b9023608642638d3315ce186c0b689cd06a61eec6a081e30f9a01c4a098c3883d7082c300820b03d6172a05cc20b0c02209c05c832703d5078e10586010432131c198807f03c63f5c0f5c14f03cf01a41e641e381ee046c19388270c960cc40f18271056e093c1c089a70876112430e94cb0ea5078e300811b01ba00bc243841f22ba186c09c81678eee37120a7c3d707d64812058c0dd06ea24ac346838c80ef3fcc1e886ae8077026c00980510076037407b800907ae0fb420c8a251f3d00ee00980dd2612109c84c80b1016e25aca5084ef007638d419086bd0d2a08c411d403b80263adc0d084ef2132109c05b94a1247220ec26286010bb21ab419380770076028e2c285fe8077176430084ef02aa49741ec8e0d29463b5401d838c80ef004c75b81a109de20ec262842701d248e498492d90a421c0c051814f03e601da04dc0130c021ab40cc80ef01ee026c84c80b7268a5284193816180d60f641dc837c8137004c30086ad033203bc0d980f7064e4aa400984ef096253b424c8005068212ac327835d068e06bc1d5405187ae0fb47e3403187ae47aa017c6a323f1004e009802f07fe00c4193869b055900c601783ff01da109c19386b1066500be00981e50416131c017811b01ee1a64031871b0fbe15e4296836504f21ccc46e80510c361f143e188091042023499e86d3058e0834018408d88fe2c4a018c0310d4e1f6c365402f805e004c341846c805f1a0c009820b01ee0024193802f1f39022620c8452807701ac1cb402f883216ac01d86f08027082c0178089011a3f3404d816121e21ac41fc80128137193c8ff809b01ee380c00483670ef626c4878408d8416044c04641618416044e07b8008811b082c044864f0226058407b879b01190586044802f041603dc0f38327119a0df2089c02f03ca046c01383270fad023688986a3013502260028915005e082c19380f7080e4fd487e88cd03dd00be10580ed01ee109c19380090225004e0f18013011200ba040cb49084d00be02a802f01ba02040b08427213203a45a488cd064a0c9c1ba808d27064da411681cd086a0072046d1390d96448a009c1e300aa00bc06e808d02c2059c0f280890102046c0f591451d6644e42b38325064e1b2c10391610556004c89782cf018e4f141aa827701de091476441eb811a056401381eb23be23341038df3238507ae0469383064e4da417e822d06ea07ac8db81f70406106c07390471172465a0f5c375011a081c05d919703ee22e4419408982ce058401787a1108203740f5808922721a8c22b844f083610d480e80e9210907ae8ef86a308ae113c08e843501d242da044c0dd03ca046c0ac82e9004e1e74976867f00aa4da49c582fd011208b42e883bf03d646dc21a81f1215a097409d41eb81ba0ba404681eb091202ec1939197120e0dd4925821f01460cda0f5c7a110821e7433f936b1c321a8c851845701d220ca0b3c16702c2015401780dd241a45648f9811b26d2474c2ea820701021e7433f92ed26d60f04174933483c73f8c0f181672439078e8f58fe301ba082c0f281e320ba109c08d80f702f61f6420d9195144a058435185b906ea45443a981f706a205620f1c1e5005e47ac0b0920722a2046c074936902b243048e686d505d2098c10381eb0101037632280dd07d6128a06ec0dd0366002a06ec0dd0c024aa400b94f9043a02340f181b70956105430786ac81bb180495494f9043a176c1739443268a090421392390cce0fb42a2808902ba15540268f9b1f823ea47d085d305da00ec06e832325b20b647e68263184e) (q (ReplayFast.packedGroup 6 0x2e20f9c62301dd06960dd828d1dc637820c5c1bb06a20c9407b8093024609d413982b325421abc1a183390bea0ffc1f392811c560b7c18781db01dd024e091809303161d746fd866d0d4a24fa0c5c1bb0246024c31a835106de18ac0db81a504de096c13a82730d06062c9408789133205642fa86a50f0a0c9495082df05c20dec0ed81051fde0c3c944827113061b1409e80db273a127c31781c9852630a206dc0db159904f609e81370c3e18ba0c5c1bb0246024c31a835105661a94192818b0e561c8490a418ba4161c7c9084093837606dc0d2851f04de096c091861504ea09cc08d8093047e09cc0dd8275024609bc0db811b04b64d1c0d2851f0c2a0914a00818b0f96227c7e18189039207cc245424589ba20142f781890be6196c885830f218d08fe19a823f147e1ddc53a409384de024c11dc3350c2a09cc11d823f84ae08fc6878c3312c2346a11fc4eb047e39246b7423b84e628fc50b8a691c922012049c10504de4d1c139810f100a024c122828f047509160c48a3b13ae28f432d81750ab611d418341fb83ca4ed20d5c39703de443c87a907b1226441a091c12303760bbc1ba80128247096408d81bb0d6217dc1a883250d5a17d40fd80f704e6480413a8123010a088c99580ef00d602dc022849904920df40f281b3069a3e0c16e833f25c1048e0dd86b10bee0d4419285f503f6164c07b8273240209d434181ab02b2399c0f2878908d2048c13783fd048a10644064245848a200423682459faa3e747dc847906c506ae12c81bb0d6217dc1a883250bea07ec2c9868304ee1fac0d5817707fa09ea0d5c6b10bee17d40fd859304ee06bc3c286ad03361fac12c81bb06a20c9407b8273240209d439b80ef035609148a291310b063e92122c32513060a4403581dd048a092c20c8e3085230c941be80b9290210a44018245059506ae3418417017a077403581ab01730a444b880b884ef09640dd86b10bee0d4419286ad0bea07ec07b8273240209d439b868306860ce41a3837b0eaa09dc0f2801307fe03f407786b90366147424c8417017a07740358291035745148939131223606ac8404291893e02e419a8a8b0916274a13bc25903761ac42fb8351064a1ab407b85f504ea1a0c13782f704ee100c13dc0ed04e204744c14277a512035c7f7824884b306ec35885f706a20c9407b85f504ea09cc13d81af06460d0c19c8345061e025c40c8f2b04b209dc17b93ba84b3004c12c909284f709cc13d811b012d09ee35885f503f61bfc33a86ad0bee164c3c2819b037603dc13a827304ee004ca40811b061d09de075840284e3405c8a085b1210109b653687771479095e5ea8777180908ee3bb8a1c846f0e3c28a88be84632c8c2ad8daa83a344cc89b80f520fd02ce2d980b303a1089e4f1876713ad087e70b824084330f64738892a84231ddc20241fb8d621ab42fb8ed283e30b143b684e683cf0ce40d741e387ce0dd20cfc4e119e204dc589419d87ae43da017c69d0d3200ba0afc3eb07ae453a07ed29b01f904c6207841102aa0f2401440a18f5e49b40e840718416095a032c21d03ca06da01fc07107ba0fdc902400f8142046c01f831900862c94007801100ca3ac425984a903664b640188131043a057c4a6851d295a0dd20afc735129900fe08d806500223ac43f390dd035201e4097803f25b203dc11d802b098e0cdc35180050b3e170c0b6839d154e1eec2ad93f2807f0c6401f804321ba046c0088eb100ca109c31b92d9129a04c607994fb029d03ce1f5863e8143437408b407f86ca05aa03bc38f057501c67e983e11fad00ae0af820b00e200ac41380308057082c0af8071046a01fc0758219090e00ac079822b081e144c213807700ce4ea49be85bb01421abc97f819b05e60e446fb83150db60c9a050c17b0416057c038823501e600ac213822b0a2601fc03b806727524df42dd818f066d01de105815f00e208d411d807f0432121c03c802b01e608ac207842701ee046c263807706b6255c32085bb283204140b787bd0f8602840988ecb0f02133a098c7df053a2012050c1891d9629140508a3c80ef086403f802b01e601c4105848701d6057c11a817b00ee04c43398955004608ec118894c826319f4810832c80ef08d4477813080e301fc075820b0432121c01580f3084e057c08d817b0c0216d435283110c6e17fc3dc89550bba1d5c011828500e2007401b83b700ed01c600e894d006e0edc038407f805603cc1158513084e057c0bd82190416045c30085b50d4a0c4431b85ff0f7217743ab801d129a00dc1db807f033a3f4c6ef87a526f9057e0798219041625240f380ee81e7086410580f301da05eca7c84cb104e057c9ef93db13a9057e9ed86ae81e703cc0af802b017a03b408d82190416072c26386010d4a175c41d80dd0bfe4cdc70a838d09221cfc082818900a207cc139894d006e0a644398aa8833b00744a68037076e01fc7d78fbb04023f1a0afc02b01d205ec10580ed017a057c10c80f30c021ab431b86330bfe1ee42ee8757003a253401b83b7039a01fc10840f381da045a03bd0a70872195a038ca8b040204e48944041966e1db45934031864e053a015c20b07ae08640ce80310086008c0de80410056082c038807701da03ac2438471033e06a41f585b3217e416c8a7841b0116015c07994090765) (ReplayFast.packedGroup 6 0x541c081478eda299c15d8d84808b100c2424017828e07dc00a8017001603dc0c5819b002a4b6419282530bb612c42ff82b3035e16d42dc93cf099253b4022419b83ee051c00a818b02ba4b6407b80170016066c356866d17c60c9400885ff1e5e4914512819c8337185422f85b500be25cc73284a70c1606cc301418b83ee051c00a815f83ce002a00bc14703ee005400581e703ee051c00a800b002e06bc33381bb01ee046c71386b104e61cdc0ae87890c6a045c15181b303161c5479781a9021e17bc51d40178336046c358861500be389c00a800b072a057c11a84d1094a005c0d984150c05057e17a898302bd066e00a800f001505c635181ac828f1d4c3c0896f1a2d04fe2c69288824b16ec0cd410b8d1e1a748fd40918b0a49ca00ec0910216051c09f8125003904fe0d581471a4a042c08d8b0702e229bc1af813f0122131c6cb8777127a3bdc08788dd091636ac6cf87c500f211847388637169a079440480dd1802329c36194ae828f042c0e38e71012200540dc84ef25b20c4407b811b04da50040f7814703921ddc6ca41c98eee07220e3c091002a06e427792d902160c4407b82730236002419081f1146233046728bcb184e043c0e341f183e2289c6418ca112a62b0a0f8c1f114d20a2c19a41f19252044451e8a15100a071e14790ea82e305c4085c0f7021600740e38091002a28f40c4836d03ce07be0ae92d90236346c66089f315bd071e0d5877714da0cac0e38293172107264f98b04838f06ac195837f06be122c1d08d95103e05743e6811b1b3a504c582410b81ee071c139801508c2046c0e48d0d18620a2456f87c107161f3423d8d1d02ba042c68d41c98236005404881c903cf00ac27741c988c2097c139801502ba4b6472d81c91ade296c66c89f315e907260858a6917f62d2c62d41c788c203dc0d580911a4a35d45378c010b8a126c3e08b070f9a53ac6cf815d03ca139a0e0c531045106ae0e381c10355071e0e381b9012207940d58e710c6e2d34a5993370d61071e3a7801d122a070403281b90e9e07c20e0c1b909361db456f8d1b047234720dcc02b012106ae3a7801c824b393c31b833f0d5a049435840918016005404880af003902460d5800b002a024468e41ab81ee06ac0058015062606e46928b0714de27bc49e8105065e365a0dcc76d01ee06ac0058015147a2b7c1c78239003a0aec68d8827190506ae005801503720bbc00e41719056007209fc381070504ae234846509dd04a63b68aaa824713bc00540fd871a1c64099405984220162022c2550089030e3b08bde813746f48ec82071fa500b62eb8915000a4e7c094849b03c60ee493c947f06760ce419e833f027e026c07e81e103820494309860f00160bbc18993a302e200b40ac80c3024503f604d813f000a4e7c48a812924f20cf419c83b90bae078c340826b0d6e03f4084800b269e4fd4140812b0805048e12481030245042600984ee813704fc002939f122a04a4a3f85d703c60194057815d080e04249e8809a8213094c0768109033904fe09485d7027b078c193413b8a062b9a094c005273e0dd4094412b81da0112094c005273e1804009825b2879030e00f80458882093a00fc045003e030a091c0ed01d613e207ec91503ce49e205cc3fb07fe082c0f2868300264c9407b80eb0046002404a81ef21d643dc87d891320e9025623e820f08a6106c8294093968e466438640158126048c0dd827501ee00542fa86a5064e0acc950846b067202e404a863b0dda05dc035837c812b06ec13a809301ee00542fb83270bea048c35282b325420ce405c864f06ba11ac004811b0e9e1a0c1be80fd0366025437f87890b121814a45806b07fa03ac0958129086610e4858412ba3c242e490491c5231a0a6409f412982522214421844e8253198433285cf12b9025619c81bb06a2056404a824901da111207ec1bb002a048c352846b01260c9c2fb835104ea03dc004811b0d0601940db815907fe0fe416d82eb1f4610cc2e683b4817324540954015837609d404980f70012046c09182730276079407e822d02b20c84714801506fa11840f780b9219d03f607e8093064d03f609d8273037609d40918093023603dc357866d036603f40f28e2702524ed474681168253002400a837d03de118409490cf038e02e209dc6af0cda06ec07b8093024609d4139825b062624fc0a592d909424c9419084be81fb0f4c07e81e5080103f613981ff01260c2c1e981bb04ea03dc004811b024604ec0ac83510b2218c42dd82610355024e08d8092812b06ec1a89199168e4c5c38982b28127048c04a8273012607940dd80f70bee1e9c31a80fd00f21abc3288631098e09d40c5813d2802237209ec8050bde04f20d2c22d035e0c94a71418b81ee08ea09eca3d13d620144eb84bd142103f6357811703e6036ea7693d2812b048c30a805f037603dc04981e50e6e0d44192818b0cd219b435283e702aa0abc04a81af067203f435c80db0c4603bc0d98c0e81b707941fd80eb01da06ec1398e29064a056407b812304ea1a0c13881a5130604f436280db0272127c0e48cc4834b18ec4aa823e812b062c334866d02aa0abc09183e70d4a06ec13983511c520c9404981e502b2185402f80f704ea1a0c3aa819b034a0dbc32681b3081202540f980eb07f62554138823f8f66)))) (q (q (ReplayFast.packedGroup 6 0x50ec03993911d3a001c18d86390032041c09784c70306009c8cb803b0d461a3c01fc68b006500ee2bc87df0c2213d200cc0110002003419281170b6a50ec0748072801b038401f80110002105c006803b003207d408b8dd7286a23342c1807b01bd00ee0088001082e045c05080c72876375c466858301ce42948ec844d096900661c88ecf00d61fbc14185b90bb21082006c011001a03ec0708001082e006404d805501bd006604d806101c9003601f8011000202b402690db0b6a534400c800d020600ec02240df81be4762081c2ab248a533c1b8812681f700440008dff25de045a070c011000202b420b8fd301c23f6c2e684331f8a1a4c2238d21107a4bb439d83ba81c33f4c7e280a1018e3e5c21a805b12263f5ca1d8dd71fb23eb434d803d2151028676789f100d500fe0088001015a038401f91e11f8a02848ec403f807e3f4c04d8213041a48146eb918481c3004400080ad08060134a1d92ef00264c242db85b91bfe538c9228deb00d63fbc13e8e52809b00440008116807f03840728061009a00fc13f8d9b0e763482030c56700f601847dc404da6ca01342b340e59fb6084c1068207242646346eb91c481c310cc7ed8213040e16749098b3b2389037e0ad91e08143015420b815a8023046c20b80a102be0044341804701d61e9c339903308a6000a06ace7104ce18dc08440118142057c00080d500221002010c36d1a7d004601086ef002203dc05080d500f20004076822b081614349cb802911de037c085829f052a07a461a8c3d046e2aba010c01101ee028406a8079000203b4115840b005208b433e80df02160a7c14a802081bf00ac26385790fbe14b40b988dd06520d7c0f48d41081a34ca06ac1770c01028605083ee808f17d42fb8046814302841ff802b0c020c4410c801d002203dc263821d00f200040768b4d084e08ac51b80430b6a18a42898e650f721314097816d0f761f3406683350542089c4f040cd8da21e3a050c01100020fbc0f280ed01420794007821d084e08ac11a851325b2131419b870b115d028633986af12aa4bfc079407fa0d2406c24e905a80e70a141c886be80df06840324067a36210cc8dc40319efa18ba014c32502b2019a008c031000200a40088401064a07940c1815905a2019e07680eb059a067c13840318022020c0be8221009202141c882b1006200d4a83404386d6517c0c4403185d2004400080290802079412e841700621ecc19382b90046114c02187af105219fc34e847702a246d2021c29b014100c607681f50722088400880010052109c11582f9115e144c41780310ada06bc94f403180920ac420081e500564be494c8103022637ac018827d00061dbc04a4031872253c2008c00100520044005800f03ce08740218dfd00ce09949d484270456144c26280df25f220bc17180308087000401480f30086021c2f1821b046900a607d802901d60a142ca85dd07220a1a014c5190b360512000c06f005201cc03f80010456109c2868411081e033412083c70bd20f0c2f285e10b0206841fd85ad064a0c9c4cd82ab020e00ac26383370316190c077811b0fbe15e407284f506d23c4459f40cd80de00a421283fb03ca1aea03fc5db286a109a039c02900de01cc1fc842480e701bc014842705f20f0c0f9822b0a1a0fec120402981da01bc03980290f4e0754358407380de000405e802901da01cc0f293b503163b6c348807f064a0c9c15581230056046c07481f909ca0a142d083910bc24f4c5fa80d5206210ac2aa94490c8e06c2039c029028d011e0d08046805301bc2ed81a10052011e0aa92390c5217ea014c3f90b6a0932000c06f035603340008581078e011ca2385e100521e9437686af08461ffa014c1db045610442898615175e0c9c19281d31a960bf4a138028808f511c21381411076011c0c9841103be077401482c91172040c17e8324800301bc09881ab019a00040aa85bd084e050433c851b028e079494481ad00e612bc5fa40738b7a109c02380191d6e01cc07085bf0cf21d1c1c286ed05a606c60f284c711861e9c01787df0af250040879515099e1ddc30d41ad80de06ac066813102aa16f42138eb7028e07942df86790e8e0504208851b035a089437689430f4e19ec4ea41ad8b7a4262098c1a1026106ae0d085db0b720554098c40f2472076c11540cd819a0d642868240819b01bc1fd81e50c1901be0d5952b0002027c9a281a10016003c33381e7043a12940bf8ecf09960c9406682c905a6046c3548e21068e01bc255822301de04c405e83f1017e0cda0d5c09f02be002c0d4d0dd0cce00ac9a281a10f660c94066811b033603dc1a38349072a12ac2079519033b1abc19b83df033a042c2f885c2833b1a8c27282930b8501be173806f0361066e1c880cc813f176c173944325522f8c9a2800b01de00ac9a593370cce15542da85b900d6027c01d418b9db622d43508866830f0dd419b417d82fa0994025414781da052a091c56b0b0e00cc1098dec80ff01fc7d680e70426462203fc07f1fae083c7e2407f841a4cb201fc18703ca00fa03bc0f700fe0e040a3807701ee01fc091819b14be1ddc1458d8319ba1b840c5419b87020aec4318a2f0f02005c370826880ef03dc03b807f947601fc688407780ee062e3c0875280ef03dc00a818b1a3228ec03b8d108317) (q (ReplayFast.packedGroup 6 0xc04055c41b2075029e03f8039045e201426680b28147013c07b811b00b6082c0f283ff010a131c03c80a7002e01d4319867303ba028a03ac01900ea186a053c04f00b6079404280a5800a5244051c4530045028610b861a8117177c09e4075873e0d9c46e865280b7013c1ff80ed07f61a8c82291e9015a00e402d80eb2155016e21a805b08a215dc375405781da013c1ff83fb240a1c2482985b101d642d2027c00b010a03b4075804f07fa01d402b870920a642d420d803908a6115c8c4883f24ee1eac1d791a929dd015e03a800b009e0ff404180eb01da046c0558057215602b404586af02160a143a989bb00de028a045c3fd0115015e00580ed01d6013c055807507fa015c81d90050d46098c05380a1014a1ac427e9064814f40143579067050a4b7a052c0ed0016020c02780ab07fa01d402b903b0bc2035c0528015015e3a3c1938325129a094410093c72055022e05080d7069e005a02bc6a3001603ac02780ab00ea0ff407b841b0072114c22b883f24ee0ebc1d685af08e202ec06380c1017a022c02b80a68183030400482d7234d031e2a880c122d902ee005803924ee0eb403a804f07fa03ac07b811b010a04bc05d80a7017b430c23c9076814f1eac04594ef014e08cc4ba40ad8836411203ac0ed009e01d405580c70d3a046c056846f0ed6410c05e8723209902b600580ed01d6013c03a80ab018e1a741fe80f70236030407380df0d5e0a140568ffd206a08144dd40df801603b402780750156031c1fe80a101ae019448a9385002e106c8218729209502ae93a80aa818f01d434e800b01d603b407b811b010a026c2d380c720063fec2e4820903ae11647fa887110de02ec06092af0cfe3fdc7fc9327007a501c0e740c781361364076872b207101d634e80eb01da01d406f809b018d037e237903e818f3ffc26c903680eb002c027843701d603b40428075092641c412081b70722141448a8893002e012408e86c5056200d4063820f0ef2192c00a894c818f026c81240c1825a0b4c0388008817b12e49c440b78d3a03d2027c00b080203ac005808502ee013c20d8017122a3834002802d00ca077400184530f5e1a3c351882d23da42bc420843508a1013e005817701d603b407b811b010a030400e80b702ba013c05e80bb201e40fc351859e818303048008433201200b400b845f0832401a060c4350872417c016801708be106482e40b7803a02dc060868f16de41242da802d2799030600e8d2114d62c0c2608d9a816f007435180b71a4229ac581875329d614c484f40b7803a02dc6cd40bd801601940ca832481771e540ae92dc816f2e3414f8d1c80af015c0df8263015215dca1983ae815b11bc04d810a81574be417b93b4814b178494489390201028e09f80008133028c000405b80b60262050c06f0296035c2004099886a026204dc6a108dd025e435878109a502467629296811f10fc00e407b91961f1a035c6090249019e09d85030eda2c82030c1e7070d014e3a981c100c501365608139190d01164c989d6807f2d4c5eb4033804a00cc00a81e680771c640a940338eda016458b835f004a00cc10583351de640bc3e284bb159500ce0f380258016005402c800b002a03dc013817308c202bc177854b003a00945718a9d15d60da43988033066a3bcc22e902f0f962b042188e7115b900ce00580f7002a009c01280af15c613542308a9d122a0c4c4138ac103b20c9c37e8a8e804b0bbc2868461002a1db4012812900660cd427b882715fe2b2c09a8a98806700540578b17099a40bc03c8acb11f2078a013c58b13ad009612f84611e49004653e84b713c5001e00080910b0a001c08b81fb0049001e00080911d9e0c9c19280072682004419b86d9084500460dd892e800f001c0f2800101223b3c19283270022136c00080910b26163433b8179022d004600086b70e02108c19b4007800216140124001800e00440008044800f00440008007022d00662bc87df11d254540878546800f001c02381e7043a00fc0088001001a029417c883b04a60c9418193690989003602883ed07ae3ebc1008fba800f00fc01584c70022000420b860103ca00341938325003203dc0268489000e009c0a686150b6a4e4496080531b5a05241c98337000a0c749c3803306c21f7c01d810f09ea186c0c6829921e500ce351803280a74c040bd81a10a3a05fc0608c6e809b18040068327064a004418180a521b60beca1a83f11d6e01341168144809b1d7c19b403f809a01843008053175e019c321803f0019019e0ed85b900c218046eb8053175e077400880ef0236001c04b40618b7200ac0088001008e08643dc80fc80a71854026c427017a2d2201fc247133a0cda019c683008a045c0268601006600fc3d7882925da118ca1a85c100a63f1c0478fb680a7080c8d8806702850136a1d92ef1f9a46dc2dc82030a85009e75b80010022045c00c8007029a0034193832511de061a00cc51b01560502003c00d064a0e440088001008a0794263811709120c9c15580ad082e491c0038427169203dc0c180b701d20a142d485a1039a014c0a285b706ee107c1728855060a04140938fa301e2006401981bd0f5e00f4414882d0f0e2104064845080331a8c05d873f099d001e0068327064a0e4400884890556491c000804503ca045c05681a10b6a) (ReplayFast.packedGroup 6 0x8e0008457107e49dc21a80231fc602247d74023800201f41d6402180de000200cc39125124a2c140834b167d00360cf80188017003c0774001801e0034074802304a60c9c000837501ba109c20c80168003002c007802303ce0004300802b0d4a16d43dc85ff02661774010800512561c641c64023801a002c00086010bb60664504934a801b002c00781b301ee000430081e7005600342ed84b126964cdc2da85b91c1a008c4a6827325b20694942832502c1008e04f8000801b002c00780f7000218040f3802b00a2094c192832725b200342eb86a5266e078c058838d129a13a41cf82a10045003600581e7001e094c19292d901de000430086ad0b6a076c2ff85dd00520034002894c8003002c0f380390366003c2658117094a172c19292d9000205a435786b101de178430a81db03c6017c4a68123035252a2000c00b001e132c0f385cb064a4b6408b84b101ee00ac19b800509860b040008026807305ec005402f89d2152444140218d5a16d401086370c5239944a685ff0b1a0002010c01d001e094c356861500be16d4005817b0366046c0108ea703d61cd4313851d269a39942538325064e066c21182d5001a0122014c0e90043008400582b3001e199c5f0873702f606cc0af84a70a3a045c63786ad0c010086010801d012d009e0148bab0eda170a010c02101ee046c142800b004e019c015802917562d145998ea90b85009e010811b0d5a253431b80388043003c07780210d5e02fc04f800c8043002c015800f01ee046c14283370c020674261400f80f2013c26380030042003c2f6802f122a001424d8e0d20da057c01585ff0b8216342eb85dd132e03dc075826b050a18dc00e803900760a8c020825f0532034c01e8ef10742207c41288230f9a1fb43df821502da05bc02e80270ab639240d380c90151010668785a5147500ee001808f004100e61428048805f003c010802f0d5a175c01c8003129a0264020402f8042003c2da8039000625342ff858d003a00040174039801e008400180390b6a1a943dc82b280730084001801d2a0e00be21f8016801f00843588003005e16ec01c806102ba1bec001804f005e00e40a792cd00421abc358861500be00ec3a181fd01e618dc002806102f6046c03585bb003a003c262812b0a323a04024c43f07e5009e11e810f004d00ee001804f005e00e4030815d02f6008435886af00d616ec372812b001e1312017c0210d5e000c01793d10006125a017c003009e00bc44c804902364e2c01d4049809e000c44c814e805f0084001804f005603dc01c814f064e108c0178041811e005a01cc003038a008201ac059027200da017c0210ce6010c35886330342389c3578003009e131c03c84ef043a0e2400e8513098a177c3c482f90046016462e811f11ba13a4661402389be196c0c440218006057c07b804f0c0200ac03c8023066e008496c82cc8047000c02789b5004618040af821d122a03b401780692a561294043804b035210ba017c023000600144da8601046a053c193837508460dcc4c593c70b761b64079800110b20d52010c4c70caa194c46e835f0041008e001815f0c02008c16692d900531da43c08b6c8047013c01580f7098e01e45cb89f506622da4002825f11b9000e0768039009e0fec10581e507fe0214041804b00521a0c00a86b101d6000c11580d50ce610444a694910092000401182b5041e00d404a4003809e0ffc01486b10d06000c0f28085014a005a014c04f01ee046c01c820b03ca131c03c869d00b5000e08d808300ae03dc01c80410d3e00bc025804f041607941ff84c700f2016c00a86af005201b403a8003006e2d94520873508460dcc045871f021e0b5c0fe80ce800701e402784c703ca082c01c869f01ee016c00a806d00ea03ac35a820f00064b349e38d4b08460dec02c81890ade144203ac3351a4e0484697406d80f2013c26381e5041600e434f80f700b600541ce839f00da237401989a70bf101b600a80f709be00140f1865d100a3cf432f405b8af21f7c05080188053015c01482ab005e105c02781e507fe021426380150d5e016c2ef806b27da10b40f194810e72466401b8059020a01b42ae405b80b600e2014c039009e0fec0f283ff064a046c01480150e22016e38f897680af00e4020869f082e013c10581e5098e01e419380b900c615e408880f7016900d6192894d006e016409c81d106020bf401a805680b3046c02c405781ce1dc410280b72361010601c81910072013c1fd9041016e03ac7fe402f8072013c1fd83ff005e1ac4009804108de10648234041823a105c04d82b909fa4174020902d259a1c9483540418b4e034410783e48073013c1ff805701da016c01c8041084e1ac43a98419115900e682280ad08ae00e4229883f01ce49dc96683af0b5e47f2020c08301da012c02b804f07f607941ff808501d60c9c19282e90556028c20b80750e6a00142118373292216ec36c82a700824be418082f3030a1abc0cb92aa8083008c07580a7008208bc82d9005207610d441c40758146013c02b8327064a0aac07b811b00b6020c076804b07f6082c0f283ff010a131c03c8075002a1abc01b894d0126094497f80a7006a0bfc17e841b00fd029e01182010155024e4a68037082e0c9c15c832501ee021403c94910126010c0118201014e))) (q (ReplayFast.packedGroup 6 0xe9c00c401f800e000400681e5015e06240ae801501ee055a00dc003000200340f280af002e002c0c4836d00ca147c76587cb113e1c9c20c87408033001c000800d03ca02bc0c4801501850026000800d03ca02bc0ae80f70012193c3318e03064e4402006c00f0016000400380150026000c07b811b001a0624002801b1a6e34445eb85c50f821f3494b897b025e00c406280ef29da008c13a882700420bc400e801f02c6059400c84351f3d008e0078001000e00340c4802303c60dd42c685810bea0752011c00b000600340c4801b1a4e00140008007002a34dc0098d1117ae17143e087cd02364a5c026811516c900860078001000e00540068189003634dc00980031a22002c0028bd70b8a1f043e6897b018a03bc08d929701ee082c413804d003e043419390f88037002c0008007002a004c001813909aa006c0108d191a5e14c44138279191d008626a80130272001c3418001117e1bd44e687d1046e49bc6fa85cd00aa149c1da400d8ec2002c1b68001000e0054001873d006a00dc6e680170a66004c697816b09aa082c647899106260074082831f0d861b8c36d800d0f9e1f0c44b83f5083a1d02006c0130aae0004003801525ae068c0668ccd018a1464039400b802603dc0008007002a29241c7811b0ec206241a78a41008a22fc11c84d50dea4e743e88a3f046e145c08287970416194422d831f11ea1aba003c0f70002001c0068021004629243b98189122a019400540238ed20032010c781001b001c07b8001148a1f7c0f2800d04b60d9a006c00701ee008c3ef40078026000c00680070042009c3a98d41117e1f3c3e185c517b6001425640278042000c0068413001a008422184d28043001c24a800d037600ac00581890052009c0108d1a8053001c24a802b0016110c014402b8376003401580211a5500ae009801b000f00340098001005600cc0168d211a66156c0f2825b0312001c69589a325b23322003c007005500ce015800d0006000468881e504b6005a016c443005600340008d1d03ca096c2e3402b801a00040158d331a82019448a84ac8057000c000802d00ca057448a81890056005c1b68ef30f96227c00981750ec63cfc692855b08e607b2016c0031a22110c68e402b8ec634ba014c003002d009600980031aee01dc4138c9a801b1e04006400b8376000c0008915000a096c10583e3001600941ba842b0c120602012c00306421c24016866e8017003c00281bb000603dc477802d022e038c06d800a801b004c1c0835f00061d4c298876d004a0034031810d11be54043998dc70f8a06ec40480211b5e13743698053058e08341bc402586be004c000815d00ca245401192d90ca627cc1e740238002019448a8336801b1db41af8013001a371c09c8dcd09c636ea006c0f7023606ec010802b04b60dcc26382a70019008613a80008027004c01480210236000401281e50065004e009811b083d004e01480230236004c000803b011a07943b6825b164100ee0148021023600041a780328053008c010811b00260cd40008ae7002a009457581e50ec22b8c0c4902f000a2b0454e842306d21b0c03d40238006046c3c0846715b9008607b811b13ae00843c089de804303dc08d89d7000200542c540138002082c009825b0236009403340138236000410580250196001e000820b03960a92001c11b0002008c001800715c2082c0128012800f008c010811b00062b8c01e80070312009e1b680288007000c0108023000e06244df80030026008401e8023000e062400d87730af1004e0038001041609bc19b4003804200f40118007031214cc0098001002a009c69b813909aa006c13c8d2f191e082c01d86db00060be2013c023095a001e000806f000d006e09c84d5021e13fc1949514800f009c00080130c6e046c00780070036008c02086b50036001401e802302362b8c5eb8d27012234da020c027002618dc011811b0c36070c00d8005007a008c08d813915c22a7481783690a7a0132013c0130c5a18f4011811b004e0c5c0ac803102e21a3c351913122760c842eb842a807b008c00980f70236275c01e863d0c5a006c51f8021148208e44c68a49062e28b201ec0f7004600040c4803d002a13ca01ec0f7004604640c4403981ee137a011c039000203dc0098637002a008c26f403b80e2000201cc0230f0203dc000806f0fbd008e3c08023004e004c31b801b000201bc08d808d0af23bdc3e087cd29d627a2013c0130c6e006c31e80f7023600040dd825b098e07940c7800c8047008c0d0800100ca0d7c02c8037006a53ac6e687cf0f8613a4105821e8047068400080650f0206ec00a8241041600aa00dc0130002082c06c88af0007000c47c40138036093400081e50416004c1ba8023004e1e04015c35f023602342bc8ef30f821f34a758166804f008c126800100260dd410581e5003606241b680271a5634cc014c6cd00f5009e126800100260dd42e340238002006c126801306ea079407b87df0b8e006c12680f70002004c1ba8366803703dc00080230416109ca8383850036052c02386db0d6e03e407f82970485008e0008eb7004639c400982ee8047000421380ed013a007484c80150d06105c07b80430042093435686b10f4e175c040934b00b200dc01a894d0a22373401181a30f9e1f0c1fa81b50311) (q (ReplayFast.packedGroup 4 0x287c08281e11e7a0c3418f400380121db4003800d0002002c1a7800508e2004c1c080150006003c0124003800e00340058827000a004c00483810002005400194eb05761f3c64f946b1785003600581cb0012000400380150026000c00680110072005c03285c5139210f2006c00d0016072c0098009070200040038015000600e43b68777002e0af403287e31b9100460048001000e00543b683a8801b002c0ae80070002002400a80f709be002400180010016082c009835f002253ac4f78309002e1f3c08283130a621f0c18f94df013a0032008c0070002002400a843c801b002c36d80010012001c00a894d05260f6c79e858921bd002e005800d00120004003801501ee046c3b68a89000a0d3c4028011053227da005c0090002001c00a801300061db40058005003253ac49e87cf180e51ac6be4019800e0004005834f000a00243b68013070200540018d85001f00fca658ba0801700243b6835f001a003c0008007002a004c08d8dbd1dee24f443689f30f8210f40978cfb0f9a07940328ddb077a0074118870325aa00bc1ed80c50722002a006c7770011002e29285f7029500260098007001a0074005800103ca02bc0c4801f1d961f043e692d50006006c4c88137001201942848507002e057400a87610ab234bc61e86cd2496) (ReplayFast.packedGroup 1 0x380010016082c006801d06260d3c0028009002a004c07b876d0006201453e8e4913de)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39119 : (runProg 6 (evenMask 217) (s39119,get4 s39119 0) p39119).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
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
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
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
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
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
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [20, 60] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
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
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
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
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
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
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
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
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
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
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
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
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5919 := (m.poolC false [34] [12, 60] 1 0 (by decide))
  have Z5927 := (m.poolC false [43] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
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
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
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
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6189 := (m.poolC false [9, 27] [12] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6207 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6251 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6265 := (m.poolC false [10, 43] [12] 0 0 (by decide))
  have Z6267 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [12] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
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
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6511 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6527 := (m.poolC false [27, 58] [60] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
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
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6645 := (m.poolC false [43, 58] [12] 0 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h28 h34 h40 h60 h64 h72 h76 h80 h84 h88 h96 h98 h103 h104 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have good : Claims4 f s39119 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3550,Z6892,(R u1 Z3 1)⟩,⟨Z990,Z5093,(R Z7680 u88 88),Z990⟩,⟨(R (R Z1865 u98 98) u104 104),(R Z5487 u103 103),(R (R Z1865 u98 98) u104 104),(R (R Z1865 u98 98) u104 104)⟩,⟨(R (R Z2679 u84 84) u124 124),Z6008,(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩⟩,⟨⟨(R Z164 u8 8),Z3818,(R Z7057 u28 28),(R Z164 u8 8)⟩,⟨(R Z1195 u88 88),Z5185,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2165,(R Z5599 u96 96),Z2165,Z2165⟩,⟨(R Z2839 u103 103),Z6198,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4308 u84 84),(R Z7245 u28 28),(R u65 Z447 65)⟩,⟨Z1394,(R Z5287 u103 103),Z1394,Z1394⟩,⟨(R u109 Z2313 109),(R Z5710 u96 96),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3038,Z6444,Z3038,Z3038⟩⟩,⟨⟨Z671,Z4594,(R Z7509 u88 88),Z671⟩,⟨(R u29 Z1556 29),(R Z5383 u84 84),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2506 113),Z5803,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R u64 (R u60 Z3282 60) 64),Z6682,(R u64 (R u60 Z3282 60) 64),(R u64 (R u60 Z3282 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3615,Z6946,(R u65 Z29 65)⟩,⟨(R u93 Z1082 93),(R Z5116 u96 96),Z7779,(R u93 Z1082 93)⟩,⟨Z1960,Z5516,Z1960,Z1960⟩,⟨Z2752,Z6052,Z2752,Z2752⟩⟩,⟨⟨Z256,Z3880,Z7101,Z256⟩,⟨(R Z1224 u8 8),Z5213,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨Z2212,(R Z5625 u103 103),Z2212,Z2212⟩,⟨(R u40 Z2859 40),(R Z6250 u28 28),(R u40 Z2859 40),(R u40 Z2859 40)⟩⟩,⟨⟨Z504,Z4386,Z7314,Z504⟩,⟨(R (R (R Z1462 u76 76) u96 96) u124 124),Z5309,(R (R (R Z1462 u76 76) u96 96) u124 124),(R (R (R Z1462 u76 76) u96 96) u124 124)⟩,⟨(R u45 Z2330 45),(R (R Z5728 u96 96) u103 103),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u64 (R u60 Z3058 60) 64),(R Z6484 u88 88),(R u64 (R u60 Z3058 60) 64),(R u64 (R u60 Z3058 60) 64)⟩⟩,⟨⟨(R Z745 u16 16),(R Z4648 u103 103),Z7548,(R Z745 u16 16)⟩,⟨(R (R Z1627 u16 16) u28 28),(R Z5407 u84 84),(R (R Z1627 u16 16) u28 28),(R (R Z1627 u16 16) u28 28)⟩,⟨Z2522,(R Z5828 u103 103),Z2522,Z2522⟩,⟨Z3353,Z6759,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3691,(R Z6973 u88 88),(R u65 Z63 65)⟩,⟨Z1120,(R Z5142 u96 96),Z1120,Z1120⟩,⟨(R u40 Z2032 40),(R Z5543 u103 103),(R u40 Z2032 40),(R u40 Z2032 40)⟩,⟨Z2779,Z6092,Z2779,Z2779⟩⟩,⟨⟨Z292,Z4182,Z7140,Z292⟩,⟨(R Z1328 u28 28),(R Z5236 u96 96),(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨Z2239,(R (R Z5655 u96 96) u103 103),Z2239,Z2239⟩,⟨Z2942,Z6352,Z2942,Z2942⟩⟩,⟨⟨Z525,Z4494,(R Z7344 u28 28),Z525⟩,⟨(R u93 Z1488 93),(R Z5334 u84 84),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2362 109),(R Z5749 u96 96),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3183,(R Z6527 u28 28),Z3183,Z3183⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4702,(R Z7582 u28 28),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1789 u33 33),Z5438,(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨Z2575,Z5855,Z2575,Z2575⟩,⟨Z3451,Z6813,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3741,Z7016,(R u1 Z104 1)⟩,⟨Z1151,Z5160,Z1151,Z1151⟩,⟨(R u45 Z2096 45),(R Z5564 u103 103),(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨Z2808,Z6148,Z2808,Z2808⟩⟩,⟨⟨Z340,(R Z4258 u84 84),(R Z7215 u88 88),Z340⟩,⟨Z1356,(R Z5261 u96 96),Z1356,Z1356⟩,⟨(R u60 (R u12 Z2262 12) 60),Z5676,(R u60 (R u12 Z2262 12) 60),(R u60 (R u12 Z2262 12) 60)⟩,⟨Z2991,(R Z6404 u88 88),Z2991,Z2991⟩⟩,⟨⟨(R u12 Z567 12),(R Z4548 u96 96),Z7388,(R u12 Z567 12)⟩,⟨(R u29 Z1504 29),(R (R (R Z5365 u84 84) u96 96) u103 103),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2411 109),Z5777,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R u64 (R u60 Z3265 60) 64),Z6644,(R u64 (R u60 Z3265 60) 64),(R u64 (R u60 Z3265 60) 64)⟩⟩,⟨⟨Z934,Z5071,(R (R Z7639 u28 28) u88 88),Z934⟩,⟨(R u40 Z1824 40),Z5464,(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u113 Z2613 113),Z5962,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3496,Z6850,Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3566,Z6897,(R u1 Z12 1)⟩,⟨Z996,Z5097,(R Z7701 u28 28),Z996⟩,⟨(R (R Z1870 u98 98) u104 104),Z5494,(R (R Z1870 u98 98) u104 104),(R (R Z1870 u98 98) u104 104)⟩,⟨(R u113 Z2708 113),Z6016,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z194,Z3840,(R Z7083 u88 88),Z194⟩,⟨(R Z1199 u88 88),Z5192,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R Z2183 u98 98),(R Z5603 u96 96),(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨Z2844,Z6210,Z2844,Z2844⟩⟩,⟨⟨Z466,Z4318,Z7273,Z466⟩,⟨Z1401,Z5293,Z1401,Z1401⟩,⟨(R u109 Z2317 109),(R Z5715 u96 96),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3044,(R (R Z6452 u28 28) u88 88),Z3044,Z3044⟩⟩,⟨⟨(R Z693 u16 16),Z4604,(R Z7516 u28 28),(R Z693 u16 16)⟩,⟨(R u29 Z1566 29),(R Z5388 u84 84),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2510 113),Z5809,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3318,Z6692,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3632,Z6952,(R u65 Z34 65)⟩,⟨Z1096,Z5122,Z7819,Z1096⟩,⟨(R Z1974 u104 104),Z5526,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2763,(R Z6060 u28 28),Z2763,Z2763⟩⟩,⟨⟨(R Z270 u8 8),(R Z4126 u84 84),(R Z7111 u88 88),(R Z270 u8 8)⟩,⟨(R u29 Z1267 29),Z5220,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2219,Z5633,Z2219,Z2219⟩,⟨(R (R Z2888 u88 88) u128 128),Z6265,(R (R Z2888 u88 88) u128 128),(R (R Z2888 u88 88) u128 128)⟩⟩,⟨⟨(R Z508 u76 76),Z4404,Z7323,(R Z508 u76 76)⟩,⟨(R u29 Z1468 29),(R Z5317 u84 84),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2334 45),(R Z5733 u96 96),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u60 Z3066 60),(R Z6500 u28 28),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨Z750,Z4660,Z7555,Z750⟩,⟨(R u34 Z1723 34),(R Z5413 u84 84),(R u34 Z1723 34),(R u34 Z1723 34)⟩,⟨(R u49 Z2526 49),(R Z5834 u103 103),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3372,Z6774,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3708,(R Z6978 u88 88),(R u65 Z69 65)⟩,⟨Z1131,(R Z5147 u96 96),Z1131,Z1131⟩,⟨(R u40 Z2038 40),Z5547,(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨Z2783,Z6106,Z2783,Z2783⟩⟩,⟨⟨Z315,(R Z4190 u84 84),Z7159,Z315⟩,⟨Z1335,Z5243,Z1335,Z1335⟩,⟨Z2243,(R Z5659 u96 96),Z2243,Z2243⟩,⟨(R u60 Z2950 60),Z6365,(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨Z551,(R Z4520 u96 96),(R Z7350 u28 28),Z551⟩,⟨(R u93 Z1492 93),(R Z5339 u84 84),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2381,Z5757,Z2381,Z2381⟩,⟨(R Z3207 u128 128),Z6582,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z883,Z4714,Z7598,Z883⟩,⟨Z1811,Z5445,Z1811,Z1811⟩,⟨(R u49 Z2579 49),Z5862,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3456,(R Z6822 u88 88),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3767,Z7025,(R u65 Z118 65)⟩,⟨Z1160,(R Z5165 u103 103),Z1160,Z1160⟩,⟨(R u109 Z2121 109),Z5570,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2815,Z6156,Z2815,Z2815⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),(R Z4276 u84 84),Z7225,(R u80 (R u72 Z381 72) 80)⟩,⟨Z1360,(R Z5266 u96 96),Z1360,Z1360⟩,⟨Z2279,(R Z5685 u103 103),Z2279,Z2279⟩,⟨(R Z2995 u124 124),Z6416,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),Z4556,Z7492,(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨(R u29 Z1508 29),(R (R Z5369 u84 84) u96 96),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2424 109),Z5784,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨(R u64 (R u60 Z3269 60) 64),Z6656,(R u64 (R u60 Z3269 60) 64),(R u64 (R u60 Z3269 60) 64)⟩⟩,⟨⟨Z954,(R Z5075 u84 84),(R Z7654 u88 88),Z954⟩,⟨(R u40 (R u34 Z1829 34) 40),Z5469,(R u40 (R u34 Z1829 34) 40),(R u40 (R u34 Z1829 34) 40)⟩,⟨(R u113 Z2617 113),Z5976,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3505,Z6854,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3575,Z6910,(R u65 Z21 65)⟩,⟨Z1005,(R Z5104 u96 96),(R Z7716 u28 28),Z1005⟩,⟨(R u109 Z1906 109),Z5499,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2720 113),Z6024,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3866,Z7089,(R u65 Z221 65)⟩,⟨Z1205,(R Z5198 u84 84),Z1205,Z1205⟩,⟨(R Z2187 u98 98),Z5608,(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨(R u64 Z2849 64),Z6218,(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨(R u12 Z475 12),Z4336,Z7281,(R u12 Z475 12)⟩,⟨Z1407,Z5298,Z1407,Z1407⟩,⟨(R u109 Z2321 109),(R Z5719 u96 96),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3048 u124 124),(R Z6468 u88 88),(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨(R u80 Z708 80),Z4616,Z7532,(R u80 Z708 80)⟩,⟨(R u93 Z1590 93),(R (R Z5395 u84 84) u103 103),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2514 113),Z5816,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3325,Z6734,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3641,Z6956,(R u1 Z38 1)⟩,⟨Z1108,(R Z5130 u103 103),Z7835,Z1108⟩,⟨(R u40 Z1981 40),(R (R Z5534 u96 96) u103 103),(R u40 Z1981 40),(R u40 Z1981 40)⟩,⟨Z2771,Z6076,Z2771,Z2771⟩⟩,⟨⟨(R u72 Z277 72),(R Z4146 u96 96),(R Z7119 u28 28),(R u72 Z277 72)⟩,⟨(R u93 Z1292 93),Z5225,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2223,Z5639,Z2223,Z2223⟩,⟨(R (R (R Z2892 u88 88) u104 104) u128 128),Z6274,(R (R (R Z2892 u88 88) u104 104) u128 128),(R (R (R Z2892 u88 88) u104 104) u128 128)⟩⟩,⟨⟨(R u12 Z513 12),(R Z4426 u96 96),(R (R Z7332 u28 28) u88 88),(R u12 Z513 12)⟩,⟨(R u29 Z1474 29),(R Z5322 u84 84),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2338 45),(R Z5738 u96 96),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z6511 u28 28),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z776,Z4672,(R Z7569 u88 88),Z776⟩,⟨(R u34 (R Z1736 u33 33) 34),(R Z5423 u103 103),(R u34 (R Z1736 u33 33) 34),(R u34 (R Z1736 u33 33) 34)⟩,⟨(R u49 Z2531 49),Z5842,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3380,Z6800,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3716,(R Z6985 u28 28),(R u1 Z90 1)⟩,⟨(R Z1142 u88 88),Z5151,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u40 (R Z2052 u8 8) 40),Z5552,(R u40 (R Z2052 u8 8) 40),(R u40 (R Z2052 u8 8) 40)⟩,⟨Z2787,Z6120,Z2787,Z2787⟩⟩,⟨⟨(R Z323 u8 8),(R Z4224 u103 103),Z7182,(R Z323 u8 8)⟩,⟨Z1345,Z5249,Z1345,Z1345⟩,⟨(R u12 Z2249 12),Z5667,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R u60 Z2961 60),Z6374,(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨Z557,(R Z4528 u96 96),Z7365,Z557⟩,⟨(R u93 Z1496 93),(R Z5347 u84 84),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2386 45),(R Z5764 u103 103),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R u64 Z3216 64),Z6590,(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨Z908,Z4732,Z7612,Z908⟩,⟨Z1815,(R Z5455 u96 96),Z1815,Z1815⟩,⟨(R u49 Z2589 49),Z5871,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3463,(R Z6826 u88 88),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3794,Z7039,(R u65 Z128 65)⟩,⟨Z1170,Z5173,Z1170,Z1170⟩,⟨Z2136,Z5577,Z2136,Z2136⟩,⟨Z2822,Z6178,Z2822,Z2822⟩⟩,⟨⟨Z406,(R (R Z4284 u84 84) u103 103),(R Z7233 u88 88),Z406⟩,⟨(R Z1383 u28 28),Z5275,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R (R Z2293 u76 76) u124 124),Z5694,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨(R u60 Z3000 60),Z6428,(R u60 Z3000 60),(R u60 Z3000 60)⟩⟩,⟨⟨Z618,Z4565,Z7497,Z618⟩,⟨(R u93 Z1532 93),(R (R Z5374 u84 84) u103 103),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u80 Z2468 80),(R Z5792 u103 103),(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨(R u64 Z3274 64),Z6664,(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩,⟨⟨Z962,(R (R Z5080 u84 84) u103 103),(R Z7667 u88 88),Z962⟩,⟨(R u34 Z1833 34),Z5475,(R u34 Z1833 34),(R u34 Z1833 34)⟩,⟨(R u60 Z2648 60),(R Z5984 u88 88),(R u60 Z2648 60),(R u60 Z2648 60)⟩,⟨Z3528,Z6869,Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3594,Z6925,(R u65 Z25 65)⟩,⟨(R u29 Z1044 29),Z5110,(R Z7727 u28 28),(R u29 Z1044 29)⟩,⟨(R u40 (R u34 Z1936 34) 40),Z5505,(R u40 (R u34 Z1936 34) 40),(R u40 (R u34 Z1936 34) 40)⟩,⟨Z2743,Z6036,Z2743,Z2743⟩⟩,⟨⟨(R u65 Z233 65),Z3875,Z7093,(R u65 Z233 65)⟩,⟨Z1212,(R Z5207 u84 84),Z1212,Z1212⟩,⟨Z2198,Z5618,Z2198,Z2198⟩,⟨(R u64 (R u40 Z2854 40) 64),Z6226,(R u64 (R u40 Z2854 40) 64),(R u64 (R u40 Z2854 40) 64)⟩⟩,⟨⟨Z492,Z4366,(R Z7308 u88 88),Z492⟩,⟨Z1411,Z5303,Z1411,Z1411⟩,⟨(R u109 Z2325 109),(R Z5724 u96 96),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u64 (R u60 Z3053 60) 64),(R Z6476 u88 88),(R u64 (R u60 Z3053 60) 64),(R u64 (R u60 Z3053 60) 64)⟩⟩,⟨⟨Z715,(R Z4628 u103 103),Z7536,Z715⟩,⟨(R u93 Z1594 93),(R Z5401 u84 84),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2518 113),(R Z5823 u103 103),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3337,Z6742,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z3649,Z6964,(R u34 (R u1 Z42 1) 34)⟩,⟨Z1116,(R Z5138 u96 96),Z1116,Z1116⟩,⟨(R u40 Z1987 40),(R Z5538 u96 96),(R u40 Z1987 40),(R u40 Z1987 40)⟩,⟨Z2775,Z6084,Z2775,Z2775⟩⟩,⟨⟨(R u72 Z287 72),Z4162,(R Z7124 u28 28),(R u72 Z287 72)⟩,⟨Z1307,Z5230,Z1307,Z1307⟩,⟨Z2235,Z5649,Z2235,Z2235⟩,⟨(R u113 Z2927 113),Z6282,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u12 Z519 12),Z4462,(R Z7338 u88 88),(R u12 Z519 12)⟩,⟨(R u93 Z1484 93),(R Z5328 u84 84),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2358 109),(R Z5743 u96 96),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6518 u28 28),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u80 (R u72 Z818 72) 80),Z4690,(R Z7574 u88 88),(R u80 (R u72 Z818 72) 80)⟩,⟨Z1782,(R Z5432 u96 96),Z1782,Z1782⟩,⟨(R u113 Z2552 113),Z5848,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3390,(R Z6807 u28 28),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3733,Z7002,(R u1 Z100 1)⟩,⟨Z1146,Z5156,Z1146,Z1146⟩,⟨(R u40 (R Z2056 u8 8) 40),Z5558,(R u40 (R Z2056 u8 8) 40),(R u40 (R Z2056 u8 8) 40)⟩,⟨Z2801,Z6134,Z2801,Z2801⟩⟩,⟨⟨(R u72 Z329 72),Z4246,(R Z7204 u28 28),(R u72 Z329 72)⟩,⟨Z1350,Z5257,Z1350,Z1350⟩,⟨(R u12 Z2255 12),(R Z5672 u103 103),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z2979,Z6386,Z2979,Z2979⟩⟩,⟨⟨(R Z561 u76 76),(R Z4536 u96 96),Z7378,(R Z561 u76 76)⟩,⟨Z1500,(R Z5357 u84 84),Z1500,Z1500⟩,⟨(R u45 Z2396 45),Z5770,(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨(R Z3259 u128 128),Z6632,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R Z930 u84 84),Z5063,(R (R Z7634 u28 28) u88 88),(R Z930 u84 84)⟩,⟨(R u34 Z1820 34),(R Z5459 u96 96),(R u34 Z1820 34),(R u34 Z1820 34)⟩,⟨(R u113 Z2603 113),Z5927,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3488,(R Z6834 u28 28),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z141,Z3811,Z7049,Z141⟩,⟨Z1190,Z5178,Z1190,Z1190⟩,⟨(R u34 Z2151 34),Z5586,(R u34 Z2151 34),(R u34 Z2151 34)⟩,⟨Z2835,(R Z6189 u28 28),Z2835,Z2835⟩⟩,⟨⟨(R u65 Z434 65),(R Z4296 u84 84),(R Z7241 u28 28),(R u65 Z434 65)⟩,⟨Z1390,Z5279,Z1390,Z1390⟩,⟨(R u45 Z2300 45),Z5703,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u60 Z3009 60),Z6436,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4588,(R Z7505 u88 88),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1536 93),(R Z5378 u84 84),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 Z2491 49),Z5797,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R u64 Z3278 64),Z6676,(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩,⟨⟨(R Z984 u84 84),Z5089,(R Z7673 u88 88),(R Z984 u84 84)⟩,⟨Z1852,Z5480,Z1852,Z1852⟩,⟨(R Z2675 u124 124),Z5996,(R Z2675 u124 124),(R Z2675 u124 124)⟩,⟨Z3542,Z6887,Z3542,Z3542⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3551,Z6894,(R u1 Z4 1)⟩,⟨Z992,(R Z5094 u103 103),(R Z7698 u28 28),Z992⟩,⟨(R (R Z1866 u98 98) u104 104),Z5489,(R (R Z1866 u98 98) u104 104),(R (R Z1866 u98 98) u104 104)⟩,⟨(R (R Z2680 u84 84) u124 124),Z6010,(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩⟩,⟨⟨(R u72 Z174 72),Z3821,Z7061,(R u72 Z174 72)⟩,⟨(R Z1196 u88 88),Z5186,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2172,(R (R Z5600 u96 96) u103 103),Z2172,Z2172⟩,⟨Z2840,Z6200,Z2840,Z2840⟩⟩,⟨⟨Z455,(R Z4310 u84 84),Z7258,Z455⟩,⟨Z1395,(R Z5288 u103 103),Z1395,Z1395⟩,⟨(R u109 Z2314 109),(R Z5711 u96 96),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3041,(R (R Z6449 u28 28) u88 88),Z3041,Z3041⟩⟩,⟨⟨Z688,Z4596,(R Z7510 u88 88),Z688⟩,⟨(R u29 Z1557 29),(R Z5384 u84 84),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2507 113),Z5805,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R u64 (R u60 Z3283 60) 64),Z6683,(R u64 (R u60 Z3283 60) 64),(R u64 (R u60 Z3283 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3616,(R Z6947 u88 88),(R u65 Z30 65)⟩,⟨(R u93 Z1083 93),Z5117,Z7784,(R u93 Z1083 93)⟩,⟨(R (R Z1971 u98 98) u104 104),(R Z5521 u96 96),(R (R Z1971 u98 98) u104 104),(R (R Z1971 u98 98) u104 104)⟩,⟨Z2754,(R Z6054 u88 88),Z2754,Z2754⟩⟩,⟨⟨Z264,Z3881,Z7102,Z264⟩,⟨(R Z1225 u8 8),Z5215,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨Z2214,(R Z5627 u103 103),Z2214,Z2214⟩,⟨(R u64 (R u40 Z2860 40) 64),(R Z6251 u28 28),(R u64 (R u40 Z2860 40) 64),(R u64 (R u40 Z2860 40) 64)⟩⟩,⟨⟨Z505,Z4388,Z7315,Z505⟩,⟨(R (R (R Z1463 u76 76) u84 84) u124 124),Z5312,(R (R (R Z1463 u76 76) u84 84) u124 124),(R (R (R Z1463 u76 76) u84 84) u124 124)⟩,⟨(R u45 Z2331 45),(R (R Z5730 u96 96) u103 103),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u60 Z3060 60),(R Z6486 u88 88),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R Z746 u16 16),Z4654,Z7550,(R Z746 u16 16)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5408 u84 84),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2523 49),(R Z5830 u103 103),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3357,Z6766,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3694,(R Z6975 u88 88),(R u65 Z64 65)⟩,⟨Z1121,(R Z5143 u96 96),Z1121,Z1121⟩,⟨(R u40 Z2033 40),Z5544,(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨Z2780,Z6094,Z2780,Z2780⟩⟩,⟨⟨Z298,Z4184,Z7152,Z298⟩,⟨(R Z1329 u28 28),(R Z5239 u103 103),(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨Z2240,(R Z5656 u96 96),Z2240,Z2240⟩,⟨Z2946,(R Z6354 u88 88),Z2946,Z2946⟩⟩,⟨⟨Z528,Z4496,(R Z7346 u28 28),Z528⟩,⟨(R u93 Z1489 93),(R Z5335 u84 84),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2363 109),(R Z5752 u96 96),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3202,Z6574,Z3202,Z3202⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4704,(R Z7583 u28 28),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1799,Z5442,Z1799,Z1799⟩,⟨(R u49 Z2576 49),Z5856,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3452,Z6815,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3756,Z7017,(R u65 Z115 65)⟩,⟨Z1154,Z5161,Z1154,Z1154⟩,⟨(R u109 Z2110 109),(R Z5565 u103 103),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2810,Z6150,Z2810,Z2810⟩⟩,⟨⟨Z343,(R Z4260 u84 84),(R Z7216 u28 28),Z343⟩,⟨Z1357,(R Z5262 u96 96),Z1357,Z1357⟩,⟨Z2269,Z5678,Z2269,Z2269⟩,⟨Z2992,(R Z6406 u28 28),Z2992,Z2992⟩⟩,⟨⟨(R u12 Z569 12),(R Z4550 u96 96),Z7390,(R u12 Z569 12)⟩,⟨(R u29 Z1505 29),(R (R Z5366 u84 84) u96 96),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2412 109),Z5778,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨(R u64 Z3266 64),Z6645,(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩,⟨⟨Z936,Z5072,(R (R Z7640 u28 28) u88 88),Z936⟩,⟨(R u40 Z1825 40),(R Z5465 u103 103),(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u113 Z2614 113),Z5964,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3498,Z6851,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3569,Z6903,(R (R u1 Z18 1) u33 33)⟩,⟨Z999,Z5098,(R Z7712 u28 28),Z999⟩,⟨Z1871,Z5495,Z1871,Z1871⟩,⟨(R u113 Z2713 113),Z6018,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3854,(R Z7084 u28 28),(R u1 Z195 1)⟩,⟨Z1200,(R Z5193 u84 84),Z1200,Z1200⟩,⟨(R Z2184 u98 98),(R Z5604 u96 96),(R Z2184 u98 98),(R Z2184 u98 98)⟩,⟨(R u40 Z2846 40),Z6212,(R u40 Z2846 40),(R u40 Z2846 40)⟩⟩,⟨⟨(R u12 Z470 12),(R Z4326 u96 96),Z7275,(R u12 Z470 12)⟩,⟨Z1402,Z5294,Z1402,Z1402⟩,⟨(R u109 Z2318 109),(R Z5716 u96 96),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3045,(R Z6458 u88 88),Z3045,Z3045⟩⟩,⟨⟨(R Z694 u16 16),Z4605,(R Z7517 u28 28),(R Z694 u16 16)⟩,⟨(R u29 Z1567 29),(R Z5389 u84 84),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2511 113),Z5810,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3319,Z6694,Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z35,Z3633,Z6953,Z35⟩,⟨Z1101,Z5123,Z7825,Z1101⟩,⟨(R Z1975 u98 98),Z5527,(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨Z2764,Z6066,Z2764,Z2764⟩⟩,⟨⟨(R Z273 u8 8),Z4130,(R Z7112 u88 88),(R Z273 u8 8)⟩,⟨(R u93 Z1281 93),Z5221,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2220,Z5634,Z2220,Z2220⟩,⟨(R (R Z2889 u88 88) u104 104),Z6267,(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨(R Z509 u76 76),Z4414,Z7325,(R Z509 u76 76)⟩,⟨(R u29 Z1469 29),(R Z5318 u84 84),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2335 45),(R Z5734 u96 96),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u64 (R u60 Z3069 60) 64),(R Z6506 u28 28),(R u64 (R u60 Z3069 60) 64),(R u64 (R u60 Z3069 60) 64)⟩⟩,⟨⟨(R u80 Z755 80),Z4666,Z7559,(R u80 Z755 80)⟩,⟨(R u34 (R Z1733 u33 33) 34),(R Z5414 u84 84),(R u34 (R Z1733 u33 33) 34),(R u34 (R Z1733 u33 33) 34)⟩,⟨(R u49 (R u34 Z2528 34) 49),(R Z5837 u103 103),(R u49 (R u34 Z2528 34) 49),(R u49 (R u34 Z2528 34) 49)⟩,⟨Z3373,(R Z6794 u88 88),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3710,(R Z6979 u88 88),(R Z87 u98 98)⟩,⟨Z1138,Z5148,Z1138,Z1138⟩,⟨(R u40 Z2042 40),Z5549,(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨Z2784,Z6114,Z2784,Z2784⟩⟩,⟨⟨Z320,(R Z4210 u96 96),Z7165,Z320⟩,⟨Z1341,Z5246,Z1341,Z1341⟩,⟨(R u60 Z2245 60),(R Z5661 u96 96),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨Z2952,Z6366,Z2952,Z2952⟩⟩,⟨⟨Z554,(R (R Z4522 u96 96) u103 103),(R Z7351 u28 28),Z554⟩,⟨(R u93 Z1493 93),(R Z5342 u84 84),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2382,Z5759,Z2382,Z2382⟩,⟨(R Z3208 u128 128),Z6584,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z894,Z4718,Z7599,Z894⟩,⟨(R Z1812 u103 103),(R Z5446 u103 103),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2586 49),Z5864,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3458,(R Z6823 u88 88),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3773,Z7028,(R u65 Z125 65)⟩,⟨Z1165,(R Z5168 u103 103),Z1165,Z1165⟩,⟨(R u109 Z2122 109),Z5572,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2817,Z6160,Z2817,Z2817⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),(R Z4277 u84 84),(R (R Z7227 u28 28) u88 88),(R u80 (R u72 Z384 72) 80)⟩,⟨Z1374,(R Z5267 u96 96),Z1374,Z1374⟩,⟨(R Z2290 u76 76),Z5688,(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨(R Z2996 u124 124),Z6422,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u28 28),(R Z4557 u103 103),Z7494,(R (R (R u12 Z588 12) u16 16) u28 28)⟩,⟨(R u29 Z1509 29),(R (R Z5371 u84 84) u96 96),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R Z2433 u103 103),Z5785,(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨(R u64 (R u60 Z3270 60) 64),Z6658,(R u64 (R u60 Z3270 60) 64),(R u64 (R u60 Z3270 60) 64)⟩⟩,⟨⟨Z957,(R (R Z5077 u84 84) u96 96),(R Z7655 u88 88),Z957⟩,⟨(R u40 (R u34 Z1830 34) 40),Z5472,(R u40 (R u34 Z1830 34) 40),(R u40 (R u34 Z1830 34) 40)⟩,⟨Z2626,Z5978,Z2626,Z2626⟩,⟨Z3506,Z6863,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3589,Z6918,(R u65 Z22 65)⟩,⟨Z1008,Z5105,(R Z7719 u28 28),Z1008⟩,⟨(R u109 Z1917 109),Z5501,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2731,Z6030,Z2731,Z2731⟩⟩,⟨⟨(R u65 Z226 65),Z3868,Z7090,(R u65 Z226 65)⟩,⟨Z1206,(R Z5199 u84 84),Z1206,Z1206⟩,⟨(R Z2188 u98 98),Z5610,(R Z2188 u98 98),(R Z2188 u98 98)⟩,⟨(R u40 Z2850 40),Z6220,(R u40 Z2850 40),(R u40 Z2850 40)⟩⟩,⟨⟨Z477,Z4350,Z7284,Z477⟩,⟨Z1408,Z5299,Z1408,Z1408⟩,⟨(R u109 Z2322 109),(R Z5720 u96 96),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3049 u124 124),(R Z6470 u88 88),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u80 Z709 80),Z4618,Z7533,(R u80 Z709 80)⟩,⟨(R u93 Z1591 93),(R (R Z5396 u84 84) u103 103),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2515 113),(R Z5819 u103 103),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3327,Z6735,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z3642,Z6957,(R u34 (R u1 Z39 1) 34)⟩,⟨Z1109,Z5131,Z7844,Z1109⟩,⟨(R u40 Z1983 40),(R Z5535 u96 96),(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨Z2772,Z6078,Z2772,Z2772⟩⟩,⟨⟨(R u72 Z284 72),(R Z4148 u96 96),(R Z7121 u28 28),(R u72 Z284 72)⟩,⟨(R u93 Z1293 93),Z5226,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2224,Z5643,Z2224,Z2224⟩,⟨(R u49 Z2895 49),Z6276,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u12 Z515 12),Z4442,(R Z7334 u88 88),(R u12 Z515 12)⟩,⟨(R u29 Z1477 29),(R Z5323 u84 84),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2339 45),(R Z5739 u96 96),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R Z6512 u28 28),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨(R u80 (R u72 Z805 72) 80),Z4676,(R Z7571 u88 88),(R u80 (R u72 Z805 72) 80)⟩,⟨(R u34 (R Z1737 u33 33) 34),Z5426,(R u34 (R Z1737 u33 33) 34),(R u34 (R Z1737 u33 33) 34)⟩,⟨(R u49 (R u34 Z2532 34) 49),Z5843,(R u49 (R u34 Z2532 34) 49),(R u49 (R u34 Z2532 34) 49)⟩,⟨Z3382,Z6801,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3718,(R Z6986 u28 28),(R u1 Z91 1)⟩,⟨(R Z1143 u88 88),Z5152,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u40 (R Z2053 u8 8) 40),Z5553,(R u40 (R Z2053 u8 8) 40),(R u40 (R Z2053 u8 8) 40)⟩,⟨Z2795,(R Z6122 u88 88),Z2795,Z2795⟩⟩,⟨⟨(R Z324 u8 8),Z4234,Z7184,(R Z324 u8 8)⟩,⟨Z1347,Z5253,Z1347,Z1347⟩,⟨(R u60 Z2250 60),Z5668,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R u60 Z2962 60),Z6378,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z558,(R Z4530 u96 96),Z7366,Z558⟩,⟨(R u93 Z1497 93),(R Z5348 u84 84),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2393 45),(R Z5766 u103 103),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3237,Z6592,Z3237,Z3237⟩⟩,⟨⟨Z926,(R Z5057 u84 84),Z7613,Z926⟩,⟨(R Z1817 u103 103),(R (R Z5456 u96 96) u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2590 49),Z5875,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3464,(R Z6830 u28 28),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3795,(R Z7041 u88 88),(R u65 Z129 65)⟩,⟨Z1172,Z5174,Z1172,Z1172⟩,⟨(R u34 Z2144 34),Z5579,(R u34 Z2144 34),(R u34 Z2144 34)⟩,⟨Z2828,Z6182,Z2828,Z2828⟩⟩,⟨⟨(R u1 Z408 1),(R Z4288 u84 84),(R Z7234 u88 88),(R u1 Z408 1)⟩,⟨(R Z1384 u28 28),Z5276,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R (R Z2294 u76 76) u124 124),Z5698,(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,⟨(R u60 Z3003 60),Z6430,(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4572,Z7498,(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1533 93),(R Z5375 u84 84),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u80 Z2474 80),(R Z5794 u103 103),(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨(R u64 (R u60 Z3275 60) 64),Z6666,(R u64 (R u60 Z3275 60) 64),(R u64 (R u60 Z3275 60) 64)⟩⟩,⟨⟨Z979,(R Z5081 u84 84),(R Z7668 u88 88),Z979⟩,⟨(R u34 Z1834 34),Z5476,(R u34 Z1834 34),(R u34 Z1834 34)⟩,⟨Z2651,(R Z5986 u28 28),Z2651,Z2651⟩,⟨Z3531,Z6876,Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3595,Z6926,(R u65 Z26 65)⟩,⟨(R u93 Z1070 93),Z5111,Z7776,(R u93 Z1070 93)⟩,⟨(R u40 (R u34 Z1937 34) 40),Z5508,(R u40 (R u34 Z1937 34) 40),(R u40 (R u34 Z1937 34) 40)⟩,⟨Z2748,Z6038,Z2748,Z2748⟩⟩,⟨⟨Z244,Z3876,(R Z7095 u88 88),Z244⟩,⟨Z1214,Z5208,Z1214,Z1214⟩,⟨Z2204,Z5619,Z2204,Z2204⟩,⟨(R u40 Z2856 40),Z6238,(R u40 Z2856 40),(R u40 Z2856 40)⟩⟩,⟨⟨Z495,Z4368,(R Z7309 u28 28),Z495⟩,⟨Z1412,Z5305,Z1412,Z1412⟩,⟨(R u109 Z2326 109),(R (R Z5725 u96 96) u103 103),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u60 Z3054 60),(R Z6478 u88 88),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z722,(R Z4632 u103 103),Z7537,Z722⟩,⟨(R u93 Z1595 93),(R Z5403 u84 84),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2519 113),(R Z5824 u103 103),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3341,Z6743,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z3651,Z6965,(R u34 (R u1 Z44 1) 34)⟩,⟨Z1117,(R Z5139 u96 96),Z1117,Z1117⟩,⟨Z1990,(R Z5540 u96 96),Z1990,Z1990⟩,⟨Z2776,Z6086,Z2776,Z2776⟩⟩,⟨⟨(R u72 Z288 72),Z4170,(R Z7125 u28 28),(R u72 Z288 72)⟩,⟨Z1315,Z5231,Z1315,Z1315⟩,⟨Z2236,Z5652,Z2236,Z2236⟩,⟨(R u113 Z2928 113),Z6286,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u12 Z521 12),Z4466,(R Z7339 u88 88),(R u12 Z521 12)⟩,⟨(R u93 Z1485 93),(R Z5330 u84 84),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2359 109),(R Z5745 u96 96),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6520 u28 28),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R (R u80 (R Z826 u76 76) 80) u96 96),Z4693,(R Z7575 u88 88),(R (R u80 (R Z826 u76 76) 80) u96 96)⟩,⟨(R Z1786 u33 33),Z5433,(R Z1786 u33 33),(R Z1786 u33 33)⟩,⟨(R u113 Z2553 113),Z5849,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3432,Z6809,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3735,Z7003,(R u1 Z101 1)⟩,⟨(R Z1147 u88 88),(R Z5157 u103 103),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2083,(R Z5559 u103 103),Z2083,Z2083⟩,⟨Z2803,Z6136,Z2803,Z2803⟩⟩,⟨⟨(R u72 Z331 72),Z4250,Z7206,(R u72 Z331 72)⟩,⟨Z1353,(R Z5258 u96 96),Z1353,Z1353⟩,⟨(R u12 Z2257 12),Z5673,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z2982,Z6390,Z2982,Z2982⟩⟩,⟨⟨(R Z562 u76 76),(R Z4538 u96 96),Z7380,(R Z562 u76 76)⟩,⟨(R u29 Z1501 29),(R Z5358 u84 84),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2397 45),Z5772,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨(R Z3260 u128 128),Z6634,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R Z931 u84 84),Z5066,(R (R Z7636 u28 28) u88 88),(R Z931 u84 84)⟩,⟨(R u34 Z1821 34),(R Z5460 u96 96),(R u34 Z1821 34),(R u34 Z1821 34)⟩,⟨(R u113 Z2604 113),Z5954,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3489,(R Z6835 u28 28),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u12 Z149 12),Z3813,Z7050,(R u12 Z149 12)⟩,⟨Z1192,Z5179,Z1192,Z1192⟩,⟨(R u34 Z2154 34),Z5593,(R u34 Z2154 34),(R u34 Z2154 34)⟩,⟨(R Z2836 u103 103),(R Z6190 u28 28),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4297 u84 84),(R Z7242 u28 28),(R u65 Z440 65)⟩,⟨Z1391,Z5281,Z1391,Z1391⟩,⟨(R u45 Z2304 45),Z5707,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3012,Z6438,Z3012,Z3012⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4590 u103 103),(R Z7506 u88 88),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1553,(R Z5380 u84 84),Z1553,Z1553⟩,⟨(R u49 Z2495 49),Z5798,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨(R u64 Z3279 64),Z6678,(R u64 Z3279 64),(R u64 Z3279 64)⟩⟩,⟨⟨(R Z985 u84 84),Z5090,(R Z7674 u88 88),(R Z985 u84 84)⟩,⟨Z1853,(R Z5481 u103 103),Z1853,Z1853⟩,⟨(R (R Z2676 u84 84) u124 124),Z6002,(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩,⟨Z3545,Z6888,Z3545,Z3545⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3563,Z6895,(R u1 Z5 1)⟩,⟨Z993,Z5095,(R Z7699 u28 28),Z993⟩,⟨(R (R Z1867 u98 98) u104 104),Z5492,(R (R Z1867 u98 98) u104 104),(R (R Z1867 u98 98) u104 104)⟩,⟨Z2681,Z6012,Z2681,Z2681⟩⟩,⟨⟨(R u72 Z180 72),Z3824,Z7063,(R u72 Z180 72)⟩,⟨(R Z1197 u88 88),Z5188,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2174,(R Z5601 u96 96),Z2174,Z2174⟩,⟨Z2841,Z6206,Z2841,Z2841⟩⟩,⟨⟨Z459,(R Z4312 u84 84),Z7259,Z459⟩,⟨Z1396,(R Z5290 u103 103),Z1396,Z1396⟩,⟨(R u109 Z2315 109),(R Z5712 u96 96),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3042,(R (R Z6450 u28 28) u88 88),Z3042,Z3042⟩⟩,⟨⟨Z689,Z4600,(R Z7513 u28 28),Z689⟩,⟨(R u29 Z1564 29),(R Z5385 u84 84),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2508 113),Z5806,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R u64 Z3284 64),Z6684,(R u64 Z3284 64),(R u64 Z3284 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3617,(R Z6948 u28 28),(R u65 Z31 65)⟩,⟨Z1091,Z5118,Z7785,Z1091⟩,⟨(R (R Z1972 u98 98) u104 104),Z5522,(R (R Z1972 u98 98) u104 104),(R (R Z1972 u98 98) u104 104)⟩,⟨Z2757,(R Z6056 u88 88),Z2757,Z2757⟩⟩,⟨⟨Z267,Z3882,(R (R Z7107 u28 28) u88 88),Z267⟩,⟨Z1254,Z5217,Z1254,Z1254⟩,⟨Z2217,(R Z5628 u103 103),Z2217,Z2217⟩,⟨Z2867,Z6258,Z2867,Z2867⟩⟩,⟨⟨(R Z506 u76 76),(R Z4392 u103 103),(R Z7320 u88 88),(R Z506 u76 76)⟩,⟨(R (R (R (R Z1464 u76 76) u84 84) u96 96) u124 124),(R Z5313 u84 84),(R (R (R (R Z1464 u76 76) u84 84) u96 96) u124 124),(R (R (R (R Z1464 u76 76) u84 84) u96 96) u124 124)⟩,⟨(R u45 Z2332 45),(R (R Z5731 u96 96) u103 103),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u64 (R u60 Z3063 60) 64),(R Z6488 u88 88),(R u64 (R u60 Z3063 60) 64),(R u64 (R u60 Z3063 60) 64)⟩⟩,⟨⟨(R Z747 u16 16),Z4656,Z7553,(R Z747 u16 16)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5410 u84 84),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2524 49),(R Z5831 u103 103),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3359,(R Z6768 u28 28),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3696,(R Z6976 u88 88),(R u65 Z66 65)⟩,⟨Z1127,(R Z5144 u96 96),Z1127,Z1127⟩,⟨(R u40 Z2035 40),Z5545,(R u40 Z2035 40),(R u40 Z2035 40)⟩,⟨Z2781,Z6096,Z2781,Z2781⟩⟩,⟨⟨Z300,Z4186,Z7154,Z300⟩,⟨(R Z1330 u28 28),Z5240,(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨Z2241,(R Z5657 u96 96),Z2241,Z2241⟩,⟨(R u60 Z2947 60),(R Z6356 u88 88),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨Z531,(R Z4513 u96 96),(R Z7348 u28 28),Z531⟩,⟨(R u93 Z1490 93),(R Z5336 u84 84),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2364 109),(R Z5753 u103 103),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R Z3205 u128 128),Z6578,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4706,(R Z7584 u28 28),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1800,(R Z5443 u96 96),Z1800,Z1800⟩,⟨(R u49 Z2577 49),Z5858,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3454,(R (R Z6818 u28 28) u88 88),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3763,Z7022,(R u65 Z116 65)⟩,⟨Z1155,Z5163,Z1155,Z1155⟩,⟨(R u109 Z2115 109),Z5567,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2811,Z6152,Z2811,Z2811⟩⟩,⟨⟨(R Z352 u103 103),(R (R Z4270 u84 84) u96 96),Z7221,(R Z352 u103 103)⟩,⟨Z1358,(R Z5263 u96 96),Z1358,Z1358⟩,⟨Z2270,(R Z5680 u103 103),Z2270,Z2270⟩,⟨(R Z2993 u124 124),(R Z6408 u28 28),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u12 Z574 12),(R Z4552 u96 96),(R Z7489 u88 88),(R u12 Z574 12)⟩,⟨(R u29 Z1506 29),(R (R Z5367 u84 84) u96 96),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2420 109),Z5781,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R u64 Z3267 64),Z6648,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩,⟨⟨Z941,(R Z5073 u84 84),(R (R Z7641 u28 28) u88 88),Z941⟩,⟨Z1826,Z5466,Z1826,Z1826⟩,⟨(R u113 Z2615 113),Z5966,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3500,Z6852,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3572,(R Z6905 u88 88),(R u65 Z19 65)⟩,⟨Z1001,Z5100,(R Z7713 u28 28),Z1001⟩,⟨(R u45 Z1873 45),Z5497,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2714 113),Z6020,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3860,Z7086,(R u1 Z201 1)⟩,⟨Z1202,(R Z5194 u84 84),Z1202,Z1202⟩,⟨Z2185,(R Z5606 u96 96),Z2185,Z2185⟩,⟨Z2847,Z6214,Z2847,Z2847⟩⟩,⟨⟨(R u12 Z471 12),(R Z4328 u96 96),Z7279,(R u12 Z471 12)⟩,⟨Z1404,Z5296,Z1404,Z1404⟩,⟨(R u109 Z2319 109),(R (R Z5717 u96 96) u103 103),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3046 u124 124),(R Z6460 u88 88),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R Z695 u16 16),Z4608,(R Z7518 u28 28),(R Z695 u16 16)⟩,⟨(R u29 Z1568 29),(R (R Z5391 u84 84) u103 103),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2512 113),Z5812,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3320,Z6696,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3635,Z6954,(R u1 Z36 1)⟩,⟨Z1105,(R Z5127 u96 96),Z7828,Z1105⟩,⟨(R (R Z1976 u98 98) u104 104),(R Z5532 u96 96),(R (R Z1976 u98 98) u104 104),(R (R Z1976 u98 98) u104 104)⟩,⟨Z2768,Z6068,Z2768,Z2768⟩⟩,⟨⟨(R u72 Z275 72),Z4134,(R Z7113 u88 88),(R u72 Z275 72)⟩,⟨(R u93 Z1286 93),Z5223,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2221,Z5636,Z2221,Z2221⟩,⟨(R (R (R Z2890 u88 88) u104 104) u128 128),Z6270,(R (R (R Z2890 u88 88) u104 104) u128 128),(R (R (R Z2890 u88 88) u104 104) u128 128)⟩⟩,⟨⟨(R Z511 u76 76),Z4416,Z7326,(R Z511 u76 76)⟩,⟨(R u29 Z1470 29),(R (R Z5319 u84 84) u103 103),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2336 45),(R Z5736 u96 96),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u60 (R Z3076 u28 28) 60),(R Z6508 u28 28),(R u60 (R Z3076 u28 28) 60),(R u60 (R Z3076 u28 28) 60)⟩⟩,⟨⟨(R u80 Z757 80),Z4668,Z7562,(R u80 Z757 80)⟩,⟨(R u34 (R Z1734 u33 33) 34),(R Z5417 u84 84),(R u34 (R Z1734 u33 33) 34),(R u34 (R Z1734 u33 33) 34)⟩,⟨(R u49 Z2529 49),Z5838,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3375,(R Z6795 u28 28),Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z88,Z3712,(R Z6980 u88 88),Z88⟩,⟨Z1139,(R Z5149 u103 103),Z1139,Z1139⟩,⟨(R u40 Z2044 40),Z5550,(R u40 Z2044 40),(R u40 Z2044 40)⟩,⟨Z2785,Z6116,Z2785,Z2785⟩⟩,⟨⟨(R Z321 u8 8),(R Z4212 u96 96),Z7175,(R Z321 u8 8)⟩,⟨Z1342,(R Z5247 u96 96),Z1342,Z1342⟩,⟨(R u12 Z2246 12),(R Z5662 u96 96),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R u60 Z2958 60),Z6367,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z555,(R (R Z4524 u96 96) u103 103),Z7363,Z555⟩,⟨(R u93 Z1494 93),(R Z5343 u84 84),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2383 45),Z5760,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3209,Z6586,Z3209,Z3209⟩⟩,⟨⟨Z906,Z4720,Z7600,Z906⟩,⟨(R Z1813 u103 103),Z5449,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2587 49),Z5865,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3460,(R Z6824 u88 88),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3774,Z7029,(R u65 Z126 65)⟩,⟨Z1167,(R Z5170 u103 103),Z1167,Z1167⟩,⟨(R u109 Z2128 109),Z5573,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2818,Z6162,Z2818,Z2818⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),(R Z4278 u84 84),(R Z7231 u88 88),(R u80 (R u72 Z390 72) 80)⟩,⟨Z1380,(R Z5269 u103 103),Z1380,Z1380⟩,⟨(R (R Z2291 u76 76) u124 124),Z5689,(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨(R Z2998 u124 124),Z6424,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u28 28),(R Z4558 u103 103),Z7495,(R (R (R u12 Z590 12) u16 16) u28 28)⟩,⟨(R u29 Z1510 29),(R (R Z5372 u84 84) u96 96),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨Z2435,Z5788,Z2435,Z2435⟩,⟨(R u64 (R u60 Z3271 60) 64),Z6660,(R u64 (R u60 Z3271 60) 64),(R u64 (R u60 Z3271 60) 64)⟩⟩,⟨⟨Z959,(R Z5078 u84 84),(R Z7656 u88 88),Z959⟩,⟨(R u40 (R u34 Z1831 34) 40),(R Z5473 u103 103),(R u40 (R u34 Z1831 34) 40),(R u40 (R u34 Z1831 34) 40)⟩,⟨Z2628,Z5980,Z2628,Z2628⟩,⟨Z3512,Z6864,Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3591,(R Z6920 u88 88),(R u65 Z23 65)⟩,⟨(R Z1014 u28 28),(R Z5107 u103 103),(R Z7721 u28 28),(R Z1014 u28 28)⟩,⟨(R Z1920 u103 103),Z5502,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2734,Z6032,Z2734,Z2734⟩⟩,⟨⟨(R u65 Z227 65),Z3873,Z7091,(R u65 Z227 65)⟩,⟨Z1208,(R Z5203 u84 84),Z1208,Z1208⟩,⟨Z2189,Z5613,Z2189,Z2189⟩,⟨(R u40 Z2852 40),Z6222,(R u40 Z2852 40),(R u40 Z2852 40)⟩⟩,⟨⟨Z478,Z4352,Z7285,Z478⟩,⟨Z1409,Z5301,Z1409,Z1409⟩,⟨(R u109 Z2323 109),(R Z5721 u96 96),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3050 u124 124),(R Z6472 u88 88),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨(R u80 Z711 80),Z4620,Z7534,(R u80 Z711 80)⟩,⟨(R u93 Z1592 93),(R Z5398 u84 84),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2516 113),(R Z5821 u103 103),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3328,(R Z6736 u88 88),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3644,(R Z6959 u88 88),(R u1 Z40 1)⟩,⟨Z1111,Z5133,Z7846,Z1111⟩,⟨(R u40 Z1984 40),(R Z5536 u96 96),(R u40 Z1984 40),(R u40 Z1984 40)⟩,⟨Z2773,Z6080,Z2773,Z2773⟩⟩,⟨⟨(R u72 Z285 72),Z4156,(R Z7122 u28 28),(R u72 Z285 72)⟩,⟨(R u93 Z1299 93),(R Z5227 u103 103),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2225,Z5645,Z2225,Z2225⟩,⟨Z2916,Z6278,Z2916,Z2916⟩⟩,⟨⟨(R u12 Z516 12),Z4450,(R Z7336 u88 88),(R u12 Z516 12)⟩,⟨(R u29 Z1481 29),(R Z5325 u84 84),(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨(R u109 Z2356 109),(R Z5741 u96 96),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z6514 u28 28),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u80 Z807 80),Z4680,(R Z7572 u88 88),(R u80 Z807 80)⟩,⟨Z1765,Z5427,Z1765,Z1765⟩,⟨(R u113 Z2549 113),Z5845,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3384,Z6803,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3719,(R Z6987 u28 28),(R u1 Z92 1)⟩,⟨(R Z1144 u88 88),Z5153,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u40 (R Z2054 u8 8) 40),Z5555,(R u40 (R Z2054 u8 8) 40),(R u40 (R Z2054 u8 8) 40)⟩,⟨Z2796,(R Z6124 u88 88),Z2796,Z2796⟩⟩,⟨⟨(R Z325 u8 8),Z4236,Z7202,(R Z325 u8 8)⟩,⟨Z1348,Z5254,Z1348,Z1348⟩,⟨(R u60 (R u12 Z2252 12) 60),Z5670,(R u60 (R u12 Z2252 12) 60),(R u60 (R u12 Z2252 12) 60)⟩,⟨Z2965,Z6380,Z2965,Z2965⟩⟩,⟨⟨(R Z559 u76 76),(R Z4532 u96 96),Z7368,(R Z559 u76 76)⟩,⟨(R u93 Z1498 93),(R Z5350 u84 84),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2394 45),(R Z5767 u103 103),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3255,Z6594,Z3255,Z3255⟩⟩,⟨⟨Z927,Z5058,Z7614,Z927⟩,⟨Z1818,(R Z5457 u96 96),Z1818,Z1818⟩,⟨(R u49 Z2591 49),(R Z5907 u88 88),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3465,(R Z6832 u28 28),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3799,(R Z7042 u28 28),(R u65 Z130 65)⟩,⟨Z1174,Z5176,Z1174,Z1174⟩,⟨(R u34 Z2145 34),Z5580,(R u34 Z2145 34),(R u34 Z2145 34)⟩,⟨Z2831,Z6184,Z2831,Z2831⟩⟩,⟨⟨(R u1 Z414 1),(R Z4290 u84 84),(R Z7235 u88 88),(R u1 Z414 1)⟩,⟨(R Z1385 u28 28),(R Z5277 u103 103),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u45 Z2297 45),Z5700,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u60 Z3005 60),Z6432,(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4576,(R (R Z7501 u28 28) u88 88),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1534 93),(R Z5376 u84 84),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R (R Z2482 u104 104) u128 128),(R Z5795 u103 103),(R (R Z2482 u104 104) u128 128),(R (R Z2482 u104 104) u128 128)⟩,⟨(R u64 (R u60 Z3276 60) 64),Z6668,(R u64 (R u60 Z3276 60) 64),(R u64 (R u60 Z3276 60) 64)⟩⟩,⟨⟨Z980,(R Z5084 u84 84),(R Z7669 u88 88),Z980⟩,⟨(R u40 Z1835 40),Z5477,(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨Z2660,(R Z5988 u28 28),Z2660,Z2660⟩,⟨Z3536,Z6884,Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3613,Z6927,(R u65 Z27 65)⟩,⟨(R u93 Z1076 93),Z5113,Z7777,(R u93 Z1076 93)⟩,⟨(R u40 Z1940 40),(R Z5510 u96 96),(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨Z2749,Z6046,Z2749,Z2749⟩⟩,⟨⟨Z247,Z3878,(R Z7096 u28 28),Z247⟩,⟨Z1216,(R Z5211 u96 96),Z1216,Z1216⟩,⟨Z2209,Z5620,Z2209,Z2209⟩,⟨(R u64 (R u40 Z2857 40) 64),Z6242,(R u64 (R u40 Z2857 40) 64),(R u64 (R u40 Z2857 40) 64)⟩⟩,⟨⟨Z502,(R Z4378 u96 96),Z7311,Z502⟩,⟨(R (R (R Z1460 u76 76) u84 84) u96 96),Z5306,(R (R (R Z1460 u76 76) u84 84) u96 96),(R (R (R Z1460 u76 76) u84 84) u96 96)⟩,⟨(R u109 Z2328 109),(R (R Z5726 u96 96) u103 103),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u60 Z3055 60),(R Z6480 u88 88),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z724,(R Z4636 u103 103),Z7546,Z724⟩,⟨(R u64 Z1615 64),(R Z5404 u84 84),(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨(R u113 Z2520 113),(R Z5826 u103 103),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3351,(R Z6753 u28 28),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z3689,Z6966,(R u34 (R u1 Z45 1) 34)⟩,⟨Z1118,(R (R Z5140 u96 96) u103 103),Z1118,Z1118⟩,⟨Z1996,(R Z5541 u96 96),Z1996,Z1996⟩,⟨Z2777,Z6088,Z2777,Z2777⟩⟩,⟨⟨(R u72 Z289 72),Z4172,Z7138,(R u72 Z289 72)⟩,⟨Z1316,Z5233,Z1316,Z1316⟩,⟨Z2237,(R Z5653 u96 96),Z2237,Z2237⟩,⟨(R u113 Z2933 113),Z6288,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u12 Z522 12),(R Z4470 u96 96),(R Z7340 u88 88),(R u12 Z522 12)⟩,⟨(R u93 Z1486 93),(R Z5331 u84 84),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2360 109),(R Z5746 u96 96),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3158,(R Z6524 u28 28),Z3158,Z3158⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4694,(R Z7579 u28 28),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1787 u33 33),Z5434,(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R u113 Z2555 113),Z5852,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3433,Z6811,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3737,Z7004,(R u1 Z102 1)⟩,⟨Z1148,Z5158,Z1148,Z1148⟩,⟨(R u45 Z2084 45),(R Z5560 u103 103),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2806,Z6142,Z2806,Z2806⟩⟩,⟨⟨(R u72 Z332 72),Z4252,Z7209,(R u72 Z332 72)⟩,⟨Z1354,(R Z5259 u96 96),Z1354,Z1354⟩,⟨(R u60 (R u12 Z2258 12) 60),Z5674,(R u60 (R u12 Z2258 12) 60),(R u60 (R u12 Z2258 12) 60)⟩,⟨Z2989,Z6394,Z2989,Z2989⟩⟩,⟨⟨(R Z563 u76 76),(R Z4540 u96 96),Z7383,(R Z563 u76 76)⟩,⟨(R u29 Z1502 29),(R (R Z5363 u84 84) u96 96),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2398 45),Z5773,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R Z3261 u128 128),Z6636,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R Z932 u84 84),Z5068,(R (R Z7637 u28 28) u88 88),(R Z932 u84 84)⟩,⟨(R u34 Z1822 34),(R Z5462 u96 96),(R u34 Z1822 34),(R u34 Z1822 34)⟩,⟨(R u113 Z2605 113),Z5956,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3491,(R Z6836 u28 28),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u12 Z155 12),Z3816,Z7054,(R u12 Z155 12)⟩,⟨Z1193,Z5182,Z1193,Z1193⟩,⟨(R u34 Z2156 34),Z5594,(R u34 Z2156 34),(R u34 Z2156 34)⟩,⟨(R Z2837 u103 103),(R Z6191 u28 28),(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4298 u84 84),(R Z7243 u28 28),(R u65 Z441 65)⟩,⟨Z1392,Z5283,Z1392,Z1392⟩,⟨(R u45 Z2306 45),(R Z5708 u96 96),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3018,Z6440,Z3018,Z3018⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4592 u103 103),(R Z7507 u88 88),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1554 29),(R Z5381 u84 84),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2498 49),Z5801,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨(R u64 Z3280 64),Z6680,(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩,⟨⟨(R Z986 u84 84),(R Z5091 u96 96),(R Z7675 u88 88),(R Z986 u84 84)⟩,⟨Z1854,(R Z5483 u103 103),Z1854,Z1854⟩,⟨(R Z2677 u84 84),Z6004,(R Z2677 u84 84),(R Z2677 u84 84)⟩,⟨Z3546,(R Z6889 u88 88),Z3546,Z3546⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3564,Z6896,(R u1 Z8 1)⟩,⟨Z995,Z5096,(R Z7700 u28 28),Z995⟩,⟨(R Z1869 u104 104),Z5493,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u49 Z2682 49),Z6014,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3830,Z7082,(R (R Z191 u76 76) u84 84)⟩,⟨(R Z1198 u88 88),Z5189,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2178,(R Z5602 u96 96),Z2178,Z2178⟩,⟨(R u40 Z2843 40),Z6207,(R u40 Z2843 40),(R u40 Z2843 40)⟩⟩,⟨⟨(R u12 Z460 12),Z4314,Z7262,(R u12 Z460 12)⟩,⟨Z1400,(R Z5291 u103 103),Z1400,Z1400⟩,⟨(R u109 Z2316 109),(R Z5713 u96 96),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3043,(R (R Z6451 u28 28) u88 88),Z3043,Z3043⟩⟩,⟨⟨(R Z692 u16 16),Z4602,(R Z7515 u28 28),(R Z692 u16 16)⟩,⟨(R u29 Z1565 29),(R Z5386 u84 84),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2509 113),Z5807,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3317,Z6690,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3620,Z6950,(R u65 Z32 65)⟩,⟨Z1095,(R Z5119 u103 103),Z7789,Z1095⟩,⟨(R (R Z1973 u98 98) u104 104),(R Z5524 u103 103),(R (R Z1973 u98 98) u104 104),(R (R Z1973 u98 98) u104 104)⟩,⟨Z2762,(R Z6058 u28 28),Z2762,Z2762⟩⟩,⟨⟨(R Z269 u8 8),Z3885,(R Z7109 u88 88),(R Z269 u8 8)⟩,⟨(R u29 Z1255 29),Z5218,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2218,(R Z5631 u103 103),Z2218,Z2218⟩,⟨(R (R Z2887 u104 104) u128 128),Z6260,(R (R Z2887 u104 104) u128 128),(R (R Z2887 u104 104) u128 128)⟩⟩,⟨⟨(R Z507 u76 76),Z4402,(R Z7321 u28 28),(R Z507 u76 76)⟩,⟨(R (R (R (R Z1465 u76 76) u84 84) u96 96) u124 124),(R (R Z5316 u84 84) u96 96),(R (R (R (R Z1465 u76 76) u84 84) u96 96) u124 124),(R (R (R (R Z1465 u76 76) u84 84) u96 96) u124 124)⟩,⟨(R u45 Z2333 45),(R Z5732 u96 96),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u64 (R u60 Z3064 60) 64),(R Z6498 u28 28),(R u64 (R u60 Z3064 60) 64),(R u64 (R u60 Z3064 60) 64)⟩⟩,⟨⟨(R Z748 u16 16),Z4658,Z7554,(R Z748 u16 16)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5411 u84 84),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 (R u34 Z2525 34) 49),(R Z5833 u103 103),(R u49 (R u34 Z2525 34) 49),(R u49 (R u34 Z2525 34) 49)⟩,⟨Z3366,Z6770,Z3366,Z3366⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3707,(R Z6977 u88 88),(R u65 Z67 65)⟩,⟨Z1128,(R Z5146 u96 96),Z1128,Z1128⟩,⟨(R u40 Z2036 40),Z5546,(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨Z2782,Z6102,Z2782,Z2782⟩⟩,⟨⟨Z314,Z4188,Z7155,Z314⟩,⟨(R Z1333 u28 28),Z5242,(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨Z2242,(R Z5658 u96 96),Z2242,Z2242⟩,⟨(R u60 Z2949 60),(R Z6358 u28 28),(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨Z550,(R Z4516 u96 96),(R Z7349 u28 28),Z550⟩,⟨(R u93 Z1491 93),(R Z5338 u84 84),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2365 109),Z5754,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R Z3206 u128 128),Z6580,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4708,(R Z7585 u28 28),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1801,Z5444,Z1801,Z1801⟩,⟨(R u49 Z2578 49),Z5859,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3455,(R Z6820 u88 88),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3765,Z7023,(R u65 Z117 65)⟩,⟨Z1158,Z5164,Z1158,Z1158⟩,⟨(R u109 Z2116 109),Z5568,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2812,Z6154,Z2812,Z2812⟩⟩,⟨⟨(R u72 Z380 72),(R Z4273 u84 84),Z7223,(R u72 Z380 72)⟩,⟨Z1359,(R Z5264 u96 96),Z1359,Z1359⟩,⟨Z2273,(R Z5682 u103 103),Z2273,Z2273⟩,⟨(R Z2994 u124 124),Z6414,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u12 Z580 12),Z4553,(R Z7490 u28 28),(R u12 Z580 12)⟩,⟨(R u29 Z1507 29),(R (R Z5368 u84 84) u96 96),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2421 109),Z5782,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R u64 Z3268 64),Z6654,(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩,⟨⟨Z953,(R Z5074 u84 84),(R Z7653 u88 88),Z953⟩,⟨Z1828,Z5467,Z1828,Z1828⟩,⟨(R u113 Z2616 113),Z5974,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3501,Z6853,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3574,(R Z6906 u28 28),(R u65 Z20 65)⟩,⟨Z1002,Z5101,(R Z7715 u28 28),Z1002⟩,⟨(R u109 Z1905 109),Z5498,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2719 113),Z6022,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z218,Z3861,Z7088,Z218⟩,⟨Z1203,(R (R Z5197 u84 84) u96 96),Z1203,Z1203⟩,⟨(R Z2186 u98 98),(R Z5607 u96 96),(R Z2186 u98 98),(R Z2186 u98 98)⟩,⟨(R u64 (R u40 Z2848 40) 64),Z6216,(R u64 (R u40 Z2848 40) 64),(R u64 (R u40 Z2848 40) 64)⟩⟩,⟨⟨(R u12 Z472 12),Z4334,Z7280,(R u12 Z472 12)⟩,⟨Z1406,Z5297,Z1406,Z1406⟩,⟨(R u109 Z2320 109),(R Z5718 u96 96),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3047 u124 124),(R Z6466 u88 88),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z696,Z4614,(R Z7520 u28 28),Z696⟩,⟨(R u29 Z1569 29),(R (R Z5393 u84 84) u103 103),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2513 113),Z5813,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3321,Z6704,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3639,Z6955,(R u1 Z37 1)⟩,⟨Z1107,Z5129,Z7833,Z1107⟩,⟨(R u40 Z1978 40),(R Z5533 u96 96),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨Z2769,Z6074,Z2769,Z2769⟩⟩,⟨⟨(R u72 Z276 72),Z4138,(R Z7114 u88 88),(R u72 Z276 72)⟩,⟨(R u93 Z1287 93),(R Z5224 u96 96),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2222,Z5638,Z2222,Z2222⟩,⟨(R (R (R Z2891 u88 88) u104 104) u128 128),Z6272,(R (R (R Z2891 u88 88) u104 104) u128 128),(R (R (R Z2891 u88 88) u104 104) u128 128)⟩⟩,⟨⟨Z512,Z4418,Z7327,Z512⟩,⟨(R u29 Z1473 29),(R Z5320 u84 84),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2337 45),(R Z5737 u96 96),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z6510 u28 28),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z767,Z4670,(R (R Z7567 u28 28) u88 88),Z767⟩,⟨(R u34 (R Z1735 u33 33) 34),Z5422,(R u34 (R Z1735 u33 33) 34),(R u34 (R Z1735 u33 33) 34)⟩,⟨(R u49 (R u34 Z2530 34) 49),Z5839,(R u49 (R u34 Z2530 34) 49),(R u49 (R u34 Z2530 34) 49)⟩,⟨Z3378,Z6797,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3715,(R Z6983 u28 28),(R u1 Z89 1)⟩,⟨Z1140,Z5150,Z1140,Z1140⟩,⟨(R u40 Z2051 40),(R Z5551 u103 103),(R u40 Z2051 40),(R u40 Z2051 40)⟩,⟨Z2786,Z6118,Z2786,Z2786⟩⟩,⟨⟨(R Z322 u8 8),Z4220,(R Z7177 u28 28),(R Z322 u8 8)⟩,⟨Z1344,Z5248,Z1344,Z1344⟩,⟨(R u60 Z2248 60),(R Z5664 u103 103),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R u60 Z2959 60),Z6368,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z556,(R Z4526 u96 96),Z7364,Z556⟩,⟨(R u93 Z1495 93),(R Z5345 u84 84),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2384 45),(R Z5762 u103 103),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3211,Z6588,Z3211,Z3211⟩⟩,⟨⟨Z907,Z4730,Z7603,Z907⟩,⟨(R Z1814 u103 103),(R Z5454 u96 96),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2588 49),Z5868,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3462,(R Z6825 u88 88),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3793,Z7037,(R u65 Z127 65)⟩,⟨Z1169,(R Z5171 u103 103),Z1169,Z1169⟩,⟨Z2133,Z5576,Z2133,Z2133⟩,⟨Z2820,Z6170,Z2820,Z2820⟩⟩,⟨⟨(R (R (R u72 Z402 72) u88 88) u104 104),(R Z4280 u84 84),(R Z7232 u88 88),(R (R (R u72 Z402 72) u88 88) u104 104)⟩,⟨(R Z1381 u28 28),Z5273,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R (R Z2292 u76 76) u124 124),Z5693,(R (R Z2292 u76 76) u124 124),(R (R Z2292 u76 76) u124 124)⟩,⟨Z2999,Z6426,Z2999,Z2999⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u28 28),(R Z4560 u103 103),Z7496,(R (R (R u12 Z591 12) u16 16) u28 28)⟩,⟨(R u93 Z1531 93),(R Z5373 u84 84),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u64 (R u40 Z2452 40) 64),(R Z5789 u103 103),(R u64 (R u40 Z2452 40) 64),(R u64 (R u40 Z2452 40) 64)⟩,⟨(R u64 Z3273 64),Z6662,(R u64 Z3273 64),(R u64 Z3273 64)⟩⟩,⟨⟨Z960,(R Z5079 u84 84),(R Z7658 u88 88),Z960⟩,⟨(R u34 Z1832 34),Z5474,(R u34 Z1832 34),(R u34 Z1832 34)⟩,⟨(R u60 Z2646 60),(R Z5982 u88 88),(R u60 Z2646 60),(R u60 Z2646 60)⟩,⟨Z3527,Z6866,Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3593,(R Z6921 u28 28),(R u65 Z24 65)⟩,⟨Z1042,Z5108,(R Z7725 u28 28),Z1042⟩,⟨Z1924,Z5504,Z1924,Z1924⟩,⟨Z2736,Z6034,Z2736,Z2736⟩⟩,⟨⟨(R u65 Z232 65),Z3874,Z7092,(R u65 Z232 65)⟩,⟨Z1210,(R Z5204 u84 84),Z1210,Z1210⟩,⟨Z2197,Z5616,Z2197,Z2197⟩,⟨Z2853,Z6224,Z2853,Z2853⟩⟩,⟨⟨Z491,Z4362,Z7307,Z491⟩,⟨Z1410,Z5302,Z1410,Z1410⟩,⟨(R u109 Z2324 109),(R Z5723 u96 96),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3051,(R Z6474 u88 88),Z3051,Z3051⟩⟩,⟨⟨(R u80 Z712 80),(R Z4624 u103 103),Z7535,(R u80 Z712 80)⟩,⟨(R u93 Z1593 93),(R Z5399 u84 84),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2517 113),(R Z5822 u103 103),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3333,(R Z6737 u28 28),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3645,(R Z6960 u28 28),(R u1 Z41 1)⟩,⟨Z1114,Z5134,Z1114,Z1114⟩,⟨(R u40 Z1986 40),(R Z5537 u96 96),(R u40 Z1986 40),(R u40 Z1986 40)⟩,⟨Z2774,Z6082,Z2774,Z2774⟩⟩,⟨⟨(R u72 Z286 72),(R Z4160 u103 103),(R Z7123 u28 28),(R u72 Z286 72)⟩,⟨Z1304,Z5228,Z1304,Z1304⟩,⟨Z2231,Z5646,Z2231,Z2231⟩,⟨(R u113 Z2921 113),Z6280,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u12 Z518 12),Z4452,(R Z7337 u88 88),(R u12 Z518 12)⟩,⟨(R u29 Z1483 29),(R Z5326 u84 84),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2357 109),(R Z5742 u96 96),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z6516 u28 28),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),Z4686,(R Z7573 u88 88),(R u80 (R u72 Z812 72) 80)⟩,⟨Z1770,Z5429,Z1770,Z1770⟩,⟨(R u113 Z2550 113),Z5846,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3385,(R Z6806 u88 88),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3724,(R Z6990 u28 28),(R u1 Z99 1)⟩,⟨(R Z1145 u88 88),Z5155,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u40 (R Z2055 u8 8) 40),Z5557,(R u40 (R Z2055 u8 8) 40),(R u40 (R Z2055 u8 8) 40)⟩,⟨Z2797,(R Z6126 u28 28),Z2797,Z2797⟩⟩,⟨⟨(R u72 Z328 72),Z4240,(R Z7203 u88 88),(R u72 Z328 72)⟩,⟨Z1349,Z5256,Z1349,Z1349⟩,⟨(R u60 Z2254 60),Z5671,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨Z2978,Z6382,Z2978,Z2978⟩⟩,⟨⟨(R Z560 u76 76),(R Z4534 u96 96),Z7377,(R Z560 u76 76)⟩,⟨(R u93 Z1499 93),(R Z5353 u84 84),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2395 45),Z5769,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R Z3258 u128 128),Z6596,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z929,(R Z5062 u96 96),Z7625,Z929⟩,⟨(R u40 (R u34 Z1819 34) 40),(R Z5458 u96 96),(R u40 (R u34 Z1819 34) 40),(R u40 (R u34 Z1819 34) 40)⟩,⟨(R u113 Z2602 113),Z5919,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3467,(R Z6833 u28 28),Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z139,Z3800,Z7047,Z139⟩,⟨Z1187,Z5177,Z1187,Z1187⟩,⟨(R u34 Z2150 34),Z5582,(R u34 Z2150 34),(R u34 Z2150 34)⟩,⟨(R Z2834 u103 103),(R Z6186 u88 88),(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4294 u84 84),(R Z7239 u28 28),(R u1 Z415 1)⟩,⟨Z1388,Z5278,Z1388,Z1388⟩,⟨(R u45 Z2298 45),Z5701,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u60 Z3006 60),Z6434,(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4584,(R Z7503 u88 88),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 Z1535 93),(R Z5377 u84 84),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2490 49),Z5796,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R u64 (R u60 Z3277 60) 64),Z6674,(R u64 (R u60 Z3277 60) 64),(R u64 (R u60 Z3277 60) 64)⟩⟩,⟨⟨Z981,(R Z5087 u84 84),(R Z7670 u88 88),Z981⟩,⟨(R u40 Z1837 40),Z5479,(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨Z2666,Z5994,Z2666,Z2666⟩,⟨Z3540,Z6885,Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3614,Z6930,(R u65 Z28 65)⟩,⟨(R u93 Z1077 93),Z5114,Z7778,(R u93 Z1077 93)⟩,⟨(R u34 Z1943 34),Z5511,(R u34 Z1943 34),(R u34 Z1943 34)⟩,⟨Z2750,Z6050,Z2750,Z2750⟩⟩,⟨⟨Z255,Z3879,Z7100,Z255⟩,⟨Z1219,Z5212,Z1219,Z1219⟩,⟨Z2211,Z5624,Z2211,Z2211⟩,⟨(R u64 Z2858 64),(R Z6246 u88 88),(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨Z503,(R Z4380 u96 96),Z7313,Z503⟩,⟨(R (R (R Z1461 u84 84) u96 96) u124 124),Z5308,(R (R (R Z1461 u84 84) u96 96) u124 124),(R (R (R Z1461 u84 84) u96 96) u124 124)⟩,⟨Z2329,(R (R Z5727 u96 96) u103 103),Z2329,Z2329⟩,⟨(R u64 (R u60 Z3057 60) 64),(R Z6482 u88 88),(R u64 (R u60 Z3057 60) 64),(R u64 (R u60 Z3057 60) 64)⟩⟩,⟨⟨Z741,(R Z4644 u103 103),Z7547,Z741⟩,⟨(R u64 Z1621 64),(R Z5406 u84 84),(R u64 Z1621 64),(R u64 Z1621 64)⟩,⟨(R u113 Z2521 113),(R Z5827 u103 103),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3352,Z6755,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3690,(R (R Z6971 u28 28) u88 88),(R u65 Z62 65)⟩,⟨Z1119,(R Z5141 u96 96),Z1119,Z1119⟩,⟨(R u40 Z2031 40),Z5542,(R u40 Z2031 40),(R u40 Z2031 40)⟩,⟨Z2778,Z6090,Z2778,Z2778⟩⟩,⟨⟨Z290,Z4176,Z7139,Z290⟩,⟨Z1327,Z5234,Z1327,Z1327⟩,⟨Z2238,(R Z5654 u96 96),Z2238,Z2238⟩,⟨(R u113 Z2934 113),Z6350,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z524,Z4474,(R Z7341 u88 88),Z524⟩,⟨(R u93 Z1487 93),(R (R Z5332 u84 84) u103 103),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2361 109),(R Z5748 u96 96),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u64 Z3169 64),(R Z6526 u28 28),(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4696,(R Z7581 u28 28),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1788 u33 33),Z5436,(R Z1788 u33 33),(R Z1788 u33 33)⟩,⟨(R u113 Z2557 113),Z5853,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3434,Z6812,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3739,Z7005,(R u1 Z103 1)⟩,⟨Z1149,Z5159,Z1149,Z1149⟩,⟨(R u45 Z2089 45),(R Z5562 u103 103),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨Z2807,Z6146,Z2807,Z2807⟩⟩,⟨⟨(R u72 Z334 72),(R Z4254 u84 84),Z7213,(R u72 Z334 72)⟩,⟨Z1355,(R (R Z5260 u96 96) u103 103),Z1355,Z1355⟩,⟨(R u60 (R u12 Z2261 12) 60),Z5675,(R u60 (R u12 Z2261 12) 60),(R u60 (R u12 Z2261 12) 60)⟩,⟨Z2990,(R Z6402 u88 88),Z2990,Z2990⟩⟩,⟨⟨Z564,(R Z4546 u96 96),Z7384,Z564⟩,⟨(R u29 Z1503 29),(R (R Z5364 u84 84) u96 96),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2409 109),Z5775,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3263,Z6638,Z3263,Z3263⟩⟩,⟨⟨(R Z933 u84 84),Z5069,(R (R Z7638 u28 28) u88 88),(R Z933 u84 84)⟩,⟨(R u40 Z1823 40),(R Z5463 u96 96),(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R u113 Z2612 113),Z5958,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3495,Z6849,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3817,(R Z7056 u88 88),(R u12 Z161 12)⟩,⟨Z1194,Z5183,Z1194,Z1194⟩,⟨Z2159,(R Z5598 u96 96),Z2159,Z2159⟩,⟨(R Z2838 u103 103),(R Z6192 u28 28),(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4306 u84 84),(R Z7244 u28 28),(R u65 Z446 65)⟩,⟨Z1393,Z5284,Z1393,Z1393⟩,⟨(R u45 Z2312 45),(R (R Z5709 u96 96) u103 103),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3037,Z6442,Z3037,Z3037⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4593,(R Z7508 u88 88),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1555 29),(R (R Z5382 u84 84) u103 103),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 (R Z2505 u33 33) 49),Z5802,(R u49 (R Z2505 u33 33) 49),(R u49 (R Z2505 u33 33) 49)⟩,⟨(R u64 (R u60 Z3281 60) 64),Z6681,(R u64 (R u60 Z3281 60) 64),(R u64 (R u60 Z3281 60) 64)⟩⟩,⟨⟨Z988,Z5092,(R Z7679 u88 88),Z988⟩,⟨Z1864,(R Z5486 u103 103),Z1864,Z1864⟩,⟨(R (R Z2678 u84 84) u124 124),Z6006,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩,⟨Z3547,(R Z6890 u28 28),Z3547,Z3547⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39119 ok39119)
