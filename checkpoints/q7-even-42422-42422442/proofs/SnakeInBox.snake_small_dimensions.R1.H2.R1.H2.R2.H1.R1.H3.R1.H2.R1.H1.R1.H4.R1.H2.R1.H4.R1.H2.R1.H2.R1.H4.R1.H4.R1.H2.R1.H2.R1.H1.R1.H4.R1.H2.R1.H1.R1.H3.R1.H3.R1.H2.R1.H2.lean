import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s26652 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 819754099167117364) (lf 57349) (lf 57349)) (node (lf 1450033) (lf 6715425586424339398702) (lf 1450033) (lf 1450033)) (node (lf 8929188018558074372242) (lf 1130511270421233712) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 17248985273) (lf 8707745990788493377558) (lf 17248985273) (lf 17248985273))) (node (node (lf 112711552835717) (lf 10470228008) (lf 112711552835717) (lf 112711552835717)) (node (lf 135801968418967) (lf 918844288031883336) (lf 135801968418967) (lf 135801968418967)) (node (lf 8389369933) (lf 1130537662458789992) (lf 8389369933) (lf 8389369933)) (node (lf 3358995) (lf 7305703377987562766374) (lf 3358995) (lf 3358995))) (node (node (lf 963870386017198214) (lf 1144031963297857622) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 516143) (lf 108862053597192) (lf 516143) (lf 516143)) (node (lf 15369543845) (lf 114361020841992) (lf 15369543845) (lf 15369543845)) (node (lf 3490127) (lf 8781541999571487998020) (lf 3490127) (lf 3490127))) (node (node (lf 57727649128485) (lf 1135001672419213352) (lf 57727649128485) (lf 57727649128485)) (node (lf 57729259986953) (lf 1062934734143586324) (lf 57729259986953) (lf 57729259986953)) (node (lf 140203773452463) (lf 9076870017950147264524) (lf 140203773452463) (lf 140203773452463)) (lf 112161126023244))) (node (node (node (lf 1597579) (lf 1144014371850010678) (lf 1597579) (lf 1597579)) (node (lf 1466419) (lf 9371846805035894243374) (lf 1466419) (lf 1466419)) (node (lf 1098999269653364884) (lf 114361558589496) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 14020088513050675347548) (lf 6494001601647080685604) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 401421) (lf 116558433779752) (lf 401421) (lf 401421)) (node (lf 106115288719513) (lf 1135024766727454806) (lf 106115288719513) (lf 106115288719513)) (node (lf 141302345474257) (lf 140754334695542) (lf 141302345474257) (lf 141302345474257)) (node (lf 3162407) (lf 8707755006783841157158) (lf 3162407) (lf 3162407))) (node (node (lf 990895282651873428) (lf 954857689472204844) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 141300197695665) (lf 85221681758220) (lf 141300197695665) (lf 141300197695665)) (node (lf 16577847527) (lf 1062957271447273480) (lf 16577847527) (lf 16577847527)) (node (lf 3162467) (lf 1107999870830952518) (lf 3162467) (lf 3162467))) (node (node (lf 8633859947400709554314) (lf 117660629778472) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 15772262603) (lf 1098963531296833558) (lf 15772262603) (lf 15772262603)) (node (lf 16577896691) (lf 140748629590054) (lf 16577896691) (lf 16577896691)) (lf 12886237340))) (node (node (node (lf 11074183301) (lf 139650862661699) (lf 11074183301) (lf 11074183301)) (node (lf 93091568025196665124454420) (lf 900825490670551092) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 135804116066455) (lf 1130531062973005892) (lf 135804116066455) (lf 135804116066455)) (node (lf 141304358953199) (lf 9076590807967389319204) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 117108257235091) (lf 105565197107252) (lf 117108257235091) (lf 117108257235091)) (node (lf 1548459) (lf 9371900864724097204300) (lf 1548459) (lf 1548459)) (node (lf 1876163) (lf 140747420631048) (lf 1876163) (lf 1876163)) (node (lf 3391797) (lf 9076626843361478115376) (lf 3391797) (lf 3391797))) (node (node (lf 88255274414894044026257412) (lf 900819991501799478) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 46734412161093) (lf 96767426281520) (lf 46734412161093) (lf 46734412161093)) (node (lf 15906726059) (lf 1099005860212703240) (lf 15906726059) (lf 15906726059)) (node (lf 3309941) (lf 1071986467645800556) (lf 3309941) (lf 3309941))) (node (node (lf 103915728511117) (lf 864786797509853228) (lf 103915728511117) (lf 103915728511117)) (node (lf 121510062301381) (lf 1044925283906158628) (lf 121510062301381) (lf 121510062301381)) (node (lf 16443662517) (lf 17181573262) (lf 16443662517) (lf 16443662517)) (lf 139651064234110))) (node (node (node (lf 4899282953) (lf 123159530987604) (lf 4899282953) (lf 4899282953)) (node (lf 9002857885867424645268) (lf 918839889314283574) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1810635) (lf 1130538759688732742) (lf 1810635) (lf 1810635)) (node (lf 1157564759124213952) (lf 1153030367264423972) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 7822230220957683957892) (lf 15033958552) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 8389107765) (lf 10403037192) (lf 8389107765) (lf 8389107765)) (node (lf 7047258149) (lf 1098968476816801800) (lf 7047258149) (lf 7047258149)) (node (lf 3260741) (lf 9003074054247129382960) (lf 3260741) (lf 3260741))) (node (node (lf 1035927981531652258) (lf 963882480913006668) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 98531217821732469624815622) (lf 135250333253750) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 130307497500845) (lf 1153003977374351372) (lf 130307497500845) (lf 130307497500845)) (lf 3359103)) (node (node (lf 97318524510351) (lf 1135012670757371948) (lf 97318524510351) (lf 97318524510351)) (node (lf 22414966854) (lf 114360350629926) (lf 22414966854) (lf 22414966854)) (node (lf 16577880247) (lf 7305649325995941199894) (lf 16577880247) (lf 16577880247)) (lf 15033983016)))) (node (node (node (node (lf 77978150488493595035746308) (lf 123157382455348) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3288719401) (lf 1008905284254859310) (lf 3288719401) (lf 3288719401)) (node (lf 5704818709) (lf 138002669371440) (lf 5704818709) (lf 5704818709)) (node (lf 1153056760913526968) (lf 8707754997987748134934) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 918828891447050372) (lf 100066028355638) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 9076653869361651925142) (lf 1135017070146060360) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101304989) (lf 1130534364192292972) (lf 15101304989) (lf 15101304989)) (node (lf 3326231) (lf 1153018272770555942) (lf 3326231) (lf 3326231))) (node (node (lf 10268885140) (lf 94568469332008) (lf 10268885140) (lf 10268885140)) (node (lf 12953575599) (lf 127553751547912) (lf 12953575599) (lf 12953575599)) (node (lf 7047274567) (lf 1107982273275625480) (lf 7047274567) (lf 7047274567)) (node (lf 3178841) (lf 1062963874422947908) (lf 3178841) (lf 3178841))) (node (node (lf 31339370061833) (lf 963865983540641832) (lf 31339370061833) (lf 31339370061833)) (node (lf 7047028745) (lf 1130538756333289492) (lf 7047028745) (lf 7047028745)) (node (lf 139654017663150) (lf 114359276781590) (lf 139654017663150) (lf 139654017663150)) (lf 15033630787))) (node (node (node (lf 1089541) (lf 112163072270412) (lf 1089541) (lf 1089541)) (node (lf 16308936883) (lf 9371900848231422787630) (lf 16308936883) (lf 16308936883)) (node (lf 1761367) (lf 1062950677531951160) (lf 1761367) (lf 1761367)) (node (lf 114852565098911132447113276) (lf 936839992964333604) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 10109185075051545919507) (lf 819749700382408748) (lf 10109185075051545919507) (lf 10109185075051545919507)) (node (lf 12953526453) (lf 1144052856703139964) (lf 12953526453) (lf 12953526453)) (node (lf 1153045214564942032) (lf 1062926485121237000) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3326247) (lf 9076843010646034153510) (lf 3326247) (lf 3326247))) (node (node (lf 303139) (lf 1144008873822109740) (lf 303139) (lf 303139)) (node (lf 1153027620231151792) (lf 882790748511567884) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 16577781927) (lf 114362497417224) (lf 16577781927) (lf 16577781927)) (node (lf 3211625) (lf 9076843028238220197958) (lf 3211625) (lf 3211625))) (node (node (lf 90673421238059478307651620) (lf 954873077803057192) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 59928551710789) (lf 747687708499165220) (lf 59928551710789) (lf 59928551710789)) (node (lf 16577880243) (lf 1071953477867782192) (lf 16577880243) (lf 16577880243)) (lf 112160655638595))) (node (node (node (lf 1543577607) (lf 963880284506996808) (lf 1543577607) (lf 1543577607)) (node (lf 134702322573477) (lf 1135012671294242868) (lf 134702322573477) (lf 134702322573477)) (node (lf 1108003719927611542) (lf 1130534361507938372) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 9445881521099197104318) (lf 8560118002699601379364) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 99516339658901) (lf 123157383151668) (lf 99516339658901) (lf 99516339658901)) (node (lf 1564843) (lf 1144037464345657420) (lf 1564843) (lf 1564843)) (node (lf 1892547) (lf 882787994900283400) (lf 1892547) (lf 1892547)) (node (lf 3473719) (lf 9076680886557006659632) (lf 3473719) (lf 3473719))) (node (node (lf 1026919682631049378) (lf 109964048957512) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 117111747322053) (lf 108862054187078) (lf 117111747322053) (lf 117111747322053)) (node (lf 1941613) (lf 1099008059235991560) (lf 1941613) (lf 1941613)) (node (lf 3309943) (lf 9003074085033454960744) (lf 3309943) (lf 3309943))) (node (node (lf 8707709976289488486564) (lf 1008905284120641580) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 130306155323533) (lf 1130534359360454692) (lf 130306155323533) (lf 130306155323533)) (node (lf 16980549813) (lf 140753461428334) (lf 16980549813) (lf 16980549813)) (lf 98966985670696))) (node (node (node (lf 13624254603) (lf 123159664312387) (lf 13624254603) (lf 13624254603)) (node (lf 65424767508503) (lf 7822320307239519846454) (lf 65424767508503) (lf 65424767508503)) (node (lf 1827019) (lf 129756331991148) (lf 1827019) (lf 1827019)) (node (lf 3318163) (lf 1098992669294493732) (lf 3318163) (lf 3318163))) (node (node (lf 5838659591) (lf 954873082366558280) (lf 5838659591) (lf 5838659591)) (node (lf 12953559197) (lf 85222217662472) (lf 12953559197) (lf 12953559197)) (node (lf 7852564549) (lf 828753594659684360) (lf 7852564549) (lf 7852564549)) (node (lf 3211591) (lf 1153052358302613552) (lf 3211591) (lf 3211591))) (node (node (lf 26940786663461) (lf 1135023664799907924) (lf 26940786663461) (lf 26940786663461)) (node (lf 127008023044231) (lf 1130493676355878932) (lf 127008023044231) (lf 127008023044231)) (node (lf 1067481769849749676) (lf 6494001588452941152268) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 3473791)) (node (node (lf 105015240155279) (lf 7896107278036934131756) (lf 105015240155279) (lf 105015240155279)) (node (lf 123159329734856) (lf 1062940781927301158) (lf 123159329734856) (lf 123159329734856)) (node (lf 16577781975) (lf 1153011674626949142) (lf 16577781975) (lf 16577781975)) (lf 918841537910636588)))) (node (node (node (node (lf 1335429) (lf 105565331415094) (lf 1335429) (lf 1335429)) (node (lf 3288703017) (lf 1008906383766503470) (lf 3288703017) (lf 3288703017)) (node (lf 134704470319301) (lf 1130533260654116912) (lf 134704470319301) (lf 134704470319301)) (node (lf 140753864818872) (lf 8707908120375079010326) (lf 140753864818872) (lf 140753864818872))) (node (node (lf 95667109314694) (lf 116558702772308) (lf 95667109314694) (lf 95667109314694)) (node (lf 1515577) (lf 123158994092108) (lf 1515577) (lf 1515577)) (node (lf 16980353229) (lf 1130538762238869612) (lf 16980353229) (lf 16980353229)) (node (lf 3473695) (lf 8560118003799113007142) (lf 3473695) (lf 3473695))) (node (node (lf 12349284500) (lf 109961632350248) (lf 12349284500) (lf 12349284500)) (node (lf 17114325167) (lf 130852286480392) (lf 17114325167) (lf 17114325167)) (node (lf 7449927719) (lf 114361557778440) (lf 7449927719) (lf 7449927719)) (node (lf 3342681) (lf 1153049061109858372) (lf 3342681) (lf 3342681))) (node (node (lf 89464347826477860678582280) (lf 954862082686615592) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 128107132035269) (lf 1130504671606538262) (lf 128107132035269) (lf 128107132035269)) (node (lf 7449944113) (lf 792723703900536868) (lf 7449944113) (lf 7449944113)) (lf 139648916717694))) (node (node (node (lf 4630585349) (lf 117660630409302) (lf 4630585349) (lf 4630585349)) (node (lf 1482805) (lf 1135030263077634094) (lf 1482805) (lf 1482805)) (node (lf 7986667543) (lf 1130537659237564472) (lf 7986667543) (lf 7986667543)) (node (lf 9445872513900345000124) (lf 1153012775078117412) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 14161207443) (lf 123156846280748) (lf 14161207443) (lf 14161207443)) (node (lf 499755) (lf 9298113886230101524552) (lf 499755) (lf 499755)) (node (lf 942181) (lf 96766553096200) (lf 942181) (lf 942181)) (node (lf 3440941) (lf 9076861025044543668262) (lf 3440941) (lf 3440941))) (node (node (lf 1400995) (lf 918829991964803118) (lf 1400995) (lf 1400995)) (node (lf 581699) (lf 1062934733606715404) (lf 581699) (lf 581699)) (node (lf 13282128667113555558440) (lf 1107994367903711240) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3285391) (lf 9076861042636729712710) (lf 3285391) (lf 3285391))) (node (node (lf 97318390292645) (lf 954875276826345512) (lf 97318390292645) (lf 97318390292645)) (node (lf 12249124496039062568972) (lf 828752501791981604) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 68727329169461) (lf 1062950676659535928) (lf 68727329169461) (lf 68727329169461)) (lf 15033720988))) (node (node (node (lf 4764917767) (lf 123158993141827) (lf 4764917767) (lf 4764917767)) (node (lf 134702591025317) (lf 9371864822732938641460) (lf 134702591025317) (lf 134702591025317)) (node (lf 23086153812) (lf 114362498113606) (lf 23086153812) (lf 23086153812)) (node (lf 141304359002305) (lf 936856485638996004) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 117110136316053) (lf 954863186761908278) (lf 117110136316053) (lf 117110136316053)) (node (lf 1466523) (lf 9372081013107238862932) (lf 1466523) (lf 1466523)) (node (lf 1925283) (lf 747687700647411720) (lf 1925283) (lf 1925283)) (node (lf 3359035) (lf 1153030368069730352) (lf 3359035) (lf 3359035))) (node (node (lf 1368103) (lf 15033958556) (lf 1368103) (lf 1368103)) (node (lf 117111747289221) (lf 127553751859304) (lf 117111747289221) (lf 117111747289221)) (node (lf 8389500973) (lf 140753461166088) (lf 8389500973) (lf 8389500973)) (node (lf 3219847) (lf 9076870070726705397868) (lf 3219847) (lf 3219847))) (node (node (lf 8707709976289488437388) (lf 1008906383632285740) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8707854109071898132676) (lf 140754334023716) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 139104664461493) (lf 936849887495389204) (lf 139104664461493) (lf 139104664461493)) (lf 109962102112296))) (node (node (node (lf 1155085) (lf 138553498820732) (lf 1155085) (lf 1155085)) (node (lf 93696104703966975552176150) (lf 9298077847537477845046) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 2056403) (lf 138005085552756) (lf 2056403) (lf 2056403)) (node (lf 3482023) (lf 9003056033251550101540) (lf 3482023) (lf 3482023))) (node (node (lf 118207768879251) (lf 1144024266716463176) (lf 118207768879251) (lf 118207768879251)) (node (lf 16980091061) (lf 91269867290632) (lf 16980091061) (lf 16980091061)) (node (lf 16443580645) (lf 1044926379994693640) (lf 16443580645) (lf 16443580645)) (node (lf 3375437) (lf 8707908139066776682552) (lf 3375437) (lf 3375437))) (node (node (lf 31339370061863) (lf 138553498763388) (lf 31339370061863) (lf 31339370061863)) (node (lf 8486466154191170060422) (lf 1130500273425743892) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1957999) (lf 9076590794773249785868) (lf 1957999) (lf 1957999)) (lf 10470228035)) (node (node (lf 131403384938639) (lf 1008918478260371500) (lf 131403384938639) (lf 131403384938639)) (node (lf 123159329734856) (lf 1098969578946330662) (lf 123159329734856) (lf 123159329734856)) (node (lf 9372058511608756486326) (lf 6789194535126662774806) (lf 9372058511608756486326) (lf 9372058511608756486326)) (lf 1144021519279570988)))) (node (node (node (node (lf 1335431) (lf 963877534855512118) (lf 1335431) (lf 1335431)) (node (lf 11879694508) (lf 1135012670891589678) (lf 11879694508) (lf 11879694508)) (node (lf 121510330671253) (lf 140749300785200) (lf 121510330671253) (lf 121510330671253)) (node (lf 2089211) (lf 1153052356557783062) (lf 2089211) (lf 2089211))) (node (node (lf 11678113926) (lf 139648446955646) (lf 11678113926) (lf 11678113926)) (node (lf 171527639564328) (lf 123159530963028) (lf 171527639564328) (lf 171527639564328)) (node (lf 17114603743) (lf 1108016360619688046) (lf 17114603743) (lf 17114603743)) (node (lf 3195173) (lf 8560172046994641551398) (lf 3195173) (lf 3195173))) (node (node (lf 103914386137229) (lf 810742501396086828) (lf 103914386137229) (lf 103914386137229)) (node (lf 141300197744817) (lf 135250333057032) (lf 141300197744817) (lf 141300197744817)) (node (lf 16040927463) (lf 140749836845064) (lf 16040927463) (lf 16040927463)) (node (lf 3490139) (lf 1153052359644790852) (lf 3490139) (lf 3490139))) (node (node (lf 11611234443) (lf 963870381587218472) (lf 11611234443) (lf 11611234443)) (node (lf 127557309112518) (lf 1044920335768289302) (lf 127557309112518) (lf 127557309112518)) (node (lf 202317522370608) (lf 792724803412164646) (lf 202317522370608) (lf 202317522370608)) (lf 95668451639342))) (node (node (node (lf 4630814725) (lf 15033983168) (lf 4630814725) (lf 4630814725)) (node (lf 64325255864341) (lf 7379517383576880857140) (lf 64325255864341) (lf 64325255864341)) (node (lf 135804116164807) (lf 1130512371275055172) (lf 135804116164807) (lf 135804116164807)) (node (lf 1720444884832141422) (lf 936845490522554404) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 10182981059645083369476) (lf 954858788715397166) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1007659) (lf 1144037464077221960) (lf 1007659) (lf 1007659)) (node (lf 106994141370981130044981282) (lf 130851414065160) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3408175) (lf 936849889374437424) (lf 3408175) (lf 3408175))) (node (node (lf 29140078338053) (lf 1144009973333737518) (lf 29140078338053) (lf 29140078338053)) (node (lf 1630403) (lf 85222084427796) (lf 1630403) (lf 1630403)) (node (lf 1925227) (lf 135253889826824) (lf 1925227) (lf 1925227)) (node (lf 3482023) (lf 1153056757825585222) (lf 3482023) (lf 3482023))) (node (node (lf 130303739125901) (lf 1135023662652096552) (lf 130303739125901) (lf 130303739125901)) (node (lf 114912724082885) (lf 891802896575283236) (lf 114912724082885) (lf 114912724082885)) (node (lf 13724904574675183108148) (lf 1107994369514717254) (lf 13724904574675183108148) (lf 13724904574675183108148)) (lf 138548935098435))) (node (node (node (lf 13355835527) (lf 1144026463994478659) (lf 13355835527) (lf 13355835527)) (node (lf 6936804533563976614036) (lf 1135030263480287284) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 761931) (lf 1130533262130511942) (lf 761931) (lf 761931)) (node (lf 17249050849) (lf 936857585150640164) (lf 17249050849) (lf 17249050849))) (node (node (lf 6641530511650192507012) (lf 1144014371111813174) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 2056347) (lf 1144052858850623612) (lf 2056347) (lf 2056347)) (node (lf 1876069) (lf 891802890870751240) (lf 1876069) (lf 1876069)) (node (lf 3350935) (lf 140751448440880) (lf 3350935) (lf 3350935))) (node (node (lf 100617059360903) (lf 963880281889751112) (lf 100617059360903) (lf 100617059360903)) (node (lf 8412670170696942895236) (lf 130852286742638) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 139104127639725) (lf 1071934786035892236) (lf 139104127639725) (lf 139104127639725)) (node (lf 3441021) (lf 1153056760509939822) (lf 3441021) (lf 3441021))) (node (node (lf 11142328842871013457958) (lf 918839888643194924) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 8707854107422429315212) (lf 1130504672680280102) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 69826975031351) (lf 9076861015148939018260) (lf 69826975031351) (lf 69826975031351)) (lf 117658683621416))) (node (node (node (lf 112710479093899) (lf 139653010145347) (lf 112710479093899) (lf 112710479093899)) (node (lf 105015777091735) (lf 9371909859828724056118) (lf 105015777091735) (lf 105015777091735)) (node (lf 9224371956932425629850) (lf 1062977065811017832) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3260681) (lf 9076861023945032040484) (lf 3260681) (lf 3260681))) (node (node (lf 819738705199775878) (lf 123159530635348) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 1564735) (lf 101165472088072) (lf 1564735) (lf 1564735)) (node (lf 15906676933) (lf 140748628738056) (lf 15906676933) (lf 15906676933)) (node (lf 3539277) (lf 1153052358839484472) (lf 3539277) (lf 3539277))) (node (node (lf 57728185999399) (lf 105564659351592) (lf 57728185999399) (lf 57728185999399)) (node (lf 57729259987013) (lf 114359612375060) (lf 57729259987013) (lf 57729259987013)) (node (lf 8523735087) (lf 1153030365653811212) (lf 8523735087) (lf 8523735087)) (lf 12886237336)) (node (node (lf 8781442908838841073806) (lf 9298122878036193493036) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 16309199059) (lf 140754334040102) (lf 16309199059) (lf 16309199059)) (node (lf 17249001705) (lf 9076590800270807924758) (lf 17249001705) (lf 17249001705)) (lf 123158389964846))))) (node (node (node (node (node (lf 155653) (lf 105565197197364) (lf 155653) (lf 155653)) (node (lf 26941189365801) (lf 864790096179003438) (lf 26941189365801) (lf 26941189365801)) (node (lf 1744981) (lf 891809493645049904) (lf 1744981) (lf 1744981)) (node (lf 16443580601) (lf 9076680872263355498518) (lf 16443580601) (lf 16443580601))) (node (node (lf 112711552966797) (lf 94568470216748) (lf 112711552966797) (lf 112711552966797)) (node (lf 135801968320663) (lf 954873085050912840) (lf 135801968320663) (lf 135801968320663)) (node (lf 15101305045) (lf 1130538761970434152) (lf 15101305045) (lf 15101305045)) (node (lf 3195157) (lf 936845490656772134) (lf 3195157) (lf 3195157))) (node (node (lf 963870385950048390) (lf 138553498730620) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 8523341871) (lf 138001997414408) (lf 8523341871) (lf 8523341871)) (node (lf 1892455) (lf 1044931877552914440) (lf 1892455) (lf 1892455)) (node (lf 3539279) (lf 9076689904751377694788) (lf 3539279) (lf 3539279))) (node (node (lf 31338833158153) (lf 105564793585704) (lf 31338833158153) (lf 31338833158153)) (node (lf 7047028805) (lf 1130533258775068692) (lf 7047028805) (lf 7047028805)) (node (lf 139654017663206) (lf 1153052355886694412) (lf 139654017663206) (lf 139654017663206)) (lf 112160387203139))) (node (node (node (lf 1335443) (lf 109964049014856) (lf 1335443) (lf 1335443)) (node (lf 3691421747) (lf 1008918478394589230) (lf 3691421747) (lf 3691421747)) (node (lf 1098995421161226388) (lf 138002669436984) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 14020088513050675347516) (lf 6789149506826970382372) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 401417) (lf 117657945423912) (lf 401417) (lf 401417)) (node (lf 12953526455) (lf 1144031965982212182) (lf 12953526455) (lf 12953526455)) (node (lf 1153045214564942032) (lf 792710503452475400) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3211559) (lf 1044949473900167206) (lf 3211559) (lf 3211559))) (node (node (lf 990895282651873420) (lf 963864888726962220) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 869299194305118384) (lf 792718755963994124) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 16040911047) (lf 1071964470836232200) (lf 16040911047) (lf 16040911047)) (node (lf 3195235) (lf 140751448621126) (lf 3195235) (lf 3195235))) (node (node (lf 1417261) (lf 15033958440) (lf 1417261) (lf 1417261)) (node (lf 13758980235) (lf 1107970730551590934) (lf 13758980235) (lf 13758980235)) (node (lf 16443662547) (lf 828759097989333040) (lf 16443662547) (lf 16443662547)) (lf 12886179907))) (node (node (node (lf 13221666949) (lf 139651064529022) (lf 13221666949) (lf 13221666949)) (node (lf 93091568025198314593222676) (lf 918839889180065844) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1108007568553951430) (lf 1062957274601717828) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 9445881521099734106334) (lf 1153018272636338212) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 117108525670547) (lf 900818891721736244) (lf 117108525670547) (lf 117108525670547)) (node (lf 1548443) (lf 1008923977966075980) (lf 1548443) (lf 1548443)) (node (lf 1876131) (lf 738672804676943880) (lf 1876131) (lf 1876131)) (node (lf 3424565) (lf 7305793455477668479024) (lf 3424565) (lf 3424565))) (node (node (lf 99517413499013) (lf 918834390011314230) (lf 99517413499013) (lf 99517413499013)) (node (lf 97926681079912863791333380) (lf 101165472792632) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16040943819) (lf 1108013059601661960) (lf 16040943819) (lf 16040943819)) (node (lf 3342709) (lf 1099008065410072684) (lf 3342709) (lf 3342709))) (node (node (lf 130304007577741) (lf 7379481350381815316524) (lf 130304007577741) (lf 130304007577741)) (node (lf 130306155323589) (lf 1130531060825522212) (lf 130306155323589) (lf 130306155323589)) (node (lf 139104664576181) (lf 1062977064938602600) (lf 139104664576181) (lf 139104664576181)) (lf 94568939094056))) (node (node (node (lf 9740205152082650513412) (lf 1135023662652096579) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1499191) (lf 123158188703798) (lf 1499191) (lf 1499191)) (node (lf 2056413) (lf 140754334302278) (lf 2056413) (lf 2056413)) (node (lf 3187075) (lf 1044949473765949476) (lf 3187075) (lf 3187075))) (node (node (lf 7822230220957885309060) (lf 138551351246972) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 8389107757) (lf 16845488136) (lf 8389107757) (lf 8389107757)) (node (lf 7852630117) (lf 1107975676205760520) (lf 7852630117) (lf 7852630117)) (node (lf 3293509) (lf 9076861030542101807152) (lf 3293509) (lf 3293509))) (node (node (lf 1035923583015338118) (lf 123158993797196) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 127008023060679) (lf 17181139086) (lf 127008023060679) (lf 127008023060679)) (node (lf 139104127393965) (lf 6493992581253686394892) (lf 139104127393965) (lf 139104127393965)) (lf 3383707)) (node (node (lf 105015240155303) (lf 1144019870012129324) (lf 105015240155303) (lf 105015240155303)) (node (lf 22415261770) (lf 138002669289510) (lf 22415261770) (lf 22415261770)) (node (lf 17114783975) (lf 936838892513165334) (lf 17114783975) (lf 17114783975)) (lf 139648916504616)))) (node (node (node (node (lf 1106053) (lf 123158390014004) (lf 1106053) (lf 1106053)) (node (lf 3288719401) (lf 9297969756748374245422) (lf 3288719401) (lf 3288719401)) (node (lf 7852433429) (lf 1044931880975925296) (lf 7852433429) (lf 7852433429)) (node (lf 140753999134904) (lf 9002902903167637831702) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 918828892453707914) (lf 12886179992) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 9076626847213796245654) (lf 1144024269400817736) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14832804045) (lf 1099008061853302892) (lf 14832804045) (lf 14832804045)) (node (lf 3359007) (lf 7231952430489609371686) (lf 3359007) (lf 3359007))) (node (node (lf 101165338640532) (lf 95667980976168) (lf 101165338640532) (lf 101165338640532)) (node (lf 17114341567) (lf 138004279394312) (lf 17114341567) (lf 17114341567)) (node (lf 7047274535) (lf 140749299908616) (lf 7047274535) (lf 7047274535)) (node (lf 3211609) (lf 140751448604740) (lf 3211609) (lf 3211609))) (node (node (lf 57728186064937) (lf 123156979630120) (lf 57728186064937) (lf 57728186064937)) (node (lf 114912455614661) (lf 140754333892628) (lf 114912455614661) (lf 114912455614661)) (node (lf 139654017630382) (lf 1107967981235650582) (lf 139654017630382) (lf 139654017630382)) (lf 15033983128))) (node (node (node (lf 872488965) (lf 112163071557699) (lf 872488965) (lf 872488965)) (node (lf 12282388627) (lf 1008923975952810030) (lf 12282388627) (lf 12282388627)) (node (lf 7986667603) (lf 1130533261190987832) (lf 7986667603) (lf 7986667603)) (node (lf 141304224719085) (lf 8560036937906308562980) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10134659219) (lf 105564660236332) (lf 10134659219) (lf 10134659219)) (node (lf 12416622745) (lf 7822338331533634011208) (lf 12416622745) (lf 12416622745)) (node (lf 140752589668560) (lf 140746883694600) (lf 140752589668560) (lf 140752589668560)) (node (lf 3424553) (lf 1153049059096592422) (lf 3424553) (lf 3424553))) (node (node (lf 319523) (lf 819750800162471982) (lf 319523) (lf 319523)) (node (lf 1153027620231119024) (lf 1130512367516958732) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15503777959) (lf 1044943972181000200) (lf 15503777959) (lf 15503777959)) (node (lf 3260777) (lf 1153049061244076102) (lf 3260777) (lf 3260777))) (node (node (lf 90673421184014633310388236) (lf 963880277192015912) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 59928551710733) (lf 1130494776941264932) (lf 59928551710733) (lf 59928551710733)) (node (lf 16309182643) (lf 1107982274886811696) (lf 16309182643) (lf 16309182643)) (lf 112163273539660))) (node (node (node (lf 2617319431) (lf 123158725681224) (lf 2617319431) (lf 2617319431)) (node (lf 134702322573461) (lf 1144019870549000244) (lf 134702322573461) (lf 134702322573461)) (node (lf 1108007568553853078) (lf 1130537660042870852) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 9408965512754617893054) (lf 8707691955289546227748) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 117108525703317) (lf 1144013271600185396) (lf 117108525703317) (lf 117108525703317)) (node (lf 1564827) (lf 9372081008709192351820) (lf 1564827) (lf 1564827)) (node (lf 1892515) (lf 1044917583901540360) (lf 1892515) (lf 1892515)) (node (lf 3178809) (lf 936857585955946544) (lf 3178809) (lf 3178809))) (node (node (lf 1026915284114751620) (lf 112163072213068) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 125907840344261) (lf 138001998004294) (lf 125907840344261) (lf 125907840344261)) (node (lf 8389501035) (lf 1108015258624950280) (lf 8389501035) (lf 8389501035)) (node (lf 3342711) (lf 9076861061328427384936) (lf 3342711) (lf 3342711))) (node (node (lf 8707655931444491223180) (lf 9371756731943835041836) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 130306960629957) (lf 1130537657895387172) (lf 130306960629957) (lf 130306960629957)) (node (lf 16443547861) (lf 140753998299254) (lf 16443547861) (lf 16443547861)) (lf 100066497314856))) (node (node (node (lf 11476787339) (lf 1135024762163740739) (lf 11476787339) (lf 11476787339)) (node (lf 65424633159703) (lf 7896107283534492270646) (lf 65424633159703) (lf 65424633159703)) (node (lf 2056415) (lf 138004548681836) (lf 2056415) (lf 2056415)) (node (lf 3350935) (lf 1107999868549251108) (lf 3350935) (lf 3350935))) (node (node (lf 5838921751) (lf 963880281621315656) (lf 5838921751) (lf 5838921751)) (node (lf 16980123837) (lf 137998775795720) (lf 16980123837) (lf 16980123837)) (node (lf 7852564517) (lf 882796790993436680) (lf 7852564517) (lf 7852564517)) (node (lf 3260743) (lf 1153029269094957112) (lf 3260743) (lf 3260743))) (node (node (lf 31338833174565) (lf 123159664885846) (lf 31338833174565) (lf 31338833174565)) (node (lf 1035945575462789314) (lf 747682760227078164) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1135037413930401964) (lf 6789149493632830849036) (lf 1135037413930401964) (lf 1135037413930401964)) (lf 3506559)) (node (node (lf 131404458762415) (lf 1008916279237083180) (lf 131404458762415) (lf 131404458762415)) (node (lf 14027423944) (lf 1130533259983028262) (lf 14027423944) (lf 14027423944)) (node (lf 16577781943) (lf 6494001593950499291158) (lf 16577781943) (lf 16577781943)) (lf 123156846370860)))) (node (node (node (node (lf 1597573) (lf 900819991971561526) (lf 1597573) (lf 1597573)) (node (lf 401453) (lf 9297978763947629002798) (lf 401453) (lf 401453)) (node (lf 117112149942421) (lf 1130534360165761072) (lf 117112149942421) (lf 117112149942421)) (node (lf 1024123) (lf 9076843001849941131286) (lf 1024123) (lf 1024123))) (node (node (lf 9597698182) (lf 117658214400086) (lf 9597698182) (lf 9597698182)) (node (lf 31339772813353) (lf 1135019269169315916) (lf 31339772813353) (lf 31339772813353)) (node (lf 14832738461) (lf 140754334613612) (lf 14832738461) (lf 14832738461)) (node (lf 3490079) (lf 8707691956389057855526) (lf 3490079) (lf 3490079))) (node (node (lf 1286299) (lf 112160655638568) (lf 1286299) (lf 1286299)) (node (lf 1144019871287656622) (lf 138004682096648) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 7986798663) (lf 1044936275599491080) (lf 7986798663) (lf 7986798663)) (node (lf 3359067) (lf 9003074065242245660740) (lf 3359067) (lf 3359067))) (node (node (lf 3154485291) (lf 963869282075574312) (lf 3154485291) (lf 3154485291)) (node (lf 1044949476249747652) (lf 882790749182656534) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 7315726385) (lf 828752500919566372) (lf 7315726385) (lf 7315726385)) (lf 139648178307139))) (node (node (node (lf 4630618117) (lf 117660629778499) (lf 4630618117) (lf 4630618117)) (node (lf 64324987412517) (lf 1144037462332391470) (lf 64324987412517) (lf 64324987412517)) (node (lf 65426781003799) (lf 1130538758749208632) (lf 65426781003799) (lf 65426781003799)) (node (lf 9445872513899808129212) (lf 6789194542823244169252) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 7748434236364146507923) (lf 1144008873553674284) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 516147) (lf 9371900862525073948744) (lf 516147) (lf 516147)) (node (lf 827459) (lf 13959806984) (lf 827459) (lf 827459)) (node (lf 3457325) (lf 1153051258119880742) (lf 3457325) (lf 3457325))) (node (node (lf 1466531) (lf 963865988238589998) (lf 1466531) (lf 1466531)) (node (lf 614467) (lf 1130534357749841932) (lf 614467) (lf 614467)) (node (lf 15638257865) (lf 140750776483848) (lf 15638257865) (lf 15638257865)) (node (lf 3375473) (lf 1153051260267364422) (lf 3375473) (lf 3375473))) (node (node (lf 97318390292621) (lf 123158993141800) (lf 97318390292621) (lf 97318390292621)) (node (lf 12249124504285601153036) (lf 1130504672546062372) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 13724936101522781798484) (lf 140749837549624) (lf 13724936101522781798484) (lf 13724936101522781798484)) (lf 15033663555))) (node (node (node (lf 4765048839) (lf 123158994116684) (lf 4765048839) (lf 4765048839)) (node (lf 134702591025301) (lf 1008922876843819060) (lf 134702591025301) (lf 134702591025301)) (node (lf 189121772027976) (lf 138002669551686) (lf 189121772027976) (lf 189121772027976)) (node (lf 17249067233) (lf 8560172045895129923620) (lf 17249067233) (lf 17249067233))) (node (node (lf 99516339626117) (lf 963870386016665654) (lf 99516339626117) (lf 99516339626117)) (node (lf 2056371) (lf 1135030265761988694) (lf 2056371) (lf 2056371)) (node (lf 1990851) (lf 792723697592205320) (lf 1990851) (lf 1990851)) (node (lf 3391803) (lf 1044949474571255856) (lf 3391803) (lf 3391803))) (node (node (lf 30239724216359) (lf 138551351279740) (lf 30239724216359) (lf 30239724216359)) (node (lf 8412670172896167502018) (lf 138004279705704) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7315497005) (lf 140753863868424) (lf 7315497005) (lf 7315497005)) (node (lf 3375485) (lf 9076897092324469669996) (lf 3375485) (lf 3375485))) (node (node (lf 1433647) (lf 9297978762848117375020) (lf 1433647) (lf 1433647)) (node (lf 8117504253868195217548) (lf 792724804284579878) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 9298262528114529304756) (lf 8707754996888236507156) (lf 9298262528114529304756) (lf 9298262528114529304756)) (lf 109964249595944))) (node (node (node (lf 3020005387) (lf 138553498501187) (lf 3020005387) (lf 3020005387)) (node (lf 93696104730988573316399126) (lf 1008922876978036790) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1728667) (lf 138005219770486) (lf 1728667) (lf 1728667)) (node (lf 3383707) (lf 9076843009546522525732) (lf 3383707) (lf 3383707))) (node (node (lf 100615582834823) (lf 963882480644571212) (lf 100615582834823) (lf 100615582834823)) (node (lf 12684992669) (lf 137999849668616) (lf 12684992669) (lf 12684992669)) (node (lf 15638241477) (lf 1062940778772611080) (lf 15638241477) (lf 15638241477)) (node (lf 3391821) (lf 8781713129760258621496) (lf 3391821) (lf 3391821))) (node (node (lf 26940786663433) (lf 139653010391166) (lf 26940786663433) (lf 26940786663433)) (node (lf 1035945575395639430) (lf 1130504671472320532) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 8523735147) (lf 936849886958518284) (lf 8523735147) (lf 8523735147)) (lf 10939990056)) (node (node (lf 131404458745999) (lf 1008922876306948140) (lf 131404458745999) (lf 131404458745999)) (node (lf 1728595) (lf 1130537658029604902) (lf 1728595) (lf 1728595)) (node (lf 17249001717) (lf 7231916392896497319958) (lf 17249001717) (lf 17249001717)) (lf 819750800632234030)))) (node (node (node (node (lf 1597575) (lf 123157517459510) (lf 1597575) (lf 1597575)) (node (lf 105564995961004) (lf 1144019870146347054) (lf 105564995961004) (lf 105564995961004)) (node (lf 134704470204565) (lf 140754334122032) (lf 134704470204565) (lf 134704470204565)) (node (lf 2056435) (lf 9076897045045469675542) (lf 2056435) (lf 2056435))) (node (node (lf 95667109314694) (lf 98966247473192) (lf 95667109314694) (lf 95667109314694)) (node (lf 106115288719541) (lf 1135023667215827028) (lf 106115288719541) (lf 106115288719541)) (node (lf 17114587351) (lf 1130538762373087342) (lf 17114587351) (lf 17114587351)) (node (lf 3260709) (lf 8707745999584586399782) (lf 3260709) (lf 3260709))) (node (node (lf 121506572181645) (lf 105564660269100) (lf 121506572181645) (lf 121506572181645)) (node (lf 106115557171377) (lf 138005219033096) (lf 106115557171377) (lf 106115557171377)) (node (lf 16577798375) (lf 891820483057057800) (lf 16577798375) (lf 16577798375)) (node (lf 3539291) (lf 1153055658179723332) (lf 3539291) (lf 3539291))) (node (node (lf 15772000427) (lf 123157516566568) (lf 15772000427) (lf 15772000427)) (node (lf 127557309112516) (lf 1130531059885998102) (lf 127557309112516) (lf 127557309112516)) (node (lf 202317522337840) (lf 828753600431194150) (lf 202317522337840) (lf 202317522337840)) (lf 98966986522676))) (node (node (node (lf 10000375941) (lf 138551351337084) (lf 10000375941) (lf 10000375941)) (node (lf 64324987297813) (lf 1008906384169156660) (lf 64324987297813) (lf 64324987297813)) (node (lf 118211661586583) (lf 114362363895876) (lf 118211661586583) (lf 118211661586583)) (node (lf 1720444884832141374) (lf 8560081973902582349860) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 1243039680132456452) (lf 963865987970154542) (lf 1243039680132456452) (lf 1243039680132456452)) (node (lf 11585104751533025017898) (lf 9372081006510169096264) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 1892581) (lf 891794094777597960) (lf 1892581) (lf 1892581)) (node (lf 3440943) (lf 8560118009296671146032) (lf 3440943) (lf 3440943))) (node (node (lf 55528894341157) (lf 105565197140020) (lf 55528894341157) (lf 55528894341157)) (node (lf 1663171) (lf 85222218645526) (lf 1663171) (lf 1663171)) (node (lf 7449976939) (lf 17181573128) (lf 7449976939) (lf 7449976939)) (node (lf 3506545) (lf 1062977069367787624) (lf 3506545) (lf 3506545))) (node (node (lf 103915728511141) (lf 1144031961552699432) (lf 103915728511141) (lf 103915728511141)) (node (lf 130305886871749) (lf 1130512369127571492) (lf 130305886871749) (lf 130305886871749)) (node (lf 13724936101521842143284) (lf 140750777073734) (lf 13724936101521842143284) (lf 13724936101521842143284)) (lf 138551552606332))) (node (node (node (lf 11208417415) (lf 1144026468625399884) (lf 11208417415) (lf 11208417415)) (node (lf 9002857885867424759972) (lf 1144037462735044660) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1558312547454173258) (lf 1071965573368102982) (lf 1558312547454173258) (lf 1558312547454173258)) (node (lf 17249050817) (lf 8560181053094384680996) (lf 17249050817) (lf 17249050817))) (node (node (lf 7822122132367603810436) (lf 109964048924744) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 9224227824150015983770) (lf 96767426125872) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 7315726437) (lf 114360215437320) (lf 7315726437) (lf 7315726437)) (node (lf 3547567) (lf 9003056039848619868208) (lf 3547567) (lf 3547567))) (node (node (lf 127005875364007) (lf 123158725361736) (lf 127005875364007) (lf 127005875364007)) (node (lf 8412670172895966150788) (lf 130851414171758) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 130307900154029) (lf 8559955859918876213260) (lf 130307900154029) (lf 130307900154029)) (lf 3473789)) (node (node (lf 11142328850567662002218) (lf 954868685662224428) (lf 11142328850567662002218) (lf 11142328850567662002218)) (node (lf 8707854109071898083468) (lf 882796796832153638) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 13798700558169410289718) (lf 1153052356423565332) (lf 13798700558169410289718) (lf 13798700558169410289718)) (lf 117660831105064))) (node (node (node (lf 112711552835723) (lf 139653010710654) (lf 112711552835723) (lf 112711552835723)) (node (lf 101717107859607) (lf 1135030263614505014) (lf 101717107859607) (lf 101717107859607)) (node (lf 1810525) (lf 1130533264412213352) (lf 1810525) (lf 1810525)) (node (lf 3293449) (lf 1153051257985663012) (lf 3293449) (lf 3293449))) (node (node (lf 963853893275631750) (lf 1144030863786229844) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 4228309039) (lf 138001057775624) (lf 4228309039) (lf 4228309039)) (node (lf 15906676901) (lf 828759092217905160) (lf 15906676901) (lf 15906676901)) (node (lf 3359055) (lf 936857587298123844) (lf 3359055) (lf 3359055))) (node (node (lf 57727112241161) (lf 918828887084204072) (lf 57727112241161) (lf 57727112241161)) (node (lf 40136939708425) (lf 138002669142036) (lf 40136939708425) (lf 40136939708425)) (node (lf 909359) (lf 1153049057351761932) (lf 909359) (lf 909359)) (lf 12886147139)) (node (node (lf 8781505959783715651726) (lf 1135030262943416364) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14295916691) (lf 828759098861748272) (lf 14295916691) (lf 14295916691)) (node (lf 17249001657) (lf 7305739397988488773654) (lf 17249001657) (lf 17249001657)) (lf 1135002774548742190))))) (node (node (node (node (node (lf 548869) (lf 900818892459933748) (lf 548869) (lf 548869)) (node (lf 3288719405) (lf 7527082325669036064814) (lf 3288719405) (lf 3288719405)) (node (lf 5704933445) (lf 1130512369932877872) (lf 5704933445) (lf 5704933445)) (node (lf 17248886969) (lf 1153029266813255702) (lf 17248886969) (lf 17248886969))) (node (node (lf 774704907278172292) (lf 95667981844526) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 7010591510958326464662) (lf 963880284305670216) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101305037) (lf 140753058881640) (lf 15101305037) (lf 15101305037)) (node (lf 3277077) (lf 8560081975002093977638) (lf 3277077) (lf 3277077))) (node (node (lf 101715094462613) (lf 139653010358398) (lf 101715094462613) (lf 101715094462613)) (node (lf 1040447) (lf 13959913480) (lf 1040447) (lf 1040447)) (node (lf 7449944167) (lf 1062946276330831880) (lf 7449944167) (lf 7449944167)) (node (lf 3391829) (lf 1153030369411907652) (lf 3391829) (lf 3391829))) (node (node (lf 57728185999397) (lf 900815587817930792) (lf 57728185999397) (lf 57728185999397)) (node (lf 4899512329) (lf 1071941933398343700) (lf 4899512329) (lf 4899512329)) (node (lf 1144045712696983726) (lf 792716007319142422) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 116559172534356))) (node (node (node (lf 1597587) (lf 109964048269379) (lf 1597587) (lf 1597587)) (node (lf 12282405043) (lf 9371864819434403758126) (lf 12282405043) (lf 12282405043)) (node (lf 9003002017000365523092) (lf 1044936279022436408) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 14020088513050675216444) (lf 7231871364596804927524) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 149536802701320) (lf 15033630760) (lf 149536802701320) (lf 149536802701320)) (node (lf 12416639129) (lf 138553499058300) (lf 12416639129) (lf 12416639129)) (node (lf 123709958095056) (lf 114358604627976) (lf 123709958095056) (lf 123709958095056)) (node (lf 3260711) (lf 8707908129171172032550) (lf 3260711) (lf 3260711))) (node (node (lf 8117414155484147122316) (lf 123156846313516) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 9445602264933595545776) (lf 1130500272888872972) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 16040911015) (lf 1107993268392067080) (lf 16040911015) (lf 16040911015)) (node (lf 3309923) (lf 8707908146763358076998) (lf 3309923) (lf 3309923))) (node (node (lf 59926403964941) (lf 138551351017512) (lf 59926403964941) (lf 59926403964941)) (node (lf 1053954476615417994) (lf 140747891458070) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16443662515) (lf 1044931880103510064) (lf 16443662515) (lf 16443662515)) (lf 13087801500))) (node (node (node (lf 13221798021) (lf 954873077803057187) (lf 13221798021) (lf 13221798021)) (node (lf 101716973740197) (lf 963875885453852724) (lf 101716973740197) (lf 101716973740197)) (node (lf 999917328870719638) (lf 1130533261996294212) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 9445881521099734106302) (lf 7231952429390097743908) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 117110136283283) (lf 954862087250280500) (lf 117110136283283) (lf 117110136283283)) (node (lf 2056381) (lf 9298122895628379537484) (lf 2056381) (lf 2056381)) (node (lf 1925351) (lf 747680004065902600) (lf 1925351) (lf 1925351)) (node (lf 3408183) (lf 8560172052492199690288) (lf 3408183) (lf 3408183))) (node (node (lf 125906229502117) (lf 123157517402166) (lf 125906229502117) (lf 125906229502117)) (node (lf 97926681115941660810297348) (lf 138001058480184) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16040943787) (lf 140753058463752) (lf 16040943787) (lf 16040943787)) (node (lf 3211639) (lf 1108015264664830060) (lf 3211639) (lf 3211639))) (node (node (lf 130303739076749) (lf 1008901985585709100) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912724033677) (lf 1062939682415673380) (lf 114912724033677) (lf 114912724033677)) (node (lf 16980549861) (lf 1108015260235645036) (lf 16980549861) (lf 16980549861)) (lf 95668450738216))) (node (node (node (lf 9597722763) (lf 1144030862041055299) (lf 9597722763) (lf 9597722763)) (node (lf 31339772698647) (lf 1135012671428460598) (lf 31339772698647) (lf 31339772698647)) (node (lf 1810587) (lf 127557308735592) (lf 1810587) (lf 1810587)) (node (lf 3285391) (lf 1062963872275464228) (lf 3285391) (lf 3285391))) (node (node (lf 1237015) (lf 139650862874750) (lf 1237015) (lf 1237015)) (node (lf 12953559221) (lf 85222083428360) (lf 12953559221) (lf 12953559221)) (node (lf 7315693637) (lf 140748494503944) (lf 7315693637) (lf 7315693637)) (node (lf 3342661) (lf 1153051258790969392) (lf 3342661) (lf 3342661))) (node (node (lf 1035927981061849222) (lf 1135019266753396812) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 118210990497927) (lf 17181925518) (lf 118210990497927) (lf 118210990497927)) (node (lf 1135037413930598604) (lf 6789140486433576091660) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 3408255)) (node (node (lf 97318524477583) (lf 7527172396562072010796) (lf 97318524477583) (lf 97318524477583)) (node (lf 22415261766) (lf 1044926383417786406) (lf 22415261766) (lf 22415261766)) (node (lf 17114783959) (lf 8560027923010472411158) (lf 17114783959) (lf 17114783959)) (lf 819749701120606252)))) (node (node (node (node (lf 1138821) (lf 1135006073083625524) (lf 1138821) (lf 1138821)) (node (lf 401455) (lf 9371756733043346669614) (lf 401455) (lf 401455)) (node (lf 64327135043605) (lf 1130531061630828592) (lf 64327135043605) (lf 64327135043605)) (node (lf 135256306679992) (lf 1153030366324899862) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 7527046286980775231620) (lf 109961633005640) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 9076653869361651826838) (lf 954875284074168396) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16980353237) (lf 1130537662727225452) (lf 16980353237) (lf 16980353237)) (node (lf 3408159) (lf 7305739406784581795878) (lf 3408159) (lf 3408159))) (node (node (lf 101165338640532) (lf 98966515908648) (lf 101165338640532) (lf 101165338640532)) (node (lf 12819292335) (lf 129752774836232) (lf 12819292335) (lf 12819292335)) (node (lf 7986864231) (lf 882806686598234120) (lf 7986864231) (lf 7986864231)) (node (lf 3277145) (lf 8707908145663846449220) (lf 3277145) (lf 3277145))) (node (node (lf 57727649128457) (lf 819754091852234792) (lf 57727649128457) (lf 57727649128457)) (node (lf 128106595147973) (lf 1130493676490096662) (lf 128106595147973) (lf 128106595147973)) (node (lf 7449976937) (lf 140747555848214) (lf 7449976937) (lf 7449976937)) (lf 138549405089916))) (node (node (node (lf 1409359877) (lf 116561118781524) (lf 1409359877) (lf 1409359877)) (node (lf 16308953267) (lf 9298122879135705120814) (lf 16308953267) (lf 16308953267)) (node (lf 7986667591) (lf 1071957876786708536) (lf 7986667591) (lf 7986667591)) (node (lf 9445872513900345131228) (lf 8707610890496253411364) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 12013707411) (lf 900814493675225132) (lf 12013707411) (lf 12013707411)) (node (lf 12953526425) (lf 1008918480139419720) (lf 12953526425) (lf 12953526425)) (node (lf 140752589652176) (lf 90169483231240) (lf 140752589652176) (lf 140752589652176)) (node (lf 3375405) (lf 8781713119864653971494) (lf 3375405) (lf 3375405))) (node (node (lf 1351843) (lf 105564794486830) (lf 1351843) (lf 1351843)) (node (lf 1153027620096901296) (lf 138002669076492) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 1908841) (lf 1062958370958917640) (lf 1908841) (lf 1908841)) (node (lf 3309929) (lf 8781713137456840015942) (lf 3309929) (lf 3309929))) (node (node (lf 90673421238059478307651596) (lf 1135017065582231592) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 59928551661581) (lf 792723704772952100) (lf 59928551661581) (lf 59928551661581)) (node (lf 9224480056519836713138) (lf 140749300678704) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 117658684194902))) (node (node (node (lf 4764803079) (lf 954875276826345539) (lf 4764803079) (lf 4764803079)) (node (lf 103916265447589) (lf 7896107282434980642868) (lf 103916265447589) (lf 103916265447589)) (node (lf 9076798001593970114710) (lf 1130538759554515012) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17249067261) (lf 9002839860469435924516) (lf 17249067261) (lf 17249067261))) (node (node (lf 99516071190661) (lf 900819991233364022) (lf 99516071190661) (lf 99516071190661)) (node (lf 2056383) (lf 1135030265627770964) (lf 2056383) (lf 2056383)) (node (lf 1990891) (lf 1062931982679457800) (lf 1990891) (lf 1990891)) (node (lf 3211577) (lf 8560181059691454447664) (lf 3211577) (lf 3211577))) (node (node (lf 1026919682161262724) (lf 116561118724180) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 112713432342661) (lf 13959913614) (lf 112713432342661) (lf 112713432342661)) (node (lf 68726792478797) (lf 140753326931976) (lf 68726792478797) (lf 68726792478797)) (node (lf 3449251) (lf 1153055660595642472) (lf 3449251) (lf 3449251))) (node (node (lf 8707709976289488486540) (lf 864791195556429868) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 130305886822541) (lf 1130538757407031332) (lf 130305886822541) (lf 130305886822541)) (node (lf 16443547829) (lf 6493992585651732906004) (lf 16443547829) (lf 16443547829)) (lf 12886237224))) (node (node (node (lf 13624270987) (lf 1144031961552699459) (lf 13624270987) (lf 13624270987)) (node (lf 93696104730989123407855654) (lf 9298059833138968330294) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1826971) (lf 130855843618926) (lf 1826971) (lf 1826971)) (node (lf 3416479) (lf 140751448342564) (lf 3416479) (lf 3416479))) (node (node (lf 10256777044238822162438) (lf 123158725328968) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 12685058221) (lf 90170355646472) (lf 12685058221) (lf 12685058221)) (node (lf 6778560549) (lf 891803990382395400) (lf 6778560549) (lf 6778560549)) (node (lf 3293511) (lf 8707755016679445807160) (lf 3293511) (lf 3293511))) (node (node (lf 22542605918217) (lf 1135024764311535702) (lf 22542605918217) (lf 22542605918217)) (node (lf 963880284776317062) (lf 1130494775867523092) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 9298226494919463764140) (lf 936845488911941644) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3539327)) (node (node (lf 131403519221903) (lf 9371846803936382615596) (lf 131403519221903) (lf 131403519221903)) (node (lf 15034097868) (lf 1071947981182058534) (lf 15034097868) (lf 15034097868)) (node (lf 16577650871) (lf 7305658333195195957270) (lf 16577650871) (lf 16577650871)) (lf 123158389948460)))) (node (node (node (node (lf 1138823) (lf 918834384642531382) (lf 1138823) (lf 1138823)) (node (lf 401449) (lf 918839888777412654) (lf 401449) (lf 401449)) (node (lf 134704470319253) (lf 1130537658700693552) (lf 134704470319253) (lf 134704470319253)) (node (lf 1040507) (lf 1153049058022850582) (lf 1040507) (lf 1040507))) (node (node (lf 95667109314694) (lf 15033663640) (lf 95667109314694) (lf 95667109314694)) (node (lf 1405154423445291048) (lf 1144026468424073292) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 16980353181) (lf 1099009161364930670) (lf 16980353181) (lf 16980353181)) (node (lf 3522847) (lf 9002839861568947552294) (lf 3522847) (lf 3522847))) (node (node (lf 1269907) (lf 15033663528) (lf 1269907) (lf 1269907)) (node (lf 106115691389105) (lf 134150821412872) (lf 106115691389105) (lf 106115691389105)) (node (lf 7986798631) (lf 1062950674377408520) (lf 7986798631) (lf 7986798631)) (node (lf 3391835) (lf 9076861041537218084932) (lf 3391835) (lf 3391835))) (node (node (lf 3020251147) (lf 123157382332456) (lf 3020251147) (lf 3020251147)) (node (lf 114362699792580) (lf 1130511268676403222) (lf 114362699792580) (lf 114362699792580)) (node (lf 1657385143260479536) (lf 114360216305700) (lf 1657385143260479536) (lf 1657385143260479536)) (lf 10940022824))) (node (node (node (lf 2483200005) (lf 15033958563) (lf 2483200005) (lf 2483200005)) (node (lf 31339638464533) (lf 9372080992216517935150) (lf 31339638464533) (lf 31339638464533)) (node (lf 65426780905495) (lf 140754334187576) (lf 65426780905495) (lf 65426780905495)) (node (lf 9335178535360133824700) (lf 7231916400593078714404) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1220629) (lf 900815593186852910) (lf 1220629) (lf 1220629)) (node (lf 516139) (lf 9371909869724328706120) (lf 516139) (lf 516139)) (node (lf 827427) (lf 127552879132680) (lf 827427) (lf 827427)) (node (lf 3522861) (lf 7231952435987167510576) (lf 3522861) (lf 3522861))) (node (node (lf 1351717) (lf 123156980531246) (lf 1351717) (lf 1351717)) (node (lf 680003) (lf 1130537656284774412) (lf 680003) (lf 680003)) (node (lf 15638241481) (lf 127557308317704) (lf 15638241481) (lf 15638241481)) (node (lf 3408241) (lf 1153052359779008582) (lf 3408241) (lf 3408241))) (node (node (lf 130304007577771) (lf 1135019264605519912) (lf 130304007577771) (lf 130304007577771)) (node (lf 100344827939107644646129676) (lf 882795697320525860) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 13724936101522781798452) (lf 114362363789380) (lf 13724936101522781798452) (lf 13724936101522781798452)) (lf 15033983132))) (node (node (node (lf 10134610055) (lf 1135019264605519939) (lf 10134610055) (lf 10134610055)) (node (lf 103915996881045) (lf 9298113875234985246772) (lf 103915996881045) (lf 103915996881045)) (node (lf 23086153800) (lf 1130531063107223622) (lf 23086153800) (lf 23086153800)) (node (lf 17249067201) (lf 8707745998485074772004) (lf 17249067201) (lf 17249067201))) (node (node (lf 117110136348821) (lf 123157517369398) (lf 117110136348821) (lf 117110136348821)) (node (lf 1400987) (lf 1144037465016746070) (lf 1400987) (lf 1400987)) (node (lf 1990819) (lf 828752495148040200) (lf 1990819) (lf 1990819)) (node (lf 3473723) (lf 1062963873080770608) (lf 3473723) (lf 3473723))) (node (node (lf 88859811084653856798556166) (lf 139650862907518) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7822338331541218279556) (lf 129752775114860) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 68726792233005) (lf 140753998102536) (lf 68726792233005) (lf 68726792233005)) (node (lf 3391869) (lf 1153056760375722092) (lf 3391869) (lf 3391869))) (node (node (lf 61026184060967) (lf 9371765739143089799212) (lf 61026184060967) (lf 61026184060967)) (node (lf 8707800064226900869260) (lf 1130500274633703462) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2023543) (lf 8707908119275567382548) (lf 2023543) (lf 2023543)) (lf 112163272884264))) (node (node (node (lf 5167751181) (lf 138553499082876) (lf 5167751181) (lf 5167751181)) (node (lf 101717107957927) (lf 9298113876334496874550) (lf 101717107957927) (lf 101717107957927)) (node (lf 2056395) (lf 17181573275) (lf 2056395) (lf 2056395)) (node (lf 3178761) (lf 1153049058962374692) (lf 3178761) (lf 3178761))) (node (node (lf 118207768879239) (lf 123158993764428) (lf 118207768879239) (lf 118207768879239)) (node (lf 16980091053) (lf 96767425511432) (lf 16980091053) (lf 16980091053)) (node (lf 15638241445) (lf 1098969576328445960) (lf 15638241445) (lf 15638241445)) (node (lf 3457357) (lf 9076861034940148318264) (lf 3457357) (lf 3457357))) (node (node (lf 57727649128487) (lf 783720896249823272) (lf 57727649128487) (lf 57727649128487)) (node (lf 1646665) (lf 1130511268542185492) (lf 1646665) (lf 1646665)) (node (lf 8523735143) (lf 8781478918390379118604) (lf 8523735143) (lf 8523735143)) (lf 95668451606574)) (node (node (lf 7010555477762724118670) (lf 9371900847131911159852) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 5839167571) (lf 1130538757541249062) (lf 5839167571) (lf 5839167571)) (node (lf 16577896681) (lf 7305703369191469744150) (lf 16577896681) (lf 16577896681)) (lf 105564794544174)))) (node (node (node (node (lf 1204363) (lf 123157516673078) (lf 1204363) (lf 1204363)) (node (lf 12886352046) (lf 7896107279136445759534) (lf 12886352046) (lf 12886352046)) (node (lf 1098999269653364932) (lf 1130511270958104632) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2056427) (lf 1153055655092715542) (lf 2056427) (lf 2056427))) (node (node (lf 106505) (lf 12886147112) (lf 106505) (lf 106505)) (node (lf 101717107974297) (lf 1144030866470584404) (lf 101717107974297) (lf 101717107974297)) (node (lf 139653010940118) (lf 140754334629998) (lf 139653010940118) (lf 139653010940118)) (node (lf 3309861) (lf 1153029267886997542) (lf 3309861) (lf 3309861))) (node (node (lf 846763051944411276) (lf 900814493943660588) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 141300197728441) (lf 17181138952) (lf 141300197728441) (lf 141300197728441)) (node (lf 15638257863) (lf 114362363183112) (lf 15638257863) (lf 15638257863)) (node (lf 3318163) (lf 1044949476047650886) (lf 3318163) (lf 3318163))) (node (node (lf 11745452171) (lf 109964048269352) (lf 11745452171) (lf 11745452171)) (node (lf 1663051) (lf 1062934734277804054) (lf 1663051) (lf 1663051)) (node (lf 202317388120112) (lf 114360350523430) (lf 202317388120112) (lf 202317388120112)) (lf 100066498150454))) (node (node (node (lf 11074117765) (lf 138551351017539) (lf 11074117765) (lf 11074117765)) (node (lf 93089501971846011145191444) (lf 9297978767246163886132) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 135804653068487) (lf 138002669535300) (lf 135804653068487) (lf 135804653068487)) (node (lf 1720444884832075838) (lf 8707655926492527198244) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 86321931657363) (lf 123156980498478) (lf 86321931657363) (lf 86321931657363)) (node (lf 1564861) (lf 1008922878454431820) (lf 1564861) (lf 1564861)) (node (lf 1925349) (lf 1044916484389896200) (lf 1925349) (lf 1925349)) (node (lf 3457327) (lf 8707691961886615994416) (lf 3457327) (lf 3457327))) (node (node (lf 88255274378863047984037892) (lf 123157383184436) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1728707) (lf 90170356514852) (lf 1728707) (lf 1728707)) (node (lf 16040960235) (lf 1062977062656868360) (lf 16040960235) (lf 16040960235)) (node (lf 3195253) (lf 1071984268622545000) (lf 3195253) (lf 3195253))) (node (node (lf 97318390243469) (lf 138553498501160) (lf 97318390243469) (lf 97318390243469)) (node (lf 112713566560397) (lf 114360216412196) (lf 112713566560397) (lf 112713566560397)) (node (lf 16980549875) (lf 127557308629096) (lf 16980549875) (lf 16980549875)) (lf 139648916750462))) (node (node (node (lf 13355901063) (lf 963886881576763476) (lf 13355901063) (lf 13355901063)) (node (lf 9002857885867424759956) (lf 9372080995515052818484) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1827037) (lf 1130534361642156102) (lf 1827037) (lf 1827037)) (node (lf 141304224555201) (lf 8707755005684329529380) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 7822230220957885309074) (lf 112163072180300) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1548349) (lf 85221546491912) (lf 1548349) (lf 1548349)) (node (lf 7852597349) (lf 1044925280483049480) (lf 7852597349) (lf 7852597349)) (node (lf 3178821) (lf 1153049059767681072) (lf 3178821) (lf 3178821))) (node (node (lf 127005875298439) (lf 1135017067730141256) (lf 127005875298439) (lf 127005875298439)) (node (lf 1630279) (lf 138004682358894) (lf 1630279) (lf 1630279)) (node (lf 139104127590605) (lf 6493929530858903093260) (lf 139104127590605) (lf 139104127590605)) (lf 3506557)) (node (node (lf 11142328850567662002214) (lf 963875884916981804) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 7449698375) (lf 1130511269750145062) (lf 7449698375) (lf 7449698375)) (node (lf 17114783987) (lf 6125057705276382412822) (lf 17114783987) (lf 17114783987)) (lf 15032713251))) (node (node (node (lf 95118293049477) (lf 1144052852273938499) (lf 95118293049477) (lf 95118293049477)) (node (lf 135802102669479) (lf 1144037462869262390) (lf 135802102669479) (lf 135802102669479)) (node (lf 6241820749) (lf 1130534363923857512) (lf 6241820749) (lf 6241820749)) (node (lf 3326217) (lf 6789194543922755797030) (lf 3326217) (lf 3326217))) (node (node (lf 963870386017198226) (lf 123159664853078) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 516151) (lf 107762541953032) (lf 516151) (lf 516151)) (node (lf 16443547845) (lf 882802288551657480) (lf 16443547845) (lf 16443547845)) (node (lf 3408207) (lf 8560181070686570725444) (lf 3408207) (lf 3408207))) (node (node (lf 31339370061861) (lf 954857684640038952) (lf 31339370061861) (lf 31339370061861)) (node (lf 7047028807) (lf 1044920335634071572) (lf 7047028807) (lf 7047028807)) (node (lf 8523735087) (lf 9076861010750892507148) (lf 8523735087) (lf 8523735087)) (lf 109962102767688)) (node (node (lf 8781505959783715618958) (lf 1144037462198173740) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 16309215443) (lf 1130504673351368752) (lf 16309215443) (lf 16309215443)) (node (lf 16577798329) (lf 9076626829067826954262) (lf 16577798329) (lf 16577798329)) (lf 1144009973803499566))))) (node (node (node (node (node (lf 155655) (lf 123157383241780) (lf 155655) (lf 155655)) (node (lf 3288719405) (lf 7822230230848925761582) (lf 3288719405) (lf 3288719405)) (node (lf 7852433477) (lf 114361021718576) (lf 7852433477) (lf 7852433477)) (node (lf 140753999134952) (lf 8560181045397803286550) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 918820095354028164) (lf 98966516727860) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 9076653869361651925158) (lf 123158725656648) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16980386013) (lf 140754334580840) (lf 16980386013) (lf 16980386013)) (node (lf 3277079) (lf 9076590809066900946982) (lf 3277079) (lf 3277079))) (node (node (lf 101165338640532) (lf 1144052854018785404) (lf 101165338640532) (lf 101165338640532)) (node (lf 12953575607) (lf 16846028808) (lf 12953575607) (lf 12953575607)) (node (lf 7986815079) (lf 1098975073886666760) (lf 7986815079) (lf 7986815079)) (node (lf 3424599) (lf 1044949475913433156) (lf 3424599) (lf 3424599))) (node (node (lf 57727112224777) (lf 918829986595848232) (lf 57727112224777) (lf 57727112224777)) (node (lf 57729259970569) (lf 1130534358286712852) (lf 57729259970569) (lf 57729259970569)) (node (lf 131407344877742) (lf 891795199121473558) (lf 131407344877742) (lf 131407344877742)) (lf 15033720984))) (node (node (node (lf 7158066364012550996100) (lf 109964250579016) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12148170899) (lf 1008922876441165870) (lf 12148170899) (lf 12148170899)) (node (lf 1098999269653250196) (lf 1130531062167699512) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 14020088513050138345532) (lf 7305658340891777351716) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 1543675923) (lf 139648178307112) (lf 1543675923) (lf 1543675923)) (node (lf 106115288703129) (lf 139653010686078) (lf 106115288703129) (lf 106115288703129)) (node (lf 140752589668572) (lf 1044912086343319560) (lf 140752589668572) (lf 140752589668572)) (node (lf 3309863) (lf 9003056034351061729318) (lf 3309863) (lf 3309863))) (node (node (lf 19193643030) (lf 1135001674567352364) (lf 19193643030) (lf 19193643030)) (node (lf 1153027620231151800) (lf 1130504670935449612) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16577781959) (lf 140750642249736) (lf 16577781959) (lf 16577781959)) (node (lf 3178857) (lf 8781695123058330501190) (lf 3178857) (lf 3178857))) (node (node (lf 59926403915789) (lf 139650862661672) (lf 59926403915789) (lf 59926403915789)) (node (lf 1679437) (lf 140754333909014) (lf 1679437) (lf 1679437)) (node (lf 16577880275) (lf 1062946278613024816) (lf 16577880275) (lf 16577880275)) (lf 109962102800456))) (node (node (node (lf 1105927) (lf 954873085252239432) (lf 1105927) (lf 1105927)) (node (lf 99517816152213) (lf 123158188687412) (lf 99517816152213) (lf 99517816152213)) (node (lf 1108007568553951382) (lf 1071964473856475204) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 9445881521099733975230) (lf 936849888569131044) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 86321931657349) (lf 963869286505037876) (lf 86321931657349) (lf 86321931657349)) (node (lf 1564851) (lf 1135030265090900044) (lf 1564851) (lf 1564851)) (node (lf 1990887) (lf 792716001010696200) (lf 1990887) (lf 1990887)) (node (lf 3424567) (lf 9002893910262034235440) (lf 3424567) (lf 3424567))) (node (node (lf 810742502000967812) (lf 1135007172125491254) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 97926681115943859833552900) (lf 107762542559300) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 9224444023324234301610) (lf 1071986461069115400) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3277175) (lf 140753327751276) (lf 3277175) (lf 3277175))) (node (node (lf 6936768500368374268044) (lf 864790096044785708) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 121510062301325) (lf 1071946881670430756) (lf 121510062301325) (lf 121510062301325)) (node (lf 16980549845) (lf 140753327210604) (lf 16980549845) (lf 16980549845)) (lf 107214061027368))) (node (node (node (lf 11476770955) (lf 1144030866671910996) (lf 11476770955) (lf 11476770955)) (node (lf 65424767508519) (lf 1144019870683217974) (lf 65424767508519) (lf 65424767508519)) (node (lf 1827027) (lf 138004280246376) (lf 1827027) (lf 1827027)) (node (lf 3293443) (lf 1071971071530221604) (lf 3293443) (lf 3293443))) (node (node (lf 5838659603) (lf 918844285347528776) (lf 5838659603) (lf 5838659603)) (node (lf 12953559213) (lf 137998641561608) (lf 12953559213) (lf 12953559213)) (node (lf 7315693605) (lf 792724797103849480) (lf 7315693605) (lf 7315693605)) (node (lf 3162439) (lf 9003083061446384140336) (lf 3162439) (lf 3162439))) (node (node (lf 8486322024707295297670) (lf 123159530668116) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 127007083520135) (lf 698140415546802196) (lf 127007083520135) (lf 127007083520135)) (node (lf 1135037413930598572) (lf 936838891842076684) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3441023)) (node (node (lf 131403519221927) (lf 7822320301741961707564) (lf 131403519221927) (lf 131403519221927)) (node (lf 123709085556937) (lf 1130531060959739942) (lf 123709085556937) (lf 123709085556937)) (node (lf 17114783927) (lf 9076536757075279380502) (lf 17114783927) (lf 17114783927)) (lf 105564660326444)))) (node (node (node (node (lf 1204357) (lf 1144013272338382900) (lf 1204357) (lf 1204357)) (node (lf 3288703017) (lf 7379517380278345973806) (lf 3288703017) (lf 3288703017)) (node (lf 102762974726246480931749908) (lf 1062946279485440048) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 140753999036600) (lf 140751448227862) (lf 140753999036600) (lf 140753999036600))) (node (node (lf 918828892453707908) (lf 112160656261196) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 9076653868811560468630) (lf 963882483328925772) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14832803997) (lf 1108015261108060268) (lf 14832803997) (lf 14832803997)) (node (lf 3440927) (lf 936849888703348774) (lf 3440927) (lf 3440927))) (node (node (lf 12349284502) (lf 12886179880) (lf 12349284502) (lf 12349284502)) (node (lf 17114325175) (lf 138004547862536) (lf 17114325175) (lf 17114325175)) (node (lf 7449927751) (lf 891813885987192840) (lf 7449927751) (lf 7449927751)) (node (lf 3293529) (lf 8781695121958818873412) (lf 3293529) (lf 3293529))) (node (node (lf 57728185999369) (lf 900818886352863272) (lf 57728185999369) (lf 57728185999369)) (node (lf 128107132035271) (lf 1130500273559961622) (lf 128107132035271) (lf 128107132035271)) (node (lf 7449976881) (lf 747687707626749988) (lf 7449976881) (lf 7449976881)) (lf 138548666662979))) (node (node (node (lf 2483101701) (lf 116561118134339) (lf 2483101701) (lf 2483101701)) (node (lf 8929043885775664726162) (lf 9371909855430677545006) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 5839052823) (lf 1130534360702631992) (lf 5839052823) (lf 5839052823)) (node (lf 9445872513900345131196) (lf 9002758795676143108132) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 14161191059) (lf 963864888458526764) (lf 14161191059) (lf 14161191059)) (node (lf 516157) (lf 7896161336625625464904) (lf 516157) (lf 516157)) (node (lf 843877) (lf 91268994875400) (lf 843877) (lf 843877)) (node (lf 3391789) (lf 9003074048749571244070) (lf 3391789) (lf 3391789))) (node (node (lf 1368227) (lf 900815593455288366) (lf 1368227) (lf 1368227)) (node (lf 565315) (lf 1130531059214909452) (lf 565315) (lf 565315)) (node (lf 7047028777) (lf 1071965570347876360) (lf 7047028777) (lf 7047028777)) (node (lf 3342697) (lf 9003074066341757288518) (lf 3342697) (lf 3342697))) (node (node (lf 90673421238059478307602444) (lf 1144024264971190312) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 12249124504285601153092) (lf 1130500274499485732) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 2007157) (lf 114361558483000) (lf 2007157) (lf 2007157)) (lf 117658213859395))) (node (node (node (lf 2617434119) (lf 963882476215304259) (lf 2617434119) (lf 2617434119)) (node (lf 101716973625493) (lf 1008918478797242420) (lf 101716973625493) (lf 101716973625493)) (node (lf 5839167561) (lf 140754334285892) (lf 5839167561) (lf 5839167561)) (node (lf 141304359002337) (lf 1153022670682914852) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 117108257235077) (lf 918834389742878774) (lf 117108257235077) (lf 117108257235077)) (node (lf 1466539) (lf 1144037464882528340) (lf 1466539) (lf 1466539)) (node (lf 1925315) (lf 140747554865160) (lf 1925315) (lf 1925315)) (node (lf 3277113) (lf 9076689893756261417008) (lf 3277113) (lf 3277113))) (node (node (lf 8412526040113556504708) (lf 117660630351958) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 125908377247941) (lf 13959807099) (lf 125908377247941) (lf 125908377247941)) (node (lf 8389501005) (lf 1108016358136594440) (lf 8389501005) (lf 8389501005)) (node (lf 3187075) (lf 1153056760107286632) (lf 3187075) (lf 3187075))) (node (node (lf 8707709974640019669132) (lf 7379517379178834346028) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130306960629901) (lf 140748495478820) (lf 130306960629901) (lf 130306960629901)) (node (lf 16443416757) (lf 936838892378947604) (lf 16443416757) (lf 16443416757)) (lf 13087801384))) (node (node (node (lf 7453250302387237781643) (lf 1144031966183538774) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 93696104730989123407855638) (lf 1008918478931460150) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1728715) (lf 138004682899566) (lf 1728715) (lf 1728715)) (node (lf 3449251) (lf 8707908128071660404772) (lf 3449251) (lf 3449251))) (node (node (lf 100615582834835) (lf 1135017067461705800) (lf 100615582834835) (lf 100615582834835)) (node (lf 12685058205) (lf 137999715434504) (lf 12685058205) (lf 12685058205)) (node (lf 15906709733) (lf 114360349671432) (lf 15906709733) (lf 15906709733)) (node (lf 3342663) (lf 9076689898154307928120) (lf 3342663) (lf 3342663))) (node (node (lf 57727112241189) (lf 1144031963566293078) (lf 57727112241189) (lf 57727112241189)) (node (lf 1035937878814244998) (lf 792718756500865044) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1135037413527748780) (lf 8707655913298387664908) (lf 1135037413527748780) (lf 1135037413527748780)) (lf 10940022936)) (node (node (lf 131404458746023) (lf 7822338316140471222316) (lf 131404458746023) (lf 131404458746023)) (node (lf 15034097864) (lf 1130534359494672422) (lf 15034097864) (lf 15034097864)) (node (lf 140204310192311) (lf 8560036930209727168534) (lf 140204310192311) (lf 140204310192311)) (lf 1144008874291871788)))) (node (node (node (node (lf 1204359) (lf 963870386754863158) (lf 1204359) (lf 1204359)) (node (lf 106114751783085) (lf 123158188638254) (lf 106114751783085) (lf 106114751783085)) (node (lf 134705007206597) (lf 1130538758212337712) (lf 134705007206597) (lf 134705007206597)) (node (lf 2072827) (lf 9076861016248450646038) (lf 2072827) (lf 2072827))) (node (node (lf 11678113930) (lf 138548935327868) (lf 11678113930) (lf 11678113930)) (node (lf 171527639580712) (lf 963886881375436884) (lf 171527639580712) (lf 171527639580712)) (node (lf 15101321431) (lf 1130537662861443182) (lf 15101321431) (lf 15101321431)) (node (lf 3178789) (lf 1153022670817132582) (lf 3178789) (lf 3178789))) (node (node (lf 1269899) (lf 783720903631814700) (lf 1269899) (lf 1269899)) (node (lf 141300197744825) (lf 138005084798984) (lf 141300197744825) (lf 141300197744825)) (node (lf 6912794663) (lf 1098979471933243400) (lf 6912794663) (lf 6912794663)) (node (lf 3473755) (lf 1153051260133146692) (lf 3473755) (lf 3473755))) (node (node (lf 11745468587) (lf 900819985864507432) (lf 11745468587) (lf 11745468587)) (node (lf 127556839325892) (lf 1130512368188047382) (lf 127556839325892) (lf 127556839325892)) (node (lf 1657385143260479536) (lf 1044925283033743396) (lf 1657385143260479536) (lf 1657385143260479536)) (lf 94568940011564))) (node (node (node (lf 4630683653) (lf 15033958467) (lf 4630683653) (lf 4630683653)) (node (lf 64325255864357) (lf 864791196093300788) (lf 64325255864357) (lf 64325255864357)) (node (lf 12618104419007622332438) (lf 891820488761327684) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2089087) (lf 7305703376888051138596) (lf 2089087) (lf 2089087))) (node (node (lf 46732801122323) (lf 918829991696367662) (lf 46732801122323) (lf 46732801122323)) (node (lf 417835) (lf 1135030264822464584) (lf 417835) (lf 417835)) (node (lf 942183) (lf 129751902421000) (lf 942183) (lf 942183)) (node (lf 3359023) (lf 7305739412282139934768) (lf 3359023) (lf 3359023))) (node (node (lf 29140078370853) (lf 1135002774078980142) (lf 29140078370853) (lf 29140078370853)) (node (lf 1614019) (lf 140754333827084) (lf 1614019) (lf 1614019)) (node (lf 128108541542600) (lf 129756331606024) (lf 128108541542600) (lf 128108541542600)) (node (lf 3457393) (lf 9076897071433748742214) (lf 3457393) (lf 3457393))) (node (node (lf 95119232770189) (lf 123159530078248) (lf 95119232770189) (lf 95119232770189)) (node (lf 12249124504285601103884) (lf 1130511269615927332) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 13724936101522781667380) (lf 1071964472984059972) (lf 13724936101522781667380) (lf 13724936101522781667380)) (lf 138549405122684))) (node (node (node (lf 11208351879) (lf 1135019269370642508) (lf 11208351879) (lf 11208351879)) (node (lf 134702322458773) (lf 9371900851529957670964) (lf 134702322458773) (lf 134702322458773)) (node (lf 23086137416) (lf 1062958374113345606) (lf 23086137416) (lf 23086137416)) (node (lf 141304358772929) (lf 1153029267752779812) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 117110136283269) (lf 1135007171857055798) (lf 117110136283269) (lf 117110136283269)) (node (lf 2056363) (lf 9372081014206750490710) (lf 2056363) (lf 2056363)) (node (lf 8929278100447367282850) (lf 882795691481792520) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3522875) (lf 1071971072335527984) (lf 3522875) (lf 3522875))) (node (node (lf 88859811120682653817520134) (lf 918844285615964232) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8412634141899923931268) (lf 138004548141164) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 139104127639757) (lf 1062927586781134860) (lf 139104127639757) (lf 139104127639757)) (node (lf 3416479) (lf 1153055660998295662) (lf 3416479) (lf 3416479))) (node (node (lf 11142112670088899674150) (lf 900825490133680172) (lf 11142112670088899674150) (lf 11142112670088899674150)) (node (lf 8707854109071898132620) (lf 828753601303609382) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 69826975260759) (lf 1153049057888632852) (lf 69826975260759) (lf 69826975260759)) (lf 116561319460904))) (node (node (node (lf 95118293049483) (lf 139653010448510) (lf 95118293049483) (lf 95118293049483)) (node (lf 105015777091751) (lf 9371900852629469298742) (lf 105015777091751) (lf 105015777091751)) (node (lf 1663131) (lf 17181925584) (lf 1663131) (lf 1663131)) (node (lf 3211529) (lf 9003074047650059616292) (lf 3211529) (lf 3211529))) (node (node (lf 118209782161559) (lf 1144026465739718732) (lf 118209782161559) (lf 118209782161559)) (node (lf 16980091037) (lf 138000520839176) (lf 16980091037) (lf 16980091037)) (node (lf 16443613413) (lf 1107976775717404680) (lf 16443613413) (lf 16443613413)) (node (lf 3490125) (lf 1153051259327840312) (lf 3490125) (lf 3490125))) (node (node (lf 31338833174537) (lf 810742494416699432) (lf 31338833174537) (lf 31338833174537)) (node (lf 4899528773) (lf 1130512368053829652) (lf 4899528773) (lf 4899528773)) (node (lf 1040495) (lf 9076689873965052117004) (lf 1040495) (lf 1040495)) (lf 98966986489908)) (node (node (lf 8781505959783715651750) (lf 1008923975818592300) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14430150867) (lf 140748629696550) (lf 14430150867) (lf 14430150867)) (node (lf 16577896633) (lf 936845489583030294) (lf 16577896633) (lf 16577896633)) (lf 123156980588590)))) (node (node (node (node (lf 1335435) (lf 1135007169977540662) (lf 1335435) (lf 1335435)) (node (lf 12886352044) (lf 1008916279371300910) (lf 12886352044) (lf 12886352044)) (node (lf 990909030104334484) (lf 1130512370469748792) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 2072701) (lf 1153056754604359702) (lf 2072701) (lf 2072701))) (node (node (lf 3288440841) (lf 109961363914792) (lf 3288440841) (lf 3288440841)) (node (lf 12416639157) (lf 123159665180758) (lf 12416639157) (lf 12416639157)) (node (lf 141302345490641) (lf 140754334679156) (lf 141302345490641) (lf 141302345490641)) (node (lf 3326245) (lf 8560181054193896308774) (lf 3326245) (lf 3326245))) (node (node (lf 990878240020267148) (lf 918828892453175340) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 141300197728433) (lf 17181925384) (lf 141300197728433) (lf 141300197728433)) (node (lf 15638257831) (lf 1044942872669356040) (lf 15638257831) (lf 15638257831)) (node (lf 3514795) (lf 1062963874557165638) (lf 3514795) (lf 3514795))) (node (node (lf 15772016811) (lf 112163071557672) (lf 15772016811) (lf 15772016811)) (node (lf 630859) (lf 1130533258909286422) (lf 630859) (lf 630859)) (node (lf 7986913395) (lf 1044926382545371174) (lf 7986913395) (lf 7986913395)) (lf 100066027659318))) (node (node (node (lf 13221601413) (lf 139650862964862) (lf 13221601413) (lf 13221601413)) (node (lf 93091568025198314593337364) (lf 9371765743541136310324) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 122609976533143) (lf 1044942876092203076) (lf 122609976533143) (lf 122609976533143)) (node (lf 14093884496544902529086) (lf 9002803831672416895012) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 99516071190675) (lf 1144009973065302062) (lf 99516071190675) (lf 99516071190675)) (node (lf 1548467) (lf 9298113888429124780108) (lf 1548467) (lf 1548467)) (node (lf 1990885) (lf 1062930883167813640) (lf 1990885) (lf 1990885)) (node (lf 3506479) (lf 9002839867066505691184) (lf 3506479) (lf 3506479))) (node (node (lf 88255274414891845003001860) (lf 105565331357750) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1613893) (lf 91269868142630) (lf 1613893) (lf 1613893)) (node (lf 15906726091) (lf 1071984262045827080) (lf 15906726091) (lf 15906726091)) (node (lf 3277173) (lf 140753059315816) (lf 3277173) (lf 3277173))) (node (node (lf 130304007577765) (lf 139653010145320) (lf 130304007577765) (lf 130304007577765)) (node (lf 130305886871693) (lf 138002669273124) (lf 130305886871693) (lf 130305886871693)) (node (lf 16443662549) (lf 130855843512430) (lf 16443662549) (lf 16443662549)) (lf 139648446742595))) (node (node (node (lf 13356032135) (lf 123159530078275) (lf 13356032135) (lf 13356032135)) (node (lf 9002839869819446395028) (lf 900825490804768822) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1810643) (lf 1130537660177088582) (lf 1810643) (lf 1810643)) (node (lf 17248821441) (lf 9076689887159191650340) (lf 17248821441) (lf 17248821441))) (node (node (lf 7822230218758660702340) (lf 117660630319190) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 4094074925) (lf 137998104625160) (lf 4094074925) (lf 4094074925)) (node (lf 7047258181) (lf 1062939679260966920) (lf 7047258181) (lf 7047258181)) (node (lf 3195205) (lf 8781713125362212110384) (lf 3195205) (lf 3195205))) (node (node (lf 819750800901554310) (lf 1144024266984898632) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 5839069255) (lf 134150821625972) (lf 5839069255) (lf 5839069255)) (node (lf 139104127590573) (lf 8781325796003048243212) (lf 139104127590573) (lf 139104127590573)) (lf 3539325)) (node (node (lf 97318524510375) (lf 123158188621868) (lf 97318524510375) (lf 97318524510375)) (node (lf 183625824419910) (lf 1130512369261789222) (lf 183625824419910) (lf 183625824419910)) (node (lf 16577880279) (lf 6493992586751244533782) (lf 16577880279) (lf 16577880279)) (lf 15033720872))) (node (node (node (lf 112710479093893) (lf 1144052856904466556) (lf 112710479093893) (lf 112710479093893)) (node (lf 135802102669463) (lf 9372080996614564446262) (lf 135802102669463) (lf 135802102669463)) (node (lf 8389369941) (lf 1099005862830047336) (lf 8389369941) (lf 8389369941)) (node (lf 3457297) (lf 7231916401692590342182) (lf 3457297) (lf 3457297))) (node (node (lf 7896026202252887867526) (lf 1135024764043100246) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 8523341879) (lf 138001863180296) (lf 8523341879) (lf 8523341879)) (node (lf 16443547813) (lf 891809487940616200) (lf 16443547813) (lf 16443547813)) (node (lf 3457359) (lf 8707755023276515573828) (lf 3457359) (lf 3457359))) (node (node (lf 26940786647049) (lf 123156845396008) (lf 26940786647049) (lf 26940786647049)) (node (lf 4899528713) (lf 1130531059751780372) (lf 4899528713) (lf 4899528713)) (node (lf 140203773485231) (lf 1153051256375050252) (lf 140203773485231) (lf 140203773485231)) (lf 109964250251336)) (node (node (lf 8781505959233624260750) (lf 9372080991117006307372) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14430134419) (lf 882802294390292528) (lf 14430134419) (lf 14430134419)) (node (lf 17248985321) (lf 7305793441184017317910) (lf 17248985321) (lf 17248985321)) (lf 1144021519413788718))))))
set_option maxRecDepth 524288 in
private def p26652 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xcdc85a8029177e2ef40518e391b2a019401381330262430c16d81e920dd430e0e08119210543060ea8154a17f0cbc27490bd880e0d12225c67900c642d482d8d9488931124233844a9fcb017c7f250bb87ee111a85cc40906891c8619b8720a16f0124076800300c542ae13590aaa16b00bc0158d66a167144c21a8360a163423c02690af8e5a42b6031828d8e3a19ea145c28b058e0a32817c129205d42ae09590a2a153074c04c50a7801e002c07c50a5801603ea823c12b02ee05548238062a147142c027815686d70ce41b550a18d4a427e398868684c301641b7425f84c20afc12f509d8906426e24b84a48e0f017c38350998196123c210456f87ce15ba080c46308ba0c3c32340fd8202005c07e50118bce404284bc12d007a051a84ac0ab01b115be24184a48ad715bc25e856aa127184c2408075204e15540d690918eb61ace39c86b28d6b1b6c35a508f8a1214c2846ce6d0be639a2845c19303b54226280814e8827104c23c50878aee4216109866ca10701940425081861a0a1283fc0ab01f541f627c83cd0add41ee7cc8026a0f315ec6df507783b63e1e30a8f86a0eb1b6439750738156037a838c0d504b941be0328090a0cf01940444ed79f320b6c2d4822e9dab3b5476b858d1da5030e0619066a0db14a40b3506b8cbe12aa1dbc309076d41a604a819900ca073a256c337090612141ad44ab895a1174255476d8eda1b5e15d86db0dad1d9e3b386c78e9a1b1a833c48f1ebd419619b85010e82030c1ad41238226048a831c3090b0941860328086a0bf045c0898086a0bb1ba439ec7510e79416e0328092a0b319042c1505782620664013505584ce055a829c3090645414600c84d6a09f0cc40298360a09b1a6c39fc7310e7d412e11282daa09304bc29284d6a08f162433a50458ea219da821c5890e4d4106373874f0ce93dde3098f76a07f135c30d85a708f140f60218358a0770cbc1a150398e9e1b9a81bc46508ee0f4a81ac267132d04f6094813c8c47184c3114d6d813a028c6b646218c261882819c61305c2188a818c61b0b4611e2817c23509c200d409f502d89be0e0c298502b852a1a843a786ca811f02ac06d408b81160034047502785c6155431346338c320c2c24c86570c8e148417584870c6614f407144598932409a1dbc197042e07ea1d8c3b108b20eda814c4810a9e3dda813c6190cae0c2c324432d892218ca071c6170c6218cc2d084f709ad037606e800f01c50cae19682bd065540960218354a047007400b8092a043150c1d2501f80ba407a7cfc2171f3d407e19c84410a4e0dca80ec3110c95406e2798352a03313d429b501788a63fb433c501589c204f2809c12f04f60592808c30f0c89403e208841708f1403628f8164a01704bc28f8162a013100c1ac50078bb612c4298500589160f5a801c5cf0c19400611282869fff010c06f4ffd8086106c06f46cd8d321b32386c74f0e4d1996332870d08a53fee05580fe8c9718643254ff98e621b3a3a0c337025a0114013468387ee11e21e5c38d0d3d001e27c83cb06b5000600380010d0519a633487409fef2d745ac84789feb140402283569fe71c74371468381721a0c2294ff18e161a663a886989fdf10a422948e9871e1a7e28e8fea8cd7102447441e38cd61a7a037c11700dd077e0f181df05b53fb6398870c80db01b4049436d86720db27f5c33906dd3f9619c8fe49fd300740814f858ce21a4237fcf850dfd3f9e29e85829fcb14ac1b74fe38a5205927f0c12f02cd3f7e05580f89fbb0f9c2524f6189123d827edc2f302413f6606080cf004d048624781209faf149c7eac33906e53f4e19c852b06e53f060898fc09fa304bc29581669f9f12141f383d29f9b194c32a864d15493f2e17583289f930ab44534fbf82263efa37dc7630df53f1e37086858e621a127dbc48507a51a0e7db86829f8b185c3194fc38ea21b7a383c52b02c919c633886fe8d5f1d5c357466f8cde1c1a7d8c1131f613f062498fbf85d2048a7dec6e30e3a1a727ddc4531f731b7c7dbc7510e153d8e2498f629ecb12e47b286dc9f6312547d846458c3219127dac6df0ea21ca27d9c11701253ec617b81229f5f14f42b347618ec216627d6c6c30e9a1d627d5c19703ed3ea626384cd0b053e9e25d84bd0b053e962bb86391f47166c3b0c7610ec61cca39bc6710e6d3e867b787528c7318542bb86389f3f0b9c1914f69854e3da27cec2cf03fd3e6e03f81229f3304c409982da9f2f065c0e64f958d421d3c36e4f93858207fa7c8c61705ea158c31a4f8f80aa024a360c7570d813e3619d833d08f13dd67ba859c9ed715440d64755844a19ce0cb82ed05b519b630982e30aa2166439987350ce619b437d87551ed53e2e1778f8981923d7a390c4fd06b1162e34b85898e9e1a8204cc589098a162a04bc097002a026231ec6150c79198e331872109713e1e7c0863c9f0b1ce43b44f8381e6043a7c0c7690d7b1ce435e4f7f83b61ccc35bc7630d6d3df605580269ef70fdc2104f79831e16727bbc5990c4e3dd639a8f738eae1d52345c7630d153dc63b586938e3e1a4a7b7c7630ec13db63b087690ce619c43a986ff1ed7189c22c83e29ed30b941914f6785da07227b2c74f0e413d8e08980831ec30bcc09141218226032c0904f5f822604827aec3a107a13d6e2a382d508f1) (q (ReplayFast.packedGroup 6 0x42c426e90d28687336c0da8de3009242dc71483431cd610c413590068687378c66d8297009242dc714910300c642d40148005036a142c84687290ea21b7c1a181b51bc6212429390b71c52142c66d804921a2394419b8372909306d42968848a20706d4285867d0cf61b6438e872f0d4e14c485584dd1cd6434e2fb8e68a16f0a5c0da852d21a6212672c8399085e26aa365c33122410a5e66d81b51c8e2124365805d216e38a4285804b052e440c735429799b6012c82a8267052d440e846872d0e3a19ec89150d1806242bc81650cba06211e40588400a0fb070c83e46cb99b6391c0da8de3009242dc714826508960a5e350874f0d960a5a344c4310d11431685a911f1c7236540f2906ea16f21247e9c05f1fa51066057847888271064209508d836a4234298484999b6391c0da852d1cb20e6402690d11bc6212473590b71c52432c804c06322064312424c04d036a1424289842d0dda1b9c424871d0e9e1cb433a87090a6240b4031845309b239440149008a16f447c85b8e38a1a3336c72c804d036a14b41cc911f1c7212d42178e2921a2436c50e468984d21a243a5c5070e9544b62068345865e0d12894c12b02ad112e095850b089501ae2a0806aa1a3074c0da85090662336c02683610dce1d3c33a86e90ea21b7c031802906df42d41a1836ea19704ac0da85090cfa19ec36c871d0e5e1a9c0aa81d3219239942bd8e670a4243b285bd0db00b604bc141906c8687447c71c8cdb036a0054865834321a1401e285812b02ae1aa436c874b8e5e1d2c8034707836a0e240978707223a098c8948de30d131b6433e8689216d44ae397853109ba4492894c74b0e5e06d4131827d1cd6141c80346878092449c343910a9ffb40b42988e5109ba39a41298ffca23b04bc88e50d3825e1c1c13e8e6b0862434a893c02d00c5449673486011cd9448e8628062a24310bc1b0508d89ba423288fc0a319b5430609590c0a23b09ec383511189ba423a877c52921dd416629e9058a21f14fc23c5075a0ea19f2731d04500c506d666d8e63222214740da8375070a443a21cc43d0871446e28e83751fd5446602c905aa22f0ce402e844106e115362a685b2a22b122c21050e782ee012c28a90e6a227146429b510fa21e394211cc239220d444672c81b506fe336a887c4f30a6d4426274840d0b71441e0bb826720564152872c01d01351b463b186d105751b3e87286ce8d0f1a1c872c7310cf106d60da90e500b23652880c0a7081200dc05c50e59cc606d48729100a20b102c22951019c8e39640238cdb220238a425a8de3220701546ca44b5885e12d2880c0571b2943de2668586896b0cc40bb8517096a43d613290d8836b06d466d50c3865e430a875c12f0e0d439e82a859f219b176c87b86a8a01b17b41454427825e4032211c42308be109a861c409006e114c385870f0ea21c7436f8749068a12c42ed50bd80a642f2859c6890db21c4283dc5ed08910d6619b8358896b43341b044b3891e047a257c4bd0b0d10d616781f486df41bc6ca41b59cc610d428e81b509b20dbc3018e6909d243e4728436f9c8e10d41b7851d067206d425a84af0146365471c907b201638a40bb80630cf61c74353905502ae39ac87485f506e239a41c684e91ca1112e1328156886b439472c8e47086a359c85a90b2886b391c72c804d036a10d46f180a3218a365471c900b089510d626c84b3095e10bc21a83611cd61b9c2fa874f1cd21c2427184e908a639947288403066e00fc1e6835aa167027c8838e39089738a40bb844aa07b0cdc01f9100886b12cc25884af086a42cc13486ed21ea176a225c1b5095e112c81e50bd8a26433482a444b809a018c6ca910300ca44220dad0e5036a391c0bb8189220a38a20dac1b520f6112c873507b809640f68758e288897112c72c836f00c619ec38e86a7207a39ac82a907b1c5141560959054a0f743ac0da503d8cfa1b6438886770ea21b7c1b785f51cd240f485f90bc889706d48758e292212365428b804d177e2ef4032906f220607a40318029000600c4016844b1ca2373c6f183370156430c83d50e984ce09948748e6aa21b1b7c20487510e16115a7b2c53b1ec9442e05380eca21302746b3436f8a3a0ce4018836ea20f027c882d0eb1c71402e0f2900aa20704ac33d871d0d4e43540aa50cda19a1bb2880c3cd06ad10e621c84788897012c132842f01da1a1c398844a836b028c71c406b83c206d403581a0a1ff03dc08743bb877611e287ec5dd09ad43ee0268512a1f30e3429b50f78db21d2a391c7510e4612e287ac71d0e911b8e09781648cd319a437150bd89e6394281ec51d207a0e34728832f006242f281ec33906e23fbc201903ca1e704ac02590558a2a4152878c53d0ad143be13e8164a1db14f42c34ffb820a3fea875d0db201543a62208de2a1cf391c872c6051cd940f6203840b1ca240f46e750e3833e0b6a1b7ce51071a0dba822d0450dbd438608c80e0a1bf00c485f50dd825614541358156a1b707946ca50d98256145c0ab50d78a3e404a86ac1d30135434e15288a28a270cc4289842d06c1434666d8e650146365471c858d1cce433e0f68096a19b1c743534343838602241d383cd1ca200c41a150cb8016005426d8e6509be070c72883cd0111432626d8530a18f40e439350c5805a373c05580311ca2) (ReplayFast.packedGroup 6 0x173c20e50b98a3243b285bc493205142d60e98218a167068c10c50b1861e0b6a851cfed0dd5409e289842d204d42867d485f0a127121c316444b809e112a847c2530839423688686daa113148c7ea507d890611e283ac5f31c8541b626f8530a0cb12141e850559f861ca4816504789ba14c2821c4e9068940f62188e40a05f13cc1ab502985d23d7a6f3c42d1bcd409e3758fed08a9409611580b29f233e447248e2302ea38ca810c493023d406e23484a49cbf10bc2188e5ea02b106c3905013874601ba5dccbb9177611e2805c4ef0a6d402603483bd1ca1168630885a10c1d401e28c85370ca63e9a7fecfa722253fee32f832a9feb14647f34fe38ca612aa7e8c2630be13e7e244811e9f37119c2104f919f2238ec0b88e2a9f2305e40c58e209edb079c7b5c52502c53d862ff832a86e314ac1b84f5b8c263db2736cf8d21951d8e02590468eaf0e04858474d8c2640a21ddc50b07751d1e0259106896b014c25a473985c6424a398c04520c91c9630e8f5a8e3f0b8c7b5443f866e10fa38ec37d22211c6e13390e68473012c11c471980a643d238bc12920291c3630990268c6718cc22c470189263e6a314c6130c5105060948140827f04a409f4347865e0d1a1b0c33106c1055609581548c7f185431f463b8c2a18ea312c6130c49189e30986268db70e0c38646958db61a52369c71f0da51bde38f87008db31c7c37b467d8db219f2004c71d00111c3e38e870e8ddb1c7437646f58e721bd233fc7390cfd1b0e3a686c28d571d3435546818eae1a02333c7570ccd1bce3ab86f28dab1d8c36a40a98ec602a238ac7310e8d12e639284b888b71c6c22d47138e2e116a36ac71308b51b4e38c845a8d031c5422d42bb8daa0aea333c6d3057502a634080a88013199c0044e6b899a159a259c113096539a6291836a9ccf014c86c4e6586fe43ea130c33904c1396609690889ca30cec810432d8c2e0cb2723c185205d38e619b90249c530c247cf4de3866e406a6e7c05b2025365628f90189acf044c7b040b3822a02ca2d6c61b0b59068609881a08c87186432146478c32191a324c6190c91058e097816282c304bc0b043a586760e9208ec1130239047e089811e824b044c092414f825a053a0a6c12d029905260968148829704b40a5415f825e057a1aac33706a90d6e19b835a8a8f18742a346318c2e18c2317c6170c5d18b630b862c86e30ce41b8422f826608ba200c33d0801051e09681468c6b185c31a4357866e0d5a1a9c33706a506d602d81b499b7149c88b4bbf80b6435a035c13100d52ef602b900a9093017c7e84755866e3fd23a8c4911f2110fe1e2835686df0fdc22141d1870610fa0abc50b02560dbc0ab41cb83960b040e8474fa17e1d2e7dc84568e5f013c095910b2142428a1b9c38306e51c462938fea8e1b00dc1b94707803a0212382c5231fd51b9e29e85648cf7142433d870d211d1b7e27c903c8d530c343aa46a18462037a344c6d90d51112e0bc844a8d0f117c221467b82560cc435086e702ae0d84131842901fd17be1d183d68883126c80e443f806e40b47da8372877705e482a836fa08614c21a1c00d012906d609782831fc503b685980ec82cf336c0da816702f638a488f8e391b2a079404b41df825e09f4294816082cb04bc0b2816304ea077a14bc12f21dd059e66d81b507120012003c7570e09001666d83bb1c52012c0da83bb1c52142c1a18339052e336c2f78dcf000a378c21d843f000e43440da400599b6059c1dd8e29036a142c88f8e3921a239440028531219213747328e691cda42d42208062800b17bc6e781b519b60eec714850b21a23944021812b0e521c9c39687510e9e1c7436f86a10cf6055403181d3000a0dba2f7ccdb052e059c21491270cfa1b6438891052249110633d871d0d4e42ac2fb8e6a87770d0c0b3829708521c1c66d4373865e137c85c4167a23e38e466d8167008e012c7148d9503ca02748378d6682cf0d0c19c8cdb036a0a5c1b981670876110421f8e6b0a0e4344003ce51000e1cb438e867b2011001e02181b5177e2ef429890c909b213747328e6908360d6c00383ba82cf391c1a181b5052e336c6f186891cd6059c1b2805f1c5243a42f6899682cf0a5c0da8e470686336c6f186891cd61a1c293911f1c721cbc84685050a16399c71481e702ce17bc04c472f836a336c6f187270e5a1d3c38e86a10cf6112c03190c51c511a1e723812f1c5243a42f687ca86e7391c1a18cdb036a0a5c2148dcf224e19f433d86d90e3a1a9c1b984411cd641543a58e2904c643aa1b9c2970852336c72381b51b9e449c33d871d0d4e0d0c88f8e391bc61a2422586871cd638a4131812f00be436c836434399b606d414b84290a5a39641cc83310a1201341b090d10dda1b9c728871d0e9e1cb433a85312192018c26c8e65207a42d214bccdb036a0a5c1a183731cd6141c42481050156401c02e911d1ff638a4131812b0096055c35486d90e5e3ff2803c1b506e639ac2968e59073210b44d5484986e639ac1a1829719b6373c4248e59223a38a40258cdb06e639ac6e781b50a0e0a5c893867d0db244aa736d07d0c5639b2424c04d0a264104893437386860a5c13f83731b9e041407e4373852e0d0c66d81b506e63964293805d0bee404c7348e2909ba142c025853120ea449a1b9c02d036a))) (q (q (ReplayFast.packedGroup 6 0x10a408143439a9605947f483431bb201048ab824f1ea6053426e915a86873fa40538dc51ed63ac428b8d4b0096059401680630cee19d42c4815503a60d0c1288f5309ba1d5a1a1cd4b005a3f0c89686ed1b8a0d0c0a64fe9814e37147b58eb10a2e1bb46a5804b02ca3bd425a916d1bb200b403187630cea074c2c490391cce0d8413184291fd2026c6e2516d8dda05946e28d4b22ae02ac7a984dd0eae45ae018802b1e2a35f40328740a2b7140478a80310ead1c6633887128ddb029c6e28f6b1d62016479885171a96012c0b280551c2e1c647a583810dda1a9c815c15503a6025a376c6ed0d9512d60538dc51ed63ac470b8d4b096a3bd238cc0a71b8a3dac75880591e62015470b800b02ca13d40a6823122b63bd438c82652055456e00584f5029a371402a805902ca0aac8ad4f6b80ae3daa8b4c28d0e5a459e2858530a15342a40aa51658da21ab40d650f7898e43da8b1c02d070a44aa8b0c03d0295457e27f8148a1f313cc87c4f558a023d528aec04122891a8627686a0a2b73cc470b8449085e228a2d2c5a5045d438601d90e0a22314040229110a25b136428084ff225a3c528abc04109fe095c0a65155807e0d528a6c501008a0d6a728c0691ca145060188062a233141429850d583ca0862053c0a722aa35f2856c25102993d5602283588e6319d481c86ca814f029c7a58d4b07121cc479891191b893d461c5843e8e631cc4014803f007a00ec78a8e791bb205946a5804d215a029c7a58f511eaa164477184df02ca1a748a087171dea068c860c321043d1cc66e28f51014e3d2c2828d4b00ca3d148ab90d5005e00c40168e791e2a37641e290610e62015486050d5a2ae019486a512189be453286acd4b009a3d440538f4b0a0a059436580631c2e19d402a809521aa3ac40f29120a2af3d146a5804d02ca1bbc376867d0e5a018c0538f4b02ca352c0178031005a39e478a8dd90a020f141ad841b0e3a3d4a053cd4b014e028c771515389da40ec09e83a70346419a8a8c4f3072210fa80ac043202910fe01f843ea29b0d1481d847d07ea451e1d986f50e2543063658e168a231444860514589ea448e127814c8797017c1e546cd846e1b3288fc05d0d3d43ee276903aa0d314748a946cd89d604fa053cd4b014e0f1e04e8d7c84eb3d542ff8f5283830e842a340b9844a0a22053cd4b014e00a401791451cf1029e05c81651a96451c75880a70cea018c1ba91231e6214741308dc4814f3d4428880a71dea02e40b28589227e055470b81d3043237140de81c100aa41a20d9c6cd052902e66a5804b228e3ac2053cf4502ca352c05c80a7005200fc01e803b1e2a39e46ec840909da447c89581a30dca087c33e82ad00c6227c026838f1e61029e7a280b902ca455c6ec80a7113e0e4478a84091142180c21140b99a9645341c28274814f0ab410e80a703d23712053c2ad043e070405c8f45078e352c8ab8dd9005a059410e821f034606f40d980a71cf2385c5df8eb103fe012c8a8906100c612241ba83f08173352c8ab8dd9005a3d140b282ad043a087c0d181bd036639e40538e17177e3ac40ff8f5f009645448308063078a0e1478a40a7837a39e40d18d4b005a059405386031ea613ac205823b027a43ec05c51598812447a8abd15722b2059410f889d1a9606f473c802f1ec6068c08c81650242041470b80490c063d4c275813d0d3a0a340318375070a38e478a515982ca3d446a58881020a385c0249159034606f473c802f0c060ab47a9821d09d6074c09e86971b8a16245de8eb10a2205528acc2ad043d448e6a5912306f600fc78a515786423d528a8cd4b005e19dc34c813d09d6455a13ac4f31e2905966a58c91191e09d400591511e9645546be803d1cf205b40bf81831d623b8c77a851f02ca0c6c0e0821ea2af180c7a95155813a352a8a9c38f04c14546005800d1a9605ec0c68eb11dc637148a7c1e5012944b68968f52a29b0dd46a5837f1e62452e28e8536a293016c88b42778a56058a13acd4b1922323c6e291491e9605ec0c7818d030e3ac477a8ee31cf2015c0f2815f02c609d413b84bb029a052c12681b105b545266a58c91191e45247718bbd1d6205b40bb8e791dea13d40a6814b037606c412282db03d20c5410e51499a963244647817302fe3ac473c8057222d448e6a5837506f6448a8a3cbbd1b8945160de9132a2870bbc08e5141806e08d409f513f809e0994894513d89fe053289dc45d088d44e625d8feaa26f0bb47cb513581e202ca899c4f5029544c623384a4a25f00e4276912b046a1b940f1813ea25710241a251258b9e108a891cf451e2a13cc21f51218b223b8a88fc4ed027a3ef41a251178a3e13d4888c6e302c60534354814aa21b14040a6510785ce0c8c16481cca20b14040a55103837a052a375c6cb085e199633286ea817702ec37050fb8d0a1a6a05dc685017543d686a86dca1df032417784931ebd1a8601c8345027e100c35050e98a1605ec0aa46c58d8a09ba1edc04b02f6449a1eac3d508c20f6a86ac51700a6162486a81549ed707c47b54de7885e379a365c0510d95439e2de84d68a83167c85f85db0e2a1b820dcc2a1064506860dc85410341436e1838324a1b3089412c50d7833e135a869c4310bb5434620d835a9cbf13142b241a180ce06826f0ce5f1bc1432e0b890bca18b) (ReplayFast.packedGroup 6 0x1df4319863111e216bc2e485d91186088c14982df1ff61b128d4c5490aa23f144774ee59c863b948d3c4fb029146962bd81da8577054c17e82bb0d7a075a8d1c6930d7d46862418ef4a33f0bfc8b8519d85d20c9a121c1af0d62090a8cdc193040e06b28ccc555090218a28cbc2f71f89465624c8653094d464e240870ca3230bdc09046b18d861ac27fdc6af0d823fea1d9c39f0765420624b84a89ff706b415b823e950b19647b54a8389ee43c2540c159210106e618381b8925f0ab47fd482785c216c4312482385ce45cc7ad47678af21d32138c2710ece236c54389491fb62a0c7b182f3104e208c244917f1ebe0324520892f15122a04542918d81ea043a540c5b105c2184c540847d231a194c3128a8b231f1d4c7b7918aa31b0fd4540847d094e1264545839f060a116c38986950ce2049c21783e0a3170c148b8518988d20f5a8c3c3d707a6461627c8358a2fb088c8c2492f85e624ba52fc46f07ad1d9e52f827111b60aac5208a8722fa16bc3b38a890b62461a3b3c2f50cb2121c318426f8bb209bc3b3863aa2fb45f41798948a2fb2a1c8be8a89125f1964497517d85220aac520917d230f2a0c7ed8948a2fb088c8be847f1f5946162d88faca2ff12248bf51838932193c25351818a9e0eba8bfcd671ebe00ec03b80bd004d45f605a894905e63d7c2448a869f5b0b847d68624a2f7049c13791798d8e1a3a8bbc52502c1297e1388a5f11b50fee7b7863c81670fec059517582da3a128b8c5770c79297e1528a5ea2d745bc0e349118616126419385f70c8d09c6138891122d60b9c32f917106163e1a8b8c271122245ac32f895f1ec6239a8b5cab9061619541738f87855a0c9a488c2e712223e1c714917122d6196c4ad91739f6212540e18fc4a2e338a4195865b22d545be27d814ca2db032412e516b860a256c50f8ab71ec615e410690e915593e1e15682709e8b0b9c10b8f449e8f0fdc222426d82a609b2488c2710cbe3d1c488492f890e3f142b188e692230b9c6a5830512820ab41958e29040224bc488857902a63e1c0ee515b890e3bd28a9c39f07c5451680d83d6a25b015c0134fbb8af243927adc2ad06553d1e7b1865f11cf0fac255427185ce09c444688ed1ec6376424481c30cbe239c7e288ef0a9e0fac7a3427191da09c444646c99eb618f2138c2e70912197c7dd88f106520cac1848307116a23342bc820d05220c141548ef51186227c475822302a603ac2ec827103ba1af436451278616195419450f580ba3f7a874c54f21cb1d8431e50a18a424282822c30705460c8a821c30705460c9a820c52706d510ce30a857d07c61bf438186710d021a543b48127086618fa815c39f202d3eb67d6823ea02f18f437f83e29fd30fdc20e4fbb8616195c1944f7d81aa3d7a7b5c5c90c613d4e369876a9e97171c3184f4586120ca2798c48920513c562ec863a9e27197c3ae4ef5892e129a3aec483094d1b6636c875c9dc701040a34eb1860a049c31d80e50baa0a2273cc5551afd398e33883e09c2f13d40a44dd989123efa6e2c489024535f602e836c9a970c1c15083269923012c1bf851700c641041b04731881200dc7dd834483671b3411b81b28a8b13c42798f12823700ec0708113023611e225ac0551ef902be0578026878f145c0aa4275815a08ba0b2c1f10135029e01d8088804b029c6e2827506e612d46a580251cf200bc7b58eb1009605947a2906907163d2c78a82791bb20f1c0e981ed21d23b8c351809f1f861a646be803b22a50f1e6e2827500b2352c04a8065078d09d613a8d4b004a39e401781650e621a5c09e81a3014e15146e247319e62029c6e28f6b1d62145c6a5804b02ca16248154275804a39e42708f4b09d609d2376c4990c8d15161098ee303da086225acdc5014e352c1ba837306fe3cc21b9c0590e0900960538d4b0dda00941ba87051e620e047a580b18a324062012c0b11bb2455c7a98d4b014e37147b58eb10096009479886ed0e0a0dcc7a584dd0a1601040b285310e523f0c86f8f150a020534127860c86e705946a5838d1e2a0d0e0188e63217d02c637680251e62029c2918dc51faa10a46a58f6b1d62012c0b2802d01623c540318409202d09e60169127208a0dca058c6ed004a3cc4053870507163d12012c6ed014e37147b58eb11a96324464783431e9613d47f48dd9005a12d401280b11c2e1cc41228251049a3d4c2a2814b1dea103478a833720ae0b6c13c82ab01f13bd66a5802d0096059473145459a9600b40b28dc5001a01142a28f148e6312d46a58fe91bb200b41a18f4b09ea1bb40538dc51ed63ac40b2814d001a011478a86031ea6151687a840c8163352c7f48dd9005a029c6e28f6b1d62145c02581650161009625a8d4b1fd2376401683431e9613d405385191b8a3dac75885170dda04b402581651922323c007814d048a094412680251c2e02c63988062804b009400e80b10b5a135c2a282db03e6026a25acd4b1fd2376401680a71b8a3dac75885170dda3bd43b181d321ca029c6e28f6b1d62145c6a5804b1fd23764016816500c619d481c8361085216247338263096a1bb408880fe881b10348214fe986863d2c05386ed1a9637147b58eb1009605940209145096a02ac7f4867522d6018a7f4c0ab014e37147b58eb10a2e352c02581650b1240e4733836104c6)) (q (ReplayFast.packedGroup 6 0x310c26f852d025a486c1ba81150226045c018921d18ae0ce490980272422011c13c8b8100c619dc7e1834521be100c12b8c8aa43b106c296921b06ba0e5a856c4ff2159106e634841b243a2cc220dcc6924362c341c88115022e487c5e287410836484402b8b54883731a490d8b0d0836487c5e28501008a045c08a874100560e2c62b804d072231e4284837500c619d4146858920721cb48f386cb0e3a10a45ce8c8b00b62fa47338263215a044407e441ba43e2f140228c6924362c34015838b18ae01341c88c7906ea0454089922100c60a34396871d1916106c12b52218a020114634921b161a0e4463c818f029a093c614521f98d2486c586802b072231e40c384e107161d5c62b521ba3aa09c45aa80592436315a2c5c58b0279487601f83c520bd486e1bf8b0ca4330dec138521783fe086290acc8b0bea323a909c115022e04bc02f80268137079404d521197d205ec63c409b822e015c04d427780be09da82cc18917ad038e82c80e2a3fb006400d851923f543b629190ec964714f429282cb05a213bc8fe90490bc20a2256ecb230146028456e520f870609c2906c65b0651482e28f900aa41303dc903c5ed0511472e16a82cb239548162c186050c8d480e0b88af8a403311c5c28c2d081a470c64a4b85978e30b48ae8b84a3ff16f431851fd825e47ee27782d108e614f426b86030bfa16b287cc51d21f147e62bb8ff6a39707dc8e54b29805600c459451f782fe06245d851f583f6058a8e4c2c305a2385c8e4804104b947ce16182d10a3e385c8e486e30b9201048f8c29f04b946fe02091bea3df004c26b51ed8a32160a3ebc4070fad30de1c2837f186d47ae191890ea3d3010c84a51e7809a0d8212bc25701c1479629e904884f709ec081911d0885423e08a811308ca11cc06d908f01b1477627c91dca3c713142b451e189be13845ff80451759477e2838530a3bb0f0c1ab51db809a060c03151d982ee018a8ebc267131932462168c90a38b4714591cb23013a2bd28eacfb316a947168e28fb315c1471604f91c4a3a70dfc62851d18c0a2f3a0b2c11702c9473e57e804515d9442e024910aa39b11dc236846508e62cfc0ea8ff6a397045c04d51c9822a045c0a5812d0982009a8e3cfb303e9471608b80931641199621686650a254446295805f2221470e1288148a24b13e427b841c81af035c89251c19f6200ec55d51bf84ae2ae28dec19d03f5174619b833b07a1170e2e185d109ad46ee0c9820514430c0c51048db89fa40541ac807f024906be2378469088d06ae0d782b1035518ce24786590b8e46da138c63304e2236a8dcc489094d46de17b86309dbf15e476f477f860a1dfa138c63304e22a1a8cbc495232d2aee24a8abaa36b032412f51b399be39bc0bd8e2ca0ef13dc2b384cd899a174a55cc4ff029d275e24a907692930c440fec5e50936191a0fcc1fd059207e2259c0cb096523ae17788ea84e318cc13889d7129129061fa86d493af2ae424491951516275c8cd8a4105be28e454451b181ca049a8d7c0cb083d46ae20286d4a34b12643298649862219228cdc4891f1541de0648aba95732ae475fc659095512a624384990c9e12a255dc2f71ebd2ae632c894911ce2ade17b8fb107920cb2556c6f50d21287e75f915f1c65256e18586571ff5230e24388c292230c2c52647398a520582336c193040a1ce2319c63304e219b44ad82e91222287c55b4a698602064c510c57920ed287e156865b12be27ae19589c3861208624afc2ad1283196c1934911855a256c17489eb0aa20b8c4888941143e0c24193865512ba2ae24a0c21305c61544180819323361ab435b91a4922301c403a8fc1155919b63368657232a12ac24283ea8e1b195c1758487122218c2336c2710c66270c386895f05d212246ec82130cbe293425588e706120f2451089590af619b455d470d8c661c344a082710c66421c4e14a398aa2257618286c89283283c4a0895c941f0bac32e8d4a92830c1c8d5470d860a09c431989c30e1a084c4a082e9024212246ec8f5f14d201c40648a3905be46bc536865d12b215245268309141e064c2bc919b03b61adc35651af85be154423f86270eb61acc0d78137132d1c362bb870ca35b0c248d5c2e9149b0ab432f8326943b0c244f6c2ad23391c361388633138627b4386495985d63f124abc201125d1c36386876511e11c367b98959092e287423d8489090a121c4ae870d12ad287632f84a692b31b044468a1d12b20ba42448f5f016a032452682230cbe0b7c1848327052226ac09b823c93db09c431989c30326081c4f4c30520ed273e22f8446938724741748489235227b432f8d4b1f0e273c18489c30af2223477a89e8911b0c142ec888ca353122432b88ee9ff70b9415383269ee3015c0af4e198af223c6182863c91df126425348ed8616194419346c98aee1b22475c0c90239233627d814a918719747e248b58902189a2d3c5a7080122b68488626911b03ac31f877f9ee2049a319c6330cbe23b2368c6d10d5a06a23bec2a9064d1b1602d815e8c672234138863311d91ac616f86b08c670ba482188cd05fa12246ec8ef51ebe01c407e88eb016a03ac44f88ad23523bd44759043119a084431988ef05c61ac446182a9064e0c2418588b511e215e404c8e188d63088c1498137047a1ac40d746338efe) (ReplayFast.packedGroup 6 0x29e456e804704f2002c02c8c0f169909e65768a7904f22c0602382d50596471c876427995da2b7404d8ae917a6301c0258af9007609e45b74af9981e011a574c59115d12bb653c8add15f2017c5764af98672484c01e803b00be059459c8b4d0136011c08983c90116068c8ac8b3c95db3ecc574859116812ba623b846d08ca11cc7d98ff687370e6c1384adb852e2ed253ccadd0146300c02680470226045c53c804715d2142456d80710136044c01f803d23c22ffc5d68aed0116068c38b86970d3a40e47f9836120760e7c8904aed808e0f246034ae9981e301a572c3c9079a30ea53cc029006200bc5ff8bad079a20660e2808c902f11b416582d108e616b431586468d0b137c81d45c3871609ea29cc385187d09ee1e187548137011c04d827b0b8614e43428c0b030e2eb2342c18d02fe2f022e1c27b15ba2bd4584829703022bb213dc27b0a730a5c56e450d8a1a41645e9450d82e605dc5fd4297807a206213dc27b15ea2bb40be868515f109ee13d8bad23a247da13dc18302fe2fec05dc6051831026e02380bb04f6026c14b8ba90c0a2f3a14bc2970a1a15c404d81bf04ae002c16a82cb1f66485a14bc09b0bfa2ea42fa825700820a5a286c09b08da0b2c286853d0a3214e49028ba88a73146429e84ef05860b440968257037e010400981490ace47ec2e1825c8a1b026c13d84ef17da2f1c64c816d02ee095c0df85b3185a2e140148149188e470c1188385192a315c900409b8a1a14e423b809b08ca11b42398ff68a73147c7b681e70036016c59181608a1b205c277851f24160dd404d853904ae06fc020803d0b66002c0a486e317ee0a7c81b91c9071e17d45b08b49168e2ce4286842d218514e604d8b3d04f6026c0c18538902f026c40b8b6104f6147c13186e30016095c04d85fd1686060c59e48178136147c13186e300b62cec1348539968618145b1427b98860b2c23282d108e62bc429c8ae904f62b9440b8af917520a14086816b04ca095c2d991cf083e1024468481795d22bc423682cb05a211cc2fe8447051e2c6413584310212234a13dc53915d22bc423682cb05a211cc5a88ba90bfa111c1478b190a2a09ac218827b102e47f4588864b0aee29e213dc5fd163200a40218afd04f62c5229ccaf10a722c045d48b518082095a580c1150bfa45740828b1915da1454580826316a22bf4847827b0072002c07d8429162b180c2a08b1496a304540898043053e0362580c46d08e63f7c07e805d088514e629c85b317521a163028b1c8b67011412b453995ca2bf413d85390c062ea412b800b0bea2be4578811505960b441438b190206099c28a8429218514e613d8ae5081200dc1978af1025613bc58a84e9217e1b74370873f052e17f458c85150b3e44242d986630476187c29c8bd715d90a5e16182d1175209740df8e1684f70dd41bb8b55160102ee0238115184a30a409a84fb04ae06fc02091c3001600a40228149046209ec05d91cf16122b9458a84df070644ac20486e10d0a3fb439f910122122ba42cf8b1904fe3fbc08140bb852e2df463f8c3f081213a405d9162852f05ec1c48b6b17e22f6c64790de84f7011c61484fb037e05241188c252386095c0228041001609ec04d829715c22d9c5a88b3916be2d1c1c48c8b21bd2d9e5cc8b9316ce2e8c63c8ba099173f1c8804c798712437c62bc59f0cd130a65f28c291887026c5704c2997ca310c5f28c29191509ee08a846d08e6016c0da827a9887015c6454c2598f2315c6218c2498af2be462b8b0898f32ec409a84fb04ae06fc0208029029208c486a8c79239e2b9458486db191f102405d4bb197622c24578817915f131e65a8818f16852fde0df91f30ad52ea65d48aed15e205ac57c4bc797da05b45e34bcf979e05b45fb4be597ca31e458446698cd24422645cb51030e2cf2634c52f04e12f5e0df8566976331a46454ba99762060c0bb8ba897632f5c0b68bb0984b30940c38bb09887063c6214b21813a2c825f2cc8f17ca05b45e04c8f82f6061c5d44c8b984a05ec5eb4c7995e205bc5764c69831e05dc5f24c57830a063c5764c439612060c5e04c29822e453a40cc4fb038a052a40bc115022e205c40c8026981f0f2482f4be9854a1b8a5e2c1130f612e761be827097030c842534b5589de452a598c11311292c3608a8117099e1344013441b86ee09c212bc1bf1199011e586804718ae013420d8c4304ae2f1401c921b06ea0e5c598806302da05fc5f48c0f177a2d52598d21b008e106c1cb8c5718860dd433b86751f8640e486f8e652429011e20d8c4304ae2f1401c921b06ea31a41c78c79030e011c0318b311702095c5e28c6924360e3c63c81870836310c276803906ea044c33b828d1f861a6439690df068a04fc8ef8c8b080608c464780dd203e17dc0874b3184ae2f14634921b071e31e40c3841b18860dd413c8047808e475212bc257161a00f404e8b3084af2e748ab921b06ea095c63c8c69071e315c586804d173a2e0420d8c43081217d43328024973b31a490d825718f22c341c78c570836310c27a837505860b4464590df0dba40e47328c8f173a05342fe825c973b486c634838f18ae2c341ba841b1886322c86f86dd2072399464786e50cfa1b847f68407009a00c48ae8c2923b2114c5f4842f1739095e12b8b0c973b06d45ce42578836)))) (q (q (ReplayFast.packedGroup 6 0x18a25a3cad9168e2b228acc5af0c5211fc2e78a26a29f096c27d8c36a29701c47e0512f80ea15540d54b6b96d60b1c7fd4faf9b4e069c6c84b9989f63eba1fdc30307f52d1e1718b4721222e62896c2fb060629f2895c1851d0944866588da30306364288dcce919a20614678510988e2118c20f510584a62aea881c20d06063eea880c215134543b68768e3b22ea340a876d0ed02f6061c71050fd837a0962540c0f3150143ee6858e8902da390a876ccd302de339a86fc4c9099e160a86bc5250b09435617685c915f206fc12d50d19ec62a42861c189031a05cc748508f82e233aa114c3fd0bbe1704114508d8a3e183a838cd450302339282cccf91a1605d46a25051844a0a12069c2ed01a601f408e50378ea63dbc5b04ff79fde2bec0c58b0a9fdf2bdc5fe818f18193f7e5fe8bd502ee2bda7b3cf6719f13f1e12382da9f2b3a5c67c81831c613df618583268e7345dc39c864498af01dc62b4f7586ea14c2614c3111851035624780d49ee31ce4424815f00b611227b3cce502de351272cc225028a1aa430d8e589e2b41342dc4c95992a29ea72cc2250d520c3430e8bb495cb31e4572825e985316042bf8c289b6736cc7b88e969b4b04d412d4c998592073a64ac9bd02a628c2647c0f506ca1122645c45d2311051617681450b9a096a63fc551032606a2612c083184931e60a285cd04bd31d61fb909898db3dcc3134673822a089c339427383ae0adc1394bed8286033412f46d9a3261b645f64c5ba0de002c8334c5780fa009a628c05b02c53086177907097db12042aa8bec97ef008404944af897612ba4f8c8b513e22fdc6104c47859e0b0416a8c189887024c0ff4c3b81d623f2114c2290b5919a6334840c986f096c12e8041029530b62a889f0888317942204c2985da19cc7cc822909ad3096249812498432af48c989f2981707dc60581fa814f3d7c053812298333e6486b82da981f00f48994c0b80ae1b8a603c1231ebe00ec8334c038a72135c010809483370b6c7cc819b09ad2ffe01f835a97f70fb476c4245848a0b6a5fbc47f0aa2189a06ac0d502492fc62c084d697db01d41d94b998aaa2e625f0c19b03812f6e2b8859897af15fc0e04bd38336151a5e7c03d22052d0e1778b42978f153c7ba88b58a9e22d25e0c1971ecd2ed626b8ba102b60a1a5d1c1cb039e065c10e4ba18bc217ac26b4b9980ea06b25c9c2ef1ebd19ae1c2866a970b012c8ec4b7d86fe476a5bcc38321192c8e2e78b2291b713f446d4b6f89ba477a13cc4eb04f1257e175895e96d70bbc8b64b6785ea45ca1edc38907b500de01b912a96c30bfc78a4af985e22be25afc03921f50f1e02983c6969b13fc8e1454589de1512413c47f104d23b617588ec96930e1486f440d806e10325a3c2e323312d0e2478f7c9683121c8c1470182261c0253cc2e90241092e27d8a78815b092c056481789fa205a59fc33924252cf6022910491870bac4614b3b892a46da1b8c05f06e12ce60228e589653048c8e080889647089406a91f096331264187864691b70d4c24988da962b173c2104b0185e645fa57cc5c90c5d2bb60fb81fb00ca44b2574c56306592b962e084d695b7178c87e4a79807a07140a747578062137c3ab4819805e13843ab40ad815a1692350cfc30d321a8240bc04321a1161e2c38817031a05ec6cc48179b4a05cc6cf4587995e32c40ba8cb48a23148c2c14279847604fa0b2c00b1fd504f6132815681c70f0c2b24005800a2b8456e80470a22002c607800516090236276808c8177040c085408d8072038a014c03909da04f2002c047005200140468165186e02ec8e9408d800a0dd40238b5502c90016014800515f22b72002c00518a202347d98b4c811b01645a6400595ba011c0b28029000a161c0178167008e059401480050b0e0d740898117038a02341e682788b0f00bc0188113022e02ec5948bb507922062002c029008e2b7460780050052161c5a68057022e04540978027066e0d7413c458785aa0b2c0fb80971699001656e804702ca13bc04d853d102e15942b383c9038a001402383c90a3214f42c381d314f207c45a64a79808e0f241d3804d01362f8457283c71f2a43ea40bc04715ba00a40898117010e158c042453980364142071d03b1f7a04f205dc39123b900a600591c5007e00a45ff83850016471401d802916de00f45d6803f17fe059404d80bb225e2fea014c00b02ca0b5416580290a3e038c8fa800b0a23416c8e24279872a09c2071c1650052147c00591c50026011c277853d01c64122014c029001647140088013008e059427785390016472c59f402984f2002c8e2803f02ca026c0238151009630dc40b91cb239a00a433a85890a22055428b8c5a805300a4031481780164714008801309de14e629e851909ae038e29c853d0022004c16184650b06038c40b45398aca02042b3427982ca002c474827902ca002c8e2803d007600fc04d85390c0a31d229ccc3b16f2059c8978c2084f3002c88d816582ca0e240b28add008e0dd436f853882cb05940518c0a82cb2b7404d80470226045c53c8165005200c40178ae515b6023458a81c50009059653c8add04f22bb45748b0115da0ce49098165007e2d1a574cadd14f209e4576804715d22c546368591180d2ba65748bfe962b13e47a84aed808e2b94005905e84f3) (q (ReplayFast.packedGroup 6 0xab40e241db95b22d1c8a59162838b29e456785af0b622dac52d4191820e24120aec973020f090c0ed8191232e3ec459d8abb02ba041c5318077106a20e48e081c5017a009c2ac84f7092a47fc26b8577245e03d4136431386260b6a136c3690bd211220aec2430322076c7d88077020e20d441c91c11576071405e8027232e156459d84f7092a03cc15291ff1742135c0ae828a8487076c0c88fb116762aec8df8107238207144eb8a47232e277c8ed821f134604dc6c890670792059a0e2c10711c106460838950823704dc4d1410783b60bac0e28d4b04863d1491188231e8a24d4106857905d6352c4a282ad12be0cac16390d5122a24f40a982930446041c08d81c313e202740ec86bb0d561b1c0c8826d0a5a485a4f8cd6b22ee35d208dcef322ee3a4a083c2ad12be0b1c19590d505920bac2468f4515d2352c30b854912b218bc22f845d08c2046c74b815f00b6041a08dd157039e046c01d922a8487076c0e291fd038a0ab410c832a838b076c17589f104863d1444a8b3b232e2d9c7d89105038a0ca445e8307041a12343018233114a005c0af90ec8487090c10988b08487076c4f88291112a2cec8cb8abb1f6244142d78549016a01c445888c9114a04dc12149f185d61854195832704020be41838309117a225446a8b3b232e2d9c7d88549116201c44f885c9119127c60c982df04464592121c2df0485076e0ed8aa513e2076c4a88f6320572a447b8c30519293be627b85d293e3076c4f84d9b8926031c91e49f1a3b60c144f84c958aee40aa4f8c9df03bb15448e441db83ba076c156890283b707740ed8f4513163d8c15688bd1d6223d24c5c2ad11290fee2bb874c83bb076c7a282e706560c9c10082f9060e077453d8a31192a15e444681d915a61afc35e86930ed23dc4093863f01ca175413484490c1e366c8348e8e83bb0b9c193830705f20b1c19582011e8a0fec0ee89f11ec63be44c5876714123e0606490fd11d5262e4c58eb113653be65088a6f1d63153c88149f1922a24d44a287678af2054c4788f8103b107767a2832b04020b9c19382f9060e0fec17089f11ec629e475882230ece0a4c0ee8a27144611fc2d8854f1f5a3bdc05a81c302391d9e4c5876713653ac6508876714dd27c648a8935128a0a4c0eec15303b90fee45e88950af23d8c87488f483bb07748bb8e9683b74884156832b03b625c417489c283b70cac100922107f60c1449282e914f20c9c4f98309138a15e470c87650ed23dcc35e882703b6272415890ef13e10fee9108eb107f60c247fd832705d224f21fdc55105c60cac1008ef905d20c9c16383fb141203244758b6b04b201c48ac8135249d3ac67588551065608c410c8309064e0ba448a8137247e0a4c4a24ef987f624d2758d221060e352c7fd82e9127a48846a582bf060e0cac100855124a218e477c8eb0a4a31d943b48f730e6e40cc2ce85af0a5a1842927d0910355492e3b28e18a44322c4481924b0546235445892211205493610991f284df03ac137524b912a0ba4193832b061208041fd88bca3f747ec39a43fb8af215441fd87330b3145e6111829306061764075826d22f2049a612c2f3184949267b18a4ea48f05ec7445245a0b64622921c16f1a69472e17f91caa4833e148a949c393860c9a91fcef7234e393a7a5c2eb060e3d2a0cac2eb091901ce0ca8073035948f603f811ea477070c10d51bd9f6247045949067237940fe293903ea473064c16f8666a46f15f48a9462985c218a291ac49d08f108ce55d91c101bd06a67b986230d5e199c11981a88dcf3e9c3735233a062174a918cc2d158e154c4fd4c2d8a9e30b2574c2f515d147fe17a91fea2eb13ec2b24091803e00640484221856e08848ba81d6812b007400b80948c97179c32545ab8b560ffc117422d845a0a1a917c88d153d172e20f84210b960d5a916c4cb09a2160a915c01d010d48a62bc888ca44f0b8445a4f4b8cb60a8c192448d891a3d2a912c5770af628ca20ac41501b9439e11582888c5b0dfc28b87628aaf12442ab455d8b8e182a2abc55d0b8a18b2196c491065a18c42ab855d21cd438628e84d68e0f00ec38390e0a44744b450882ff1465191e18785e70caa191a38fc1930e3d488617f921f8aa2084c8e4426f85fe09ba90ec15903e9485627a814c9df31a342ea8f73242a40ca0eec5791df107660ee82b503b1486e2f680f7201a09dc22452178baa183a90ac5af0c15484e022910ca4230c2410b8324a40b172c26b5201839a072401e913c9ed70cf419b841c92830bc47b545bb807a00ec12c45b785e20aa44a044b18b7612c42db51fd8612257a5f8c57f17e147ee35781aca3ef07ec0fb805720b547d600a800b0111109624583d908de10928b0c2ef0192458447551f385fe47228f8c363073147860ce80792025097e27a84f104bd4776297859ca3b7084c4ef51d98aa2458a8eac6d91521474e27b8566a3a3016c0fc51cf826204bc0fb45958e6e16528e6c4fb0acd472e2ec863e8b8308942e685c11769438e30e90e2a39315dc87251c7898a159a8e1cf6f11e146de8c4805b03e9466601d803d04bd46260fd81f50a4a1b8a341c48b0d0544168828b3aa30717243268b3aa2ff0ffc23c517582a20a128b0d16d22c209626d2c5af1b4945ce8c99091225d45b612c84ff04b9458e17181ad2122) (ReplayFast.packedGroup 6 0x3d541f3914c8c630bac3184d1789fa3dea06dc0db1ff60382614c2e902392a1620384e90b71091e12382748a2f186461444b7a1aa145a178c2f1090e2a120a0c03509d60502229c6eb085e12dc22985b90e7a1c2a607cc0f1a2e34ca21ec43d20813bae1ba8e9d8052145a72bcf9502ee05ac6724d17870a3c12607c37706fe349a39fc3a107ad1a6e0de8b3c8d2f10bc22945b5837a303a28bc51b0a6d12c602580628367145c82740299a2e435427984ef09ea14d426c85fd0bea17e401481b30b6a354c6728d190072101c11b84b10d9916d62fc85f50bfa136429a84f509e6435468b84ef0052349c0d9c37f070a395c78d8eeb005e08dc09f81b30d2e1a6c13185890e7e16d425b8f0519b643ac74e913f1c0900a60148d4d070a3c5a014c02906fe0e147758f051e36395c66d802f1c0a06cc131826521d63a72014c5510a9e33946a98d27080e00a401c8fbc9a2f435427984f50a6a17f428d85f91a2e3bdc1c28377220233942f6816b1f2a34cc02f86e29a2f435427985fd0bf2345c7754dd184763742726c0390281391672684071c89446e2428ef4a21f12148ca4d17870a3462686cd0d080e345a882c16b19dd3bde77b8d26a2034404672816b1a3144067ca8d2706e20ddc6994f47892e3d1a87ec46709453d0e7a184071e1143a68748cdf1a2a05ac67950e9a1d2060c0bb8e2ca1d3392c0b68e92a1ab14d41384ef79cae060c7754eb39dee39ec0b58eb2a1870dc42f690ea8e9f101c3a74fbd9f7a0d1a858c2e51c920c9a7f4c4831fd1413624190b09303154c4c044b1a09a12c2858c41d08ce129a847c659167518c632e86309ef7120c7bd4649801a002c324507fa24a159430e910ea0a7196c4ac41958cb60652828c3110c893fde28e836a8edb18540c9876d1c313dae182812697af123c8d74819830e20625bec02f16f9071617a81c495070bf4541419f833e2f5a591c2ef164509e601a827885ab0b5400285490586073233dc0530cf52bb68e78aec88670c1421940d7830205a475140af8b9e3dac06b90c5015e108a7f0c0f720f5089e05f82269b8313cc6e04f899f123a2c0b98d0c9f1306248474eb599fa39fc0bb8eb49f03016c83f4f7d802a002c0424ef38a56135a4f2c3cd13c93b960da84429daf061c0b68ea29d0b08144f14e49858e0af412d401d803a003c0444db3825a36ca715c4950c69344e6898fee9bd30b9482940d585de0352689cff7031206346134c579a26315a6e0c03f06b136ce09881c88adb13ec2b64db1a332419a6d6c5490009089e1ff82269b3b12547d880651651364e27884f504b535d627983589a27430c6898175031633a2689d0c319e205c46894227844e44d20cdc2ed03352ffe27c835293cb13e45ff424d875a2792122c24d048935b630c8225216135ae6b58d751ada05bc0c3911a9aeb35ac0c78179223535b666a817b1c4535ae6b58d6d02d6060c88d4d6d9d2205b46894d6b9c9238ac0bb8cdc98af315c73e8e85031e339a62bcc571a0605e467d4c5782f605dc75d4c3b80aa015c82849c193820824102897893832704107898297f701540864ae5802e002c0704a8381d6049a2dfc5bf240916562ca87688e732cec54191968da313dc2b446bb8aa21b42324cfd90221057670c8fa11169041e7d0862682031ce408088e10556040439c88e102ba43bc8808bfb02021ce4470815d05de3e2422e80c911d620e4083821d043e3e040de8649026615fc2c08ae48203041c08083110e72440410e86ba96d715ec6d444cd899a159250ec2232471040639c910102ba28747b18bfb187635ac39c883911c2041c30c815d022628741798f990bce04045b58f5f017a315a6b5ca1d02ba0bcc39c88e11072041c30c81131f3208740cb82db0456315e17985e7054a04044f88c57024530ee0ae8a1d05e6044c0838c3b02ba3d8c1f68dc096d71ce488086ba943b1ce40ae8a1d05ee23844d18a4713be04dc39c821f220205747218ee5028e366c9184a1d8e7244040ae8ca5043e291c4d189df026e390a4f8c0f302b20a2a39cc15d020e0ba4185877d020e0c2c0ae82e9065227c45b581070616057417481131876287410b8f630e720fb46ce82ad114a23540a988bc943b041c0ae82e906162dac4f88ca5055a07f407e8a1d114a232445881371bd1329684b8ee3023930ee30c8097219e07848118ed70c892dae15189f0968f032c0924a1d987623524f8c10702ba0ba47be498b8122300a07dc05501f51aee04b8dac8d57016c7f0462f80fa031c08e415d82ba25422d4cd6d194a0284680415d82ba041c18582e713160c9a136c00d0016024a121d0ad09fe47ba0edc4fd0ba507162af85c50c5d05764a8815d020e0c2c4af889482bb05744a841918b5208ba0aec895020e0c2c7fd893d12e22494083830b112a3fec48a8551026e0ab40fe832b064e086415f896b02ba19140f381ed050e25141498d93234e36c20aec5d50bce2514111829305fa03ac8bd4107820e2a9c0ae8191020e07144118904838b041c553810713fa06440ae8213120a275c52d8fb100e22aec05a91970a920bdc6a58a7d0d6226fa0c8c107154e041c0ae81c503223d1451989bf05d2352c53e8153055a27b47ad82c71f02296c1498db2838b05740838ad913fa084c2a8819114f22b3c23f81c503b6064c50e8a32838b))) (q (q (ReplayFast.packedGroup 6 0x75460e8231000214242318f5f0522311486483c78e560a567fc829885230b14166914b23d502be000850903aa02bc1ae85c30c36118c30b861908e204b420e8f050812312c29887270e5640e47fc829108162dd41cb8aff0f9e39948f38231049e31342148c1d078e0a5425d8fd0852311c4231841d0521102600081d50eae10242038b16881311c4231841d03aa02bc1ae82918b860a42000c1d5015e0d742e1846308e23104000841d1902101c148c3971351000605785c30c36185c27f91572212174c118800083ab02bc1ae85c30c36185c1cb81d518822c2c026829109fe455c8848b7f0ba619ac2048251021a19946138c8302ee06d45f34291815e07546208b0b0062170c640840716921b7437086e520723fb433e8e650d2e320c5cd81b517ce2e148cc8c2683ab075457f817b031a2f7460084e9229631242c68c4483ab0a44057861b0c2e21740ea854b89fe455c12891090ba50756057835d072e0a4442e85c30c36118c238841d03aa152427d914b064a152c58b8453080e05d44238af323ca1644589454b831a2de45b841d588e2118c20e80af06ba0e5c284829110ba0cc42e181d50a962c5c0c68c148a971b3c30b8407108a2ac42a5859315ed152e26f818d1692306c2a586dd0bf6198c2cf8c168d9f2c3c0c68c1083ab11c4231841d015e0d741cb85c30c3207546468b0f080e05ec5598beb09d215dc64441d588e2118c20e80af06ba0e5c148885d10ce1b3c0ea8b168d9f170c23a84630c2e101c55885510a9e279c3678aaa90cf13a45a2858d09d232742fd8c0a90bb344c57d914b02f607dc5ec858d09d230ba148c509015e0d741cb85c308ea118c148818f02f2062c6898aff15e6114c8a5885d09fe455c5e7910915ce0f6456f8409075a2aaa42ecaff05222c5c20386eb15d606d4306400198822dfc20491cf085a000433247d7831e227a3e9c52902ee2f9a1e3c5890c3a186c30c87d3135e135c294852117ba31242be83c68f9f26b44d485b1131d1f1e143817720691cc602983ba8d9f06f41ec44e98c3a18640f390d688a72c3c8a58af6864b010489141f79856063c58741d582f62fca057c73110ce0754235835d08e2175422184f50c3a186c231812d0a66135c29c80210026485405781f7180210b442e8409080e2dc48ab8c1483ef11ac1ae84710baa110c21682150fb50756433873103aa13d42e1861d0c360b141668463025a14cc26b85390042004c90a80af03ee300462685f90bfa0c943678c1c83ef08c416282cd006207dc2fc85f50bfa0c9422981b509d21f3c367817317b113a660a8fdf0fad114e27486cf182a114c5c746cf83121f3a274cc311722114e274840708a507de118804d182e07dc3718263053e30cc0c482950d9e018a0fbcc1705ae0b345fa817321be08340fb87c6a1e713942718c4aa1c305dc8794c0b8b8631246448c9b0062139473286e91f8642fc01b8c03992e455c5c3486787a6452c100873109ea14b430e861b08c604b429984d70a7200840099215015e219c58ac577130b166c8e1873290cf185c30c885b10fe219c2a78c450812101c5c1915719191cc62e1827083ab1cc48a582970c3a186457f8adf03aa47b401984f50b86187416b861b059a04b4589850f15c614cc6018c0b04c62c7c2fc85ff16362c5c216854083ab2bdc27a85c305ae0b348898d9516262bcc0fb81d5130a05c458a4731961e2bfc272873121c22c5c57f84f506ba170c30e861b08d6118c238812d0baa10742218407085a2abc42e853309ad2c5657d8605163d1cc657f85c322ae2b9c2fa8b1b085a1cc22e1d159242e413c28d851f242608c41ba8f550b8611ac16682d308e22c548ae80d1050e110c910922306fe2c6a911c37f15f62bcc216826711a548865818c6117be1d1c60f52178b8644921e9c47508c6452c2da83d887a311d423183d3052e0f4258ac46308e22c528acd1590b864816585837f18a945662e1838906fa2c0a2e1d1590b851a6e23a84630b661a6c1eb5159871247f49028c4108d60ce409684630c3a11d416c8501207e320c7798be706ea3d543aa921322b2485c6405159846209448ac5217846211c42d79115049e45663a38c268b87481457f8375160e413c2918b13167a14048fe8b0b05ae0b142e1843f22b20732902c38323fa0e1458551fd825a13d483751ef8b2631aa779c61d0c360ce477951cf990617cc64351cd8c3a185c86491cd0b2231bc0718c88a39b187430b8c1101c630228dfc61b0c3214a414185f0a35f3ed48b351998bf6321a3a0cb5300aa02ac3a08065165e00ac2bd862ca1c32c6c2fc8b1ea0df187430d833921c119ee02a867a968b45645894b2780961c9c2c4815503a62d1402a906f013a2c9a854c5030c32452c615858d185e432439385892151437e30c90dea2f716346175177875a40ea8b2c04b0775452e30e86172295458e30e86190a21456630e86170b1a2c3c8a5c1bf239945061c39140a27f0e146205135989e0dec58f5125a24a2bfc1bf8c38a24b0ddc1c28b029f7b3ef460051018b2231ba86acc1f00a62f62836cbe300a6314a827c61d0c3604b419b850109ad3c6e19c861d0c3604b478d84d70a06148c8368fbd8b2231227cac59119113c6e27d84ff1e36142c2c98bea9e37164c8238c8c9e2f14242858bde9e0b137c26e8c4a9def) (ReplayFast.packedGroup 6 0xcc1289157167a140419b861d05ae186c16285cf229a0f140e681f7031e05e45799049168907de08888a4825700040958f55229a0e441e28b0b013a2cba095c0012426173c019402d8002484c0198251209e170c57d802d184e47f428d851f0722075461990d51eaa100c332402d8002484c0198251005a307c1c585cf1ea900b601991570002484c1288b7315f600b428083370b86187430d804d025630cc73286650dde100c33e914d07b6018c1e18bd903ee41248bd412b809a00cc000921304a2413c2e185210a5230bc5ec817b0b2242a45fe40c58002484c01985cf1ded00ce000921300661404192846308e2108477b82a905562382019c001209e484c11885c300663d548a68391078a03146138b0b165e00ac1488be702ee2e1414a8678818b000459e8033229a0f1416b82c5078607341008f550722413c062812b08a50a46294860c8257183429083d2818b170c000904f00663d541c8914d078603140c78503242608c414c8ff90e56027482390c90521031661583bb0c1900ce000904f0a06484c11885c3080604ac1c8838b00662bec6138c31183e13740268037186614a45ec817b0e3a1c9c81c8b270d962e42019c00102560e2c1c882c524260b4c12e80c501a23084201904f0a06170c0198529075a0f4458b8b0315e61374375817915d619ec57143d1831e22021d6c001209e14a429082c524260b4c12e85030b862c2c62a8c7d17ce1bac3a08b9a806700040958391006509ee58d842d160504ae0009213058a0b4c12e80d1209e170c13d812b075a0f4480185c30fae00048278521167a09ec16b82c50a0210fc5a281cc87a7163458943d1875a30ac80183bb8a4245ea095c00124260b14169825d01a209ec201904f0a06170c8fe85190a36147c1dd8afb183e30ac6178c3317b20cc429d8e6502561ba461884e30b3e1c8a1ddc2d3059a146c28f828707a20eec44f43d188d611c42218af316362c0c133842d14d50eee28f851b03aa05dc026866517e90eb616282d304ba03446138b0b113e1f4c8014343894a1982121cc5d085a326a01bc59f0a2641742dc4033a006484a000c001077600cc58591fd160500ce1dd8001006e3154019860518c500ce00082430a66000460f84f50066187430d8619025a135c1a183ad180a163c2c18c5c875b13d40008c3907a62f3c3ea83ad16550d0e000818902ee30145ef8bbd1695090e2e1901903ab307c16682d30a36147c63087c717bd00de1dd91fd081a00dc0ea8c2702ee13a45f341d5a3fa0eec62085c3048632045a484070e9500de20683bb23fa31041e880330b8600dc1218c811882118c30b861908e2107420389a91372321c19086610a9e0f9c4d84037806213948fe85c3184e13a45f3804b170a0d0c33b8c811f8613fc8ab81d5006e2f3c6ad44e9a3fa09dc0f28b52881b47f41dd916318fa00cc2c78c0c8777000420683bb1872458c62443bb881a0eec2748001160513a68b18b1287771034000854118ba00c401984db0002170c30e86190b2630142748bdf1e2e05ec025854b183e0eec63085210b0a074c3b1454b8002170c121840918bd1506018840d0b86150412191630a951506206803322c6170c6178031025a186c30e833909b6150426b84ff0a971d3c64b45418a56149c5f79165193510362c680328487186c30b854a806700040198c592296301414b8b2b013e2c0a019d1fd006631ec14b914b165e303404f8b0a8067187430c85110066452c6228c890a0a2c3c0188243188a170c2048c8d22ae07445c14409a0aa42fa121d14b161e00c42e1861d0c3604b40fb817b17d614ac8758dcf0486098c13e8b9f191a00942188540806704b401984091de613ec3674409815e2f540bd8452815f05d433540339f7a170c0968033015e3e5427d8ef31e3502be26f85c32232304a019c5c30e523f0c2048c11052e2c940198685074e02ba204c7291f86170c2c88c89052e2ccc01986db217e300a1e8c61d0c2e0f44204800118a647f46338731081a308c0008c5323fa319c2aa8c3d09be170c30e86190a461a5c2c98585181206f40f38b2d17c646bc0ea440d8002314c8fe8c67081a2f8c02f858d18de3db4331440d8002314c2b68c71187a10348fe8c670c3216343ab440da3fa319c285812b09be0cbc19c85c30c3a11d430d82d908d6118c096903f064a135c6398b7b0a46167c2068f6518dd15b60008c5323fa319c19c861d0c3604b427f84d70a461cc22aacc3d0002314c8fe8c6707a2185c2aa8b2d0ada31ac1d6866918e21b944da855112f515b630e86170ad919a661e83ad0cd216bc61e84630c2e11c420e8407157d19a661e83ad0b5e118c238841d080e15444f74555987a170c01e9097029608c427f8c710aaa093c5bd86690b3e31cc2fd8c768aab000462991fd18ce00f40a584ff052e31ac1e886e118e230f4231861708e2107420389b112fa15544dc47579f4e31ba398c58d18dd1b965a686e198461a5e0c78b068cd7063457946638b263022204d17518d50a466468297166907560199176815f187430b91748003170c30d861703aa000428480af09fe455c88485d304a20a4426f81d116e610245c485f3171510261ae861d0c3611ac30c84710baa10b439884430fb626ec5b690490aee2e1a148c0af09fe186c30b91572212174c12882c50b86)) (q (ReplayFast.packedGroup 6 0x147c6318c9117f119163318ca1163e30d4322800117a204bc5fc82670e8e204c11a8385171640546274663802630d40008bd10c3a186c16282d30a3600a42fa8eeb09ae327c12d82371009191633286450cc6318c1b882cd05a6481c66d860e8ccb1914097866318c63bcc61a800117a22c7c0c1802f09e213cc64f8c4f0d9a1a747f98b488cc7004c322812f0c3a186c3328c870a3e198c26b466580022f4440c8b1e8c8b098c61a800117a22c7c0c182cd05a62fe4143828519b6318c73386450d4d198e61a800117a22c7c0c182c505a613c42798d93193e44d411b898e8c8b0a345be45218a42186c30c85f108520d841be8eeb190d18fe16682d30baa0a1c81a463180022f443188c3503062c7a318c01300022f4430e861b08d6118c2388b1f030e05b46438bf9025e2efc28f8ba709ae180c2798c9f189e107474e8407070a32842238431155d09366278c9300022f4416b8475058a118c59b81cf07b2069c12642d580260c340cb82250d5219cc08b82d50b76009c61d921c8ba3011459e91372219170e01485368b7304dc0d5456d801e42922aac4990c85008632d8f5a8027008400940b9860e02e214dc29b2001152e18482171f55150632d8af881730a6c05c44e99ece05b40c38eaa876f3e441db817d030205a474843b7876e05ac89544e3854e46d2269c9c30655133e181876c89930c2c32244c192be0ab432d89ea88a70ba40dc443380022edc2038bca866f0b5c19b441782fe05a40c08cf087e3388c719817319a90ede73e816f1d750d061508e28867b0b9419e4107820e23c219cc6511f950cde00081c885330abc45a41638cb6410a0a7c2e90645006e185865513d9004e08088390f6a1e2c53c8861099e130400984d30cb6195443a801b10a643bc7b1880b0ba61fb40a785670b6215441db8e76803721d441c87b50f1629e443084cf09820cdc1d3854f0aca006c1ba834107e23c2200dc54f10f620e43c582ad10961f8410a81631c521fe400d85790ec1058e3f08215074e1fb41718298803721ec26784c90672006c3fc858502c60c0c2bc8ead1e5a18fc0299026881b172432d8b3a876f04dc3f043ad9f4223c2092c2f702490cf614d90da85330ce419b8bc70a5a0fb41c9429188da129a010c2910c2e0eb420683e70532133c264801300422d042c1841701120cf4010801b01260eda20bc0210036024c26784c90b0613041e383b70aee15a44618842878f35641a2c09d19710a6600d80130532417c1a243ad9d7e0a4219dc39f08650a4619d910f06760a4426784c10aca004c0108087078e0eb420840a3882e02740518d6e882f34140508ca8882332dc04e8d56878f0cec14884e90f750d167d98b2115c10a46089848905210cf620883c706720cdc78c8f351aa200c4026874f204e3d5c2fa8f588677133c2648583082214b41a28453067621fc42b8577082e0cf45888b130531105e6a8833d8146166c8a986f70e750cee26784c108a615941a2801b0042024c19d885b0a9e011c6e38b5705310cee0108411099e13242c1834508a613042b284e30036024c2bb8dc9093e105c19d833d008e3e32271c0130042122425084e30aee3544043809d1b05138e24487c0867b000416b852d078e0ce419b857718ba31246448bc9067a153c0e48b5f04021b747d28b1320723992229c4e3068b150422983450f75114e2a0887f0aee133c26485830982159442b84531e81150625584cf0992160c20884c10a82122425284970bf20eb41a285650a960edc6df454b867a00947a085770aaa152c3a9455590b6464c3f8454b8c263dbc8c5885b10de12041cf842b0da90d1626784c1068a3d8c2b343b78aee15ec42183b70ffd150683587a48a77125c22145038ba61842274c54f0f55139618291c889c70f9c206433d8a9e15443f4433b8042006c049833b067a114c8fc885a88a7153c7b8887e882f0b0c162829888230ce419b8397081b0f1c13843e9854e37a21e3c3750992130419c8337078e14dc1e9c37f07120e1477e43d1893611e21bbc37706fa347a1e3c4c109920dd419c83c706ee0e0c29b8d2a878f0cdc19c83750992130468d837d0a6e347a1ddc3831a550eb600d8bf6868b12142e8429986760cf424f84a108f10a5617283288523186424c8f8c83ef3e2475a418b8976478a095c9e5102e0492062c3c309ee0d4c20b84110c5641fc24f83e8806f00e41a24033890e18c2016c04500022cfc8884001825a186c30e85c300020cdc2809213209e08c40168033184600dc201914d0d3630240628c6702564124880412b866e187423a82d908d6118c5f1812b207e2c1c3a38c7282572f8c0c58c53217a1644639852118dd03160168001006e100c8a6869b181200cc611904f0b8647f428d851f18a631cc8658be2806f00b4000904f0b8600dc63391fd0a36147c0624037805a000482785c3006e31bc29185250a420316629906d0cca31ca01bc02d0066308c000904f0a06484c11885010b8615c401b8c0903160f1c8e64037805a00042d9858d18d500ce0168001242608c482785010b86118c2388251064a31c42108b7b229a102c34d8c090066319c26e91010a4614942908c5320da00dc63940338002484c1288501064a118c23884211eaa14cc827402d805a000490980330786173c8a6402d825600b406280012426) (ReplayFast.packedGroup 6 0x42a33ec42123d2107233dc495232e2cec33286d08cef1524829466b891223ba2c5c02f02da012c2c591288cd3126404c426984d2099474342679bf2099c6f5406589be012c0bd91692281004e032803b0025199617a91ff038a3f142ac82428cc7179c58c4649832e3eac15e81c88c8b01641b6463f8a7a148c1214631a062403c2e9462d87aa2ce40b3436f892e0dba304c2eb241914fe7cd875c896b00fc4f2835b09fa18d2034c53f00d20e92009c0130969170600986488337004c0cd45bf802616fa196c013065914e600985c08a63004c5f845178026145a290c0131831144e0098c468a1f004c72c450580262bb2270c01315b5136600991e489af004c58044b180262ed2147c01317410a160098fd884f3004c82b424d80264122121c01309ad009e009802683c73fac26283a483ab126c2f2864282ab0a7c80040e38a0e141464d40c5800210a4216842f179a46fc5c6403784e2055401b838906fa3f94581403782aa038c01b800105ae0b6416282d303aa09c4126824304f2078c1c48aef162e0e0c57f84fd202a031421f825915ce2c3c56f81cf046a069c4bb427987122bea121c38915e5078e00082d3058a16bc12d81d5059a0e24577823706fa090c5818cdb050a2bac132898c83ab00040f181d51765078e000818502f22eaa0eac18502de2f620aac155006e038c00082c508c6185c169847103aa2bec5778e9d0bfe2c6c12d8b17046e090c28f920b0a6e2c3c279841d15fe101c0f18a5484872c6c0008aef15f60b341698af3050e05ac8eb41d582aa00dc071800103aa09c41c2837f176e43e45dd41d58bfe3a74017828f09e643e488985370a3e090c0ea818302da2f62121c24306fe307a121c37f18be08dc91041d585a60b3428f828708e211ac2218619135e07544d589970bb2090c6198bf504f218b2147c4b103060a3c13844b188e217fc231841d00020b4c162825b1d3a12c426c8c4b09bb0e1413844d9805e0b3430b82d3046e1b343e789910d3a44947f98b49089e226c62689930e3648248758bdc896311c4231841d0c2e30c414787ce889b00042268afb02fa2bba226c00102fe06245d9428f983a0e1457d415789de159a0aac2711616481489f828f18cd038e0718155006e055c58585fb1906102462a8271070a3104147c09d16a62cbc1478260881301341bf902686870dfc1384337871209c2147c4bb087d09fe0ad858281c7055c13883890c3a185c1be838316062bfc8b18b130b1a2c3c27c80e2836700040bd81871755055e01b81570366302213ec00109c213745e5424d87122c1a0d9c46b08c6185c30c8321068506060c0816917cd055e0aa815718ce47bc10081b30c3a185c27c85668367000416b82c5038e1b7c19b415782aa319c0ab80370002059c0c08c3d0002059c30e8617160e0e1c0d981a30ad6474c1d38c7116be3f0c3948b6f0bf631ca0d9c3870002059c01c861d0c2e023438b83a70d3a15947f984f7169231c20abc15518d6164c63341558c0a00da09ec16902fe2bca029c00117aa2ebc0b68af680a315ec2bb8a2e806f18c41268c63006e0dfc58f403782ae321c1268c63027a00dc2fe842d194100de0ab8c87049a318c09e89ab006e327428780510dde1a240d98bf900a6055413cc6190afa26ba0d9c46b08e22efc222405183660d845fc8051177e2e9a01bc0131356055c643824d18c604f40008bd10c3a186c235861708e214643e889ad0c06135c64f84d909e6313c01b86e903662fe45df8029089900de01c8fc30d3200dc2d8813e82af0934631846b0c3211c41be8157193a09e46508443085a15dc55a427980022f4413c8187163d09e61268c63027a0df4284800117a213842fb8531193e1ca43938699207209e43658b8b174e2d9408280ab04fe015407f842923ce2c7a0abc24d18c60df4284813d00022f4430d861902ae2fe4292828f04fa17dc2f88b1f193e10a40c391e7218e1c72147c24d18c60df423584711942110c21686311355055e1be800117a213840b7805302ae32848ef90c70a25055e029800117a205bc1be850909c2459c0ab872704c640e4290424d8c6209320f1c59f09d62a143a181e30aa23932126c609194211ac16682d308e212c4627824d174e111c218837117f20a3c1358a6b070a2c7a126c4b10c123284126911f190d09360008bd1189e13b401c813d0c36185c2838383081207448168c9f17161ca412980ab020a3f0c35080370076100c77c824c896314e428e8c870c7e182429c852b0a3a2fe42588b1e8a731824650800117a211ac2388539190e138432291df0e4e16243318ba7088e42ac1b88bf88cc7182429c8645027a2c7c2588dcf17f112c60008bd11942321c27091df005e1cb414684b08c8b14e4643863f87122c7a29cc61d0c3613cc29c8fea8c1309c43048c870a4e1c4430e861b0a722c7c2798385189d182658f8cdb174e00045e8802f0712061c0248063051a1cb427091671fca2fe209ec00117a230d458f81830c8a321c27086090c7e318c66d8ba70712012409e90c317f118fe000881917a118260008bd10c8a321c58f86091fca206463146098c8a32843048c87186a00045e88b1f03062fe4870863f0d460e1c34c8c4f1c8e40545c546458cc6182c009866319422c7c61a800117a2060c017861d0c3613c432284d720de))))) (q (q (q (ReplayFast.packedGroup 6 0xbac196479d8cb2424a266c4f701c23ec4266479b871a40523cbc50106491e461c5826088b712041cf845a8f1b153c370478b8c163bac308478785ee38aa3c2c049215e477a07fc00f001603fa383cfa70499046608c87068a730a7c29c473181221cc21bbc37f06ed11362268fde8cef081c33b4781800245223bbc001222d1dbe24190808dd30a94374466385ce484214dc3070535050611d81408a270b2428943bf8ca6198a034c3bf00d11db60978ef28ec7156c5f0476180022eaa3abc00117751d460008bb68ddf00045b446dd80022bba367c00117851b360008bcc856700045d7422185660882139c2fb04e512c618684b08a730c3429c467785c631fa287c29f0a1d091600082448a270b5c28945c78b8e31d22b1c2f70ea2158c0418c2522ae2e8a0fec30b0caa07f22a5c091041a19dc10087310f42152c3cc46a7826204cc30c830b05b5152e097854b0d4e18649164677840200143f3452f89a2132c185906284df088c13743f187e205a40bf8ce8863b14bc002409181220c7441a4091863a19dc367830901221344265830b0b0a1fdc0808877063208342bc8da88d4f0c2410b852e8cef0c743d845958dde200a2aec7cd041e1f9a18ec2f1087d0c5e3cc85790f790a46676816f1a5509a6152921a84cf16544784181826604b41768258824b273c25140f98ca607f2057c4650521008e0b78af280231254092400580220aa41958023000a0af40088133025a0aa412d8309025e17fc1db86a7040e1f12011c005060e004415e8133025a0aa412d8259004602bc09781810be60caa011c2a90032008c07c80c91eb617fc36e4181830209a41338df084d309ac1348e7c83033b041348df8815f001400883070f960af40978133025a0aa412d8f61076d004621f87eb0cee0014184830b002215744074011887e001418487f70cee02bc0a98203000a04bc7448317002102be33b81810f91004633b831d00220014184830b05f213442658585015d19de008800506120c1c097812d0fca20043f987cb040604dc7218e3f062e17fc1db40af89a2130c30f85670cee02bc3668ede815f088c05746778d4e15e477485ff1dcd02be30980ae83030c740c08004863b0014184830706160c7440787ef104215763fe87e3025e04b41018153026e3882267cd991b5609ac6c2431d800a0c2418e87fb00420c243ba431da4961854002830705f210fc18e881b143a1faa18ec43f100d0606111861305f202be91c924a8023004421f800506120c1c18587eb10ee206c3fb880710e2088c17084ce802310fc2d7865b16761ec2002c005058a0ca40c08011087e001430280af0fbd060600282c5064502be097812d015e30345d7816f17a902be097812d015e06045e14011800a0b141548322800b04c4099801105d60b6c2328677000900462ae82e50eae00442ae831d1eb5157609881330aba0b6a3abc43f0f0d004619182e900221e5a353c12f025a1a9a008c32300220ba42a887b68e9f35a4651816d1ac51d2e2fc82868e370fc467d816d1cf900460028f9905d2004400f808509a2130c2b380a28abb004400c801f022602148e2452f826204cc1738db31b5a0b6a21fc52f0e36130c26a855d087e174c008802301be1ddc3c287730f1a16c43a5848520521dba3a5c78d09a2130c097812d0aca1e042a78eaf1cee05b46a44743854603e221fc71b0cbe14bc2ae8483232a10fc36d87770f1a1e443c082e10e570c142a786c8887f14bc3b780190e3609c432f91a109963f5425584c31bb210fc607471b8a5e1de2365cc0f04e114be365855d025e04b4297871b0e5619ac3a1820f0e96087c87d474b855a0ba426947438032007c049922d0fde1d062bb8dc88e5713442618567025a1e6c3938797026e39ea38dc52f0d961cac3cd87a1055a24bc38d82e7042e465477a8d4b0f321ef43d691790f391cae29786cb0aba132c26184d509123d8c3358fdb05e63bd43a185d31a9617c4156860a8a5f194c32f872b0d96157426584c30e860f9c29b8741245a1ef43d3857700c214bc69f4743900620ec41f88290aee0b8410a874c8e571574835883b0e861344261855d0aca41ac00884d50f421cac4148fdb0a9e174c416835b1e851d0e83587a10e833d8c395473b890a451238dc71b02211b2e3ca86cb0cbe1f32365c489232a132c00c84d5003e129c77a846b0fb23f540498dbb085a1f346e586cb0be11cc626884c31ec60bcc2b28db28e57157441d880305c21f9c2a887a1091246544ae883e8e4f1edc2a887968e370044011848309120382319c4832329157632c8487003e157417b91970c661c6c8ca84ab02460f245948b671eb620b417b84870cb23bd40978019003e024c594922d16ce07e47ad8831107e20a437587f48e3715743198023046515763b7855d141e1e822aec659090e3bd48ca855d055a1e821afc35f04e11c466f38de08ddf0a4c408455d8996004400c802309aa040c2f8810b0aba0382375c47d06751ba607b900c8dcb11f4370c39f228d1b7e32c915a8dbb04bc0968d6b0f291b6e1f384aa8da348b40ff46cf8226185c17b8f988d9b154440646cb82260c1c1748f988d530ddc68d46a7876e1f0a043c0150016021a351c225053a0972350c61308fe1a0234ec35f07c91a6e05e84008d2f194c3354689892e196425346858556) (q (ReplayFast.packedGroup 6 0xa6e8f08026817302e47c0829a86730c2c19c436786ce0e5a31ac217055237a21dac65f20850cd627e8352866717a42ef80908663157c31a432f86621ecc19a83330cc2217c3b988730c2611fc19788690f121b543a983b510f219ec413881d10120a940648110876b0cc43d98789003620da197c3310f120cc4330885f0ee621cc23f87b3065e0ccc3d688790f461bc43a98827101243bc475885100e20ed23d6c33103fa20da3b9c331020219343b988788f5703cc03f466186621ecc33087888e9310c4781443f8c9a07548cb852305ee19340ea831d0a7a10fa37ec2f70e92236c37e80108f2703d47d8807f80f201fc0134749808640548c287868dfb27943c3466194f220da2b7c65b020112d6330810087c30bdc24a84b50022010c40b835b09f21e1a198c56f07c21e4c3b9886d0e1a21ac22c85710e920cd419883330d421bf22b7c7490ade1ea622782708f470cd419986150da91e4e3a483e1106615bc22788248e931d243b988410c6620ba3a4c7730f261d243df87a189323c4a3a4c77310ca1c3443186130cae126425384850e911e4e3b98793235221923c9c65f14f219ac3c947858cbe46e2397c3890f09193e135872e8b830e8404843e187c2125c2e08489094a15bc1f545c1892e0f84327832f066a0ccc2e087a3105621045a0883d0c261e823d1c5c103fa1efa2e0c49707c217023bac4870cba129a2e0c5c10c9f11ec32784a68b8315dc30a83310666170437ec6fd07bd193e327865d0f45193e3ba87b887c3125c24284a706620ccc32f83e10ce21da48c58653108112a6254864f156d1e9624b90ba825f04bc0138351083d1e5601b84788f071964574477b86d60db425d800b06ad1dc61ab8fe88e9701747f5473186aa0d4c381c00b227119ee30a833506663d4c5b0456f8cf615bc5a088410ade121c33d8b410c3e197436d84a710b2125c3b886fd0e061bcc34a87308cf715bc32c867a8e4f15dc80b467b8e4e15bc243861f06620ccc25583e707c21c0c34a8ef50cf51c9e30a856f090e0cc419983e10dfa1c0c37985c10d2a11f43a5865d1dea1c9a3a5c77b105e46443d14713861229322b7c7950e260f9c83587950e261e7c24c83a7066a0ccc3bd8841060a45c43b286a10ade20ba1dac54f07691c4e19a83330f4a20ac3c187130ee21d2c35086fc8f4b184c1978335066612043d0c6d50de246023cfc4851fb91e563ca849910fa1dce8c587730ed11e56199833107c219c43b48795107a195c8c5887c8f2b129c24487b88f1f194c36d47798ae21102389ca790e261dd624087a88e27184c19a83330e261dce338877186620ccc1f0474b8c261d2619a8331066621342408e630e2515be2b787a914f220aa2b7c3e70ade0d24835846717ae1e8a398c72710d61ee43c78a8305d2352c40f4727865e230c1758549076201c46ec87af0ee22a0c6a5879e8cf721544278a83102a1e0c507882a8ccb0b94825458b84d6162a044c1b7011118fe1dc84191ffd170619983350d0116fe17b8495237916561e18bfe8b0b0bdc6ce455d886210b46fd454b8082485229cc2f3024514c623f829322f9143e0cb81fe89d30b1c7ce41719a1e05c467644e18ca6155226bc70f0e9113567d1917089a337ec2168dfc827f08ec09f44c38b3e434a09fcf15027d001600287a48027001400944b1800a18fa226c0050cc910fe002867a85ab001416a43b7800a1702196c00520dd0c9e00285be863b0014196428f800a14e2142c0050a61090e002850e82af00142704133800a12c2098c005051d04be0028284825b001426b4091800a090a013c005004d013e02790dc80330114856400589d200143028327025a04bc00c858521d900160488327003204bc0028779089a0c72002c019025e0c9c09683b709d217fc724843f106a00640978327025a0edc27485ff1c9210fc04880050e622252048c019025e0c9c096854b076e13a409987270986024415e82f305de1f9c2ae8803026e38cc3a58594812300640978327025a152c1db87270986024441d81310fce15742688157003204bc193812d076e13a409985ff0aa2096c75e8e3d1dc208dc40141318e4e130c2a5813109a91c9e00c87a1125e1ec22a5c3270a9613a41938019025e04b430290ec8da305fc67c46a782e633920bec17102fa3342274c4e90b0b0c9c2a5c2110a9514be3018e3e89d30c9c00c812f025a43ea26ac43f1069132e244909a898700643988004864f1f343ef8019125e1dca18dd1b306363a940b68d3c8637061c0b78cf2862f395c3d543159956069c6a6418189d23d9c718817b1ce904c60648180803f0f9c835401980321e8400c8835087e466c3bc40198122130c268801905ce159c174831f063604bc09687271d661e5200cc317062a024426184d1042e159c00c801f064e1a9c049812f02621b42193c1130e4e011a18bc31509a2132c26184d513160c9c29783170cae2d8c353431789a2132c2c287751f32044c18b8b588eeb15ec5ae452f89aa130c26884cb13162f143538f990b0a21dc2bc8b5c864f1fdc32f83270f5a040218ac3190202135426184d109960c244c5830b060e14bc18a83190f6a1dd43ccc5791b911dd6099812d087e09643cc80c90ee91ed609788210ffa1f8c0a98da08f5b0aa421f47ab9d2e393c0b68d188f4f43ac77247a58cb6) (ReplayFast.packedGroup 6 0x29a401c80306d520165ed81fe81bf196406f43859e0e0e1469a48038c8a2002354c3d30d5120062918fe503f11ffe03a88828ffb194c4a447fb8bca1382275c9650aa2247a09fc4eb027d1fe6848829e8d571aac2a042d585ce449a167c19d05a9097616782c104b91fde17581628b7308447bc429f842216e2121c24305b20a7a3ead19f13991f1e17086c8891b084409b8e3c81bf0bdc24a8fb123822aec24680de85ab0c34825429f853e0b52364c2ff0d911ef63e380268d570b1c8a741c785e6071a13bc2770d551e8e13c87d4835b084c0d6445b8c26116a12ac2550f791e4e15387a281e303c43c94665860e1992330c2e50cc118c627e86308a7f120c29f42d585da0b523fac64d03a9037e4a0801d01bd1fce10989d88fe33a1450d47ef8452173404847ed8bf61122032c38700c916ae2fd844687a316ac1e847af830e390a06bc0d702cd06460c887ae8b1714542c547eb831a05cc755417f831a05fc73a41c7984a020c0e340d781ae3a0c0b78ed2846f08dc6e843d18c320f423f4c111102e0e5a3f3c1670fce34440b68e8e8fcf060c88245e98bd21f9c3f4816b19d6101c67a47e999c2101c66b47e7830605dc71784071c4917a672285e902da34322f4ce95080e3a2a2e1c5e90b851f9688f84428fc7117423483d88fc312ec72f47df88e616aa3edc60d0b4312fc2c9c4c70a6d164676a85931e7616447a045938b1e164c79e45038b42140a0bacd0119de05d469a47d988be158487a8442838f071c19287d7839a13ec0e345ab88e216ac16d47d5804e01f40374539833214e213bc2770a3e314483d46ab909217e428f86ab08911f4e1c483831a391f461fb90c48f9f429c04747cd8a4e146c1cc47cb888e110c07a87048f932b9408647c7822a45fa3e2c0430211171615e81c686630bd42e283308f8703d4078807d1f6116b624a85e90b5a11323e0cfe11fca1ba22b0c45f2275156e2b0855b012109ce8b782728f7f4854909839684a7181c129860e8f7b00047e347bb8a6614d404845ad8bbe17cc3c4455f87fa111a2acc1e308f10dce7f283731f550cce3c3855f0ab20ccc2d680908f131e243c345ad87fa16b23dac0f50f6901f603b807c8f7303d408446f595262a344138a42875f1d4c3ad86f5073e46ac1d747b7804e323c2fd87128f6b03c401347b381e202f408547af84f20b6a3d6c65b10451c4e8c68026887f179421f8448899b13340e7453980ee01bc23085388da31b447184405880a0ca409585e300422d9c15682eb09a5178e194865b02551016194812b081a0654119849520a63efc202801d0792196c267c4ab02011016095832905d6196c82180fd092a3efc829840d04962aec0ca836704662cec7a281c3012a0cac30185f70e26057c87684cf133101a6034923486cf005c00580de80231254008412b929e0d9c1948a9f11be464454b8fb100e2470417b84870cb2423c34b85c5232e2a8c0e2854921e204ac8338615151e11f42bb86e1080a36da1b3c3291ec62a7c46f9191025a0f842438659089a239c18ec53306cd071655b84aa82770f9c1a4839482731ecc3c3407d80fa009a004c13902760022008c1c506220bdc08986172306193418e8b3b232e16f42e2818b050a148480880ad045e0074008431d85ee193459d8557063a16f42f141c58c9a071422691ff0bc70a142f190508bbb177414241ad80ea154c0d6478b8af6422a3c4c55f0ab2024236ac57b22a50fee29485f086531b541fd8201065224bc1fd821513411b561fd86d5042627da389c20d042a262236ac329153e0fec10687b114550fee1fd896d07f61e2436a89f906521e2c8d482e915ae29a43898a2c8dab0ca43c4878b05ce1c4c1fd896d07f60ca43c4878b0f5a2b5c36a8a2c8f5b0b9c488478b87f62a8236acf630daa2b123c4c3fb15a51df625f8e6a8de3121424f83e70f2912de305878b096e18421fdc7af06520fec378877d090a0c24156865f149a465433189ed05ba25bc51c89228efb1ebc1fd86f106120ca4156865f0cc627b4491808b0f5a15ac73c89608de31ebc1fd86f1090a197c8ca87888de31ebc19483fb0de2025c04c865f0ef91bc618591a91266258452682e70de10fee19487af0f6a2a8c1fd894f23363d8c52289dd05c228e21fdc94f2336291417083fb151d1ed634b894e8f6716bc20747af92d62a7c3d7832900362b541568e29210e27da317c2f30c5d1ec61568e288f5f2a7c4b58a2b06521ebc4fb81930036288456a47af94560ca47b18ac300363ac456a44c980fe3f021f4cfa1104d0cbe10b83e8801300241974273a4260f620ddc15303b209cc2b885d5099106c60d881bb05b51eb64b0807512451e8e064810a8973031c03e8c2886530ca447f432f865e12e2391c32f0e45002619780088de319b4491467b8af61bc2194c8fd11be19ec3d1889306523d8c2a888ae8f4723cc33d88df11fa153c44983298cbe0c241748dd91e6246747a29043065201c405a82a9114622bc46982010d62231a33dc8fd11be22ec44991a9120208342bc86f113d223cc0c9867a8f13025c04c877d80a237223a6c54f076518a623f85b10c511bc62a7820d0e9a166415882af1efd0a662a7848107661bc437a8f6f0eb60a648b84773a2aa38e47cf46ff8af6421236ad2370dfe386233dcf63115d198618586550ef9))) (q (q (ReplayFast.packedGroup 6 0x23c41a290e50eca1da4340867f0d7a0eac05281d902f626f2369d1bb13e504e6102813909533d8c189c9c1043618dc04b809906250bde4e08a1714d2277a09cc20502720bdc50c8a93041a12a47ed84b30ad6086c62d89e10aa6369a254ca930dd62a6a17bcfb1157602f432c9197034248ec59d91c105ee185c31b8231022646e42de866904ea025c152881d00ee2704189c5771b5109d613a8312827318545528a91142e0c148c88abb1c32083454c80b50eca1dac7dd83f508fa001c3698549075204e2102c7ad09520ba47b1801b104627fc51a8301040a20a46a5845b14fd20a632f8ad8904715bc3f8c65d156e41aa254c8230f5a12a47b187f11436086c412c09701322daa254c4a91f9a04023d6c829104a20a4260c7ad0981209653c8097003628d4565882515a120a64119191012e20845a08a1b153a2a54412c0990af60fd423e839f0daa2d6c38c4821812e2a4450b8a9907da0e7c1fa847d10421b52411caa50d2e2aa214ec39f07bd09be149826e846f08dc0b3414385e601f47cb40a185da0a7408b80a1044a4364540814286170c2c32a8f8690432d3c38c41bb81d606ea3e4d1b70f911f662188cc31bca05ec6ee448f891e2d1a25fc20d042608544ba411fa12e3b8c08f424785e6044c0de81b1029a047425f824684070b7c10147c7923624ec09b890e81df03bc81245938a8e055a281c5030b26174a0eac5e50f960752157c2af0d39028614e80a0836300040d8463f80f61f1a1e0c3c10c7d135622e87d8827f15dc26a4035806a04fa40fc57b127120767c1802690370ddc1384815a31e209a409c55300ea0a7a389cd9b1f8201e43894811816a42da290c22f0a411f4e3e981108fdf015c40742bb855a043a101c19304060aea20fc3c5083d0aee11182ba816703bc059462d83f6056c2894419826e18b208ac0e1022a10623eac2a513e20c343d380268f272a2c8ee89a68b031f544f140bba1de23ac8fa801d01920aac2c0822901751a8e88e8bbf072d033621480cc8b0303241778113044a0c343d786a2819b0aac0648c2921de47d400e80cd02061e4a12fc7bb0c1908a615582290bca11042c0857f050a1fbc12f860c901f43ac371851f073102861128a81022e0282167c05523a1045e08b82ce901b1b8c0fc46a9843e46222f8c60d0be20d6a1e9ca9516c229821ddc3a10f750bf618282fd11b103ee81180fa853707940ac829a86ef1aa41e983770775202e1ad8394900317c430347ff88be297a3d7d0e3051d071e0cb81c682ff1ebc0bf90708f5f3b743d78d0a8fd741643f592471db90fee1fd860e89173f4c0fc81f51f523e9c2918512833b067424545f1897e12ec2f847d38026043a2ddcd930c1916662a882e30b3102267c584630192044c15382e5060e089422981b121b1019e2dd806701111e2e103878a8f9b1f342f847c78332404a245c301024d04be245812e8a7b425c29e462d82ce469c31646b982f6363a0d4c6b905c2184c0d4430f861e179c15287a781de439a35cc6b90f1517063d3844687ab0f54802834f0b811dd63ba8ce11ce205ec71747a19cf60c8472543799a5e34fc1bc8d22801f003c00581028eeb1dd40b7818719e91dd6753816d1a811aae3558775030a05ac75247759cde05e471646ab9de2392c0b78e928d2b1a543558179031e33ca355cea502ee34f21c2c7d307091a567788d1502f63a4a1becd3506fa34a233ec04306ad194687b84af0ba5172625d836a81ff03fc84a422b90023faa059c22b018202ca2dbc2a905d616dc2e486aa8c970a9487f4647854a043a2b4c3f70cf914f659c91a707b1116e2bd8a832346422a1b3c29d01990abe7c28a8282c70c3c32540cd844a458205fcee30221028605f80cd004d0256157865102c6223c0b1809506ce1dd444b854f060a4724050829886cf058c04a81fd11310d162bc820d1309058e04a80df892e1e1204ac09501be0ca40b1888f05d2197c8218233119d058e06f88f72352223a06fc0df012a0ca47b881630f4222620b1cdd905d246a403889070902153c32f904311b20ecc5568a8281bf02540b1865f068a225c2a780df1e8a440c4424345812a058c6ec80710532197c17490430652235c119c5771119058e04a832902c6226444888970932191c1fa88890466116c17e8695024d08ce075888882c737648d48071120e23ec309815f8902153c3e340df8ad6022c3ff8d7e812b057c44781951e624704479865d00660bac2e480df02c608cc8398b671e8a233c04a88b701d608346c2415f832a230c2a4865d0e1a057c44c83671e8a224404b80990aee224c1a2880c86cf0bac0b180fd02be00cc2de870d1132230c27b818b0ad2022c3ff85f10a7a15dc6af8d81049710c4449415f9186152432e80330e1a0bac6ec8f31080a01c42e480df02c6092c1b38b671e8a0cac301815f1016203445c922911a120361fa847d0c2a1b82405c8bf1f920834876480985c6220a3bac4970ee91f1e1fa86e08287050c013467ba06e464a328c2af11ba19447b888e48ca31a5c44545998af2041a157c8f511c20abc1738101056a240c2a7867b117a085c31a8655208a232448287c711a90ad62b788e0855f238447a88b10aa6040403a82130ca224142bb91c90b320ad415791fa8ca3194436c8902900f1524461419d8d2a116a053c2c1033a) (ReplayFast.packedGroup 6 0x24184801b12be26f453d826f15b103a600387b101cd002600380e705d229e41a084531a960a84652820102ae006c0b1800901d2124c7e08d9b00f240a43ea80bd0bf20a6c6b540e9826e45cc30f8c2d0ad62af409b85b1104e39dc3a9875b0be61a2c3598025225e10c47b58ac880130b84229820105420c2453c89b7137e1f7423f88270aa20c143a9875b020e1a2c7b786b30aea15cc31d85d50bae27c43d384c9136600240748f6a82c70d0453c89fd102a27ca0abc0e7000e0ba41a08453194a0a843fb815709263f046cd8079205202f440e415793f626f409b8ac70ad648c440987a10d5e1cd42dc8cde81cf06144ef80e70c3e001c25a81010aa2058c53181a103321d4c4139033153216bc06590990846119c1fc8b39069e0a1480e85fb02ae067c1e18236834347544ef416381ce187c25a818513be001c152830f0bce27c436c8a9100fe058c2d884b31531058e30f84b513be42142b8816308d2119c18782a50bce27c436c8a9100fe124c1098551043e268c29e848d026e106471f83c317ae41da0c2c0e7000e0b8430f84b5030a434453188b5033b1d4c0ccc68b150506161798613054a0c3c2f389f100fa123c54c847f104e1d4c520839f21a1039e55280e7030a277c18284950c2e18dc2148113042612748e487270a920e7455d91910f0e11e4818869a830b0c142b18c951521039e0038089954a0044553406780ea154c23e83b30dc21be415c86b50359001e0038067233602240cc82e914f246a45038a0d07ea06145058a4d060e280407585d91ed6039c446419980ce466c0038089140506160038067233602248c88a0707ea3ec40388697141a185432c9197038a15243728a048113019c34b80890cbe026404b879900ce0224497820105d229341838dd900e229e40c286972336001c52b8a3f07ea03ac541819d0d1a29443578f630e3e272a044c08900ce466c00381a1033248a451b41a18112061403380072336271c33684a914850666152813900cd061603386972336001c0c282e9149a0c1c2608a5d245228f20c2c0670d2e12248cd8007030a0bcc6b3815f1ebe292417984890226185c32c91ff232e068413a4185862602220afc2a502733e0c096408d8cb21132044c0670d2e466c0038a4a80cf001c0338a091686289c7c5847b21de288c475807113ae28c450b801b1466153c0448a1116c21d943798f730762101c3104067800e019c09c808c82bb1d94171855118d904e600d815d081a43bc475807102be04e47588579111a29ba09cd12d14fa2b24541868d0d221bcc7b9867f0d7a1cdc09c415f94f648a456c415d947648a452d4127a06e1892046c00700ce291c17790ef024202345318a91153203ac0934139841a153c45a80a507621674158806503ad049e1fa819c80cf001c03387f70036049c044c08906cd049e53c8a5b14a6296423f8eb10b32049a033c007148e019c7c5847b21de2a9c19d8a9080cf0bbc06482a5044a43640898d6d11d643bc0334127a4922722046caa513ae291a039c5510a9e27ba031c37500c501a60658f9f054a02cc3d5810a800f001c03980690119039e346868f0d4219bc1ee843680d301a410c892e80d301a46ec8f6300e246a453c82e9125e197c15681bd1a96043c36280e7062e0a644c340e78c2628a40af8a24811b001c039806905c21a5c50d84a90e562852003c07300d2039c1748a791bb23cc48d48071016a24bc3c2865f055a08043348d4b012e02341808799000e27d422d8a76800f16c423f813913aa15ec54182af000e1a32046cdd900e246a453c83011ec6043c07281270d1a1a4c3798f730ed60572003c2231ee6001c36082e107ea16c423f86a10c52103c11f824107520a4c046415d9c32209c56084810e9904e60c991d881cf01cc034869701ce086c4e0882481cf3d8c7ed823101ce02de05b8a9c81cf187c7588e191f421bd205bc47f07ea359c0388f630c261e3454a40a98aa2153c4ec407380d20b841188139142e29e400d8a271466209c3a98f6f16c218e450885d508a6057410c40098aa20b8403983f5035a44bc15b800901ce02dc054415d88a6080418382ad0f4e29e41748f630972288c5e3852d103a18340cc8077227a1334614413980d204e453c8fdb02b904e603482e10272057400d82ad040a209c3a9868b1ede2a0c0c28e1914f90616183845304020612102c6d3159d061618086130ea61d7c3458f6f0d6e049c07282210dae064c70c89fc82bb1bfc4ef413980d20b8409c801b1ec6081441387530d162a0c0c28a7d02ba29ba0c2cf6303090816567815d157906162298201060e0ab400d830105c216c423f88270ea61d643458f6f0d6e1b0c09380e50442081405a8fad048210c431c8ac9137e06145e34205855a042a09ccf63104101a609c82e9040a0d1403487f10466081409c834500d21fc47b182e90756352c04b857d0c6e0264181888d13a641e43c583e70d7e29b437b869c875704e432f806982720d147b1820500d228c48dd89fa80d3124c81480bd1f8229e431b84290cb6185c0898b3b232e01a42d18400868b04e41748205068a13041d582338cbe352c1198a128757081409c84c114f20ba41d58d4b0d0215f444686eb14e11a069148a74875704e432f8345827229e410286150ade2b1c5188acd08fa15e4106830507ea)) (q (ReplayFast.packedGroup 6 0x29e3da810e801302ec3e18abb1f6211240d780bd00fa02240044011800e101403380bb032e18bc179801109360c4422087df0f96111c64787b5014e14e205dc62f05e617b407b87d50ac201dc0914067800e101403385ad0bca18bc7b184b5016f122484d812d002a005c24b84a70f6e0faa033c097000e101431782f30a721ed40d785611ebe019c647862f000e101429c87b5021e0bcc0908f6306aa0fac84d81010c0a0e1413840a7832e0bcc003840502260c44220902320b601b42bf90cf03e2050c3eb86e90aca124c1e8408981ea01642244067818e02f43d14009892a0cc400b836900be113403384e900120cca033c495032e0cc430b82f302263ea47f387890a4207ac900401da0560222004c5bd0c562f4c0484007800e002400d832f0199006e00e80092336006c00380bb0969007600d80090556001c8cd80c9022631e44758f8b01a611742308463096a065c18885170ce6141480e81c30b25006e4eb8009800e00248d6801b001200747b1803f0d2e015652589c7210e292201fc6590389007600d800914861a5c7b88a4a8037002400391ad00121a5c00d801d237212ac23380551ec62adc01f84890196107c25940558012122400d800700aa029c033812109660af48fa821f2489019e004801b003a0154033869701d1019e0038fb1232e1ce42c291f50316087c4064055803a0024473801b0d2e04b46b38fdb00e202dc02a8066816f122404683e1063900760048489003a02dc06584b301de180408840efa22a108c23383c5094902de00486970036196400e8f63007f00fc05b80ef16c20bfc3b28f73104e487c4ed40efa10e273201fca6715522a740ce8826803b006c0048489000e007430080ef014e087c07980cb024212cc21182bd23ea00fc833918881e7002434b801b0cb203a4077c0090cb2006c34b8d671fb601c4077805580d201543a98f6f05320f4a077c0090cb21a5c033401d80121224003801d014e196400d869701e603a607380e901de3e8402a40f3824212cc1db82bd23ea419c35440ef8b021b641e940e994ca03a492689e080ab489c37a401d801204b4087805d00b63f6c00e87731ace196400d869700ce015410081bd016e0b84077852d0bfe2f1c54685e9133d03be1bb8d6b133902de532826f13490156004812d00aa001c0cb801b236e0b3c17c857100123f6c32c869700ce18f43b28f730dea489c544844f15350076004862f1fb604b400d86970852043c02e80ef01e614d4405842900121a5c00d8fdb0c5e04b4087805d01de03cc29680070cb20bcc02d87bf00aa12246b38017032e044c24f80b705f2001c179812d021e0074100813f00cd03ce2f8839681df17fc3f440b783fe42847d48e511f4e08bc91990e304bd01a67b88a9280cf3f6c05b8aa8803b065c0e486e7059d006e1528069001200748dc846909560a94244800700363d8c55b86db043e03bc088810f002612dc80a907707b1006e004801d054a001c1868697091204e405380f3023e087c0938dc5057e087c0ae82e10036041c2ea828901ca10ac033410782ba041c00d4127854a0c348fa905b23ee07d47d48fa70ba6056430540f3800e0c3439c821f0b7d007600e82a500d3032c088401d801219641528489000e10a4089801d1ec6366c034821f01de408c088810f01e6004c0369187006e058a077c2a50d2e049c0af815705823712034c009003a3d8c0348659054a1e7c1f380ef00f2371464582dd0a922574037c9e10426139200ec0090cb21a5c2448007003a0fac03780a7043e057c13690670b51057e152830d03ea07ec7d48fa71ffa174c30681598506043a037c15f001100760348009054a001c34b84890852044c09c80a7003a3e7c6e280c7017a0afc16e82c5103a2a0410f806f00da05642d4410782ba18e4083876482bb15ac4f089a501d212320acc659061a127c23c83f30b4e0a24072806780ce3dac34681079ee61bd4413919313b5019e4f08a9b00ce2a4a037c30d00de07d40fd854304fd00760048489000e0a9409c80a70cb201a418686970852044c00e91f520b6087c8fb81f5091615c47d48e511f4e0934200861d08f2127c0ac8111018e0d6c1c9852d02ba0b84083826709021fca0aec9e10426099a0acc0e900e60eb441340e993c2154c54940698012196434b80e900d23f6c07340e9854a002434b8489000e10a4089815f02b23e7c6e280c7017a0afc1628a81004e03a41d1815d043e043c2d48163893e1bc473685a70fb610020aec3e713c610644d34159854a03a47c1815780fe02f40884127861a056421a8a8081df366c3cf881d08ce02f407740e98012057c32c869701cf2aa400dc9e30db22a52004c009000e04040738a3b148e29e43d8801b0cb6294c4e48a5b14b211fc0ae8b6081cf00240038101061a0a94073814f14f21ec400d865b0402294c4ca89c914b6296423f855105c6189c3a9875b1ede19fc35986390baa27c43d384c9149e01d48978bc7030e0292073ca470013002400380e705d20c2453c80e9194a055c156801b029e08040b1818509263f048148071016a049c0cc819f8aa21ac20ccca73104e15443fc412785c2266c4db8127137d0616100861f0ad648c40c2813722e61e841498a6e830b266c4df867b1365058e17089d113e627f4093c5b108fe049a0abc0e7000e) (ReplayFast.packedGroup 6 0x15c01f892880af249436d891d090a15dc8c587690ce23bd434e8922807f443c492403d807e085c184865f149a27b4835805703ce079404d803d090a1b6c77a84a70166030c05f85292119030e3be80cb20160fea059c46705820afc540815b017e41dc1e480b3202604ba05fc2c103820c9c28184fd09e21f8c3078119036a042a01ec1e5011615ac01e84108137197c30581b5021d015e10b80bf06122934160865f13da00fc02b84850db6129c25b80c303fe026c065900b1ad5030e7fe8d6a813709b48418111202a1f8a02bc2170ad600f4874403f842e0c2422c86570dda46a40f3803f232a0ab40148485017e15ac355803d924e153c48f401d81a6085c080856f01ce01d4458803d00ae195453c80c70ea63dbc4fe83050039015e10b8075124900f62b780d3042e039c03a88b100ae00f404d90ef1249026e080923101360214074892481771954079407580ae00f410b80f1017601d44b8855105c604044a286550d9225ca03ac0751206025446488d50aa23f0403880ee80eb080453c8007065201d40618a5914f604dc1498d650f6603bc389923081df0a4c09b82010d621e8405a856b079e40a2061ca7900ea001c194855101861ecc38980ee818704dc0cc86b11022030a03ac07100ea3f046148ac7149e2af453780b50a6102ee078810100ae041c05d80070c960ca2077c6d9149d030e8b980ee81770c7c4818095119215447e0870100e20a7c32a86ad0d6624143458f6f0eb60c1431d88270baa23e405d80c30535041e08381178caa0402083c9710aa20b8c079c95d12e503c602b803d01e203cc2a8897081e7040432a809b010a251410091f312e503c60808057007a085c0898655010a03a44819087120903a68778f8b09c6001c918856b08be11742ff85f30652170435540e781a615bc08080e70caa26fa073c9bd042e421c4bf40bba3620a2a042c30905ca08943d7825a807b00f402bc321020100f610b803d02020c7c6528057010a154449240858202196c4b840578202085c01e831f194a385c8d380570d2a245202bd1a7212e0794208403d81d2039c1728001042e080402b85b5007a2f3c25d84ff017624547be8085022e24944b886e30aa21a5205dcb3d026a2d0c05d89f3116243bc91883ed1e8502ee038830901e2240c064836721de09749188db123ea06ac37186af017503c65a182e322e603bc877855103561acc3ad862708fe23e2077c2e324622af40d5847f1159015e07480e7042e015c07788eb1f820252077c92512e21544208405785ca085c59e8001026a0c2410081e100ae095416d811d0492225449289710aa20b8c8b98963084a259c23f86270ea61a2c342830b01ca3dac4b940e98a82039e10b85b705ca2d4414b811d042e233400584fb0a9200045cc8915013609b4184877d0196144c0ff86650dc5034e49a90b3138a22f425c8009000e23ac0648a2b00ef01dc3da8684819b001c06f8328819712ec8e3405780ae11b42328b311702197c10b82c309a5015e1568fb300ae002c1618309019a085c0658a4d02262452066c2c30645032e5d49133176102f67b18894816f102c0a08ff108a102965cd842f18a9023655288e312a602262448f8b002101fe24b879e80f3186c30e809080df14cc29a806f0f1e01fc17880690e1a01e410f89c10292025c3e38d9080ff022403f83bf0a6614d403781610ca61e3c24c808d08b246e40fe8571065224c49208a82811b025c10e8983142a286410a8d990a9e369c85c8cb10c8605dc2fe8da281131a5c03f83bf0a6614d403781610f1e08343298097011211640fe857106522a0c348868f0d7a19c436381bb22a6244a044c20d043a36640a9890e80ff194c335853500de0efc495878f0a5a0efc4a1857b041a454c37d87330b2e153c4a340798ca612640348b3b0e7217d4321406f8ca600fc02a4069890e023202ac3110dd900fe2ee91a4803b45c44fe4011800e10140048011003a01a401f84970d2e1e7c3e0805500de276c4f083e90b0101be0088007080a01a401f84970f3e1f0434b8009003a01540379087153a209c10985510eb61cdc3c9406f85be2aa40378a8914ca185418282130aee462c111813f0eca1da4333867f0ce206941f28381014901a606580b6807f0024008801d154a2a6423f89df000e101455282e3096a084c2a886ff1eee1de450b401d9b36001c202803f1576171c7d8808913be01fc05e8079154e04043db82130dfa0fbc5438305027e0e0c6da40118022002434b801d01ce0c140348f7113b21fcc0ee4011803a00244ef8a91154a00448ed9172803b001c20280090c3e12540448689154e007417b40898fea10fc32680f10e7101fe55d80bd1f62001c202858500fe04048c685fb0111031e4e489fb104e27ca05dc735100902de6cd8109204201e43da40a793be2a94548866d142d019e1e291548023277c08d8a468013001c202800901be0404003840500121ec413482ad0f6612e4179811300ce0c641238011006e029c7df845f08ba02dc07a82ba816f09e40c882db039e110c2d28b550c190046003840500121ec415687b3097200443db40678012001c20282ad09720bcc0a782c900ce029e03b80a680cf45ac8834011812e14e2004c007080a3d8c31780b7000e101400485e50b5a12d2004c007080a019c00880090969)))) (q (q (q (ReplayFast.packedGroup 6 0x3dec300817880e703c4039415d8912001c77a840482ab0c340aa415385c600fa0a2c5611de904c624b81308283120c2e54131888a117c3f68ef4823f0bb40e640ff88c2051207cc215121d03c6217842d1c3503be10a820d130503ae1ba845481bf0dd481d40db86ea115a069c37506c101860308270807b034c01e40d9827e2542059c01b0165033628e815c81930bc40ac40c389e619f205ac12b032a0ca200dc0b50ffa1fec329801b0bca468477a8fe301d6158402e88e90c0e1b7c32840b5803607f405a80b98022238205ac1fd12a101be7b18094803701bc0ac81fd016a254400d8b92816b01bc0fe895101922382058c5cd0b75026e85d83f70fc901be24d85e50ca60efc04d825300de02c4251815303aa1352058c5e50ca6026c129806f22360faa04dc653223603e415e82c7013609641558094813703e415e82c70ff6194c2f2809b22da03bc307409b8ca60944303806f0161023e2f1812b12b20ca2045c5df0abd021e7b48894810b10bc2168df880e73cdc7058449086204ac019832880d337d42188ece807b381c2188f28803f007c01e806900e30e5c07983e7102d01a632f80ab203e017430782ad0e8500f632f8611055a0a8c154807100d1007e037801f007a17d4019808520d60e4406685f50cbe413449780330bea17f403982e51ff642c42698309037e16d404b809908220f1c061854f01e215f449b40738bfa06d42fa80ab0a96038401d826d00e6198c04c80b880e715ac05685e921d201cc4b440858a6a17f42fa806f0cbe01c404285ed050204c42b6830701560364172833d04b630dc0df86630362026423b8bd2810b01c432f806901fa1f3c241876f07221f42038c0df013603f201ec03d055a0a8c154860300d2037c038406981ba03fc2418568807b007c32f806906124674331808b0c1614cc0558085125e257c05a826d0cc615ac1848ffb233a02b401e81410821021632f801f00d20c248ce807101b6023c00f865f00d2198c184919d00e2036c06e82f10ad60a54305849722ae002c13690a7010e0a3c0428f6d08e6119423b872481b71dbc1c7836e810f14cc29a8079045a400414387bb01ba105416884e90a8641f2038c56d00e101a6299865f00de02ac255832b071e026410c82e700d2410c04b80eb0652040c06d803b00e2001c04340eb892e047a06dcdc501730f1c2bb881e816b197c4979157061238a44f6895f149a3fec045856b01b60b043ae832708d2151c86781e7015a00f40a090e8815b15ac097841080e302ac07e809b0172036202bc0570aee025483583e704e2062c8cf87690ce21a7406f840480af062c13191a905fa02547b188b309120ba4798811300e2185c461865d00662adc84080ad080a03f410980eb08b637dc6c488bf03d2015a038d1a9120e229c04a8f63235222cc6ec818b00e23cc405a820f0322067c4654191812a3d8c174865f0552134a0c5d1a90316026c46c418b831615dc174865f20860c14109908721ca201c46b418b812a3d8c04d88a8830b03245c98159003505ee295805f092e3f5204fceb9013e34420bcc111012905a6084809482c70e141cd416180021d547aa83b90d05057e109821512fd05761c79018813f027c6b940f3873203ca0adc59f006905660ac88e1081a22520acc9d712a204fc153815911da46ec4b94159803a37a449a4157a16a00720aac6730141054e22f90fc824b125c092415199ee10c4662414588d2129a0a1c3571a2e0d52079c0f304e104fe492812d80ee2252053c20b05c2184c0c981370d7501de03b891500ee0ab4714893505ce0c2c4b98303042a029c70c87650ed21b0435e8737025a04fc49a8579042a05e40ec412d842a24d449e812d0af228840ec82b1056e05bc11e80b5022104b62bc82150b35029e0538077065e040432a8143042a04b20a1c077122904b649a89450ece25ca053c0a7054e3e0a053c0770202029c32a8972814f01dc19789351c3201dc19787690d7a19840538915126a082448a894512e6054c2bc81d8814f040403b86610ed21af415382e7060e06e4100801d12e615e4053815502a20762053c225028a17ac2f085f3026201e40cd8bed161901ae035827080ef12e40048007019223ac03b840480fb3adc2178df08037238425a801b12a2124c008812d044e03243dc807d0452029a00dca9f12a2006c47041418aa613aa09cc761056605cc36e411d823a43ec0b486a6826b1dfc8c5412f825e26044da412f8aa2153c4bd412d91d60042093c7711fd2010c7bd41219a9a16346a8411f8d0e129a08ec6d11d11046e08d8cb51b3e05b46cb411b823632bc0b78cac8237061c35c411982323a7c0b68e5a8233061c0bd8e268217150c1eb410782ce3b5c9218cee81e70df41c4837f1e3903c62bd8a3481df01bc88940e988be44c2073c55d1ddd034e216842f1c25032e15e8c98818f12ec7ea40c38aee15ec51240bf88c2406a059c36b2082148c270409b85d20ed2035c37900d60e041bd8f0e80d73c9c1c38f0080af01ac16d403f924a00fc32f891a807f246c4418925007e247c04d870d12b6249c48c86130902153c02b848312420ebc314409b807e247c441892512520c1404d89270a9e24bc15682011f76245c18489091ff600f204dc929124a230c2a4892f12be08041848fbb122d015e8ca8924807f) (ReplayFast.packedGroup 6 0x3a7404d40f18816374a06fcde5199605b46f740d99e020d0c69140bb892e03c48d083f7020a16aa053c0a7173a0cdc69640a79a7a0d0c7924087810e34849078d3c810f137419b8f0c80eb01d4696841b1a4101d626e83431dfd00fe25e834f0749008678584dd1a7500764a881010caa25cc0108201003a24d453480d88043008403a82d5007d01d6010833912e2021c49e8075128a088c00e893505f6029c48a40878cc20086043893d003a24d444a80770042037a043c0bb12e6007449a815912e20aa470c8f6f025a0af4163803f02a6021a05dc89512e6185403a8945003a24d403b8f69007e24f41018914803b04dc05d801c826f007417081530c6a24f200ec1d3003a0c243048970817704fc2a880bb020101d62b7807481bf00fc0c9820712e2154418081a880eb01d444a40878aa21ab43a986771b4a188a03ac97100ee00fc48a808700ea0862043c077007e245410882a1060e021c49e8137032a04e459c8ee322be16c42118966800b001409e80df00ae057c2a881a310122572002c0df00ae001444b413d81be015c01f865f0191037e2b780df120622c42a882e312ba057a09cc0031c2e457c50f8d07031e3b6a029c139027a014a064c19b019201ac7a28099012e1d020cdc63702bd06661dc841282bf03240af910f0129057e064811711c1037e05e8094819323944828057113101ae04a8f63111501461a1841b19f9001604a82b50f06001410f82b503360ad432c80950f060144461803305d6015c03583e70786134c15186030bee1b7c07e8c6900c2057c1258cca80d73afc15a4051856a02540028783043d001615a8095019219643c185570292066432c84ab0cb202540d080330c0617dc461819d0aae03243c1814907ce0f0c32c80950e1a3d2c00284910c121b7c253830901fa19a404b811b0a5601ac06f80508343196419580950cb2155c0648783029206620cec89d0337015c4404199913a22ac4608195842204dc001418b842622aa06fc0df086210b46c340f9842a022444e40df9b7210bc6c540898092037c04480f882cf35149078d2682bf350c9078d248253348c9078d3e81ef017c0e585d101dd03b66a28b9d1a6503ae1af812a81bf255c024c04900ee057a069c0070809019612a80e080bf08541098978809b106c692404981f200460088089030900e60248ff700920134001805f00ca14747f5800b1aea33f427680391fca339c88f8cc71a0a04a42fe8d0901a6180c68340d3880e09ac28a859f09861d147e1873d0e4615341a340658a3a3fac0058d751fca447c26e85fd1be639fc764816d04d6145402786a50e2a130c3018ec680bf01247f2911f00be41a402683f70bfa158403291510c061072032c7a5080610a40e580651f5e22c415689de80cb1d3c6b48d711aba013c0d286a480bf181476c404d96aa012602483430c0a342a024c6051da100c668083431d9500ae32085108007334c0158ddf00920134719805f1c760cdc001826304ca38848758e37085e0672001ccd3009a38cc02f8e3b031e0cdc0158ddf0092000c03186750cf216247f6844b01d63884214842f1fa638da001ccd300be38ec19b802b1bbe012400180311c6a019421781ac80cb03b4075405f99a6017c72084091c6e03dc669805f1c82102471b84dd21f238d202fc5f91c850136669805f066e38ec26e8e35009a43e471b405f99a6013471b80d300be37340268e371c762de40d58e3480bf013471b8cd30056377c0c58e3b066e059c1c58e350062137c0328e2100be14ac0ca903d01d61c2c7e180df074e2fa404a4195831638ec669804d1c6e0cdc0b3838b1c6a036c0d0418b809a38dc669802b1bbe0acc5d6819509ba062c0b38e3509e61e6c02183b91c7e0f2c1ac8e210806104c21e8e41207a167c28a826b08a2135c2ed4195809a38dc66980d3871a38d406d852e809b334c0158ddf00920d0c217840901d63904384903901a614240cd402b99a606c471b8195009a38d426e8395005638ec20480951c820f9c0cc41b199a6013471a84dd005638ec07bc38f02cd01360158e3b19a603dc02641a59fda114207bc02b1c760e440b3404d8686447c71b402b99a614b401590ed031e06d47198e41223a102471b402b834a03dc0d8872d005601320d8c1a50362334c19b80f71eea136c71e83c302cd06c628585071c4206d4720402b99a600ac6b183c502cd0136387828d19a60cdc0d88e2101d6018c2148fd3009a38da0d8ccd3066e012c03141a581ee0e9c66983371c6a06c40dc803109be40b47da80de81ef334c19b852d034a38d41cb80f700ca388207bd0eb012a03dc7e941b999a60cdc29690ed031e1a8c71941b18a5a334c19b83970a0e407c72041a599a60cdc0d281ad9c6e06ae1c58166834b334c0ca8094833f125c3414195832a0d0a0cdc5fd1c7506560b3819b1c6a0e440ca804d1c76067c719818f034a1cb414680630056358c3e98d90834b1c7483a8e3e833f067c2178ddf032a04146e68e3b036a388487683db051a1cb438e81a18bee38fa0cfc195033638d4026819f072206720cfce4306ba17e4079419d9c76142407590a301a5066e0ca835d067e0e5c2fa8e3f01b7101c5a48fb901b506662fc8100832b10247204191809e09ac866418b866e137471d80c31c69039e268842f01cd03c624b8483094e)) (q (ReplayFast.packedGroup 6 0x4e0568111021e057407f83d9002608647a2813b862e04ea0acc0d909ba34ba09dc90b0af60562026c04d0276084c111c06f055a12dc10bd0150221084e09d821f0012146428d81d7042e086c6a7413b842601348a88005043e04ec4454221832e454428f85190b2a35d47aa800d0016032c621404d8a36085c026421b8aee255210cc21909a60c247c9404d809a34c210bc51b04260d0c26e8f0322a202746bb42138a363c841a18d38842302b4097820f80de038a0c7c18f1295007659e914d00f60072015c12f08de11840d78543088a00ac060420d8bf21122105ceb719fe3a043a38ece828304a40a081a1001a1562104cdbd066e32ca103c5e91299081630284ce840704bc807419189e200a4305401d8322007202ac05500390026004801c82bb057400e4131826200720ffcf47003905160a2801c80e701cc00e4141828200720cfc19f003905ee0bd801c803f007c00e407180e2007203fc07f003907f67db801c83ef419400e40ff81fe0072057c0af0039050e0a1801c83eb132c00e4127824e0072092c125003902ce059801c83d718cc00e41e1a1020072074c0e9003902fe05f801c83bb469400e41d98f1e00720ebc4e1003907563cf801c83a71e7400e41d18e7600720e7c76f003907361b7801c839314fc00e41c59fd200720e1cf7b003900ce019801c837f3bdc00e41bba09a00720dcd09b003906c66e2801c835b3bd400e41ab91ce00720d1c92f0039061e7cf801c82fb427400e414f895a007209bd06b003904ce7e7801c825f125c00e412989060072091c4990039042e1f3801c8207196400e40e3894e0072062c4a500390306251801c8177127c00e40b1890e0072056c485003902ae19b920f19f902a62968087066e163409440a5803a149424284d90216024204dc01d092e1dbc2fc809a811315dc0af406f8cbe0072031c53b0039012e8ca801c805f00742358463094e11d416c84710de2018c017804b180e01bc32f86170ad6086c4e080a9182101be00e82cd08d6118c253861d05ae186c30c90c103ea1c1c0fd404b8096018e037802e809700740318463005e048c23582d908ea11c425381370de2187416b861b059a18641698c0723ea0224025821f231207ec7d381328113187430d82cd04320c8c4e087bb1fdd018e00e846b08c6129c23a82d908e21bc4017817d08c6185c603856b025e2d5a02bc06f043d012e02b814e805f06b4055801d08d60b6423a847108c6129c09b82a50c3a186c15687bb0c0217ec15580a5020a02b4486802f0886178c0d8827b0096000423a846b08c611c45dc8b770476317a025c81908121b32017c61d0c320e2c28890eb005e2c2c57f8b7915cd00be058827d01c63dd4394872d0d320a34044802f0dde07443a8402f805e1c5c03181a30096087c5ea40b19882036c64040ad803a11ac16c847508e204dc00080ad071643ac3ba802301b606cc62040ad88d611c422185e3036209ec0c381b3018a1d5a052c01d015a0aac2358463094e17ec30082d908ea11c409b861b0c3a1eec15682a5000216ac08485e315ca243c05880a50e22061c0d540b1803a11ac16c847508e2118c25381370c3618743dd86f10002185c1c58fd521d61f8418d80530eea43cc4a6821f0866101c0d18aff189a2e542c58bdc815b00742358463094e17ec30082d908ea11c409b861b0c3a1eec37880010176107421085e3071604140528711035609f40178819030e2e5c3978c60815700740d6846b05b211d42388463094e04dc37880ab003a186c30e87bb08d6118c25382cd05a6043c08880c1016217cc3f48327015a017408140b1803a043c30d861d0f7611ac23184a70cbe000430681b51ad6243a056c7e90a560c9a055c01d035a11ac16c847508e2118c25381370de2000430e861b059a0b4c3dd810f022202ac0dc805d203e183405680b100f21db4081c363050e040a056c61b0c3a1eec00082d70c2e038477c85d30076073c25d8fd50c9609b48758d6b015906e6088810f015605c43f4804304b603820d8cc55085a320a0d6c01d08d6118c253847505b211c43788094831306242b341ab95d610bc581418989de13dc306405980b211e20bec009012905c61cb881a8277359c00e406f803a002403740238dba008c58540bd82760072028c0bd00a23b0a0abc11d0c0a02e60ab800301721c6a0abc3f1031205f208bc6cb020318140fb80bd020206240b992191d19040620d8170817b014426e8cfe817305ac0c18ce680ef484c2a5816280db002c8174049866e3b3200ec10101720074024801d012a01b44829087017a22c2036c1170171012632d8902803b007402480b9020201dc32a82ad029e0c2404b8099244a36a202bc06d00ae01de0d5806d82ae01dc037405980b201b20d5c65f02b906a619b8d00834b0cdc26e8f108343319419b8b04833b38342188f38830b15dc79a40b992a2061405c419b832e0dcc0fa4009a33600220c2c18511c10216673800321da05ac01c8cfa80d302140344195898e0daa0c9c3b90086104c6ba4191890a17ba02ac5190a6e3ff4803802900a9063e2a7808c815302a40464159997213746db41538a2a064209fc13f1a3a0d0c77d413f89ba106c694413d8872410209cc4dd196d04de250879480ab155402a84ae807f19f42098015897600fc00a8fea825b) (ReplayFast.packedGroup 6 0x16447f28c57004e06fc02290ad0f2e070c3228586804f009c7a883b91fca014c5f281cb019e200c0fc80df825e1a0c1368358819f12fc87640279fca014c25d850109fa09845f290ed03f2164409e80ef00de181a00bc017097a39a4291801b0b05005e382800b002e39a40978fe500a60d64013868303423d4456e40c789f212c2057cea302e605d203bc073031a05d2039c1a91da501c61ca813e80db042c0b140418862069201ecc69003e00f40878109025e04c432582ab21d601c42d5860107fe0fdc070894d0f8a01043ba840700d901c609484cf015e05141128166807b31a4039810f021201c40f5803d0bf617dc03b403d803e04ac084810f007a0dc406285c90649031606f84311a863aa40b68e7280ef00dc00f812b054a133c05781270c0e06ac0c0817f02ce077c09e81e7027501ce087801f0c0a180c0b2812b00e201cc0f581bb21f20312039c071021e01cc3028603099e0e440dd4073803e043c152812b00e207ac4aa821b018e1da43388109019e0aac03980770f7e042c1ae829d129501ce038801f021e0a9409581eb12aa086c06387690ce201cc1ae90eb020e0f7c085839f1295031e8e5893e80e701c40f580bd023101c608782a50556042400f894d15ca04b403980c7027203cc0b8807102161f141ad84bb09f22fa40e9818f063504e600f812b129a0fd4572835d21d63f5c84481d712aa086c30a81070216252c1cf847d0e320f7a063c3250082031c3df4073803e04ac08785fd0c0a180c29984cf1faa0e440398407028104b600f894d0f5204aa093d15d22ae20041924119803e034c088c9551ee2252a062cffd0275029e05680c4803f0ab40378111003e049c0534111855a046200fc06f055a068c0c88111021e007c0098536824f0ab410881268253118c01781b8824f04dc1f581198222007c08740d181a20aac088402f858a00ba00ac163002a03ca078c0f901e103fe05680e28117131c3a5808a81e302ac5aa8050819b01540e2801b00de181410f8f63019a086c06c40cd9fca033410340c3803602b410081ad00de087c7b1895518d22c5205fc0bf03ed029e30786112082085c0b84047808e0cdc06f409b8232026a051c1f501a5022610d80d30111026e1488cd8810f4214455407582be0d7c0c2404f997a2e7465d40479992483c665403f807e0cdc26e8c3e807f2c249078afc804f0e841d1809106d2009a01ac12f0259009610f850f043900360128343001a006478f40259a6e006600680a70032003403a4019801a006401285f906863cca012c019001a011c1a18c59009e009480a915d007e02ec305402580320d0c006804f008a009401a8129039a023c2188e09008e1e0475080870c0a180c0e440879ba6011477682390e8e3cbc11885ff15720444064404f80320d0c0068025006a04a40e6808f0862382472e8087009e05b40c18ea1177e3bb2043c34318b2011c01f80bb1e65013e2018dd3009e056c797404f9ba6454430185cf1dda08d40c38111110d00d61a18f551aea397402180351e5e17fc79940359ba603c42cf80610069006600680a7003218146a640198032057c04385771a8d00660068075014e013c1dc80ad161e34b402380ff033e0062043c00d014e01d48a8804f015a012c04c841103da028a027c0c302f100fe0c980c280330d7c047400d8032003419f80868033147400682610271003600682030432026c7f2803f024e013c18d86951eaa00643cb81c30c8a370a027cfe51d4a02b40238f3b077204f4012804f1afa023c2188e10809f14540238429025e11e421d8e1104d6013c352909f0e2a442c2618dd5202a3d22093c03f001a080c10c80471fee1a7c0058d75033e0ee40be403f84063c3428e911f1c023fdc214809b1fca3a6c00680ad0432011c0148439004a14dc27a85451caa167c0b68152805304bc04583a1035e00a4048400d84060864023800d07d63c22006c77b025e00fc0a1800d00163fac0f184bb06a6403c093421998f63114279832c82cb043c2fe86050289026e1018d211a7a13cc28e809b02ca0d5a04dc4f3161e011c7fb869f00160d640cf83b90135080e023852d066e34845878d370432352480a8cbf040602b41dc813d1fca00946798223085204bc0b08479063610ec3278ccc840713f419a8357001a002c3bd81e30405086669b8b0f008e08640128225887a04f42939041007e3fac0058142827b02b41dc813c843334dc587852d008e167c10c80ad07723f946798223085204bc0b08479063610ec0d28ccc8447023c6be843119990866587852d008e1d5466f873108063f9418d8035197e1dec097803f807e38e2109cd3b06863c8a0d2c59f02a504965df85fd0c0a04920cdc0870b1e3c3c26e8d3e83133f940cd404983120d0c024418999fe2e746814167834a059a0acc05100ea163c06cc15908360362055c0ab1d8a13746814141828210b42178e0282831d246ff406d9a3e3a640b68e52802b0054036869e802b06243bd803707ee04bc09481a108f200541ab867d001605020c4cde306a60d5425d816501e504ee10d835f1e69004e28c851b03ae004c296821f0012080410d898512a903fe6ba80430221004e09b82ad00de12dc28d82230a3e1464262811122ae0fac00980ff0cc60c244af818881ff01bc15684b70222455c0ae80970275))) (q (q (ReplayFast.packedGroup 6 0x6e41e180c301e100360098070800f31a403080250002001400380f302e20f0c1e2800d003a0ee45858b091a56067c075400d82e2087c006401d82e203cc0df8ba305da0bd406e8061009e31a400e81db1a8100760b880f3037e337411d840b1189001e00e8025000e05c41e283c3000a015c0064007803a00140008025015a3a7402a8007006a02d402b80270a3e00b4077806900a203f42b683c507722c8c1398039017100b60fc80fb01f201a2003c005000e3d8c10f400780aa3a7400e800500020094016812b004e147c003806901de07e41368d75022d009e02a8026805b015474e801d000a00040128449000e009e29b900b09e60562003c51f022e147c25d8055037e35d405c826d214e00e400380ee803b001402b8025000a03e40184013839a018c6e087fe800b0004002400783f20c343164001804a001c009810b00020e4c01687ba8003004c085802501e6001c2808b3d00260004085853300b9000600981d90002004c0858025000e140407980450132009a000c007167a06dc2808bcf003a484c05680130216000400f802502aa00f48db81fb01e60a1407c802a807b001c2808bcf0026042c01280f306220b2c003800124262cf40aa801d0c7e08c402280ad0026042c00f802501f200ac3c087b503f204ac85082ab0416003c2048ec102ee3a1a015c02b02561f34034402b841a078200ec0130692001c59e9213008a14040858001004a408c04b80a1032e03cc3f7802b003a024c7c7803d0b6a00fc0f980278a66009a01fc0a305560434032850d15e2480c57a403d832e02b41eb811f08ee07a412a824517f500ae009810b000e2cf401280f30a66156a009c007004a00ac0b884f51b2a14dc08b801302e100ae90980d11ea9008e001807d030633fc2178cc6801f33fc2168d08800f001c2678023004a001c03884f30bf200ac1a680bd03b214cc3dd8605001e00f40248513007e3fd405281f103de0164029804c80b3028c5e0807b0faa1f244074053803e017a026c007004600ac3dd800f007a009429985f9009200fc30281f12241012600f827701de3144034812a807f00f4012807109e6144c0e083cd0b5100f600f821d043e079c3b1400f8046001c007402b80460094003807109e614dc28f84cf001f18143f340078046007c012810b001e00ac003812b0f8203d4213810b0d96030c08040078046042c74e8025001e001c02a80d903ae007c10d402b8216015400780d91d3a075c00f84490111003e0858e9d003e13cc29b851f001e11240958711005602e4073804d086210b40b58dec8057042c74e800f0892007c09584f30a6e147c302811d009a10b40ce400f821602b40158605054a180c08281ad0392003c6ba402b821613cc29b851f002602e2011c025004603cc1e2817080470094004c01f01e6042c0b883c30046002410e81e518d2018465a402382e2007c006c0f700910026079810b02e20f0c006801f01360d0c5ce8cdd194e105c0d38049043e2e8c17682f506be007c079810b01360d0c5ce8cdd082e012410f800900462f940b883b9015a0ca4097819f0c621dd405b804f00860452012c025007a014c015810b007d014e1c683bb026500f6012810b007a00ac01fc053020d00f6012810b026e009401e802b043e00fc029c17b03a900fe0858205017100f6012803d00a614742ad803e80a700f403680248047008c0d986cf02da2f9a01ec02b004a0e34056810b010201ec1a583bd007a3f4c083403d825e47c41b280790f7900ae0298b3d004a00f401592130f2e0aa402c405d815a02442ad873e80a7009401e806c807f042c05f402d815a00b201ec10b015a14741c684f5012200b61d08f5d052e07f2015c0250216058c016834b069a315c5e7825703a100960398024804f02443b1814a804b009c012802b1fca315c10f81bd01860db4820836b1afa002c30684bb029a455c0879143111500ae0138001004a005c015805d00ee02a4061802b007e02b40e3888b00a600f2054c1490e06051a03bc2ab049e01dc10f80f9015501de612888a80bb0db41b58803001612ec10f814d064a016661282ab1115014e097805d08760164115402b843a03bc0554027804a005c7f28027208235f4015804780e604aa015c047018a10c490783371a49009e061802b0a4613140978027004a005c056820f1fca014c08187ea80a73f9406b80ab01de014c3248189032e0f242e240538156159c054819a805700947f282610235009e0598025002e3f9425d836b04c23e9c06181f9015603bc03787ea804b005c7f28ff70a3a14dc27a802502ae13c409780ad019a038a012c01716aa02fa00bd0f9002e009429180c7004e014c03b80ad07ae1c1402e802b1cd101de01b90091fca2f94734812f015a03a423c40538a023d545e783d4804f1c140058e69025e3f9401381bf02c22ec485687970385009e8b183b90e0a002c7348fe517ca067c1ac801b1f4d009600b8fe5015a009c1e18053004a41046be808f018a0cdc0a8816f0fb2338a012cfe517ca35ac1e283c3077202b409780af019601dc0128ba30f2212ec16280de815f087c03bc32101c5014e01381bf2426014c039c01f0009014e1e280d501a2222a013c01700a6009c2808bcf03a1014e7f285b3020d005e7f28017078601cc03b80ae804f3f940834017802e) (ReplayFast.packedGroup 5 0x654000400b801e005400f80d306d60fac263800a802b000c00786450411004e47185511155003e0078013002e01bc00a80198022243a00bc00f002601bc44e8015825e022c00083ea802704bc05380030029003e097800301fe0fac00a40038c0a000c00f815d0b42133c1f5800b8002243a001c6050c060154005803500063fdc03a400b8c0a168410283eb0002180c02a800b223e1b2c6ba804302be22842bb8ddb08163d5a006c0fd0017002c1098021001a3cfc19b8d3a801b3fdc09781cf018202b46f1400b801e002c00680ed066e0d0c795400d801a059c01b8224801b2c7419b8c848017003c0b3800d003a10c4023812f0892111c85d83fd037e1654033801900261c840058fe50e0a005c0908d44802f0cdc73a8d7b1d56139c0d3858a8027007421881670026005a00ecd55066e3d3a00bc017066e354c6728cc1062a02da00bcf4d1cea35ec6eb81a7016d004e71c80171fca004c19b8eab034a3d32009cd53008233e2007c00f06ba00342178013008d003e007801300e6007409540138b861122007c00f001623a2007c00f1aea13cc0a7902f0786004c0ff808f003b3a740ce4013a05e35d41dc803720d23fdc5b1819e801f0fac36580ad035a3fda006cba7174a383c007810b001a38540098e0d0a3a23a47fb800b199e04bc014868309ba35d470240139c1e003c0858343199d003e0078e15001b0034707400f9c1e0fac6678e0f071e383404a801f001e38742fa8e1f089210b4095400f9c1e0e4406d8e04801b333c19b8ccf021605a4006809d1ac100362678ccf066e042c006803b02ba41846c6400d82160252003c113078a06c40c382ef03320f02002c171000e06fc033859502560324002400782e206ac1e183c50192222c095817116862ce4002c35f1e660d7c7308d79034e22aa001c12b00660ca2000c025000e042c079807109e600140008533000600740798071043e2cf40ab4003800e0014001807f0255000e0128001000a001c08580f300e213cc00987bb069a00340da805b161a1ddc011821f00be003c0018183013e416c6d74023800e042c01280f30a660004002807109e6007600e888a801b00940008005000e042c079807109e6004c3dd800d015a009c3b1809903ce08540798071004600ac1219212804f087c02f8b3d0045004e299810b0bfa04945df812b1116004c00ec08300b9004e10f805f00d100360ec8007800e015474e800500020094030815f004e004c0068025000e3a74000800500aa01840af8215004e073400e402782560d7c2bb8d2e803b007427981bf0a6e147c042821d0442087a00ec02501860142009c005015a)) (q (ReplayFast.packedGroup 3 0x4440ea8001021e039409a400b801201cc0af806b0316004c2724009800602c408180e2800f007c0084005873e1b541f1892d0ae20772001c073025e000c069812b0246001c10d8004800f04bc00180d302462552002c88d127e04d40728646800704bc0918095000a222c03584cf156e022400140058206048c097808900d6000e04388e28003000c00080f300e60fac000800302e20014000800302e2001c0df83eb078a0022003c001000605c41f583c5077202b41a88007055609cc004c0090031001e1f58001000605c4002c02f1116001c09780bb00090006005800f000201bc151800c8003003c005889d012a) (ReplayFast.packedGroup 1 0x730012002c003800112aa012c0f5801b015a11ec4a6812b12960fd41cf808d0c261c6400240018006002c03980070c6e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26652 : (runProg 6 (evenMask 217) (s26652,get4 s26652 0) p26652).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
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
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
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
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [60] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 54] [60] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h8 h15 h16 h39 h44 h56 h64 h68 h72 h79 h80 h84 h103 h108 h120 h124
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u7 := (R u39 (R u15 (R u8 Z309 8) 15) 39)
  have u14 := (R u16 (R u15 (R u8 Z779 8) 15) 16)
  have u12 := (R u16 (R u15 (R u8 Z782 8) 15) 16)
  have u32 := (R u16 (R u15 (R u8 Z785 8) 15) 16)
  have u48 := (R u16 (R u15 (R u8 Z786 8) 15) 16)
  have u29 := Z1466
  have u93 := Z1467
  have u40 := (R u56 (R u39 (R u8 Z2040 8) 39) 56)
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u45 (R u39 (R u15 Z2397 15) 39) 45)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have good : Claims4 f s26652 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4422,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1201,Z5509,Z1201,Z1201⟩,⟨Z2133,Z6456,Z2133,Z2133⟩,⟨(R u124 Z3091 124),Z7357,(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨Z292,(R (R (R Z4905 u12 12) u14 14) u84 84),Z292,Z292⟩,⟨Z1402,(R Z5708 u32 32),Z1402,Z1402⟩,⟨(R u45 Z2337 45),Z6664,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3401,Z7569,Z3401,Z3401⟩⟩,⟨⟨(R Z563 u79 79),(R Z5046 u12 12),(R Z563 u79 79),(R Z563 u79 79)⟩,⟨(R u29 (R u15 Z1567 15) 29),(R Z5994 u68 68),(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨(R u113 Z2558 113),(R (R Z6821 u40 40) u68 68),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3686,Z7737,Z3686,Z3686⟩⟩,⟨⟨Z1002,(R Z5325 u84 84),Z1002,Z1002⟩,⟨Z1828,Z6214,Z1828,Z1828⟩,⟨Z2831,Z7032,Z2831,Z2831⟩,(R Z4086 u12 12)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4510,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1254,Z5550,Z1254,Z1254⟩,⟨(R Z2185 u108 108),(R Z6502 u40 40),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R Z3179 u64 64),Z7489,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u16 (R u8 Z367 8) 16),(R (R Z4945 u12 12) u84 84),(R u16 (R u8 Z367 8) 16),(R u16 (R u8 Z367 8) 16)⟩,⟨Z1445,(R Z5741 u32 32),Z1445,Z1445⟩,⟨Z2475,(R Z6712 u64 64),Z2475,Z2475⟩,⟨Z3498,Z7600,Z3498,Z3498⟩⟩,⟨⟨(R Z720 u80 80),(R Z5095 u14 14),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1650,(R Z6030 u7 7),Z1650,Z1650⟩,⟨(R u113 Z2612 113),(R Z6843 u68 68),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3765,(R Z7774 u40 40),Z3765,Z3765⟩⟩,⟨⟨Z1091,(R (R Z5367 u32 32) u84 84),Z1091,Z1091⟩,⟨(R u109 Z1905 109),Z6282,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2921 113),(R (R Z7106 u7 7) u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩,(R (R Z4146 u14 14) u32 32)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4551 u32 32),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1332,(R Z5598 u32 32),Z1332,Z1332⟩,⟨Z2235,Z6548,Z2235,Z2235⟩,⟨Z3242,Z7510,Z3242,Z3242⟩⟩,⟨⟨Z489,(R (R Z4980 u12 12) u32 32),Z489,Z489⟩,⟨(R u93 Z1486 93),Z5801,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2509 113),(R (R Z6763 u64 64) u68 68),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3564,Z7641,Z3564,Z3564⟩⟩,⟨⟨Z908,(R Z5128 u14 14),Z908,Z908⟩,⟨Z1723,(R Z6122 u7 7),Z1723,Z1723⟩,⟨(R u113 Z2714 113),(R Z6871 u68 68),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3848,(R Z7808 u40 40),Z3848,Z3848⟩⟩,⟨⟨Z1135,(R Z5420 u32 32),Z1135,Z1135⟩,⟨Z1961,Z6378,Z1961,Z1961⟩,⟨(R u124 Z2976 124),(R (R (R Z7151 u7 7) u40 40) u64 64),(R u124 Z2976 124),(R u124 Z2976 124)⟩,(R Z4188 u14 14)⟩⟩,⟨⟨⟨(R u8 Z160 8),(R Z4656 u48 48),(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1359,(R Z5654 u32 32),Z1359,Z1359⟩,⟨(R u109 Z2315 109),Z6596,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3314 u120 120),(R Z7538 u64 64),(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩,⟨⟨Z510,(R (R (R Z5007 u12 12) u32 32) u48 48),Z510,Z510⟩,⟨(R u29 Z1507 29),(R (R Z5958 u7 7) u68 68),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2526 49),(R Z6803 u68 68),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3637,Z7679,Z3637,Z3637⟩⟩,⟨⟨(R Z984 u84 84),(R Z5159 u14 14),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1789,(R Z6162 u7 7),Z1789,Z1789⟩,⟨Z2779,(R Z6931 u64 64),Z2779,Z2779⟩,Z3880⟩,⟨⟨Z1177,(R Z5462 u32 32),Z1177,Z1177⟩,⟨(R (R (R u39 (R Z1999 u7 7) 39) u40 40) u47 47),(R Z6418 u40 40),(R (R (R u39 (R Z1999 u7 7) 39) u40 40) u47 47),(R (R (R u39 (R Z1999 u7 7) 39) u40 40) u47 47)⟩,⟨(R u124 Z3029 124),Z7311,(R u124 Z3029 124),(R u124 Z3029 124)⟩,(R (R Z4296 u48 48) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4451 u48 48),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u8 Z1207 8),(R Z5516 u48 48),(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R u44 Z2151 44),(R Z6464 u40 40),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u124 Z3100 124),Z7365,(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨(R Z296 u72 72),(R (R Z4909 u12 12) u14 14),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1409,(R Z5715 u32 32),Z1409,Z1409⟩,⟨(R u109 Z2359 109),Z6676,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3430,(R Z7577 u64 64),Z3430,Z3430⟩⟩,⟨⟨(R (R (R Z613 u68 68) u80 80) u108 108),(R (R Z5073 u14 14) u84 84),(R (R (R Z613 u68 68) u80 80) u108 108),(R (R (R Z613 u68 68) u80 80) u108 108)⟩,⟨(R u93 Z1581 93),(R Z6006 u68 68),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2578 49),(R Z6827 u68 68),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3725,(R Z7743 u40 40),Z3725,Z3725⟩⟩,⟨⟨Z1006,(R Z5334 u84 84),Z1006,Z1006⟩,⟨(R u44 Z1838 44),Z6228,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R (R Z2837 u103 103) u120 120),(R (R Z7060 u7 7) u40 40),(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩,(R (R Z4103 u12 12) u48 48)⟩⟩,⟨⟨⟨Z35,(R Z4518 u32 32),Z35,Z35⟩,⟨(R u93 Z1287 93),Z5571,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2189,Z6514,Z2189,Z2189⟩,⟨Z3183,(R Z7493 u40 40),Z3183,Z3183⟩⟩,⟨⟨(R Z429 u13 13),(R Z4954 u12 12),(R Z429 u13 13),(R Z429 u13 13)⟩,⟨(R u124 Z1452 124),(R Z5752 u32 32),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R Z2485 u80 80),(R Z6726 u68 68),(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3506,Z7621,Z3506,Z3506⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5101 u14 14),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1656 u80 80),Z6062,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u113 Z2616 113),(R (R Z6848 u40 40) u68 68),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3794,Z7785,Z3794,Z3794⟩⟩,⟨⟨Z1117,(R Z5375 u84 84),Z1117,Z1117⟩,⟨Z1930,Z6350,Z1930,Z1930⟩,⟨(R u113 Z2934 113),(R Z7114 u7 7),(R u113 Z2934 113),(R u113 Z2934 113)⟩,(R Z4155 u14 14)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4568,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1342,(R Z5606 u32 32),Z1342,Z1342⟩,⟨(R Z2239 u108 108),Z6556,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3261,Z7516,Z3261,Z3261⟩⟩,⟨⟨Z497,(R (R Z4986 u12 12) u48 48),Z497,Z497⟩,⟨(R u93 Z1490 93),(R Z5810 u48 48),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2513 113),(R Z6769 u68 68),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3577,Z7650,Z3577,Z3577⟩⟩,⟨⟨(R Z931 u84 84),(R (R Z5138 u14 14) u32 32),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1749,(R Z6134 u7 7),Z1749,Z1749⟩,⟨Z2734,(R Z6875 u68 68),Z2734,Z2734⟩,⟨Z3856,Z7834,Z3856,Z3856⟩⟩,⟨⟨Z1143,(R Z5438 u48 48),Z1143,Z1143⟩,⟨Z1966,Z6388,Z1966,Z1966⟩,⟨(R u124 Z2985 124),(R (R Z7169 u7 7) u64 64),(R u124 Z2985 124),(R u124 Z2985 124)⟩,(R Z4262 u84 84)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4675 u48 48),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1370,Z5665,Z1370,Z1370⟩,⟨(R u109 Z2319 109),(R Z6610 u40 40),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3326,(R Z7543 u40 40),Z3326,Z3326⟩⟩,⟨⟨(R u15 Z530 15),(R Z5014 u12 12),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R u93 Z1529 93),(R Z5966 u68 68),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2530 49),(R Z6807 u68 68),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3644,(R Z7684 u64 64),Z3644,Z3644⟩⟩,⟨⟨Z990,(R Z5176 u14 14),Z990,Z990⟩,⟨Z1811,Z6180,Z1811,Z1811⟩,⟨(R Z2783 u120 120),Z6959,(R Z2783 u120 120),(R Z2783 u120 120)⟩,Z3884⟩,⟨⟨Z1182,Z5467,Z1182,Z1182⟩,⟨(R (R Z2077 u103 103) u120 120),Z6430,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R u124 Z3033 124),(R Z7319 u64 64),(R u124 Z3033 124),(R u124 Z3033 124)⟩,Z4336⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4470 u32 32),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u56 Z1214 56),(R Z5527 u48 48),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨Z2170,Z6476,Z2170,Z2170⟩,⟨(R u124 (R Z3104 u108 108) 124),Z7383,(R u124 (R Z3104 u108 108) 124),(R u124 (R Z3104 u108 108) 124)⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),(R (R Z4914 u12 12) u14 14),(R (R Z347 u72 72) u79 79),(R (R Z347 u72 72) u79 79)⟩,⟨Z1413,(R (R Z5720 u32 32) u48 48),Z1413,Z1413⟩,⟨(R u109 Z2363 109),Z6684,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3464,Z7582,Z3464,Z3464⟩⟩,⟨⟨(R (R (R Z617 u68 68) u80 80) u108 108),(R (R Z5078 u14 14) u84 84),(R (R (R Z617 u68 68) u80 80) u108 108),(R (R (R Z617 u68 68) u80 80) u108 108)⟩,⟨(R u93 Z1594 93),(R Z6014 u68 68),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2588 49),(R (R Z6831 u40 40) u68 68),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3732,(R Z7758 u64 64),Z3732,Z3732⟩⟩,⟨⟨Z1014,(R Z5345 u84 84),Z1014,Z1014⟩,⟨Z1856,Z6252,Z1856,Z1856⟩,⟨(R u56 Z2847 56),(R Z7083 u7 7),(R u56 Z2847 56),(R u56 Z2847 56)⟩,(R Z4118 u12 12)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4530 u32 32),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1307,(R Z5579 u48 48),Z1307,Z1307⟩,⟨(R u44 Z2199 44),Z6524,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨Z3207,(R Z7500 u64 64),Z3207,Z3207⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4961 u12 12) u48 48),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1470 29),Z5772,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u49 Z2492 49),(R (R Z6736 u7 7) u68 68),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3530,Z7625,Z3530,Z3530⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5106 u14 14),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6082,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2652 u60 60),(R Z6854 u68 68),(R Z2652 u60 60),(R Z2652 u60 60)⟩,⟨Z3823,Z7789,Z3823,Z3823⟩⟩,⟨⟨Z1122,(R Z5383 u84 84),Z1122,Z1122⟩,⟨(R Z1947 u40 40),Z6358,(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨Z2965,(R Z7123 u7 7),Z2965,Z2965⟩,(R (R Z4170 u14 14) u48 48)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4603 u48 48),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1348,Z5624,Z1348,Z1348⟩,⟨(R (R (R u44 (R Z2265 u12 12) 44) u48 48) u60 60),(R Z6570 u40 40),(R (R (R u44 (R Z2265 u12 12) 44) u48 48) u60 60),(R (R (R u44 (R Z2265 u12 12) 44) u48 48) u60 60)⟩,⟨Z3294,(R Z7523 u40 40),Z3294,Z3294⟩⟩,⟨⟨Z501,(R Z4995 u12 12),Z501,Z501⟩,⟨(R u93 Z1494 93),Z5852,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2517 113),(R Z6793 u68 68),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3589,(R Z7659 u64 64),Z3589,Z3589⟩⟩,⟨⟨Z936,(R (R (R Z5143 u14 14) u32 32) u48 48),Z936,Z936⟩,⟨Z1756,(R Z6146 u7 7),Z1756,Z1756⟩,⟨(R u56 Z2749 56),(R (R Z6880 u64 64) u68 68),(R u56 Z2749 56),(R u56 Z2749 56)⟩,⟨Z3868,Z7844,Z3868,Z3868⟩⟩,⟨⟨Z1147,(R Z5449 u48 48),Z1147,Z1147⟩,⟨Z1971,(R Z6400 u64 64),Z1971,Z1971⟩,⟨Z2990,(R Z7240 u40 40),Z2990,Z2990⟩,(R Z4274 u84 84)⟩⟩,⟨⟨⟨Z247,(R Z4702 u48 48),Z247,Z247⟩,⟨Z1384,Z5678,Z1384,Z1384⟩,⟨(R u109 Z2323 109),(R Z6620 u40 40),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3335,Z7554,Z3335,Z3335⟩⟩,⟨⟨Z542,(R Z5020 u12 12),Z542,Z542⟩,⟨(R u93 Z1533 93),(R Z5978 u68 68),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2550 113),(R Z6812 u68 68),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3671,Z7718,Z3671,Z3671⟩⟩,⟨⟨Z994,(R (R Z5185 u14 14) u48 48),Z994,Z994⟩,⟨Z1815,Z6188,Z1815,Z1815⟩,⟨Z2787,Z6980,Z2787,Z2787⟩,(R (R Z4051 u12 12) u14 14)⟩,⟨⟨Z1193,(R Z5476 u48 48),Z1193,Z1193⟩,⟨(R (R Z2082 u72 72) u120 120),Z6438,(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,⟨Z3051,Z7332,Z3051,Z3051⟩,Z4368⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4492,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R (R Z1250 u72 72) u84 84) u120 120),(R Z5540 u32 32),(R (R (R Z1250 u72 72) u84 84) u120 120),(R (R (R Z1250 u72 72) u84 84) u120 120)⟩,⟨Z2180,(R Z6490 u64 64),Z2180,Z2180⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7394 u64 64),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u103 103),(R (R Z4920 u12 12) u14 14),(R (R (R Z351 u72 72) u79 79) u103 103),(R (R (R Z351 u72 72) u79 79) u103 103)⟩,⟨(R (R (R Z1439 u12 12) u32 32) u60 60),(R (R Z5733 u32 32) u48 48),(R (R (R Z1439 u12 12) u32 32) u60 60),(R (R (R Z1439 u12 12) u32 32) u60 60)⟩,⟨(R u109 Z2411 109),Z6694,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3489,Z7591,Z3489,Z3489⟩⟩,⟨⟨Z714,(R Z5089 u14 14),Z714,Z714⟩,⟨Z1641,(R Z6022 u68 68),Z1641,Z1641⟩,⟨(R u113 Z2602 113),(R (R Z6838 u64 64) u68 68),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3739,(R Z7765 u64 64),Z3739,Z3739⟩⟩,⟨⟨(R u93 Z1076 93),(R Z5357 u84 84),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R (R Z1869 u68 68) u108 108),Z6270,(R (R Z1869 u68 68) u108 108),(R (R Z1869 u68 68) u108 108)⟩,⟨(R (R u56 (R Z2864 u40 40) 56) u64 64),(R Z7095 u7 7),(R (R u56 (R Z2864 u40 40) 56) u64 64),(R (R u56 (R Z2864 u40 40) 56) u64 64)⟩,(R Z4134 u14 14)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4536 u32 32) u48 48),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1323,Z5588,Z1323,Z1323⟩,⟨Z2229,Z6536,Z2229,Z2229⟩,⟨(R (R Z3232 u47 47) u64 64),(R Z7504 u40 40),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R Z483 u12 12),(R Z4972 u12 12),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u29 Z1481 29),(R Z5782 u48 48),(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨(R u49 Z2505 49),(R (R Z6744 u7 7) u68 68),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3538,(R Z7635 u40 40),Z3538,Z3538⟩⟩,⟨⟨Z900,(R Z5114 u14 14),Z900,Z900⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6102 u7 7),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2681,(R (R Z6861 u40 40) u68 68),Z2681,Z2681⟩,⟨Z3830,(R Z7796 u64 64),Z3830,Z3830⟩⟩,⟨⟨Z1131,(R Z5401 u84 84),Z1131,Z1131⟩,⟨Z1951,Z6366,Z1951,Z1951⟩,⟨(R Z2970 u60 60),(R Z7143 u7 7),(R Z2970 u60 60),(R Z2970 u60 60)⟩,(R Z4183 u14 14)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4619,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1354,(R Z5645 u48 48),Z1354,Z1354⟩,⟨(R u45 Z2299 45),Z6584,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u124 Z3302 124),(R Z7531 u40 40),(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩,⟨⟨Z506,(R Z5001 u12 12),Z506,Z506⟩,⟨(R u93 Z1498 93),(R Z5868 u48 48),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨Z2522,(R Z6797 u68 68),Z2522,Z2522⟩,⟨Z3613,(R (R Z7666 u40 40) u64 64),Z3613,Z3613⟩⟩,⟨⟨Z979,(R Z5151 u14 14),Z979,Z979⟩,⟨Z1762,(R Z6154 u7 7),Z1762,Z1762⟩,⟨Z2769,(R Z6897 u7 7),Z2769,Z2769⟩,⟨Z3876,(R Z7851 u64 64),Z3876,Z3876⟩⟩,⟨⟨(R Z1171 u7 7),(R Z5455 u32 32),(R Z1171 u7 7),(R Z1171 u7 7)⟩,⟨Z1975,Z6408,Z1975,Z1975⟩,⟨Z3018,Z7285,Z3018,Z3018⟩,(R Z4290 u84 84)⟩⟩,⟨⟨⟨Z282,(R Z4707 u48 48),Z282,Z282⟩,⟨Z1392,Z5697,Z1392,Z1392⟩,⟨(R u109 Z2328 109),Z6654,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3355,Z7559,Z3355,Z3355⟩⟩,⟨⟨(R Z559 u79 79),(R (R Z5037 u12 12) u48 48),(R Z559 u79 79),(R Z559 u79 79)⟩,⟨Z1553,(R Z5986 u68 68),Z1553,Z1553⟩,⟨(R u113 Z2554 113),(R (R Z6817 u64 64) u68 68),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3679,(R Z7729 u64 64),Z3679,Z3679⟩⟩,⟨⟨Z998,(R (R Z5316 u32 32) u84 84),Z998,Z998⟩,⟨Z1821,(R Z6202 u40 40),Z1821,Z1821⟩,⟨(R u56 Z2796 56),(R Z7008 u64 64),(R u56 Z2796 56),(R u56 Z2796 56)⟩,(R (R Z4078 u12 12) u32 32)⟩,⟨⟨Z1197,Z5497,Z1197,Z1197⟩,⟨(R u109 Z2115 109),(R Z6448 u64 64),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u124 Z3083 124),Z7341,(R u124 Z3083 124),(R u124 Z3083 124)⟩,(R Z4404 u48 48)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4426 u32 32),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1202,(R Z5510 u32 32),Z1202,Z1202⟩,⟨Z2136,Z6458,Z2136,Z2136⟩,⟨(R u124 Z3093 124),Z7360,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z293,(R (R Z4906 u12 12) u14 14),Z293,Z293⟩,⟨Z1406,(R Z5710 u32 32),Z1406,Z1406⟩,⟨(R u109 Z2356 109),Z6668,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3413,(R Z7570 u40 40),Z3413,Z3413⟩⟩,⟨⟨(R Z564 u79 79),(R (R Z5049 u12 12) u48 48),(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u29 Z1568 29),(R Z5996 u68 68),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2575,(R Z6823 u68 68),Z2575,Z2575⟩,⟨Z3688,Z7739,Z3688,Z3688⟩⟩,⟨⟨Z1003,(R (R Z5329 u32 32) u84 84),Z1003,Z1003⟩,⟨(R u44 Z1832 44),Z6216,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R (R Z2834 u103 103) u120 120),(R Z7033 u64 64),(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩,(R Z4087 u12 12)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4514 u32 32),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u29 Z1255 29),(R Z5554 u48 48),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2186 u108 108),(R Z6504 u40 40),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R Z3180 u64 64),Z7490,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u16 (R u8 Z370 8) 16),(R (R Z4946 u12 12) u84 84),(R u16 (R u8 Z370 8) 16),(R u16 (R u8 Z370 8) 16)⟩,⟨(R u124 Z1446 124),(R Z5742 u32 32),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R Z2482 u108 108),(R Z6719 u68 68),(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3500,(R Z7606 u40 40),Z3500,Z3500⟩⟩,⟨⟨(R Z721 u80 80),(R Z5096 u14 14),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R Z1653 u80 80),Z6054,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u113 Z2613 113),(R Z6844 u68 68),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3767,(R (R Z7775 u40 40) u64 64),Z3767,Z3767⟩⟩,⟨⟨Z1095,(R (R (R Z5368 u32 32) u48 48) u84 84),Z1095,Z1095⟩,⟨(R u109 Z1906 109),Z6286,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2927 113),(R Z7107 u7 7),(R u113 Z2927 113),(R u113 Z2927 113)⟩,(R (R Z4147 u14 14) u32 32)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4552 u32 32),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1333,(R Z5599 u32 32),Z1333,Z1333⟩,⟨(R Z2236 u108 108),Z6550,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3258,(R Z7511 u64 64),Z3258,Z3258⟩⟩,⟨⟨Z492,(R Z4981 u12 12),Z492,Z492⟩,⟨(R u93 Z1487 93),(R Z5802 u48 48),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2510 113),(R Z6765 u68 68),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3566,Z7643,Z3566,Z3566⟩⟩,⟨⟨Z926,(R Z5129 u14 14),Z926,Z926⟩,⟨Z1735,(R Z6126 u7 7),Z1735,Z1735⟩,⟨(R u113 Z2719 113),(R Z6872 u68 68),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3849,(R Z7809 u40 40),Z3849,Z3849⟩⟩,⟨⟨Z1137,Z5421,Z1137,Z1137⟩,⟨Z1962,Z6380,Z1962,Z1962⟩,⟨Z2979,(R Z7158 u7 7),Z2979,Z2979⟩,(R Z4254 u84 84)⟩⟩,⟨⟨⟨(R Z165 u12 12),Z4667,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1360,(R (R Z5658 u32 32) u48 48),Z1360,Z1360⟩,⟨(R u109 Z2316 109),(R Z6600 u64 64),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3318,(R Z7540 u40 40),Z3318,Z3318⟩⟩,⟨⟨Z511,(R (R Z5010 u12 12) u32 32),Z511,Z511⟩,⟨(R u29 Z1509 29),(R (R Z5960 u7 7) u68 68),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2527 49),(R Z6804 u68 68),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3639,Z7680,Z3639,Z3639⟩⟩,⟨⟨(R Z985 u84 84),(R (R Z5160 u14 14) u48 48),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1799,(R (R Z6166 u7 7) u64 64),Z1799,Z1799⟩,⟨Z2780,Z6947,Z2780,Z2780⟩,Z3881⟩,⟨⟨Z1179,(R Z5463 u32 32),Z1179,Z1179⟩,⟨(R (R (R u39 (R Z2001 u7 7) 39) u40 40) u47 47),(R Z6420 u40 40),(R (R (R u39 (R Z2001 u7 7) 39) u40 40) u47 47),(R (R (R u39 (R Z2001 u7 7) 39) u40 40) u47 47)⟩,⟨(R u124 Z3030 124),(R Z7312 u40 40),(R u124 Z3030 124),(R u124 Z3030 124)⟩,(R Z4310 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4452 u48 48),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u56 Z1208 56),Z5519,(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨(R u44 Z2152 44),Z6470,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u124 (R Z3101 u108 108) 124),Z7367,(R u124 (R Z3101 u108 108) 124),(R u124 (R Z3101 u108 108) 124)⟩⟩,⟨⟨(R Z297 u72 72),(R (R (R Z4910 u12 12) u14 14) u32 32),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1410,(R Z5716 u32 32),Z1410,Z1410⟩,⟨(R u109 Z2360 109),Z6678,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3460,Z7578,Z3460,Z3460⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),(R (R Z5074 u14 14) u84 84),(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u93 Z1583 93),(R Z6008 u68 68),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2579 49),(R (R Z6828 u64 64) u68 68),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3726,(R (R Z7747 u40 40) u64 64),Z3726,Z3726⟩⟩,⟨⟨Z1007,(R (R Z5335 u48 48) u84 84),Z1007,Z1007⟩,⟨Z1845,(R Z6232 u64 64),Z1845,Z1845⟩,⟨(R (R Z2838 u103 103) u120 120),(R Z7066 u7 7),(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩,(R (R Z4104 u12 12) u48 48)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4519 u32 32),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u93 Z1292 93),(R Z5572 u48 48),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u44 Z2192 44),Z6516,(R u44 Z2192 44),(R u44 Z2192 44)⟩,⟨Z3195,Z7495,Z3195,Z3195⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4955 u12 12) u32 32),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u124 Z1455 124),Z5754,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R (R Z2486 u80 80) u108 108),(R (R Z6730 u64 64) u68 68),(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,⟨Z3510,(R Z7622 u64 64),Z3510,Z3510⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5103 u14 14),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1657 u80 80),Z6068,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u113 Z2617 113),(R Z6850 u68 68),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3797,(R Z7786 u64 64),Z3797,Z3797⟩⟩,⟨⟨Z1118,(R Z5376 u84 84),Z1118,Z1118⟩,⟨Z1934,Z6352,Z1934,Z1934⟩,⟨(R u113 Z2939 113),(R Z7116 u7 7),(R u113 Z2939 113),(R u113 Z2939 113)⟩,(R Z4156 u14 14)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4572 u48 48),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1343,(R Z5607 u32 32),Z1343,Z1343⟩,⟨(R Z2240 u108 108),Z6560,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3263,Z7517,Z3263,Z3263⟩⟩,⟨⟨Z498,(R Z4990 u12 12),Z498,Z498⟩,⟨(R u93 Z1491 93),Z5816,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2514 113),(R Z6773 u68 68),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3581,(R Z7652 u40 40),Z3581,Z3581⟩⟩,⟨⟨(R Z932 u84 84),(R (R Z5139 u14 14) u32 32),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1750,(R Z6136 u7 7),Z1750,Z1750⟩,⟨(R u56 Z2736 56),(R Z6876 u68 68),(R u56 Z2736 56),(R u56 Z2736 56)⟩,⟨Z3857,Z7835,Z3857,Z3857⟩⟩,⟨⟨Z1144,Z5442,Z1144,Z1144⟩,⟨Z1967,Z6392,Z1967,Z1967⟩,⟨(R u124 Z2986 124),(R (R Z7172 u7 7) u64 64),(R u124 Z2986 124),(R u124 Z2986 124)⟩,(R Z4266 u84 84)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4687,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1380,Z5666,Z1380,Z1380⟩,⟨(R u109 Z2320 109),(R Z6612 u40 40),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3328,(R Z7544 u40 40),Z3328,Z3328⟩⟩,⟨⟨(R u15 Z531 15),(R Z5015 u12 12),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u93 Z1530 93),(R Z5968 u68 68),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2531 49),(R Z6808 u68 68),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3647,(R Z7696 u64 64),Z3647,Z3647⟩⟩,⟨⟨Z991,(R (R Z5178 u14 14) u48 48),Z991,Z991⟩,⟨(R Z1812 u103 103),Z6182,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R Z2784 u120 120),Z6960,(R Z2784 u120 120),(R Z2784 u120 120)⟩,Z3885⟩,⟨⟨Z1183,(R Z5468 u48 48),Z1183,Z1183⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),Z6432,(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,⟨(R u124 Z3034 124),Z7320,(R u124 Z3034 124),(R u124 Z3034 124)⟩,(R Z4350 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4474,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u56 (R u8 Z1217 8) 56),Z5530,(R u56 (R u8 Z1217 8) 56),(R u56 (R u8 Z1217 8) 56)⟩,⟨Z2171,Z6480,Z2171,Z2171⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7386,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R (R (R Z348 u72 72) u79 79) u103 103),(R (R Z4915 u12 12) u14 14),(R (R (R Z348 u72 72) u79 79) u103 103),(R (R (R Z348 u72 72) u79 79) u103 103)⟩,⟨Z1415,(R Z5723 u32 32),Z1415,Z1415⟩,⟨(R u109 Z2364 109),(R Z6688 u64 64),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3465,Z7583,Z3465,Z3465⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z5079 u14 14) u84 84),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R Z1604 u79 79),(R Z6016 u68 68),(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨(R u49 Z2589 49),(R Z6833 u68 68),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3733,Z7760,Z3733,Z3733⟩⟩,⟨⟨(R u29 Z1044 29),(R Z5346 u84 84),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1865 u108 108),Z6254,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u56 Z2853 56),(R Z7084 u7 7),(R u56 Z2853 56),(R u56 Z2853 56)⟩,(R Z4119 u12 12)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4531 u32 32),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1316,(R Z5580 u48 48),Z1316,Z1316⟩,⟨Z2205,Z6528,Z2205,Z2205⟩,⟨Z3208,Z7501,Z3208,Z3208⟩⟩,⟨⟨Z455,(R Z4965 u12 12),Z455,Z455⟩,⟨(R u29 Z1473 29),Z5773,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u49 Z2493 49),(R (R (R Z6740 u7 7) u40 40) u68 68),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3531,(R Z7626 u64 64),Z3531,Z3531⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5109 u14 14),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6088,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u124 Z2662 124),(R (R Z6855 u64 64) u68 68),(R u124 Z2662 124),(R u124 Z2662 124)⟩,⟨Z3826,(R Z7790 u64 64),Z3826,Z3826⟩⟩,⟨⟨Z1124,(R (R Z5385 u48 48) u84 84),Z1124,Z1124⟩,⟨(R Z1948 u40 40),Z6360,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R Z2967 u60 60),(R (R Z7127 u7 7) u64 64),(R Z2967 u60 60),(R Z2967 u60 60)⟩,(R (R Z4171 u14 14) u48 48)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4604 u48 48),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1349,(R Z5633 u48 48),Z1349,Z1349⟩,⟨(R (R u44 (R Z2266 u12 12) 44) u60 60),(R Z6572 u40 40),(R (R u44 (R Z2266 u12 12) 44) u60 60),(R (R u44 (R Z2266 u12 12) 44) u60 60)⟩,⟨(R u124 Z3296 124),Z7525,(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨Z502,(R Z4996 u12 12),Z502,Z502⟩,⟨(R u93 Z1495 93),(R Z5855 u48 48),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2518 113),(R Z6794 u68 68),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3591,(R Z7661 u40 40),Z3591,Z3591⟩⟩,⟨⟨Z941,(R (R Z5146 u14 14) u32 32),Z941,Z941⟩,⟨Z1759,(R Z6148 u7 7),Z1759,Z1759⟩,⟨(R u56 Z2750 56),(R (R Z6882 u64 64) u68 68),(R u56 Z2750 56),(R u56 Z2750 56)⟩,⟨Z3873,Z7846,Z3873,Z3873⟩⟩,⟨⟨Z1148,Z5452,Z1148,Z1148⟩,⟨Z1972,Z6402,Z1972,Z1972⟩,⟨Z2997,Z7260,Z2997,Z2997⟩,(R Z4276 u84 84)⟩⟩,⟨⟨⟨(R u8 Z250 8),(R Z4703 u48 48),(R u8 Z250 8),(R u8 Z250 8)⟩,⟨Z1386,(R Z5688 u48 48),Z1386,Z1386⟩,⟨(R u109 Z2324 109),(R Z6624 u40 40),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3341,Z7555,Z3341,Z3341⟩⟩,⟨⟨Z546,(R Z5023 u12 12),Z546,Z546⟩,⟨(R u93 Z1534 93),(R Z5980 u68 68),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2551 113),(R Z6813 u68 68),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3672,Z7723,Z3672,Z3672⟩⟩,⟨⟨Z995,(R (R Z5186 u14 14) u48 48),Z995,Z995⟩,⟨(R Z1817 u103 103),Z6192,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u56 Z2789 56),(R Z6984 u40 40),(R u56 Z2789 56),(R u56 Z2789 56)⟩,(R (R Z4058 u12 12) u84 84)⟩,⟨⟨Z1194,(R Z5489 u48 48),Z1194,Z1194⟩,⟨Z2083,Z6440,Z2083,Z2083⟩,⟨(R u124 Z3079 124),Z7333,(R u124 Z3079 124),(R u124 Z3079 124)⟩,Z4374⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4494 u48 48),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1251 u72 72) u120 120),(R Z5541 u32 32),(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨Z2182,(R Z6492 u64 64),Z2182,Z2182⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7395,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R (R Z4939 u12 12) u84 84),(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨Z1440,(R Z5736 u32 32),Z1440,Z1440⟩,⟨(R u109 Z2420 109),Z6696,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3493,Z7592,Z3493,Z3493⟩⟩,⟨⟨Z715,(R (R Z5091 u14 14) u32 32),Z715,Z715⟩,⟨Z1643,(R Z6024 u68 68),Z1643,Z1643⟩,⟨(R u113 Z2603 113),(R Z6839 u68 68),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3741,(R Z7767 u64 64),Z3741,Z3741⟩⟩,⟨⟨(R u93 Z1077 93),(R (R Z5358 u48 48) u84 84),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R (R Z1870 u68 68) u108 108),Z6272,(R (R Z1870 u68 68) u108 108),(R (R Z1870 u68 68) u108 108)⟩,⟨(R (R u56 (R Z2865 u40 40) 56) u64 64),(R Z7096 u7 7),(R (R u56 (R Z2865 u40 40) 56) u64 64),(R (R u56 (R Z2865 u40 40) 56) u64 64)⟩,(R Z4138 u14 14)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4546 u32 32),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1327,(R Z5593 u48 48),Z1327,Z1327⟩,⟨Z2230,(R Z6538 u40 40),Z2230,Z2230⟩,⟨(R (R Z3234 u47 47) u64 64),Z7506,(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨(R (R Z485 u12 12) u14 14),(R Z4973 u12 12),(R (R Z485 u12 12) u14 14),(R (R Z485 u12 12) u14 14)⟩,⟨(R u29 (R Z1483 u13 13) 29),Z5788,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u113 Z2506 113),(R Z6755 u68 68),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3539,Z7637,Z3539,Z3539⟩⟩,⟨⟨Z901,(R (R Z5116 u14 14) u32 32),Z901,Z901⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6106 u7 7),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2682 49),(R (R (R Z6862 u40 40) u64 64) u68 68),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3831,(R Z7803 u40 40),Z3831,Z3831⟩⟩,⟨⟨Z1132,(R Z5407 u84 84),Z1132,Z1132⟩,⟨Z1956,Z6368,Z1956,Z1956⟩,⟨(R Z2972 u60 60),(R (R Z7144 u7 7) u64 64),(R Z2972 u60 60),(R Z2972 u60 60)⟩,(R Z4184 u14 14)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4620,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1355,(R Z5646 u48 48),Z1355,Z1355⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u47 47),Z6586,(R (R u45 (R Z2312 u13 13) 45) u47 47),(R (R u45 (R Z2312 u13 13) 45) u47 47)⟩,⟨(R u124 Z3303 124),Z7533,(R u124 Z3303 124),(R u124 Z3303 124)⟩⟩,⟨⟨Z507,(R (R Z5002 u12 12) u32 32),Z507,Z507⟩,⟨(R u93 Z1499 93),Z5907,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2523 49),(R (R Z6798 u40 40) u68 68),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3620,Z7675,Z3620,Z3620⟩⟩,⟨⟨Z980,(R (R Z5152 u14 14) u48 48),Z980,Z980⟩,⟨Z1763,(R Z6155 u7 7),Z1763,Z1763⟩,⟨Z2770,Z6911,Z2770,Z2770⟩,Z3877⟩,⟨⟨(R Z1172 u7 7),(R Z5457 u32 32),(R Z1172 u7 7),(R Z1172 u7 7)⟩,⟨Z1976,Z6410,Z1976,Z1976⟩,⟨(R Z3023 u60 60),(R Z7289 u64 64),(R Z3023 u60 60),(R Z3023 u60 60)⟩,(R Z4292 u84 84)⟩⟩,⟨⟨⟨Z283,(R Z4708 u48 48),Z283,Z283⟩,⟨Z1394,(R Z5700 u48 48),Z1394,Z1394⟩,⟨Z2329,Z6656,Z2329,Z2329⟩,⟨Z3357,(R Z7560 u64 64),Z3357,Z3357⟩⟩,⟨⟨(R Z560 u79 79),(R Z5041 u12 12),(R Z560 u79 79),(R Z560 u79 79)⟩,⟨(R u29 Z1564 29),(R Z5988 u68 68),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2555 113),(R Z6818 u68 68),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3680,(R Z7733 u40 40),Z3680,Z3680⟩⟩,⟨⟨Z999,(R Z5318 u84 84),Z999,Z999⟩,⟨Z1822,(R Z6204 u40 40),Z1822,Z1822⟩,⟨(R u56 (R u39 Z2797 39) 56),(R Z7026 u64 64),(R u56 (R u39 Z2797 39) 56),(R u56 (R u39 Z2797 39) 56)⟩,(R (R Z4079 u12 12) u32 32)⟩,⟨⟨Z1198,(R Z5501 u48 48),Z1198,Z1198⟩,⟨(R u109 Z2116 109),Z6450,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u124 Z3085 124),Z7344,(R u124 Z3085 124),(R u124 Z3085 124)⟩,Z4414⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4430,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u8 Z1204 8),Z5512,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u44 Z2138 44),Z6460,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u124 Z3096 124),(R Z7361 u64 64),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨(R Z294 u72 72),(R (R Z4907 u12 12) u14 14),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1407,(R Z5711 u32 32),Z1407,Z1407⟩,⟨(R u109 Z2357 109),(R Z6670 u64 64),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3417,Z7572,Z3417,Z3417⟩⟩,⟨⟨Z594,(R (R Z5050 u12 12) u48 48),Z594,Z594⟩,⟨(R u29 (R u15 Z1569 15) 29),(R (R Z5998 u40 40) u68 68),(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨(R u49 Z2576 49),(R Z6824 u68 68),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3708,(R Z7740 u64 64),Z3708,Z3708⟩⟩,⟨⟨Z1004,(R Z5330 u84 84),Z1004,Z1004⟩,⟨(R u44 Z1833 44),Z6218,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R Z2835 u120 120),(R Z7056 u7 7),(R Z2835 u120 120),(R Z2835 u120 120)⟩,(R Z4094 u12 12)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4515 u32 32),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u93 Z1281 93),Z5558,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2187,Z6510,Z2187,Z2187⟩,⟨(R Z3181 u64 64),Z7491,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R (R u8 (R Z376 u7 7) 8) u40 40),(R (R (R Z4947 u12 12) u48 48) u84 84),(R (R u8 (R Z376 u7 7) 8) u40 40),(R (R u8 (R Z376 u7 7) 8) u40 40)⟩,⟨(R u124 Z1449 124),(R (R Z5745 u32 32) u48 48),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R (R Z2483 u80 80) u108 108),(R (R Z6723 u40 40) u68 68),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,⟨Z3503,Z7618,Z3503,Z3503⟩⟩,⟨⟨Z722,(R (R Z5097 u14 14) u48 48),Z722,Z722⟩,⟨Z1654,Z6056,Z1654,Z1654⟩,⟨(R u113 Z2614 113),(R Z6846 u68 68),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3773,Z7782,Z3773,Z3773⟩⟩,⟨⟨Z1105,(R (R Z5371 u32 32) u84 84),Z1105,Z1105⟩,⟨(R Z1920 u103 103),(R Z6290 u64 64),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2928 113),(R Z7112 u7 7),(R u113 Z2928 113),(R u113 Z2928 113)⟩,(R (R Z4148 u14 14) u32 32)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4561,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1335,(R Z5602 u32 32),Z1335,Z1335⟩,⟨(R Z2237 u108 108),Z6552,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3259,Z7512,Z3259,Z3259⟩⟩,⟨⟨Z495,(R Z4984 u12 12),Z495,Z495⟩,⟨(R u93 Z1488 93),Z5805,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2511 113),(R Z6766 u68 68),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3574,Z7646,Z3574,Z3574⟩⟩,⟨⟨Z927,(R (R Z5133 u14 14) u48 48),Z927,Z927⟩,⟨Z1736,(R Z6128 u7 7),Z1736,Z1736⟩,⟨(R u113 Z2720 113),(R (R Z6873 u64 64) u68 68),(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3852,(R Z7810 u40 40),Z3852,Z3852⟩⟩,⟨⟨Z1140,(R Z5426 u48 48),Z1140,Z1140⟩,⟨Z1963,Z6382,Z1963,Z1963⟩,⟨(R u124 Z2983 124),(R Z7165 u7 7),(R u124 Z2983 124),(R u124 Z2983 124)⟩,(R Z4258 u84 84)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4671,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1368,(R Z5661 u32 32),Z1368,Z1368⟩,⟨(R u109 Z2317 109),(R Z6606 u40 40),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3324,(R Z7541 u40 40),Z3324,Z3324⟩⟩,⟨⟨Z512,(R (R Z5011 u12 12) u32 32),Z512,Z512⟩,⟨(R u93 Z1527 93),(R Z5962 u68 68),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2528 49),(R (R Z6805 u64 64) u68 68),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3641,(R Z7681 u64 64),Z3641,Z3641⟩⟩,⟨⟨(R Z986 u84 84),(R Z5163 u14 14),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1800,(R (R Z6168 u7 7) u64 64),Z1800,Z1800⟩,⟨(R Z2781 u120 120),Z6948,(R Z2781 u120 120),(R Z2781 u120 120)⟩,Z3882⟩,⟨⟨Z1180,Z5464,Z1180,Z1180⟩,⟨(R (R (R u39 (R Z2002 u7 7) 39) u40 40) u47 47),Z6426,(R (R (R u39 (R Z2002 u7 7) 39) u40 40) u47 47),(R (R (R u39 (R Z2002 u7 7) 39) u40 40) u47 47)⟩,⟨(R u124 Z3031 124),Z7314,(R u124 Z3031 124),(R u124 Z3031 124)⟩,Z4322⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4462,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u56 (R u8 Z1211 8) 56),Z5520,(R u56 (R u8 Z1211 8) 56),(R u56 (R u8 Z1211 8) 56)⟩,⟨Z2156,Z6472,Z2156,Z2156⟩,⟨(R u124 (R Z3102 u108 108) 124),(R Z7369 u64 64),(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩,⟨⟨Z298,(R (R Z4911 u12 12) u14 14),Z298,Z298⟩,⟨Z1411,(R Z5718 u32 32),Z1411,Z1411⟩,⟨(R u109 Z2361 109),Z6680,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3462,Z7579,Z3462,Z3462⟩⟩,⟨⟨(R (R Z615 u68 68) u108 108),(R (R Z5075 u14 14) u84 84),(R (R Z615 u68 68) u108 108),(R (R Z615 u68 68) u108 108)⟩,⟨(R u93 Z1590 93),(R Z6010 u68 68),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2586 49),(R Z6829 u68 68),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3729,Z7754,Z3729,Z3729⟩⟩,⟨⟨Z1008,(R Z5340 u84 84),Z1008,Z1008⟩,⟨Z1847,Z6240,Z1847,Z1847⟩,⟨(R u56 Z2841 56),(R (R Z7067 u7 7) u64 64),(R u56 Z2841 56),(R u56 Z2841 56)⟩,(R Z4114 u12 12)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4526 u32 32),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u93 Z1293 93),Z5575,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u44 Z2197 44),Z6518,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z3205,Z7496,Z3205,Z3205⟩⟩,⟨⟨(R u65 Z440 65),(R Z4956 u12 12),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u124 Z1458 124),(R Z5756 u48 48),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R (R Z2487 u80 80) u108 108),(R (R Z6734 u7 7) u68 68),(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,⟨Z3527,Z7623,Z3527,Z3527⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5104 u14 14) u32 32),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1658 u80 80),(R Z6072 u40 40),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨Z2628,(R Z6851 u68 68),Z2628,Z2628⟩,⟨Z3799,Z7787,Z3799,Z3799⟩⟩,⟨⟨Z1119,(R Z5380 u84 84),Z1119,Z1119⟩,⟨Z1943,Z6354,Z1943,Z1943⟩,⟨Z2942,(R (R Z7117 u7 7) u64 64),Z2942,Z2942⟩,(R Z4166 u14 14)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4595,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1344,Z5611,Z1344,Z1344⟩,⟨Z2241,Z6564,Z2241,Z2241⟩,⟨(R u124 Z3291 124),Z7519,(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨Z499,(R Z4992 u12 12),Z499,Z499⟩,⟨(R u93 Z1492 93),(R Z5845 u48 48),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2515 113),(R Z6774 u68 68),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3582,Z7654,Z3582,Z3582⟩⟩,⟨⟨(R Z933 u84 84),(R (R Z5141 u14 14) u32 32),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1751,(R (R Z6138 u7 7) u40 40),Z1751,Z1751⟩,⟨Z2742,(R (R Z6877 u64 64) u68 68),Z2742,Z2742⟩,⟨Z3861,(R Z7841 u64 64),Z3861,Z3861⟩⟩,⟨⟨Z1145,(R Z5443 u32 32),Z1145,Z1145⟩,⟨Z1969,Z6396,Z1969,Z1969⟩,⟨(R u124 Z2987 124),Z7203,(R u124 Z2987 124),(R u124 Z2987 124)⟩,(R (R Z4270 u32 32) u84 84)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4691,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1382,Z5670,Z1382,Z1382⟩,⟨(R u109 Z2321 109),(R Z6614 u40 40),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3331,(R (R Z7545 u40 40) u64 64),Z3331,Z3331⟩⟩,⟨⟨(R Z536 u12 12),(R (R Z5016 u12 12) u48 48),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u93 Z1531 93),(R Z5974 u68 68),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2532 49),(R Z6809 u68 68),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3649,Z7700,Z3649,Z3649⟩⟩,⟨⟨Z992,(R Z5181 u14 14),Z992,Z992⟩,⟨(R Z1813 u103 103),Z6184,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2785,(R Z6974 u40 40),Z2785,Z2785⟩,Z3886⟩,⟨⟨Z1184,Z5472,Z1184,Z1184⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),Z6434,(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,⟨(R u124 Z3035 124),Z7323,(R u124 Z3035 124),(R u124 Z3035 124)⟩,(R Z4352 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4479,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u56 (R u8 Z1220 8) 56),(R Z5533 u32 32),(R u56 (R u8 Z1220 8) 56),(R u56 (R u8 Z1220 8) 56)⟩,⟨Z2172,Z6484,Z2172,Z2172⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7387 u64 64),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R (R Z4916 u12 12) u14 14) u48 48),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R (R Z1437 u12 12) u60 60),(R Z5724 u32 32),(R (R Z1437 u12 12) u60 60),(R (R Z1437 u12 12) u60 60)⟩,⟨(R u109 Z2365 109),Z6690,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3467,Z7585,Z3467,Z3467⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R (R Z5083 u14 14) u48 48) u84 84),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1637,(R Z6018 u68 68),Z1637,Z1637⟩,⟨(R u49 Z2590 49),(R Z6834 u68 68),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3735,Z7761,Z3735,Z3735⟩⟩,⟨⟨(R u29 Z1050 29),(R (R Z5347 u48 48) u84 84),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R (R Z1866 u68 68) u108 108),Z6256,(R (R Z1866 u68 68) u108 108),(R (R Z1866 u68 68) u108 108)⟩,⟨(R (R u56 Z2862 56) u64 64),(R (R Z7087 u7 7) u40 40),(R (R u56 Z2862 56) u64 64),(R (R u56 Z2862 56) u64 64)⟩,(R (R Z4126 u14 14) u84 84)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4534 u32 32) u48 48),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1321,Z5586,Z1321,Z1321⟩,⟨Z2209,(R Z6532 u64 64),Z2209,Z2209⟩,⟨Z3209,Z7502,Z3209,Z3209⟩⟩,⟨⟨Z459,(R Z4969 u12 12),Z459,Z459⟩,⟨(R u29 Z1474 29),Z5778,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u49 Z2494 49),(R (R Z6742 u7 7) u68 68),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3534,Z7633,Z3534,Z3534⟩⟩,⟨⟨Z883,(R (R Z5110 u14 14) u48 48),Z883,Z883⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6092,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u124 Z2668 124),(R (R Z6857 u40 40) u68 68),(R u124 Z2668 124),(R u124 Z2668 124)⟩,⟨Z3827,(R Z7793 u64 64),Z3827,Z3827⟩⟩,⟨⟨Z1125,(R Z5388 u84 84),Z1125,Z1125⟩,⟨Z1949,Z6362,Z1949,Z1949⟩,⟨(R Z2968 u60 60),(R (R Z7129 u7 7) u40 40),(R Z2968 u60 60),(R Z2968 u60 60)⟩,(R (R Z4172 u14 14) u48 48)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4615,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1350,Z5636,Z1350,Z1350⟩,⟨(R (R (R u44 (R Z2267 u12 12) 44) u48 48) u60 60),Z6580,(R (R (R u44 (R Z2267 u12 12) 44) u48 48) u60 60),(R (R (R u44 (R Z2267 u12 12) 44) u48 48) u60 60)⟩,⟨(R u124 Z3297 124),Z7526,(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩,⟨⟨Z504,(R (R Z4997 u12 12) u48 48),Z504,Z504⟩,⟨(R u93 Z1496 93),(R Z5856 u48 48),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2519 113),(R Z6795 u68 68),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3594,(R Z7662 u40 40),Z3594,Z3594⟩⟩,⟨⟨Z959,(R (R Z5147 u14 14) u32 32),Z959,Z959⟩,⟨Z1760,(R Z6150 u7 7),Z1760,Z1760⟩,⟨Z2754,(R (R Z6883 u64 64) u68 68),Z2754,Z2754⟩,⟨Z3874,(R Z7848 u64 64),Z3874,Z3874⟩⟩,⟨⟨Z1155,Z5453,Z1155,Z1155⟩,⟨Z1973,Z6404,Z1973,Z1973⟩,⟨Z2999,Z7278,Z2999,Z2999⟩,(R Z4280 u84 84)⟩⟩,⟨⟨⟨(R u8 Z263 8),(R Z4704 u48 48),(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1388,Z5691,Z1388,Z1388⟩,⟨(R u109 Z2325 109),(R (R Z6626 u40 40) u64 64),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3351,(R Z7556 u64 64),Z3351,Z3351⟩⟩,⟨⟨Z547,(R (R Z5024 u12 12) u48 48),Z547,Z547⟩,⟨(R u93 Z1535 93),(R Z5982 u68 68),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2552 113),(R Z6815 u68 68),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3675,Z7725,Z3675,Z3675⟩⟩,⟨⟨Z996,(R Z5313 u84 84),Z996,Z996⟩,⟨Z1818,Z6196,Z1818,Z1818⟩,⟨(R u56 Z2792 56),Z6988,(R u56 Z2792 56),(R u56 Z2792 56)⟩,(R Z4066 u12 12)⟩,⟨⟨Z1195,Z5493,Z1195,Z1195⟩,⟨(R u45 Z2084 45),Z6444,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u124 Z3080 124),Z7334,(R u124 Z3080 124),(R u124 Z3080 124)⟩,(R Z4378 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4495 u48 48),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R (R Z1252 u72 72) u84 84) u120 120),Z5545,(R (R (R Z1252 u72 72) u84 84) u120 120),(R (R (R Z1252 u72 72) u84 84) u120 120)⟩,⟨(R Z2183 u108 108),Z6496,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7396 u64 64),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u16 (R u8 Z364 8) 16),(R (R (R Z4941 u12 12) u32 32) u84 84),(R u16 (R u8 Z364 8) 16),(R u16 (R u8 Z364 8) 16)⟩,⟨Z1442,(R Z5737 u32 32),Z1442,Z1442⟩,⟨(R (R Z2433 u79 79) u103 103),(R Z6700 u64 64),(R (R Z2433 u79 79) u103 103),(R (R Z2433 u79 79) u103 103)⟩,⟨Z3495,(R Z7596 u64 64),Z3495,Z3495⟩⟩,⟨⟨(R Z718 u80 80),(R Z5092 u14 14),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1645,(R (R Z6026 u64 64) u68 68),Z1645,Z1645⟩,⟨(R u113 Z2604 113),(R (R Z6840 u40 40) u68 68),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3756,(R Z7770 u40 40),Z3756,Z3756⟩⟩,⟨⟨(R u93 Z1082 93),(R (R Z5363 u32 32) u84 84),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1871,Z6274,Z1871,Z1871⟩,⟨(R (R u56 (R Z2866 u40 40) 56) u64 64),(R (R Z7099 u7 7) u40 40),(R (R u56 (R Z2866 u40 40) 56) u64 64),(R (R u56 (R Z2866 u40 40) 56) u64 64)⟩,(R Z4142 u14 14)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4547 u32 32),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1328,Z5596,Z1328,Z1328⟩,⟨Z2232,(R Z6540 u40 40),Z2232,Z2232⟩,⟨(R (R Z3235 u47 47) u64 64),Z7507,(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨Z486,(R (R Z4974 u12 12) u48 48),Z486,Z486⟩,⟨(R u93 Z1484 93),(R Z5797 u48 48),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2507 113),(R Z6758 u68 68),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3540,Z7638,Z3540,Z3540⟩⟩,⟨⟨Z906,(R (R Z5122 u14 14) u48 48),Z906,Z906⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6114 u7 7),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2708 113),(R Z6869 u68 68),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3843,(R Z7804 u40 40),Z3843,Z3843⟩⟩,⟨⟨Z1133,(R (R Z5410 u48 48) u84 84),Z1133,Z1133⟩,⟨Z1957,(R Z6370 u40 40),Z1957,Z1957⟩,⟨(R u124 Z2973 124),(R (R Z7146 u7 7) u40 40),(R u124 Z2973 124),(R u124 Z2973 124)⟩,(R Z4186 u14 14)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4652,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1356,Z5652,Z1356,Z1356⟩,⟨(R u109 Z2313 109),Z6588,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3306,Z7534,Z3306,Z3306⟩⟩,⟨⟨Z508,(R (R Z5003 u12 12) u32 32),Z508,Z508⟩,⟨Z1500,(R Z5954 u68 68),Z1500,Z1500⟩,⟨(R u49 Z2524 49),(R Z6800 u68 68),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3632,(R Z7677 u64 64),Z3632,Z3632⟩⟩,⟨⟨Z982,(R Z5155 u14 14),Z982,Z982⟩,⟨Z1765,(R Z6156 u7 7),Z1765,Z1765⟩,⟨Z2777,Z6920,Z2777,Z2777⟩,Z3878⟩,⟨⟨(R Z1173 u7 7),(R Z5458 u32 32),(R Z1173 u7 7),(R Z1173 u7 7)⟩,⟨(R u39 Z1989 39),Z6412,(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R u124 Z3026 124),Z7307,(R u124 Z3026 124),(R u124 Z3026 124)⟩,(R (R Z4293 u48 48) u84 84)⟩⟩,⟨⟨⟨Z290,Z4731,Z290,Z290⟩,⟨Z1395,(R Z5701 u48 48),Z1395,Z1395⟩,⟨(R u45 Z2334 45),Z6660,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3359,Z7567,Z3359,Z3359⟩⟩,⟨⟨(R Z561 u79 79),(R (R Z5042 u12 12) u48 48),(R Z561 u79 79),(R Z561 u79 79)⟩,⟨(R u29 (R u15 Z1565 15) 29),(R Z5990 u68 68),(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨(R u113 Z2556 113),(R Z6819 u68 68),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3682,Z7735,Z3682,Z3682⟩⟩,⟨⟨Z1000,(R Z5320 u84 84),Z1000,Z1000⟩,⟨(R u44 Z1826 44),Z6210,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u39 Z2807 39),Z7029,(R u39 Z2807 39),(R u39 Z2807 39)⟩,(R Z4082 u12 12)⟩,⟨⟨Z1199,(R Z5502 u48 48),Z1199,Z1199⟩,⟨(R u109 Z2121 109),Z6452,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u124 Z3087 124),Z7351,(R u124 Z3087 124),(R u124 Z3087 124)⟩,Z4418⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4450 u48 48),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u56 Z1205 56),Z5514,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R u44 Z2150 44),(R Z6462 u40 40),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u124 (R Z3099 u108 108) 124),Z7364,(R u124 (R Z3099 u108 108) 124),(R u124 (R Z3099 u108 108) 124)⟩⟩,⟨⟨(R Z295 u72 72),(R (R Z4908 u12 12) u14 14),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1408,(R (R Z5712 u32 32) u48 48),Z1408,Z1408⟩,⟨(R u109 Z2358 109),(R Z6672 u64 64),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3427,Z7576,Z3427,Z3427⟩⟩,⟨⟨(R (R Z612 u68 68) u80 80),(R Z5056 u12 12),(R (R Z612 u68 68) u80 80),(R (R Z612 u68 68) u80 80)⟩,⟨(R u93 Z1580 93),(R (R Z6000 u40 40) u68 68),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2577 49),(R Z6826 u68 68),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3719,(R Z7742 u40 40),Z3719,Z3719⟩⟩,⟨⟨Z1005,(R Z5331 u84 84),Z1005,Z1005⟩,⟨Z1834,Z6220,Z1834,Z1834⟩,⟨(R (R Z2836 u103 103) u120 120),(R Z7059 u7 7),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩,(R (R Z4102 u12 12) u48 48)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4516 u32 32),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u93 Z1286 93),(R Z5567 u48 48),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2188 u108 108),Z6512,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R Z3182 u64 64),Z7492,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4951 u12 12) u84 84),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1451,(R (R Z5746 u32 32) u48 48),Z1451,Z1451⟩,⟨(R (R Z2484 u80 80) u108 108),(R Z6725 u68 68),(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,⟨Z3505,Z7620,Z3505,Z3505⟩⟩,⟨⟨(R (R u15 (R (R Z750 u7 7) u13 13) 15) u47 47),(R Z5100 u14 14),(R (R u15 (R (R Z750 u7 7) u13 13) 15) u47 47),(R (R u15 (R (R Z750 u7 7) u13 13) 15) u47 47)⟩,⟨(R Z1655 u80 80),Z6060,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2615 113),(R (R Z6847 u64 64) u68 68),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3793,Z7783,Z3793,Z3793⟩⟩,⟨⟨Z1114,(R (R Z5372 u32 32) u84 84),Z1114,Z1114⟩,⟨Z1924,(R Z6292 u64 64),Z1924,Z1924⟩,⟨(R u113 Z2933 113),(R Z7113 u7 7),(R u113 Z2933 113),(R u113 Z2933 113)⟩,(R Z4150 u14 14)⟩⟩,⟨⟨⟨Z88,Z4564,Z88,Z88⟩,⟨Z1341,(R (R Z5603 u32 32) u48 48),Z1341,Z1341⟩,⟨(R Z2238 u108 108),Z6554,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3260,(R Z7514 u40 40),Z3260,Z3260⟩⟩,⟨⟨Z496,(R Z4985 u12 12),Z496,Z496⟩,⟨(R u93 Z1489 93),(R Z5809 u48 48),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2512 113),(R Z6767 u68 68),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3575,Z7649,Z3575,Z3575⟩⟩,⟨⟨(R Z930 u84 84),(R Z5136 u14 14),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1737,(R Z6130 u7 7),Z1737,Z1737⟩,⟨Z2731,(R Z6874 u68 68),Z2731,Z2731⟩,⟨Z3855,(R (R Z7811 u40 40) u64 64),Z3855,Z3855⟩⟩,⟨⟨Z1142,(R Z5432 u32 32),Z1142,Z1142⟩,⟨Z1965,Z6386,Z1965,Z1965⟩,⟨(R u124 Z2984 124),(R (R Z7166 u7 7) u64 64),(R u124 Z2984 124),(R u124 Z2984 124)⟩,(R Z4260 u84 84)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4672,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1369,(R Z5662 u32 32),Z1369,Z1369⟩,⟨(R u109 Z2318 109),(R Z6608 u40 40),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3325,(R Z7542 u40 40),Z3325,Z3325⟩⟩,⟨⟨(R u15 Z525 15),(R Z5012 u12 12),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u93 Z1528 93),(R Z5964 u68 68),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2529 49),(R Z6806 u68 68),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3642,Z7682,Z3642,Z3642⟩⟩,⟨⟨Z988,(R (R Z5173 u14 14) u48 48),Z988,Z988⟩,⟨Z1801,Z6170,Z1801,Z1801⟩,⟨(R Z2782 u120 120),(R Z6951 u40 40),(R Z2782 u120 120),(R Z2782 u120 120)⟩,Z3883⟩,⟨⟨Z1181,Z5466,Z1181,Z1181⟩,⟨Z2067,Z6428,Z2067,Z2067⟩,⟨(R u124 Z3032 124),Z7318,(R u124 Z3032 124),(R u124 Z3032 124)⟩,(R Z4326 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4466,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u8 Z1213 8),Z5522,(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨Z2161,Z6474,Z2161,Z2161⟩,⟨(R u124 (R Z3103 u108 108) 124),(R (R Z7376 u40 40) u64 64),(R u124 (R Z3103 u108 108) 124),(R u124 (R Z3103 u108 108) 124)⟩⟩,⟨⟨(R Z299 u72 72),(R (R Z4912 u12 12) u14 14),(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1412,(R Z5719 u32 32),Z1412,Z1412⟩,⟨(R u109 Z2362 109),Z6682,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3463,(R Z7580 u40 40),Z3463,Z3463⟩⟩,⟨⟨(R (R (R Z616 u68 68) u80 80) u108 108),(R (R (R Z5077 u14 14) u32 32) u84 84),(R (R (R Z616 u68 68) u80 80) u108 108),(R (R (R Z616 u68 68) u80 80) u108 108)⟩,⟨(R u93 Z1592 93),(R Z6012 u68 68),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2587 49),(R Z6830 u68 68),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3730,Z7755,Z3730,Z3730⟩⟩,⟨⟨Z1009,(R Z5342 u84 84),Z1009,Z1009⟩,⟨Z1850,Z6248,Z1850,Z1850⟩,⟨(R u56 Z2844 56),(R Z7082 u7 7),(R u56 Z2844 56),(R u56 Z2844 56)⟩,(R Z4115 u12 12)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4527 u32 32),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1304,Z5576,Z1304,Z1304⟩,⟨(R u44 Z2198 44),Z6520,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3206,Z7498,Z3206,Z3206⟩⟩,⟨⟨(R u65 Z441 65),(R Z4960 u12 12),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u29 Z1468 29),Z5768,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u49 Z2490 49),(R (R Z6735 u7 7) u68 68),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3528,Z7624,Z3528,Z3528⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5105 u14 14),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6080,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u56 Z2647 56),(R Z6852 u68 68),(R u56 Z2647 56),(R u56 Z2647 56)⟩,⟨Z3800,Z7788,Z3800,Z3800⟩⟩,⟨⟨Z1121,(R Z5381 u84 84),Z1121,Z1121⟩,⟨(R Z1945 u40 40),Z6356,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2946,(R (R Z7120 u7 7) u40 40),Z2946,Z2946⟩,(R Z4167 u14 14)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4599,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1347,(R Z5620 u48 48),Z1347,Z1347⟩,⟨(R u44 Z2244 44),(R Z6568 u64 64),(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z3293,(R Z7521 u64 64),Z3293,Z3293⟩⟩,⟨⟨Z500,(R Z4993 u12 12),Z500,Z500⟩,⟨(R u93 Z1493 93),(R Z5846 u48 48),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2516 113),(R (R Z6778 u64 64) u68 68),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3585,Z7658,Z3585,Z3585⟩⟩,⟨⟨Z934,(R (R Z5142 u14 14) u32 32),Z934,Z934⟩,⟨Z1755,(R (R Z6139 u7 7) u40 40),Z1755,Z1755⟩,⟨(R u56 Z2748 56),(R Z6879 u68 68),(R u56 Z2748 56),(R u56 Z2748 56)⟩,⟨Z3866,(R Z7842 u64 64),Z3866,Z3866⟩⟩,⟨⟨Z1146,Z5444,Z1146,Z1146⟩,⟨Z1970,(R Z6398 u64 64),Z1970,Z1970⟩,⟨(R u124 Z2988 124),(R Z7207 u40 40),(R u124 Z2988 124),(R u124 Z2988 124)⟩,(R (R Z4272 u32 32) u84 84)⟩⟩,⟨⟨⟨Z244,Z4692,Z244,Z244⟩,⟨Z1383,(R Z5675 u48 48),Z1383,Z1383⟩,⟨(R u109 Z2322 109),(R Z6616 u40 40),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3333,Z7552,Z3333,Z3333⟩⟩,⟨⟨Z541,(R Z5019 u12 12),Z541,Z541⟩,⟨(R u93 Z1532 93),(R Z5976 u68 68),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2549 113),(R (R Z6810 u40 40) u68 68),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3651,Z7703,Z3651,Z3651⟩⟩,⟨⟨Z993,(R Z5182 u14 14),Z993,Z993⟩,⟨(R Z1814 u103 103),Z6186,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R Z2786 u120 120),Z6977,(R Z2786 u120 120),(R Z2786 u120 120)⟩,(R (R Z4050 u12 12) u14 14)⟩,⟨⟨Z1192,Z5474,Z1192,Z1192⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),Z6436,(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,⟨Z3044,Z7326,Z3044,Z3044⟩,Z4366⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4490,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1229,(R (R Z5537 u32 32) u48 48),Z1229,Z1229⟩,⟨Z2179,Z6488,Z2179,Z2179⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7390,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u103 103),(R (R Z4919 u12 12) u14 14),(R (R (R Z350 u72 72) u79 79) u103 103),(R (R (R Z350 u72 72) u79 79) u103 103)⟩,⟨(R (R (R Z1438 u12 12) u32 32) u60 60),(R Z5732 u32 32),(R (R (R Z1438 u12 12) u32 32) u60 60),(R (R (R Z1438 u12 12) u32 32) u60 60)⟩,⟨(R u109 Z2409 109),Z6692,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3488,(R Z7587 u64 64),Z3488,Z3488⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z5088 u14 14),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1639,(R Z6020 u68 68),Z1639,Z1639⟩,⟨(R u49 Z2591 49),(R Z6836 u68 68),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3738,(R Z7762 u64 64),Z3738,Z3738⟩⟩,⟨⟨(R u93 Z1070 93),(R Z5353 u84 84),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R (R Z1868 u68 68) u108 108),Z6260,(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,⟨(R u56 (R Z2863 u40 40) 56),(R Z7089 u7 7),(R u56 (R Z2863 u40 40) 56),(R u56 (R Z2863 u40 40) 56)⟩,(R Z4130 u14 14)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4535 u32 32) u48 48),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1322,(R Z5587 u32 32),Z1322,Z1322⟩,⟨(R Z2215 u47 47),Z6534,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨Z3211,Z7503,Z3211,Z3211⟩⟩,⟨⟨Z469,(R Z4970 u12 12),Z469,Z469⟩,⟨(R u29 Z1477 29),(R Z5781 u48 48),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u49 Z2496 49),(R (R Z6743 u7 7) u68 68),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3536,Z7634,Z3536,Z3536⟩⟩,⟨⟨Z894,(R Z5113 u14 14),Z894,Z894⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6100 u64 64),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z2677 u84 84) u120 120),(R (R Z6858 u40 40) u68 68),(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩,⟨Z3829,Z7794,Z3829,Z3829⟩⟩,⟨⟨Z1127,(R (R Z5398 u48 48) u84 84),Z1127,Z1127⟩,⟨(R Z1950 u40 40),Z6364,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R Z2969 u60 60),(R Z7133 u7 7),(R Z2969 u60 60),(R Z2969 u60 60)⟩,(R Z4182 u14 14)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4616,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1353,Z5637,Z1353,Z1353⟩,⟨(R (R (R u44 (R Z2268 u12 12) 44) u48 48) u60 60),Z6582,(R (R (R u44 (R Z2268 u12 12) 44) u48 48) u60 60),(R (R (R u44 (R Z2268 u12 12) 44) u48 48) u60 60)⟩,⟨Z3300,(R Z7530 u64 64),Z3300,Z3300⟩⟩,⟨⟨Z505,(R Z5000 u12 12),Z505,Z505⟩,⟨(R u93 Z1497 93),Z5862,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2521 113),(R Z6796 u68 68),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3596,(R Z7663 u40 40),Z3596,Z3596⟩⟩,⟨⟨Z960,(R Z5148 u14 14),Z960,Z960⟩,⟨Z1761,(R Z6152 u7 7),Z1761,Z1761⟩,⟨Z2768,(R Z6896 u7 7),Z2768,Z2768⟩,⟨Z3875,(R Z7850 u64 64),Z3875,Z3875⟩⟩,⟨⟨(R Z1169 u7 7),(R Z5454 u32 32),(R Z1169 u7 7),(R Z1169 u7 7)⟩,⟨Z1974,Z6406,Z1974,Z1974⟩,⟨Z3011,(R Z7282 u64 64),Z3011,Z3011⟩,(R Z4288 u84 84)⟩⟩,⟨⟨⟨Z281,(R Z4706 u48 48),Z281,Z281⟩,⟨Z1391,Z5692,Z1391,Z1391⟩,⟨(R u109 Z2326 109),(R (R Z6628 u40 40) u64 64),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3352,Z7558,Z3352,Z3352⟩⟩,⟨⟨Z548,(R Z5028 u12 12),Z548,Z548⟩,⟨(R u93 Z1536 93),(R Z5984 u68 68),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2553 113),(R Z6816 u68 68),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3677,(R Z7726 u64 64),Z3677,Z3677⟩⟩,⟨⟨Z997,(R Z5314 u84 84),Z997,Z997⟩,⟨(R u44 Z1820 44),Z6200,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u56 (R u39 Z2795 39) 56),Z7007,(R u56 (R u39 Z2795 39) 56),(R u56 (R u39 Z2795 39) 56)⟩,(R Z4070 u12 12)⟩,⟨⟨Z1196,(R Z5494 u48 48),Z1196,Z1196⟩,⟨(R u109 Z2110 109),(R Z6446 u64 64),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u124 Z3082 124),(R Z7335 u40 40),(R u124 Z3082 124),(R u124 Z3082 124)⟩,(R Z4402 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4507,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R (R Z1253 u72 72) u84 84) u120 120),(R Z5546 u48 48),(R (R (R Z1253 u72 72) u84 84) u120 120),(R (R (R Z1253 u72 72) u84 84) u120 120)⟩,⟨(R Z2184 u108 108),Z6500,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3158,(R Z7397 u64 64),Z3158,Z3158⟩⟩,⟨⟨(R u8 Z365 8),(R (R Z4942 u12 12) u84 84),(R u8 Z365 8),(R u8 Z365 8)⟩,⟨(R u124 Z1443 124),(R (R Z5738 u32 32) u48 48),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨Z2469,(R Z6708 u64 64),Z2469,Z2469⟩,⟨Z3496,Z7599,Z3496,Z3496⟩⟩,⟨⟨(R Z719 u80 80),(R Z5093 u14 14),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1647,(R (R Z6028 u64 64) u68 68),Z1647,Z1647⟩,⟨(R u113 Z2605 113),(R Z6842 u68 68),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3763,(R Z7771 u40 40),Z3763,Z3763⟩⟩,⟨⟨(R u93 Z1083 93),(R (R Z5364 u32 32) u84 84),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u45 (R u39 Z1873 39) 45),Z6276,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u49 Z2895 49),(R Z7101 u7 7),(R u49 Z2895 49),(R u49 Z2895 49)⟩,(R Z4143 u14 14)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4550 u32 32),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1330,Z5597,Z1330,Z1330⟩,⟨Z2233,Z6546,Z2233,Z2233⟩,⟨(R Z3237 u47 47),Z7509,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨Z488,(R Z4978 u12 12),Z488,Z488⟩,⟨(R u93 Z1485 93),Z5800,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2508 113),(R Z6759 u68 68),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3542,Z7640,Z3542,Z3542⟩⟩,⟨⟨Z907,(R (R Z5127 u14 14) u32 32),Z907,Z907⟩,⟨Z1712,(R Z6118 u7 7),Z1712,Z1712⟩,⟨(R u113 Z2713 113),(R Z6870 u68 68),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3847,(R (R Z7807 u40 40) u64 64),Z3847,Z3847⟩⟩,⟨⟨Z1134,(R (R Z5411 u48 48) u84 84),Z1134,Z1134⟩,⟨Z1960,(R Z6372 u40 40),Z1960,Z1960⟩,⟨(R u124 Z2975 124),(R (R Z7148 u7 7) u40 40),(R u124 Z2975 124),(R u124 Z2975 124)⟩,(R Z4187 u14 14)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4655 u48 48),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1357,(R Z5653 u32 32),Z1357,Z1357⟩,⟨(R u109 Z2314 109),Z6592,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u124 Z3309 124),Z7537,(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩,⟨⟨Z509,(R (R Z5006 u12 12) u32 32),Z509,Z509⟩,⟨(R u29 Z1505 29),(R Z5956 u68 68),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2525 49),(R Z6801 u68 68),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3633,Z7678,Z3633,Z3633⟩⟩,⟨⟨(R Z983 u84 84),(R Z5156 u14 14),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u39 Z1770 39),(R Z6158 u7 7),(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨Z2778,Z6928,Z2778,Z2778⟩,Z3879⟩,⟨⟨Z1175,(R (R Z5459 u32 32) u48 48),Z1175,Z1175⟩,⟨(R (R (R u39 Z1998 39) u40 40) u47 47),Z6416,(R (R (R u39 Z1998 39) u40 40) u47 47),(R (R (R u39 Z1998 39) u40 40) u47 47)⟩,⟨(R u124 Z3028 124),Z7308,(R u124 Z3028 124),(R u124 Z3028 124)⟩,(R (R Z4294 u48 48) u84 84)⟩⟩,⟨⟨⟨Z291,Z4732,Z291,Z291⟩,⟨Z1396,Z5707,Z1396,Z1396⟩,⟨(R u45 Z2335 45),Z6662,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3395,Z7568,Z3395,Z3395⟩⟩,⟨⟨Z562,(R Z5045 u12 12),Z562,Z562⟩,⟨(R u29 Z1566 29),(R Z5992 u68 68),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2557 113),(R Z6820 u68 68),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3684,Z7736,Z3684,Z3684⟩⟩,⟨⟨Z1001,(R (R Z5322 u48 48) u84 84),Z1001,Z1001⟩,⟨(R u44 Z1827 44),Z6212,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2828,(R Z7030 u64 64),Z2828,Z2828⟩,(R Z4084 u12 12)⟩,⟨⟨Z1200,Z5508,Z1200,Z1200⟩,⟨(R u109 Z2122 109),Z6454,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u124 Z3089 124),Z7353,(R u124 Z3089 124),(R u124 Z3089 124)⟩,Z4420⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26652 ok26652)
