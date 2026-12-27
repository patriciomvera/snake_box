import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1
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
private def s19164 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 17046683688) (lf 57349) (lf 57349)) (node (lf 6936804533563976614036) (lf 137999715794980) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14832804045) (lf 107759119499332) (lf 14832804045) (lf 14832804045)) (lf 3178841)) (node (node (lf 13490004101) (lf 16644423726) (lf 13490004101) (lf 13490004101)) (node (lf 499765) (lf 9002758780282980319240) (lf 499765) (lf 499765)) (lf 1621353597059760200) (lf 116559171977232)) (node (node (lf 47832447049751) (lf 136353132675136) (lf 47832447049751) (lf 47832447049751)) (node (lf 118210990497927) (lf 828743699054903316) (lf 118210990497927) (lf 118210990497927)) (lf 140204310323383) (lf 4295294992)) (node (node (lf 31338833158153) (lf 9371909876321398472788) (lf 31338833158153) (lf 31338833158153)) (node (lf 14430134419) (lf 135247849914390) (lf 14430134419) (lf 14430134419)) (lf 3457297) (lf 136350045372446))) (node (node (node (lf 7158066364012550996100) (lf 1116991675177533484) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 105015777091751) (lf 138001058168888) (lf 105015777091751) (lf 105015777091751)) (node (lf 6510338129) (lf 1108019656671527020) (lf 6510338129) (lf 6510338129)) (lf 3195235)) (node (node (lf 5167751181) (lf 12080119860) (lf 5167751181) (lf 5167751181)) (node (lf 4228243487) (lf 1107960283043561480) (lf 4228243487) (lf 4228243487)) (lf 1648378493627318318) (lf 1144009973803499566)) (node (node (lf 1288081174635470870) (lf 9298077857433082495048) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 57729259986953) (lf 747678907372978196) (lf 57729259986953) (lf 57729259986953)) (lf 1040507) (lf 819750793317302288)) (node (node (lf 59926403964941) (lf 85221278613512) (lf 59926403964941) (lf 59926403964941)) (node (lf 9003002017000365523092) (lf 882795694166409252) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3178789) (lf 9371954882630858309662))) (node (node (node (lf 13221601413) (lf 116559775957036) (lf 13221601413) (lf 13221601413)) (node (lf 1405158271937314856) (lf 10402725968) (lf 1405158271937314856) (lf 1405158271937314856)) (lf 1990891) (lf 3342701)) (node (node (lf 783713206178758790) (lf 139650057355316) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 581699) (lf 891789699013197836) (lf 581699) (lf 581699)) (lf 139104933028053) (lf 548928)) (node (node (lf 88253503491431971867082756) (lf 1144050658216755272) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1663051) (lf 81370840432660) (lf 1663051) (lf 1663051)) (lf 2089213) (lf 109955995140112)) (node (node (lf 11745452175) (lf 137998105411596) (lf 11745452175) (lf 11745452175)) (node (lf 135254830145734) (lf 828753597881057318) (lf 135254830145734) (lf 135254830145734)) (lf 3408175) (lf 1135006070465789992))) (node (node (node (lf 79187223900077411688054791) (lf 100067235512366) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 1564843) (lf 630578719991365640) (lf 1564843) (lf 1564843)) (lf 134155788124324) (lf 3473789)) (node (node (lf 1220629) (lf 117659958689846) (lf 1220629) (lf 1220629)) (node (lf 117111478853765) (lf 747675610448707598) (lf 117111478853765) (lf 117111478853765)) (lf 69826975260727) (lf 963886874261880867)) (node (node (lf 88859811120682653817520134) (lf 123159530176596) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 990904631520952460) (lf 91266713174038) (lf 990904631520952460) (lf 990904631520952460)) (lf 3293443) (lf 14227767312)) (node (node (lf 64324987412501) (lf 137999715434518) (lf 64324987412501) (lf 64324987412501)) (node (lf 1728715) (lf 882806689282687032) (lf 1728715) (lf 1728715)) (lf 3178821) (lf 918844280247222312)))) (node (node (node (node (lf 548875) (lf 1008923970718318632) (lf 548875) (lf 548875)) (node (lf 9002857884217955877012) (lf 1130537657895387172) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1826911) (lf 108858631127110) (lf 1826911) (lf 1826911)) (lf 3342681)) (node (node (lf 2885787659) (lf 1117009267498057774) (lf 2885787659) (lf 2885787659)) (node (lf 1024061) (lf 7305793433487435923464) (lf 1024061) (lf 1024061)) (lf 1621353596925313064) (lf 10603749406)) (node (node (lf 1220745) (lf 15033172032) (lf 1220745) (lf 1220745)) (node (lf 963880284776317062) (lf 81370839957524) (lf 963880284776317062) (lf 963880284776317062)) (lf 9372063017957968363702) (lf 116553870016528)) (node (node (lf 10920724715757726105608) (lf 1144050659156279382) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 5704818709) (lf 7305658340891777351716) (lf 5704818709) (lf 5704818709)) (lf 3277077) (lf 9371729702649489375262))) (node (node (node (lf 2483101701) (lf 918828887084367916) (lf 2483101701) (lf 2483101701)) (node (lf 855785096552530086) (lf 1130538758749208632) (lf 855785096552530086) (lf 855785096552530086)) (lf 942181) (lf 3342691)) (node (node (lf 94567463469188) (lf 1144013269854847028) (lf 94567463469188) (lf 94567463469188)) (node (lf 12819292319) (lf 666609718046916620) (lf 12819292319) (lf 12819292319)) (lf 16577880275) (lf 12080930868)) (node (node (lf 1843359) (lf 123158724870216) (lf 1843359) (lf 1843359)) (node (lf 4899512329) (lf 7305739396888977145876) (lf 4899512329) (lf 4899512329)) (lf 2056427) (lf 1135002771930857488)) (node (node (lf 11611234469) (lf 137997836976136) (lf 11611234469) (lf 11611234469)) (node (lf 5839151127) (lf 9002902910864219226148) (lf 5839151127) (lf 5839151127)) (lf 3326245) (lf 1008900880973791272))) (node (node (node (lf 7231862348606289805445) (lf 138550008840236) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 16711622837) (lf 138005084799056) (lf 16711622837) (lf 16711622837)) (lf 7315726437) (lf 3178869)) (node (node (lf 95668115988614) (lf 1117015864970575924) (lf 95668115988614) (lf 95668115988614)) (node (lf 1630403) (lf 6789068429939049660430) (lf 1630403) (lf 1630403)) (lf 136905641074869) (lf 963882476215304227)) (node (node (lf 99517413499013) (lf 16644669516) (lf 99517413499013) (lf 99517413499013)) (node (lf 15772246155) (lf 1098959680724336660) (lf 15772246155) (lf 15772246155)) (lf 2072825) (lf 16643522576)) (node (node (lf 855780147877691534) (lf 1130511268139532302) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1549291054145634376) (lf 882796793812254758) (lf 1549291054145634376) (lf 1549291054145634376)) (lf 3211577) (lf 954863182198259752))) (node (node (node (lf 11208351879) (lf 1144009971319963694) (lf 11208351879) (lf 11208351879)) (node (lf 1466523) (lf 6789041405042750504968) (lf 1466523) (lf 1466523)) (lf 7047274567) (lf 3383707)) (node (node (lf 5704687637) (lf 1117009268034928694) (lf 5704687637) (lf 5704687637)) (node (lf 125908377182341) (lf 9076626824669780443150) (lf 125908377182341) (lf 125908377182341)) (lf 13798700558169410289718) (lf 136353804476502)) (node (node (lf 127005338427527) (lf 123159664394326) (lf 127005338427527) (lf 127005338427527)) (node (lf 120960037978252) (lf 1098979471933243414) (lf 120960037978252) (lf 120960037978252)) (lf 3482023) (lf 16912449552)) (node (node (lf 64324987297813) (lf 138001997414422) (lf 64324987297813) (lf 64324987297813)) (node (lf 9224371956932425629850) (lf 891813888537444408) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3293509) (lf 136352864206888)))) (node (node (node (node (lf 1204357) (lf 138555109113896) (lf 1204357) (lf 1204357)) (node (lf 65424767508519) (lf 1130512369261789222) (lf 65424767508519) (lf 65424767508519)) (node (lf 8523604055) (lf 1107994367903989830) (lf 8523604055) (lf 8523604055)) (lf 3539291)) (node (node (lf 13624270987) (lf 9371954891426951331886) (lf 13624270987) (lf 13624270987)) (node (lf 138551150149804) (lf 891787499989942280) (lf 138551150149804) (lf 138551150149804)) (lf 7315742763) (lf 1134996726899245086)) (node (node (lf 12349243528) (lf 136353669611584) (lf 12349243528) (lf 12349243528)) (node (lf 1646665) (lf 7231862348601457147924) (lf 1646665) (lf 1646665)) (lf 9372058511608756486326) (lf 783720896249823248)) (node (node (lf 11745468587) (lf 1130480481410842632) (lf 11745468587) (lf 11745468587)) (node (lf 117112149942421) (lf 9002758795676143108132) (lf 117112149942421) (lf 117112149942421)) (lf 3293463) (lf 9371765731446508404766))) (node (node (node (lf 2483200005) (lf 1144008871808335916) (lf 2483200005) (lf 2483200005)) (node (lf 1107989974287311014) (lf 138001863508036) (lf 1107989974287311014) (lf 1107989974287311014)) (lf 106994141370981130044981282) (lf 3260777)) (node (node (lf 112161729912964) (lf 9298059832039456702516) (lf 112161729912964) (lf 112161729912964)) (node (lf 17114325151) (lf 738667310071709708) (lf 17114325151) (lf 17114325151)) (lf 68727329415221) (lf 1135006073083625524)) (node (node (lf 319523) (lf 1117009269242888264) (lf 319523) (lf 319523)) (node (lf 57729796874249) (lf 828743702679060500) (lf 57729796874249) (lf 57729796874249)) (lf 16980549821) (lf 1144013269854748688)) (node (node (lf 846771849111306380) (lf 1130484879725854732) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 65426781003799) (lf 1098968476817162276) (lf 65426781003799) (lf 65426781003799)) (lf 3309863) (lf 11677319208))) (node (node (node (lf 2617319431) (lf 9371954890327439704108) (lf 2617319431) (lf 2617319431)) (node (lf 417835) (lf 138005084799080) (lf 417835) (lf 417835)) (lf 7852630117) (lf 3252619)) (node (node (lf 44531361882121) (lf 12214337590) (lf 44531361882121) (lf 44531361882121)) (node (lf 97926681115943860034904130) (lf 828740400520019982) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (lf 9298276040563618513108) (lf 15033720928)) (node (node (lf 1026919682631049378) (lf 1117009269511323724) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 59928820162629) (lf 891802890870751254) (lf 59928820162629) (lf 59928820162629)) (lf 139654890193120) (lf 136352864206864)) (node (node (lf 3691421747) (lf 1130493676355878932) (lf 3691421747) (lf 3691421747)) (node (lf 12765696389844770111562) (lf 91266445082662) (lf 12765696389844770111562) (lf 12765696389844770111562)) (lf 3350935) (lf 1144014369366392872))) (node (node (node (lf 1122313) (lf 9371846805035894243374) (lf 1122313) (lf 1122313)) (node (lf 2056347) (lf 738665111048454152) (lf 2056347) (lf 2056347)) (lf 7449927719) (lf 98966985793588)) (node (node (lf 12147925125) (lf 1135043457754038326) (lf 12147925125) (lf 12147925125)) (node (lf 8412670170696942895236) (lf 891790796914212878) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 140204444672183) (lf 138555109433468)) (node (node (lf 1035927981061849222) (lf 16644833376) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 53331750363153) (lf 107759522054166) (lf 53331750363153) (lf 53331750363153)) (lf 3490055) (lf 1144030862041055248)) (node (node (lf 134702322573477) (lf 138005084798998) (lf 134702322573477) (lf 134702322573477)) (node (lf 794717) (lf 101162318168120) (lf 794717) (lf 794717)) (lf 3227975) (lf 136353132675112)))) (node (node (node (node (lf 1204359) (lf 9371729710346070769708) (lf 1204359) (lf 1204359)) (node (lf 93696104730989123407855654) (lf 1130537658029604902) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 17114587351) (lf 135247849914448) (lf 17114587351) (lf 17114587351)) (lf 3490145)) (node (node (lf 1140957189) (lf 7822239241346715402292) (lf 1140957189) (lf 1140957189)) (node (lf 8523358271) (lf 1107960283043332104) (lf 8523358271) (lf 8523358271)) (lf 13429720636300764741676) (lf 11544059948)) (node (node (lf 6241296397) (lf 1144052852273938496) (lf 6241296397) (lf 6241296397)) (node (lf 57729796874311) (lf 738671709997269012) (lf 57729796874311) (lf 57729796874311)) (lf 16712114361) (lf 954857684640038928)) (node (node (lf 15772016811) (lf 1130494775062216712) (lf 15772016811) (lf 15772016811)) (node (lf 1098999269653364932) (lf 828752498369429540) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 3473693) (lf 116558836432926))) (node (node (node (lf 11074084997) (lf 112161729380396) (lf 11074084997) (lf 11074084997)) (node (lf 31339772813353) (lf 138001997725766) (lf 31339772813353) (lf 31339772813353)) (lf 1876131) (lf 3195245)) (node (node (lf 25840603766799) (lf 116560312827956) (lf 25840603766799) (lf 25840603766799)) (node (lf 175926223028284) (lf 828739302619283468) (lf 175926223028284) (lf 175926223028284)) (lf 136905641320661) (lf 136351656992822)) (node (node (lf 1368227) (lf 1117010368754532424) (lf 1368227) (lf 1368227)) (node (lf 110514207752328) (lf 882786898073387028) (lf 110514207752328) (lf 110514207752328)) (lf 14093884496544902398014) (lf 954863182198259728)) (node (node (lf 61026049777679) (lf 1130511268005314572) (lf 61026049777679) (lf 61026049777679)) (node (lf 1108007568553951430) (lf 1107975676206350372) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3244331) (lf 900818886352863272))) (node (node (node (lf 4764852231) (lf 98967723868206) (lf 4764852231) (lf 4764852231)) (node (lf 1548459) (lf 135250333057132) (lf 1548459) (lf 1548459)) (lf 6778560549) (lf 3219847)) (node (node (lf 1204243) (lf 1117002670965063734) (lf 1204243) (lf 1204243)) (node (lf 117111747322053) (lf 7231862345302922264590) (lf 117111747322053) (lf 117111747322053)) (lf 9298262528114529304756) (lf 16912769148)) (node (node (lf 30239724216359) (lf 9298167931624653324364) (lf 30239724216359) (lf 30239724216359)) (node (lf 100344827939109294114947084) (lf 828753594659684374) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 3219847) (lf 954875276826345488)) (node (node (lf 12282388627) (lf 137998642249748) (lf 12282388627) (lf 12282388627)) (node (lf 2056413) (lf 1098969576328986662) (lf 2056413) (lf 2056413)) (lf 3473729) (lf 123151745286184))) (node (node (node (lf 9740205152082650513412) (lf 9298077843139431333934) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 4362575917) (lf 6789149491433807593480) (lf 4362575917) (lf 4362575917)) (lf 16577781959) (lf 94560953065488)) (node (node (lf 954862087049461892) (lf 136352864206912) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12027736550504451858498) (lf 1098956382189453326) (lf 12027736550504451858498) (lf 12027736550504451858498)) (lf 140204310421719) (lf 10603446288)) (node (node (lf 57727112241189) (lf 17047683198) (lf 57727112241189) (lf 57727112241189)) (node (lf 5839151123) (lf 1098987168514752534) (lf 5839151123) (lf 5839151123)) (lf 3326217) (lf 139654620758032)) (node (node (lf 101716973625493) (lf 1130511269615927332) (lf 101716973625493) (lf 101716973625493)) (node (lf 761933) (lf 1107986671322628152) (lf 761933) (lf 761933)) (lf 3162443) (lf 14362001448))))) (node (node (node (node (node (lf 90117) (lf 136353669611560) (lf 90117) (lf 90117)) (node (lf 9002857885867424759972) (lf 137999715991588) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16980353237) (lf 1098986069003206724) (lf 16980353237) (lf 16980353237)) (lf 3211609)) (node (node (lf 109960357789828) (lf 138550143057966) (lf 109960357789828) (lf 109960357789828)) (node (lf 8389107765) (lf 828737103596027912) (lf 8389107765) (lf 8389107765)) (lf 13282128667113555558440) (lf 16644333584)) (node (node (lf 10256777031044682629126) (lf 1144026463994478656) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 127007083520135) (lf 882786895388655636) (lf 127007083520135) (lf 127007083520135)) (lf 140204310192311) (lf 109955994943504)) (node (node (lf 57728185999397) (lf 1117015867118059604) (lf 57728185999397) (lf 57728185999397)) (node (lf 1744981) (lf 135247849947158) (lf 1744981) (lf 1744981)) (lf 3490065) (lf 1134993975837786142))) (node (node (node (lf 1089541) (lf 9297969755648862617644) (lf 1089541) (lf 1089541)) (node (lf 135802102669479) (lf 138001058201656) (lf 135802102669479) (lf 135802102669479)) (lf 1585320401457348688) (lf 3228003)) (node (node (lf 81000834017446539126980612) (lf 1008905279020466228) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8523341871) (lf 6789041407241773760524) (lf 8523341871) (lf 8523341871)) (lf 1990771) (lf 819754099167117364)) (node (node (lf 1288081174635470862) (lf 9371864833728054919240) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 5436416069) (lf 747678908983590932) (lf 5436416069) (lf 5436416069)) (lf 2072827) (lf 900815587817930768)) (node (node (lf 59926403915789) (lf 137997836746760) (lf 59926403915789) (lf 59926403915789)) (node (lf 1098999269653250196) (lf 882795694300626980) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 3195173) (lf 1135043456143425566))) (node (node (node (lf 11074183301) (lf 117659287601196) (lf 11074183301) (lf 11074183301)) (node (lf 12416639157) (lf 16845176912) (lf 12416639157) (lf 12416639157)) (lf 1990819) (lf 3162479)) (node (node (lf 86871016292486) (lf 7896161325630509187124) (lf 86871016292486) (lf 86871016292486)) (node (lf 614467) (lf 76972793921548) (lf 614467) (lf 614467)) (lf 139104933028021) (lf 13423108168)) (node (node (lf 88255274378863047984037892) (lf 9372081006510169096264) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12175328511995280900106) (lf 81371108868116) (lf 12175328511995280900106) (lf 12175328511995280900106)) (lf 2089209) (lf 112155286831120)) (node (node (lf 12819226791) (lf 1130537656284774412) (lf 12819226791) (lf 12819226791)) (node (lf 6510272597) (lf 9002839861568947552294) (lf 6510272597) (lf 6510272597)) (lf 3359031) (lf 100059853537320))) (node (node (node (lf 9597689991) (lf 8264961095818015064110) (lf 9597689991) (lf 9597689991)) (node (lf 1564827) (lf 630578721601978376) (lf 1564827) (lf 1564827)) (lf 1892455) (lf 3506557)) (node (node (lf 3556941843) (lf 123157516910646) (lf 3556941843) (lf 3556941843)) (node (lf 125907571875973) (lf 9076545759876487626766) (lf 125907571875973) (lf 125907571875973)) (lf 69826975162455) (lf 1008922875703066708)) (node (node (lf 88859811120685952352403462) (lf 16644735060) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 112713499443340) (lf 882806686598234134) (lf 112713499443340) (lf 112713499443340)) (lf 3326211) (lf 14362001424)) (node (node (lf 31339638464533) (lf 137999849668630) (lf 31339638464533) (lf 31339638464533)) (node (lf 2056403) (lf 882806689416904760) (lf 2056403) (lf 2056403)) (lf 3195205) (lf 13422362664)))) (node (node (node (node (lf 77978150488493595035746308) (lf 136353803845672) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 9002857885867424645268) (lf 1130538757407031332) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 6510338135) (lf 1098987168514834502) (lf 6510338135) (lf 6510338135)) (lf 3359067)) (node (node (lf 9597722763) (lf 9298113871936450363438) (lf 9597722763) (lf 9597722763)) (node (lf 12685058221) (lf 882780299124572168) (lf 12685058221) (lf 12685058221)) (lf 1925227) (lf 954852741804097566)) (node (node (lf 1515669) (lf 2031680) (lf 1515669) (lf 1515669)) (node (lf 1035937878814244998) (lf 81371108392980) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 9372063017957968232630) (lf 16643325968)) (node (node (lf 3154485291) (lf 1135043460572610656) (lf 3154485291) (lf 3154485291)) (node (lf 7852433429) (lf 747687703466000420) (lf 7852433429) (lf 7852433429)) (lf 3162391) (lf 98966650126366))) (node (node (node (lf 4630585349) (lf 11543248940) (lf 4630585349) (lf 4630585349)) (node (lf 9076653869361651925158) (lf 1130512371275055172) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 827459) (lf 3178857)) (node (node (lf 112159649513604) (lf 109963242962996) (lf 112159649513604) (lf 112159649513604)) (node (lf 17114325175) (lf 882782497342144524) (lf 17114325175) (lf 17114325175)) (lf 16577880243) (lf 963869287243235380)) (node (node (lf 1835166) (lf 16644636744) (lf 1835166) (lf 1835166)) (node (lf 57729259970569) (lf 828743700665794580) (lf 57729259970569) (lf 57729259970569)) (lf 2072701) (lf 1144009971319816208)) (node (node (lf 12684992677) (lf 137997836992520) (lf 12684992677) (lf 12684992677)) (node (lf 7986667591) (lf 90166933454884) (lf 7986667591) (lf 7986667591)) (lf 3162407) (lf 136350984929320))) (node (node (node (lf 1105927) (lf 139649520484396) (lf 1105927) (lf 1105927)) (node (lf 136351858475188) (lf 138005219033168) (lf 136351858475188) (lf 136351858475188)) (lf 7852597349) (lf 3195253)) (node (node (lf 9346855575561) (lf 9371954894725486215220) (lf 9346855575561) (lf 9346855575561)) (node (lf 1663171) (lf 666610817424326670) (lf 1663171) (lf 1663171)) (lf 139104664461525) (lf 1008918477656555596)) (node (node (lf 125906229502117) (lf 138552156323916) (lf 125906229502117) (lf 125906229502117)) (node (lf 1053954476615417994) (lf 1098959680724369428) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 16980582625) (lf 138546787123216)) (node (node (lf 1433773) (lf 1130512367651176462) (lf 1433773) (lf 1433773)) (node (lf 189121772027976) (lf 891803991053746214) (lf 189121772027976) (lf 189121772027976)) (lf 3309881) (lf 1008906378532012072))) (node (node (node (lf 13355835527) (lf 7527172397661583638574) (lf 13355835527) (lf 13355835527)) (node (lf 2056371) (lf 639585920856735752) (lf 2056371) (lf 2056371)) (lf 7047274535) (lf 3408255)) (node (node (lf 10182981059645083369476) (lf 9298113876334496874550) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 8412670172896167502018) (lf 882783599270068238) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 136905775538391) (lf 1135024764781297750)) (node (node (lf 819750800901554310) (lf 16644751446) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 53331750395977) (lf 1107986671322202134) (lf 53331750395977) (lf 53331750395977)) (lf 3514795) (lf 17046683664)) (node (node (lf 101716973740197) (lf 16844980246) (lf 101716973740197) (lf 101716973740197)) (node (lf 6510321749) (lf 9002902921859335503928) (lf 6510321749) (lf 6510321749)) (lf 3342661) (lf 1135017065582231592)))) (node (node (node (node (lf 1335429) (lf 139654620758056) (lf 1335429) (lf 1335429)) (node (lf 65424767508503) (lf 137999850209318) (lf 65424767508503) (lf 65424767508503)) (node (lf 6376054815) (lf 1107994367904022598) (lf 6376054815) (lf 6376054815)) (lf 3318163)) (node (node (lf 7453250302387237781643) (lf 9372080992216517935150) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 4362592311) (lf 74773770665992) (lf 4362592311) (lf 4362592311)) (lf 137454725709994) (lf 1144003926154002462)) (node (node (lf 1302683) (lf 1144030862041055296) (lf 1302683) (lf 1302683)) (node (lf 4899528773) (lf 7305649324896429572116) (lf 4899528773) (lf 4899528773)) (lf 16712130805) (lf 810742494416699408)) (node (node (lf 11611234443) (lf 1130481580922486792) (lf 11611234443) (lf 11611234443)) (node (lf 134705007206597) (lf 7231952429390097743908) (lf 134705007206597) (lf 134705007206597)) (lf 3326231) (lf 136350045569054))) (node (node (node (lf 4630683653) (lf 109962706092076) (lf 4630683653) (lf 4630683653)) (node (lf 1107989974220161190) (lf 138001863524420) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 1892581) (lf 3309929)) (node (node (lf 1171471) (lf 9371846808334429126708) (lf 1171471) (lf 1171471)) (node (lf 1441187619047702584) (lf 7231871351402665394188) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 68727329300533) (lf 1144013272338382900)) (node (node (lf 352291) (lf 9298113886230101524552) (lf 352291) (lf 352291)) (node (lf 7047028745) (lf 9002839851673342902292) (lf 7047028745) (lf 7047028745)) (lf 1139548161054572732) (lf 900819985864507408)) (node (node (lf 1433647) (lf 1130493675819008012) (lf 1433647) (lf 1433647)) (node (lf 65426780905495) (lf 1107975676206120996) (lf 65426780905495) (lf 65426780905495)) (lf 3326247) (lf 1144009971319816232))) (node (node (node (lf 4764803079) (lf 1135043457082949676) (lf 4764803079) (lf 4764803079)) (node (lf 11585104751533025017898) (lf 138005219033192) (lf 11585104751533025017898) (lf 11585104751533025017898)) (lf 7315693637) (lf 3342711)) (node (node (lf 1224988445433233416) (lf 954863182198341686) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 97926681079912863791333380) (lf 78070694461454) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 9298276040563618513076) (lf 15033172035)) (node (node (lf 1026915284114751620) (lf 9298113888429124780108) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 44535388872717) (lf 90165322481686) (lf 44535388872717) (lf 44535388872717)) (lf 3162371) (lf 1135017065582231568)) (node (node (lf 12282405043) (lf 1130504671472320532) (lf 12282405043) (lf 12282405043)) (node (lf 1827037) (lf 91266713518118) (lf 1827037) (lf 1827037)) (lf 3375425) (lf 109955995140136))) (node (node (node (lf 40134926016521) (lf 112161863598126) (lf 40134926016521) (lf 40134926016521)) (node (lf 9224227824150015983770) (lf 738665112659066888) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 7986798663) (lf 112161125400643)) (node (node (lf 14295408773) (lf 918844280247222336) (lf 14295408773) (lf 14295408773)) (node (lf 8412670172895966150788) (lf 891790798524825614) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 136905775440087) (lf 139654621061246)) (node (node (lf 8486322024707295297670) (lf 138553498501216) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1513254010118275088) (lf 108857020432406) (lf 1513254010118275088) (lf 1513254010118275088)) (lf 3178761) (lf 136353803845648)) (node (node (lf 134702322573461) (lf 138005219033110) (lf 134702322573461) (lf 134702322573461)) (node (lf 8389369941) (lf 1098979471933440056) (lf 8389369941) (lf 8389369941)) (lf 3260743) (lf 1135019264605519912)))) (node (node (node (node (lf 1597575) (lf 810742495222071340) (lf 1597575) (lf 1597575)) (node (lf 93696104730989123407855638) (lf 1130538757541249062) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14967038111) (lf 135247849947216) (lf 14967038111) (lf 14967038111)) (lf 3514795)) (node (node (lf 3020038157) (lf 8264961099116549947444) (lf 3020038157) (lf 3020038157)) (node (lf 4228309039) (lf 74774039298056) (lf 4228309039) (lf 4228309039)) (lf 69826438324271) (lf 954857689941966892)) (node (node (lf 156136825651220) (lf 112163608428616) (lf 156136825651220) (lf 156136825651220)) (node (lf 44535120453641) (lf 6789149498030877360148) (lf 44535120453641) (lf 44535120453641)) (lf 136905708437688) (lf 136350984929296)) (node (node (lf 15771984011) (lf 1130504670667014152) (lf 15771984011) (lf 15771984011)) (node (lf 990909030104334484) (lf 828752498637864996) (lf 990909030104334484) (lf 990909030104334484)) (lf 3490077) (lf 16644292638))) (node (node (node (lf 13221568645) (lf 8265060173910305767468) (lf 13221568645) (lf 13221568645)) (node (lf 35737953558569) (lf 138001997742150) (lf 35737953558569) (lf 35737953558569)) (lf 1925351) (lf 3244397)) (node (node (lf 9961448974183116652550) (lf 123157382692916) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 175926223028280) (lf 828739304498331660) (lf 175926223028280) (lf 175926223028280)) (lf 136905641320629) (lf 1135007172595253302)) (node (node (lf 1400995) (lf 9298122893429356281928) (lf 1400995) (lf 1400995)) (node (lf 110514207752328) (lf 882786898207604756) (lf 110514207752328) (lf 110514207752328)) (lf 14093884496544365527102) (lf 136351656099856)) (node (node (lf 11142112669538808283150) (lf 1130512367516958732) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 122060220809414) (lf 7231952430489609371686) (lf 122060220809414) (lf 122060220809414)) (lf 3326251) (lf 954862082686615592))) (node (node (node (lf 2617434119) (lf 9371756733043346669614) (lf 2617434119) (lf 2617434119)) (node (lf 1548443) (lf 138005219033196) (lf 1548443) (lf 1548443)) (lf 16443547845) (lf 3375485)) (node (node (lf 1543675923) (lf 7822338321638029361206) (lf 1543675923) (lf 1543675923)) (node (lf 125907840344261) (lf 738668409583337486) (lf 125907840344261) (lf 125907840344261)) (lf 9298276040562678857908) (lf 16912449603)) (node (node (lf 30239321546759) (lf 9371954907919625748556) (lf 30239321546759) (lf 30239321546759)) (node (lf 112713566560397) (lf 882796790993436694) (lf 112713566560397) (lf 112713566560397)) (lf 3227907) (lf 136353132675088)) (node (node (lf 16308953267) (lf 137998642282516) (lf 16308953267) (lf 16308953267)) (node (lf 1827027) (lf 1107976775717978150) (lf 1827027) (lf 1827027)) (lf 3506497) (lf 16643522600))) (node (node (node (lf 9740205152083120300038) (lf 9371864819434403758126) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 532541) (lf 747672310303211528) (lf 532541) (lf 532541)) (lf 16577781927) (lf 98966985670672)) (node (node (lf 47830836371475) (lf 1144024264971190336) (lf 47830836371475) (lf 47830836371475)) (node (lf 12027736542807803314182) (lf 1107963581578444814) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 140204310421687) (lf 136350045290512)) (node (node (lf 31338833174537) (lf 139654889193596) (lf 31338833174537) (lf 31338833174537)) (node (lf 14430150867) (lf 135247849717782) (lf 14430150867) (lf 14430150867)) (lf 3244301) (lf 1144052852273938448)) (node (node (lf 134702591025317) (lf 891802896575283236) (lf 134702591025317) (lf 134702591025317)) (node (lf 1024093) (lf 891820483728162884) (lf 1024093) (lf 1024093)) (lf 3293515) (lf 15033172008))))) (node (node (node (node (node (lf 155653) (lf 1135023662652096552) (lf 155653) (lf 155653)) (node (lf 9002857885867424759956) (lf 137999716024356) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16980353229) (lf 1098986069003436100) (lf 16980353229) (lf 16980353229)) (lf 3277145)) (node (node (lf 1138699) (lf 139649654702126) (lf 1138699) (lf 1138699)) (node (lf 499757) (lf 828737105206640648) (lf 499757) (lf 499757)) (lf 13282128667113555558440) (lf 810737553727979550)) (node (node (lf 10256777044238822162438) (lf 14227767360) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 127008023044231) (lf 891794094777614356) (lf 127008023044231) (lf 127008023044231)) (lf 135805189939383) (lf 112155286634512)) (node (node (lf 57727112224777) (lf 1144050659022061652) (lf 57727112224777) (lf 57727112224777)) (node (lf 6241820693) (lf 6789149506826970382372) (lf 6241820693) (lf 6241820693)) (lf 3522833) (lf 8264916051025648255006))) (node (node (node (lf 872488965) (lf 9371756731943835041836) (lf 872488965) (lf 872488965)) (node (lf 135801968418983) (lf 138001058218040) (lf 135801968418983) (lf 135801968418983)) (lf 1843421) (lf 3260771)) (node (node (lf 112711552835723) (lf 136351521964084) (lf 112711552835723) (lf 112711552835723)) (node (lf 8523341855) (lf 6789068428839538032652) (lf 8523341855) (lf 8523341855)) (lf 7986913395) (lf 900818892459933748)) (node (node (lf 12819095695) (lf 116561655005256) (lf 12819095695) (lf 12819095695)) (node (lf 57729796874309) (lf 747678909252026388) (lf 57729796874309) (lf 57729796874309)) (lf 2089211) (lf 11677319184)) (node (node (lf 11068316684945203691532) (lf 85221278810120) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 1761367) (lf 891802891542118436) (lf 1761367) (lf 1761367)) (lf 3260709) (lf 1144050655398182942))) (node (node (node (lf 13221666949) (lf 123156845821996) (lf 13221666949) (lf 13221666949)) (node (lf 136901614297269) (lf 16845209680) (lf 136901614297269) (lf 136901614297269)) (lf 8929278100447367282850) (lf 3285391)) (node (node (lf 95667109314694) (lf 1117009267900710964) (lf 95667109314694) (lf 95667109314694)) (node (lf 680003) (lf 1107962482066587660) (lf 680003) (lf 680003)) (lf 136905641205973) (lf 13422362691)) (node (node (lf 88255274414891845003001860) (lf 116561923440716) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 15772262603) (lf 1098959680724140052) (lf 15772262603) (lf 15772262603)) (lf 17114800353) (lf 524304)) (node (node (lf 11745419407) (lf 1130538755796418572) (lf 11745419407) (lf 11745419407)) (node (lf 6510272585) (lf 882796793409601574) (lf 6510272585) (lf 6510272585)) (lf 3424567) (lf 900819985864507432))) (node (node (node (lf 11208302727) (lf 9371765740242601426990) (lf 11208302727) (lf 11208302727)) (node (lf 2056383) (lf 6051171642093026263048) (lf 2056383) (lf 2056383)) (lf 7449944167) (lf 3539325)) (node (node (lf 5704425491) (lf 16644489270) (lf 5704425491) (lf 5704425491)) (node (lf 125908377247941) (lf 7231952417295469838350) (lf 125908377247941) (lf 125908377247941)) (lf 69826975031351) (lf 136353670258772)) (node (node (lf 100617059360903) (lf 138552693194836) (lf 100617059360903) (lf 100617059360903)) (node (lf 120960038027404) (lf 891813885987192854) (lf 120960038027404) (lf 120960038027404)) (lf 3350935) (lf 15033171984)) (node (node (lf 64325255864357) (lf 138001057775638) (lf 64325255864357) (lf 64325255864357)) (node (lf 1728667) (lf 9076680890955053170744) (lf 1728667) (lf 1728667)) (lf 3227973) (lf 963880277192015912)))) (node (node (node (node (lf 1106053) (lf 136354475016232) (lf 1106053) (lf 1106053)) (node (lf 1499191) (lf 1130504672680280102) (lf 1499191) (lf 1499191)) (node (lf 8523620447) (lf 1107994367903793222) (lf 8523620447) (lf 8523620447)) (lf 3391835)) (node (node (lf 13624254603) (lf 9371900848231422787630) (lf 13624254603) (lf 13624254603)) (node (lf 16980091061) (lf 882780300735184904) (lf 16980091061) (lf 16980091061)) (lf 7449976939) (lf 136350045331486)) (node (node (lf 12416360585) (lf 16912449600) (lf 12416360585) (lf 12416360585)) (node (lf 8486466154191170060422) (lf 1098959680723664916) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 9150697582724241866934) (lf 138546786926608)) (node (node (lf 7181033515) (lf 9372081019704308629600) (lf 7181033515) (lf 7181033515)) (node (lf 64327135043605) (lf 747687705076613156) (lf 64327135043605) (lf 64327135043605)) (lf 3211543) (lf 1116991674238009374))) (node (node (node (lf 1409392645) (lf 136350985093164) (lf 1409392645) (lf 1409392645)) (node (lf 1107989974287311026) (lf 138001863278660) (lf 1107989974287311026) (lf 1107989974287311026)) (lf 876647) (lf 3211625)) (node (node (lf 918828891447050372) (lf 7896107282434980642868) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 12819226783) (lf 76971182833676) (lf 12819226783) (lf 12819226783)) (lf 9224480056519836713138) (lf 1008905283517022260)) (node (node (lf 1335331) (lf 138551887888456) (lf 1335331) (lf 1335331)) (node (lf 7047094345) (lf 828743702276407316) (lf 7047094345) (lf 7047094345)) (lf 14020088513050675216444) (lf 12080021520)) (node (node (lf 11611185293) (lf 1130537656016338952) (lf 11611185293) (lf 11611185293)) (node (lf 5839052823) (lf 90167201890340) (lf 5839052823) (lf 5839052823)) (lf 3211559) (lf 1135001672419213352))) (node (node (node (lf 1006706695) (lf 1117009267363840044) (lf 1006706695) (lf 1006706695)) (node (lf 516157) (lf 16845209704) (lf 516157) (lf 516157)) (lf 7047258181) (lf 3228021)) (node (node (lf 44531361898509) (lf 1135043457619820596) (lf 44531361898509) (lf 44531361898509)) (node (lf 1728707) (lf 9002677718788222386190) (lf 1728707) (lf 1728707)) (lf 139104664461493) (lf 1144026463994478627)) (node (node (lf 125906229436549) (lf 139651667968076) (lf 125906229436549) (lf 125906229436549)) (node (lf 1679437) (lf 1107966880113328148) (lf 1679437) (lf 1679437)) (lf 2072801) (lf 139646432968720)) (node (node (lf 1425580) (lf 137998239596558) (lf 1425580) (lf 1425580)) (node (lf 189122443133000) (lf 891803992664358950) (lf 189122443133000) (lf 189122443133000)) (lf 3359035) (lf 136351656099880))) (node (node (node (lf 13356032135) (lf 109962840309806) (lf 13356032135) (lf 13356032135)) (node (lf 1400987) (lf 6125057697579801018376) (lf 1400987) (lf 1400987)) (lf 7986864231) (lf 3506559)) (node (node (lf 12147925139) (lf 1117015865104793654) (lf 12147925139) (lf 12147925139)) (node (lf 7822338331541218279556) (lf 882783599672721422) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 136905775538359) (lf 1135030262339436640)) (node (node (lf 1035927981531652258) (lf 138552827412566) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 44535388905489) (lf 107759119400982) (lf 44535388905489) (lf 44535388905489)) (lf 3547567) (lf 136353669611536)) (node (node (lf 134702591025331) (lf 16845176854) (lf 134702591025331) (lf 134702591025331)) (node (lf 6510321741) (lf 9076689898154307928120) (lf 6510321741) (lf 6510321741)) (lf 3162439) (lf 1144024264971190312)))) (node (node (node (node (lf 1597573) (lf 1144052852273938472) (lf 1597573) (lf 1597573)) (node (lf 65424633159703) (lf 137999850242086) (lf 65424633159703) (lf 65424633159703)) (node (lf 8523603999) (lf 7248609360) (lf 8523603999) (lf 8523603999)) (lf 3375457)) (node (node (lf 1155085) (lf 819754092523339828) (lf 1155085) (lf 1155085)) (node (lf 4362592303) (lf 74774039101448) (lf 4362592303) (lf 4362592303)) (lf 68726792478765) (lf 116559171977256)) (node (node (lf 1269907) (lf 136353803845696) (lf 1269907) (lf 1269907)) (node (lf 57729259987013) (lf 738671708118220820) (lf 57729259987013) (lf 57729259987013)) (lf 136905775554745) (lf 94562295316496)) (node (node (lf 15772000427) (lf 137997836271624) (lf 15772000427) (lf 15772000427)) (node (lf 121510330671253) (lf 7305739405685070168100) (lf 121510330671253) (lf 121510330671253)) (lf 3375389) (lf 112160789856286))) (node (node (node (lf 4630814725) (lf 1117002670293975084) (lf 4630814725) (lf 4630814725)) (node (lf 1515577) (lf 138001997496390) (lf 1515577) (lf 1515577)) (lf 1925349) (lf 3342697)) (node (node (lf 17043571204107) (lf 112162266251316) (lf 17043571204107) (lf 17043571204107)) (node (lf 1441187619047702584) (lf 747674509326467084) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 68727329169461) (lf 954863187500105782)) (node (node (lf 417827) (lf 9371900862525073948744) (lf 417827) (lf 417827)) (node (lf 110514274869385) (lf 882786896194338836) (lf 110514274869385) (lf 110514274869385)) (lf 2089087) (lf 918834384642424848)) (node (node (lf 25841409253391) (lf 1130494775330652172) (lf 25841409253391) (lf 25841409253391)) (node (lf 135804116164807) (lf 90167202086948) (lf 135804116164807) (lf 135804116164807)) (lf 3457321) (lf 819754091852234792))) (node (node (node (lf 1543626759) (lf 1144050656337707052) (lf 1543626759) (lf 1543626759)) (node (lf 1564861) (lf 16845226092) (lf 1564861) (lf 1564861)) (lf 7852564549) (lf 3449251)) (node (node (lf 1225023080250851340) (lf 1008906378532094006) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 97926681115941660810297348) (lf 1107963581577740302) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 9298276040563618382004) (lf 2031779)) (node (node (lf 1026919682161262724) (lf 9371900864724097204300) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 59928820162573) (lf 90166933094422) (lf 59928820162573) (lf 59928820162573)) (lf 3187075) (lf 1144024264971190288)) (node (node (lf 12148170899) (lf 1130512368053829652) (lf 12148170899) (lf 12148170899)) (node (lf 1810643) (lf 91266713714726) (lf 1810643) (lf 1810643)) (lf 3408193) (lf 524328))) (node (node (node (lf 9740205138888510980100) (lf 7896125293534955274286) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1548349) (lf 738665112927502344) (lf 1548349) (lf 1548349)) (lf 7986798631) (lf 116559171977283)) (node (node (lf 14295670933) (lf 13422362688) (lf 14295670933) (lf 14295670933)) (node (lf 1630279) (lf 78072305549326) (lf 1630279) (lf 1630279)) (lf 136905775440055) (lf 1144052854756982908)) (node (node (lf 31338833174565) (lf 139653010145376) (lf 31338833174565) (lf 31338833174565)) (node (lf 1728595) (lf 108858631045142) (lf 1728595) (lf 1728595)) (lf 3211529) (lf 136354475016208)) (node (node (lf 103916265447589) (lf 1130494776941264932) (lf 103916265447589) (lf 103916265447589)) (node (lf 761941) (lf 101162318364728) (lf 761941) (lf 761941)) (lf 3293511) (lf 1144026463994478632)))) (node (node (node (node (lf 1204363) (lf 7527082324569524437036) (lf 1204363) (lf 1204363)) (node (lf 101717107957927) (lf 1130511270958104632) (lf 101717107957927) (lf 101717107957927)) (node (lf 17114587295) (lf 135247849947240) (lf 17114587295) (lf 17114587295)) (lf 3539297)) (node (node (lf 5167521805) (lf 9297978767246163886132) (lf 5167521805) (lf 5167521805)) (node (lf 4228309023) (lf 1098953083654569992) (lf 4228309023) (lf 4228309023)) (lf 69826438291503) (lf 136350985904172)) (node (node (lf 156136825651212) (lf 7822338331533634011208) (lf 156136825651212) (lf 156136825651212)) (node (lf 7047028807) (lf 7231871355800711905300) (lf 7047028807) (lf 7047028807)) (lf 2056315) (lf 1135001672419213328)) (node (node (lf 8633859947400709554314) (lf 1130511267736879112) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1098999269653364884) (lf 9002839860469435924516) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 3522845) (lf 138549069316126))) (node (node (node (lf 10000375941) (lf 1117004869317263404) (lf 10000375941) (lf 10000375941)) (node (lf 35737953542185) (lf 1130537660177088582) (lf 35737953542185) (lf 35737953542185)) (lf 1990887) (lf 3260781)) (node (node (lf 96217938911371) (lf 16644472884) (lf 96217938911371) (lf 96217938911371)) (node (lf 175926223011896) (lf 7305793435686459179020) (lf 175926223011896) (lf 175926223011896)) (lf 139104664576213) (lf 524323)) (node (node (lf 1466531) (lf 9371954905720602493000) (lf 1466531) (lf 1466531)) (node (lf 13490503816) (lf 891794097059708948) (lf 13490503816) (lf 13490503816)) (lf 1148555360443547838) (lf 1135007169977434128)) (node (node (lf 11142328850567594852366) (lf 137998105182220) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 135254830145746) (lf 7305739406784581795878) (lf 135254830145746) (lf 135254830145746)) (lf 3457325) (lf 1008905279020367912))) (node (node (node (lf 4764917767) (lf 819750793988456494) (lf 4764917767) (lf 4764917767)) (node (lf 2056381) (lf 138005084799086) (lf 2056381) (lf 2056381)) (lf 16443547813) (lf 3391869)) (node (node (lf 14161191059) (lf 9371864823832450269238) (lf 14161191059) (lf 14161191059)) (node (lf 112713432342661) (lf 738668411193950222) (lf 112713432342661) (lf 112713432342661)) (lf 2023543) (lf 17046986878)) (node (node (lf 56628003266567) (lf 1144050658485190732) (lf 56628003266567) (lf 56628003266567)) (node (lf 121509793800333) (lf 891803990382395414) (lf 121509793800333) (lf 121509793800333)) (lf 3260675) (lf 1135019264605519888)) (node (node (lf 8929043885775664726162) (lf 1130537656821645332) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1827019) (lf 882806687403638840) (lf 1827019) (lf 1827019)) (lf 3522881) (lf 138546787123240))) (node (node (node (lf 9740205152083120300036) (lf 116559910174766) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 8389140541) (lf 747672311913824264) (lf 8389140541) (lf 8389140541)) (lf 15503777959) (lf 286736)) (node (node (lf 30238650327047) (lf 13690830912) (lf 30238650327047) (lf 30238650327047)) (node (lf 98531217821732469624815622) (lf 738671705165316116) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 135805995245751) (lf 1134993975837704208)) (node (node (lf 57728185999399) (lf 1117010369559838804) (lf 57728185999399) (lf 57728185999399)) (node (lf 14295916691) (lf 7248609302) (lf 14295916691) (lf 14295916691)) (lf 3244303) (lf 86865713889310)) (node (node (lf 134702859460757) (lf 1130512369127571492) (lf 134702859460757) (lf 134702859460757)) (node (lf 15101305045) (lf 891820485338775620) (lf 15101305045) (lf 15101305045)) (lf 3457357) (lf 2031656))))) (node (node (node (node (node (lf 548871) (lf 1144030862041055272) (lf 548871) (lf 548871)) (node (lf 9002839869819446395028) (lf 137999716040740) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1135030266232471756) (lf 1107993268392394820) (lf 1135030266232471756) (lf 1135030266232471756)) (lf 3293529)) (node (node (lf 1006739467) (lf 7896161322331974303790) (lf 1006739467) (lf 1006739467)) (node (lf 8389107757) (lf 828737105475076104) (lf 8389107757) (lf 8389107757)) (lf 1621353597059530792) (lf 819744752982736926)) (node (node (lf 84023517546408279781031942) (lf 14362001472) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1035945575462789314) (lf 81369229344788) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 9372063017957968363734) (lf 327696)) (node (node (lf 57728185999369) (lf 9372081013107238862932) (lf 57728185999369) (lf 57728185999369)) (node (lf 7852433477) (lf 7231871364596804927524) (lf 7852433477) (lf 7852433477)) (lf 3195157) (lf 1116987276191432734))) (node (node (node (lf 1409359877) (lf 7822239236948668891180) (lf 1409359877) (lf 1409359877)) (node (lf 135802505322663) (lf 1130537659237564472) (lf 135802505322663) (lf 135802505322663)) (lf 843877) (lf 3309923)) (node (node (lf 112711552835717) (lf 1135006070465888308) (lf 112711552835717) (lf 112711552835717)) (node (lf 12819292335) (lf 666609717912698892) (lf 12819292335) (lf 12819292335)) (lf 16577896691) (lf 918833290969448500)) (node (node (lf 999903581552459918) (lf 117661166649416) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 7047028805) (lf 7231952420594004721684) (lf 7047028805) (lf 7047028805)) (lf 2056435) (lf 136351119163408)) (node (node (lf 11068532865973856059404) (lf 137997836943368) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 7986667603) (lf 891802893152731172) (lf 7986667603) (lf 7986667603)) (lf 3309861) (lf 819749693805658152))) (node (node (node (lf 13221798021) (lf 16644407340) (lf 13221798021) (lf 13221798021)) (node (lf 16711622839) (lf 16845226064) (lf 16711622839) (lf 16711622839)) (lf 1876069) (lf 3482023)) (node (node (lf 95668115988618) (lf 9371900851529957670964) (lf 95668115988618) (lf 95668115988618)) (node (lf 1614019) (lf 1107962482066817036) (lf 1614019) (lf 1614019)) (lf 136905641205941) (lf 13423370312)) (node (node (lf 88255274414894044026257412) (lf 123158993305676) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 13758980235) (lf 81371109064724) (lf 13758980235) (lf 13758980235)) (lf 2089185) (lf 116553870213136)) (node (node (lf 96218744414351) (lf 1130493675953225742) (lf 96218744414351) (lf 96218744414351)) (node (lf 6510256201) (lf 882796793678037030) (lf 6510256201) (lf 6510256201)) (lf 3178809) (lf 12214255656))) (node (node (node (lf 13355786375) (lf 11677466670) (lf 13355786375) (lf 13355786375)) (node (lf 1466539) (lf 6124958618387998687240) (lf 1466539) (lf 1466539)) (lf 7986815079) (lf 3359103)) (node (node (lf 3556941829) (lf 139650191573046) (lf 3556941829) (lf 3556941829)) (node (lf 117111747289221) (lf 828740402130911246) (lf 117111747289221) (lf 117111747289221)) (lf 65427854778423) (lf 1135023665269669972)) (node (node (lf 127005875364007) (lf 139652204838996) (lf 127005875364007) (lf 127005875364007)) (node (lf 990904631520952460) (lf 101162049536022) (lf 990904631520952460) (lf 990904631520952460)) (lf 3416479) (lf 2031632)) (node (node (lf 64325255864341) (lf 138001863180310) (lf 64325255864341) (lf 64325255864341)) (node (lf 2056395) (lf 891813888269008952) (lf 2056395) (lf 2056395)) (lf 3260741) (lf 1008916274136809512)))) (node (node (node (node (lf 1138821) (lf 1144037459110920232) (lf 1138821) (lf 1138821)) (node (lf 31339772698647) (lf 1130511269750145062) (lf 31339772698647) (lf 31339772698647)) (node (lf 6510338079) (lf 1098987168515031110) (lf 6510338079) (lf 6510338079)) (lf 3490139)) (node (node (lf 11476787339) (lf 1117015864567922734) (lf 11476787339) (lf 11476787339)) (node (lf 16980091053) (lf 891787498379329544) (lf 16980091053) (lf 16980091053)) (lf 7315742795) (lf 136350381883422)) (node (node (lf 1515657) (lf 17046683712) (lf 1515657) (lf 1515657)) (node (lf 1035945575395639430) (lf 6789140490831622602772) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 9372063017957162926262) (lf 139646432772112)) (node (node (lf 90068884478223274941366282) (lf 1144052860461236348) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 134704470319301) (lf 747687705345048612) (lf 134704470319301) (lf 134704470319301)) (lf 3277079) (lf 1116992773749653534))) (node (node (node (lf 4630618117) (lf 1135001672419377196) (lf 4630618117) (lf 4630618117)) (node (lf 1107986675685277862) (lf 138001863475268) (lf 1107986675685277862) (lf 1107986675685277862)) (lf 942147) (lf 3228009)) (node (node (lf 112161729912970) (lf 1117002670830846004) (lf 112161729912970) (lf 112161729912970)) (node (lf 17114325167) (lf 7231862344203410636812) (lf 17114325167) (lf 17114325167)) (lf 2007157) (lf 136351522775092)) (node (node (lf 303139) (lf 139651399532616) (lf 303139) (lf 303139)) (node (lf 5436416009) (lf 828743702544842772) (lf 5436416009) (lf 5436416009)) (lf 14020088513050138345532) (lf 136351521865744)) (node (node (lf 103915460010125) (lf 1130538755527983112) (lf 103915460010125) (lf 103915460010125)) (node (lf 7986667543) (lf 90167336108068) (lf 7986667543) (lf 7986667543)) (lf 3260711) (lf 1144008871808172072))) (node (node (node (lf 1543577607) (lf 1117015864433705004) (lf 1543577607) (lf 1543577607)) (node (lf 516139) (lf 16845226088) (lf 516139) (lf 516139)) (lf 7047258149) (lf 3277173)) (node (node (lf 44531361898505) (lf 9372080995515052818484) (lf 44531361898505) (lf 44531361898505)) (node (lf 46734412161093) (lf 747675606019391502) (lf 46734412161093) (lf 46734412161093)) (lf 139104664330421) (lf 14227767331)) (node (node (lf 810742502000967812) (lf 8265096220299510841420) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 59928820162635) (lf 882795691481792534) (lf 59928820162635) (lf 59928820162635)) (lf 2040033) (lf 13422362640)) (node (node (lf 1466419) (lf 137998239629326) (lf 1466419) (lf 1466419)) (node (lf 778315) (lf 9002902911963730853926) (lf 778315) (lf 778315)) (lf 3391803) (lf 1135007169977434152))) (node (node (node (lf 891803995215036551) (lf 9298059828740921819182) (lf 891803995215036551) (lf 891803995215036551)) (node (lf 2056363) (lf 6789140484234552836104) (lf 2056363) (lf 2056363)) (lf 7449927751) (lf 3539327)) (node (node (lf 14295408787) (lf 9371954895824997842998) (lf 14295408787) (lf 14295408787)) (node (lf 8412634141899923931268) (lf 9002893891570336563214) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 140204444672215) (lf 1144037459110920227)) (node (node (lf 1035923583015338118) (lf 139652339056726) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 53331750395921) (lf 107759387836438) (lf 53331750395921) (lf 53331750395921)) (lf 3358983) (lf 1135023662652096528)) (node (node (lf 99517816152213) (lf 16845226006) (lf 99517816152213) (lf 99517816152213)) (node (lf 8389402717) (lf 101162049732664) (lf 8389402717) (lf 8389402717)) (lf 3211591) (lf 954875276826345512)))) (node (node (node (node (lf 1138823) (lf 8264925065921484406828) (lf 1138823) (lf 1138823)) (node (lf 93694038668630720082395158) (lf 137999850258470) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 15101321431) (lf 7382827088) (lf 15101321431) (lf 15101321431)) (lf 3408225)) (node (node (lf 1140957195) (lf 100067638165556) (lf 1140957195) (lf 1140957195)) (node (lf 4362592287) (lf 74774173319176) (lf 4362592287) (lf 4362592287)) (lf 68726792233005) (lf 117653515862051)) (node (node (lf 1269899) (lf 138555109113920) (lf 1269899) (lf 1269899)) (node (lf 5436416071) (lf 738671709728833556) (lf 5436416071) (lf 5436416071)) (lf 16712130745) (lf 11543085072)) (node (node (lf 11745452171) (lf 1130493675550572552) (lf 11745452171) (lf 11745452171)) (node (lf 134704470204565) (lf 828752496758816804) (lf 134704470204565) (lf 134704470204565)) (lf 3391773) (lf 1117004868377739294))) (node (node (node (lf 9463472261) (lf 9298059827641410191404) (lf 9463472261) (lf 9463472261)) (node (lf 35737953558581) (lf 138001997692998) (lf 35737953558581) (lf 35737953558581)) (lf 1990885) (lf 3178861)) (node (node (lf 17043571204103) (lf 9371864822732938641460) (lf 17043571204103) (lf 17043571204103)) (node (lf 1441187619047702584) (lf 7231952416195958210572) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 13724904574675183108148) (lf 1008906378532012067)) (node (node (lf 1351843) (lf 8265105225299742343240) (lf 1351843) (lf 1351843)) (node (lf 13490503876) (lf 882786897804951572) (lf 13490503876) (lf 13490503876)) (lf 14093884496544902529086) (lf 12214255632)) (node (node (lf 61026049810471) (lf 1130504670935449612) (lf 61026049810471) (lf 61026049810471)) (node (lf 135804653068487) (lf 1098968476817358884) (lf 135804653068487) (lf 135804653068487)) (lf 3162411) (lf 98960341893160))) (node (node (node (lf 2617368583) (lf 9372080991117006307372) (lf 2617368583) (lf 2617368583)) (node (lf 1548467) (lf 138005084799084) (lf 1548467) (lf 1548467)) (lf 7852564517) (lf 3187075)) (node (node (lf 1225023080250851336) (lf 1144014369366474806) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 97926681115943859833552900) (lf 6125057700878335901710) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 9150688575524852891828) (lf 2031683)) (node (node (lf 1368103) (lf 9371909871923351961676) (lf 1368103) (lf 1368103)) (node (lf 59928551661581) (lf 1098968476816801814) (lf 59928551661581) (lf 59928551661581)) (lf 3195139) (lf 13690830864)) (node (node (lf 16308936883) (lf 137998642053140) (lf 16308936883) (lf 16308936883)) (node (lf 1810635) (lf 91266847932454) (lf 1810635) (lf 1810635)) (lf 3440961) (lf 116553870213160))) (node (node (node (lf 79791760605864921497911300) (lf 1117004869451481134) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 4362575925) (lf 9002749773083725561864) (lf 4362575925) (lf 4362575925)) (lf 6912794663) (lf 16644333635)) (node (node (lf 117110136283269) (lf 954873077803057216) (lf 117110136283269) (lf 117110136283269)) (node (lf 56630687883271) (lf 1107963581578215438) (lf 56630687883271) (lf 56630687883271)) (lf 136905775308983) (lf 86864103194640)) (node (node (lf 22542605918217) (lf 16913465468) (lf 22542605918217) (lf 22542605918217)) (node (lf 5839167571) (lf 108858899480598) (lf 5839167571) (lf 5839167571)) (lf 3293449) (lf 138555109113872)) (node (node (lf 134702859493557) (lf 1130504672546062372) (lf 134702859493557) (lf 134702859493557)) (node (lf 8389369933) (lf 1098979471933636664) (lf 8389369933) (lf 8389369933)) (lf 3342663) (lf 14227767336)))) (node (node (node (node (lf 1335443) (lf 98967589650476) (lf 1335443) (lf 1335443)) (node (lf 135802102669491) (lf 1130512370469748792) (lf 135802102669491) (lf 135802102669491)) (node (lf 1843297) (lf 135247849963628) (lf 1843297) (lf 1843297)) (lf 3162467)) (node (node (lf 42334217707533) (lf 9371765743541136310324) (lf 42334217707533) (lf 42334217707533)) (node (lf 8523341879) (lf 1107960283043528712) (lf 8523341879) (lf 8523341879)) (lf 13503584176538450182190) (lf 11678277678)) (node (node (lf 1302559) (lf 1117004871196311624) (lf 1302559) (lf 1302559)) (node (lf 4899528713) (lf 7305658332095684329492) (lf 4899528713) (lf 4899528713)) (lf 1024123) (lf 1144008871808172048)) (node (node (lf 1417261) (lf 1130512367248523272) (lf 1417261) (lf 1417261)) (node (lf 1098995421161226388) (lf 882795692287361060) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3359007) (lf 1117009266424315934))) (node (node (node (lf 11074117765) (lf 9371864818334892130348) (lf 11074117765) (lf 11074117765)) (node (lf 1405154423445291048) (lf 1130538759688732742) (lf 1405154423445291048) (lf 1405154423445291048)) (lf 1892515) (lf 3309933)) (node (node (lf 96217938911367) (lf 138550545711156) (lf 96217938911367) (lf 96217938911367)) (node (lf 565315) (lf 882782498147827724) (lf 565315) (lf 565315)) (lf 139104664576181) (lf 1335360)) (node (node (lf 1351717) (lf 1135043458961997896) (lf 1351717) (lf 1351717)) (node (lf 13490487432) (lf 9002902902068126203924) (lf 13490487432) (lf 13490487432)) (lf 17114833145) (lf 1144014369366392848)) (node (node (lf 11745452199) (lf 137998105378828) (lf 11745452199) (lf 11745452199)) (node (lf 135254360342726) (lf 828753596270444582) (lf 135254360342726) (lf 135254360342726)) (lf 3359023) (lf 136351521865768))) (node (node (node (lf 4765048839) (lf 7379517380278345973806) (lf 4765048839) (lf 4765048839)) (node (lf 1564851) (lf 6789032397843495747592) (lf 1564851) (lf 1564851)) (lf 15369543845) (lf 3416479)) (node (node (lf 945853788618653843) (lf 116560447045686) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 125908377215173) (lf 6789149494732342476814) (lf 125908377215173) (lf 125908377215173)) (lf 69826975260759) (lf 17046683715)) (node (node (lf 88859811084653856798556166) (lf 9372081008709192351820) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 120960038027460) (lf 91266444738582) (lf 120960038027460) (lf 120960038027460)) (lf 3285391) (lf 1144026463994478608)) (node (node (lf 1482805) (lf 1130538756333289492) (lf 1482805) (lf 1482805)) (node (lf 2056415) (lf 882806689014251576) (lf 2056415) (lf 2056415)) (lf 3547567) (lf 139646432968744))) (node (node (node (lf 13490004103) (lf 117659421818926) (lf 13490004103) (lf 13490004103)) (node (lf 4094074925) (lf 747672312182259720) (lf 4094074925) (lf 4094074925)) (lf 135255433986214) (lf 1335312)) (node (node (lf 47830836371463) (lf 954875276826345536) (lf 47830836371463) (lf 47830836371463)) (node (lf 127008023060679) (lf 747678904554274836) (lf 127008023060679) (lf 127008023060679)) (lf 140204310323415) (lf 100059182333968)) (node (node (lf 57727112241161) (lf 9298122900026426048596) (lf 57727112241161) (lf 57727112241161)) (node (lf 16309215443) (lf 134148204068886) (lf 16309215443) (lf 16309215443)) (lf 3408145) (lf 10603528222)) (node (node (lf 134702322458773) (lf 90170356006948) (lf 134702322458773) (lf 134702322458773)) (node (lf 15101305037) (lf 9002902928456405270596) (lf 15101305037) (lf 15101305037)) (lf 3244369) (lf 16912449576))))))
set_option maxRecDepth 524288 in
private def p19164 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x4c40b04d17826211ac68b4cc19796047c05c8cc099f30a341394bcb975633e45e5442997560ccc09c8c61041a10a45a985d10af2164c67344298ca618d45d5820d04462ecc2338428901704e4630822317660ebc4054d0788f6341a633c06d18cd343e1db8d0e86170b241854d2f80b616ba696c40107390c2e188830a9913103464446398cb218e22e3c03b010511d60bd82110b8e11d2695c5af19d1173633485cd04a534a606d8389006603aa693c38b079511ce145820887670ecc10984729a4b04e463043a389ee08ba1cfc39f07aa0e8a691c0db071204141e58d218b2617443044d1f89ee0efa178c2c705e133066608ada9a3b0eb417e4d1b886e141a68cc6570b15345e107816088eb04c423a4d15891a1262689c0db020934460278b5286bb0d741ad83e89a1f0ed41f44027821601e40138b149a1b11bc17d4d0b844a089c13946218cb218842184d098116031265bc005020911d623a8cb680fb08340b8407b80f6000403e4d07844605c2681c19904e533f601584549017091c4054cfb808a04425e5c04b19fa29c40338065174a2d4c5c58bcb063a33ec16083ad19ea0bf267eccfd02fe01cc5c5806d174a11a41608b5300960eb467982fc99fb0ccc5d6804b19fa01b45c58b5308d6340c58a80271a0b01e42bc85d10c6a1212681ccff1a03042c5cb4cff88d6083c66c8caf19ed32a6654807899fb2e9423482c10096333431586570bda0bf41d68b5299f705f40878b9699e717d4679848099f311245d64cf78892121267accf1090933ce309863299e332843154455857e11541c382d4995315e42e885f705f50f06164833519510efe1df83db078133be0368c6c99db0dec1de4ceb894e116c2224ce982122c52671c38905a911ce2398ce3020930f61638c3c99cf013c082800500f1339610a8cd8956300a40128ab099c7333c2f9447388e60ecc17e4ce1999a014c66fc63300f233763098576846311e4033830c845f08bc12f823099b700dc65f4c9d825e327266cc13119a5335e098821102fa0584657848699ab19442be4cd388d6016c0b04cd1894e1454286430785920c1a2d7c13101b6083c0b081050b5e333e322858e841701ac18542078416095c1034c6180da3182453c41b0779136e26d88a7050e206a26dc27d04ee09e441144d5826e00fc0a741a789b610dc26a409f8a3e0fdc04f8c97092e069c33085bd8c8e16f2666c4690909332e1c883e89993022c0544cc7894e134a662c4a708b6134a661c2a704512f2e234846b1795330604580c0997f022c056450f8a4a148c2a8450b8a1610f42874655818a064c04581b08b8b19542e24cbd8776141a65dc08b0155192e32c864a8187022c0614cb98276064c0104cad80a632b265bc21102c132d623b82fb85820bea659c2c100be0bf2327c6450c9d32c60648572995f03243154cad85820bec03b8cab8bda195c2b94a2786620c644cf49dd944e078c4ee4ca980760bc2653c4450a4e12a41f44ca5825e169c0a342d3857e0b4a651c2c105f1328632b85ec828704bc0a14c9f857e113419282d2993b078c22780310289326e22683270909171e11f85ab0cae171a058c41b024d02be057800f0161326620082d906c131e614a8c788997132c25e8444992f0a1c24b852e992b09f41f7840b1927108c648c2b90c32186c2ed4c8f8a46100c2608532991b0e2c08d4c8b826e00e422e81fb02a9156602282ec8aaf002c2ac85569913108c29d8c878cce1852157c2af0a7932162278142990711f4640c13902dd0e4e11683bd03a60dec07c438f871e0e4c1f44c7f883e04aa0f8c1f10a3510a62748429090931f6200836498f7132428d4c7984fa0ae2302c5650b91157e2af8605079531de09c81708a7b149429e45878cb2161a321c6570c8531d62b2862c8b53117c02382ee82d704e40b545a38c06159632c85a2838715942d44093822e024a0dfc1c3037e09ca318c63118e719143024c7183ce2312184c2c9061131be164830a98db0b2423e830a98d703bc079802098d310041cd430f85920c3a633c2c908fa0c3a0b9c13908fa05ca2bdc6510af5162632285888c77194431d4c65894e1342631c6590bc5318623e817098bf18ec32885e498bb16dc30b45e98cba185a2d3c5e90c26169a62dc3cb0b2f178c32c86028acf159c2cb811a98b3178c32c862c986310c4618863698af10cc2844c558b36198a629c2670391314609d813d04e5313e1a383e8987f148c14785328b03147c61f456980c6020c00780c284370a4c10d40d58ad2160406a4c4d8baa16de32f85968b07310415a456b8bb603542b585828aab15542db818e906f09f413c8836859b0b2c16683e89897029c0a481b098930384257839c988f074c622c191051609ca621c3fb0235310632e85d490bf0a54149885e8437074410d4c3f87f614b261ec45b05e1032632b85aa818f031c00b80c8987719bc2eec2b50adb15b42ee461f8aaa187c21845bf8cd216fa61cc37b0739197632f865c986f0a5c15c8c35824630ce2e9859f8cd2167a333c6690ccd30c632b861e985f0ae4616c6670cd2174a615c295185309ec15c809b0bb604742cdc56b0b3515fe04d811d01aa0af62cb865f0afd0aee15d883d013a1c6a15dc09b01421d6a126c2bd049a0aea613c3f104f6046a612c40f052e0482611c34506bd) (ReplayFast.packedGroup 6 0xc445d7808b035a02b40a9843305b605bc603810d17b52ebe0458037175e2ee40d680a8975f060c3ba4bab806a113c241862d18c615941698143069a067c66d4ba599422d4c5c1410d88d61844316862b18c603242c58b4d021a2fe42748b828cb3301c5d28afb00ae043c5fc8659041e2e0a5d2c17d0eeb043c5fc43d788d605fc0af436986c60f5c1b447738ee61dd45cfc3c30ed9041e0b580c1041a047c0834b97855208b25c5c9ff19452d4e02e8d1c962b074c1004adb88f632020ccc19908892ac667982fa94e331642404a0186a2327a243c48706e527fe63985f293f7112424044e980b613a2405c3fd0735109e18884268cd3165c168465f87fe0d7a32cc44d00f9183e017860e8caf00cc22a4653806e020a328c3ad1a5d191e2f98ccf1a25191603280828c6b10042d6c39b09130f841b044878b761792213c489084e121a215c131041e13a40be807d0b5a10ac2ab4629872e30f2313c0670611189628685070552188e20e81268c370d1c049461993f627f41f4461388d20bea308c44d0905183e1a98c9e8c1b1624005430d88fa0c32305c3f11919181e23d8cbc8bff11ac66b45fd864233822bfc2850afd11d602884748bf705f467f409f850e027a2fcc2c719d517d60978c848bbf147c64b4147825e051a0a0c12f02810516097814485a30afc16842d7857e0b5a10dc2370435058e098816285fb0b0417e415f8262057a29bc5210a6d14e629085388a5b147c296452f8a3e14ba29dc5210a75162e193858a8b3b177c2ce45858bbe16122c0c61b0b01157630d855c8ba3186c30c45638ba2158a2acc5d10ab115e62e885788adf184c2b745618c2615822f6c6130c0d178e30985f48b23184c2c845cf8c8e17f22dac6470b6915c632f857084a7197c12945a98cd216a2030c66900c1170e33485c2831f19440c745bb8ca217fa1a1c6570685154e32b8552886318a421845b98c4e10c22d9c625086116be311843087a318441e845a98c160f422c0c60f07a115c630683d0868717e41a1456f8bf60d0a129c5cf04a5063e2dc818e8ac716ec0c740618ade01822aec57100c1002e2ae800a8ab7156c00545538aa6002a2b0c561001515662b1800a8a670164686420b8592082a256c05f196902c608980b08927060c64e434b858e156206fc11501bd067629384ac827704ec0ce416d827205b2165c2cb0695055609b815482a304dc0a84153826e054a176c2c705d90bce16382f2885314a4249430d85920c320eec13d03b9053e09b814e824f044c09343c18a4614ca1d9c2890b010bbe16382ee85d70b1c175417380da05ca17cc2c70b5108c62028c3e844711a41608cf505f1058619383b280fb11ac098822302c1000e5a9807d00ba2e94001823100aa2b6c185c47d02df019409c81c502dd01f621480030462019403e83c108fa0c2a2d5c33518dd08c621482308b2711e4637423180062d4c5c5805b00fa2eac2358b97078205f41888d2b059208c400143c196a601f4164800317562e5c2c98b8b026211ac0be820f19a616cc2e886090c6a326c2428b9f088e0cd41e08383079608c61d283af04622eca2c9c00300fa019c23e8c6f00fa000c19a8b9f175611340018baf08ca120431686590bc6162c674458f80ce31ba2c5c03319b115f60338c6c8aef0a9c62345318ba216ca274c17d1a2d01f6001810900f9128e1a3836480fb01f4214c10f0005087620c82ae80fb2c545d58ba508d22e5c03e8b8b02fa10a203ecba517562e5c18e8b1508d20b04001813900ca2d4c06d83ad043a0bf45d985f308f619142c7807d1a2510a65a983ad0b5d0ece0198c9b18b23362111ccaf0909087616083b2800729c4688800283ef0cfc63740279a420412001c21d004e29c45d58187172e05fc5c5800300da01ec5d98b53075e0ccc09c847d08ce318410689ff140205c46898d230b262e7c2e886090ca6349c1e584e917620e0c251845b03ee14c426c400397562e9423482c114e20c8421483a505fa17c4328857d0bda195c2b9802702fe2e2c0c38b970aee01a45e583bf15b601d41118003036602ea2bbcbab14e2009c0bf8b8b030e2e5c03d83be844704e4111847b02d910a62148b52843b2c545d58a71004e061c6804171827205c40b7821d037d10a65d58a71174a0c84699407b8272341a013ca7117560ccc5388429171601445a9842917162eac2358487175629c40138429171611ac09883a50c5618cc32b86130b1616ac2bb815f00f201ec0d980051562330408145f78af2174431a8486885317dc4058027074a10a45384cd9857e1134671480b94e234445d58b97101634dc2138488901717dc5d58a7116a6009c1d2862b0c66195c309858b0b5615dc68b880b19cd2eb608f812a90172e2c1068d248bef29c45d58027074a2e94160846900a60bf42fa86130c6633da013cb53175a202c5c58a71009e17dc0134cd1989a0aca2fbcbab08d615e42bb85d10c2618d42d8848519ca112c5d985f71761202e5d6880b174a0cf41d687e48bef2eac69a8b8b08d615e42bb85d10c2617dc2d88cd9041a334423c8ba51a3b0b0468e4d3588f6088c6684ccb99be326a5d6cb9717562d4c6658b8b19fe2eb2665cc671a69037606e83e8872b0e546654d37975633de67b8bac9a6b2d4c5d28d33867a0eb4493438d871a0b5615f82d49a63)) (q (ReplayFast.packedGroup 6 0x106c27b83bc842f0a4c10b82b70b8b17142eb42dd85ba0cfa611c40506f60b6461083991846132a2b8c40d0a420fc42b844cd86f60e6a25fc4bf099a111226bc43d0866135a62cc3f1183d311e1f88c1f187f317421145858b0a1872610c2ff066d0f761f083dd0779307e142809b02392e3e53a8bb502fe2e3a60ec50304592366457823711b1306e616853882db11ec0b64c138316027a603c38101bd2fe615284150a752a860708aa08bbf0fdc2ef416582ca330a5edc5610b712f2e25783b297730a6429c4bb3850612d42964bb187ba0d925d7c5830a592eae15a8c410a5d2e961ce8b8387c20d925a6c0f507392bee1be80de958f0dec1dd4aa1895e081252dc1590431296623c83068eeb0dec1cc466189ca14e232cc4790b1d173e16583e886b319842e783588c5300e40a945a7871a07940d74455806a0e342d384548b83135c26881d319f106f6235805107ae34c40e8829b04a617040de45f788d6326a0b8c5d3057105060f18140821b117c0b8407588be011c083405788be011c179404b805201e2012cb83021a015c550804b158e009403a804f00f2043460f8c1d08ca01d42fb4605808607fc2be45f183f605520b8c04705e1043660e805706662a82025cc1d00ae2a84199804a81b304340a2404b80ae2a8406c804d15f601445ed804b0207071468440d9983a03645dc844f02e2307c232807500ae341455040d982e201d402b8aa101b22bec026862900f1036601f813702e217c460982c9183a01d402b8aa1011601ac01080d90186047c32c80790ae6032468c8605074a040c5c1465980ae2a840278b828c0b01ac02b8aa1018a0c3c0d9847d0c0918a601f8cdd0c6618a2328c1b907ad05c602b8aa1005200ac5dc8c0708be06b40b845f180ae2a840298c1f183a119403a85f1004601046658c068c0b0f5c5ed45f18be21812314cc1f183a119403a81ad02a6111c242460595f601d402b8aa11836033c38345f180ae2a842f88029177206b466445ef88ca17ba2f8cc1d00ae2a840298c1f08ca01d46544533808a18a21c6c1e50719135622c82d2871b115c0a2432b88de00940688cac847f03d41024221868a10a20dfc1d3045906be302823e821b0434075417180ae2a84011802902a62ee20afc47100a2033c0dc80771962057a03acc1f035e3074011800d001e015c550817f030a2f6c5dc8047008600fc6038b4d158e0cac03a8c1300ae2a840df8afb038a031203ac44d00ae2a8419581851772061c5fc817f17b6296c52c853308fa2bec0b8804d019606ac0fa807502a215d422e8c63071a30820d7cc1f00ae2a8452d8a59035e2b1c26a8221177230740bf818706422f6c5fc85f11825088602b82211541135602b8aa114b6296426a8c13183a05fc0c3818517b62fe45dc85f180da11f40b881ab03ea053a299c06b00ae2a840bf8bdb038a320a26ac0571542135460d41a9835209ca0dfc025019606fa26ac46f00a6009406885f105f506be02b8aa1035e2ee4110c185183906fe0268532835f015c55081bf17f206bc5ed817f183906fe02b8aa1030e30720d7ca5b14b206bc0d6815309aa10cc21a81eb02e206fc00b816d0276088413945338a6617c66558074835f07d40d745ef99ea0bea2bec45d02a90c5601a8315028a31d4666457783a60a9c116455f87a60ef2243c43318dd10be07a8c38838700d422c842f03c617ac0e18144885f0e2416a41af835e053a160c3ad062e0bf2083cc77190205542bb81528177117c0aa405798360b0402b8bdb183e01940838afb085e304c02c85330be233542438ac7010e306c06680bb036605ac106857c890f015c5ed8065006e041c57d8c1f085e304c29985ef0aca04245a6855f183a043c5c18bf9090e124c1068bb902d6072c2d2c45f02a515f65c18487820e2bec60f842f182614cc2f98ccf02122d3406d84868abf015c5ed8065006e020c2178336890f01641d68104885f015c5ed8c1f00ca04245a6842f158e00dc0418335180e3074232844d14e2162a217c05717b604245a6810715f6306c066857d066a301c60e858b06a6121a0b0c1ad02a5015e60e85a502122d34083846b00ae05f40bc8bf91772322c01c8c21071605846098b8308572d4c1d6855f0be505860338083066a196202bc46b0b4a041c57d805702122d343288bb9007210bc5fc8161180e117c0a981ad158e021c0168b8301b610aa217c10715f604245a685a50ca22ee401c846b00ae04c46458c210716112c0b08485180e18b422f864b02a605540d681df158e12dc043802d085e155c06d8b828ca311ac02b8031089e19442fa819f090618ac064815f0d2f06cc0e6465188d6159431684828b8f00e40a745a58622307418e83271826301c03385c685830cb460e41078eea041c0318a5b14b20b045dc8039183a05f45ed816f038a10cc0b5815302aa074c0d581a904e60aa406342c183063072086c5890b49041e60e8ba502122d340b08c0700c600ec041833518260b04188810d158e00b45c183bf01b62d4c02e83ad0ca217bc2f9869717b6155c66781c5010a041a328c477021e04245fc8b830ca22d325d2c46308d605bc5ed410d975e00dc031808306222ec45dc844f021a301c19a8c1308d2120c5d2862a821b2ec45dc8063006e020c1888baf021a2eac5ed846302dd2ec603180370106) (ReplayFast.packedGroup 6 0xfdc1aa852e82db05b40b983be907710045d2478584fa14b229ec5030a7901a6431878500d2211413d8299057220ec2ea484584f60a3414c84050782152426782b90baa16dc63a8c1f1089218e0348971098608c43c2827b0532218a63ac3f51305159e2b385d4986f09ec6834c3382b206225eec4c9176303d4103406980d225ca0e3c2a7022632d413981c70c45253e13d8295127b353c6574937882630da448c47b197920ee2db8891051a20ec26783c091231014201883a90c70ae42ea85b71aa1214613081b0907709ec4a78caf19a620ea40bc27b195d1e1603489750a8225ca0d4c4dd197901a603481a90a56092429a8550835301a40d482350f0906a60e5806912ea04ac08582b10226090c292828b04fa08d443182b30baa16dc40b865d03522f2c10448178516099c0f58d090361190618083be89130f5424440698c8201a414c8d3a901303d40ea8afa8c8319044ba4785986609322b1c623025510261498cd084a30a6412841b786ae2f72039c3d3176101a60e5864100e606dc13e880905320ae42ea85b7102e0a6413e82b90ba6167c2b185d50b6e1e1413e82990572174c33381d3055232d411684dd08f614e42048069024d20264488c790baa16dc42841b78c8209f44048891053206da404c80900e5238e294819504e5203e145814b098e080a404c2950516074c6ab4563882a34ba039c0731a7d094632d866519961772039c12b10c609f403981b785720fec145819f0baa31d42db865d196232bc1d9852f011211442b1407384fa31e42ea85b7195a31e42ec85b50baa19742e98667051619040db8bcb109e0814103825f027e094440788e30cc220240ac8072901f02c4088853780c6020a039c937101208ec039425191de24f4407823b02b201ce0398188836f31e42ea865d0ba6199c14588630c8209f428f81df04a235645e582050a36073c26e85370b9a06dc47185c31a8a08626acc52b0aa1355e13e8d479a8e0ae26aacd4f1885354e2ea82b89a8f2a842ea478599d21e1240bcce9102d34fe4318d3b84fa0ae4619c5d50b6e33a442245bf8566048661981208377170c2df8159047606ea320c54312e1158e24885630c82126263ac5d50ba6147c55081cf0b990a86150812291db0fec144880d0235223e05f8d3e909f05240788206901b31541d9425198ea22ec4ba884f1a8e04ac2a1825110c609f469d82b884a3150c128880d047623b2128ccbd09ba218c13e82b90baa174c2e1828b111e2a840e7880d14b623b20ddca5b04a206ea6a8ccaf128d352e145814b0361351e09581d3196a0aac11685010c4601a60348c8099d713441024c5f98be1262427cd4b1a8e072c427827d19d623b26a5c97518ea352c45d4d4f989a0ae26a5cd4b025505c62cf81709a9b0b641b44d4b83a632d40e286229a9316941cf4d478a8625d26a2c8e304761fea6a1c26704b209b40cc4d4184ce09641014d3f817a00820ebc1d7033934f62978d059a0a199210ec4ef0439349e0ea802098eb349c484436188020b6467c8398850f0a1c1fb84970a5e198c2cd8c748117024404583609a4f25d445d8d27046a150c1268d3b8baa16dc69d419998a206641394d3b99d2213a431c29510c534e6035833a80f701a403d4d3780d231da69acc4d0499218e14988629a67075c1394d2f8172048a4a7ccaf129d34ae21b84330a19349e09581cb05161494089841d056206a465481269a4709cc6288195088934862ea85b7196132a632a8ca900c619520d4c28b03d606a2254c4a90889347603186229a2f0cfc19b8067061d05ae032816a9a230b641af413b811e04ea686c4af0a3508860ca82208b070a4c2c14d09812a32c2683c2b70baa16dc657409f84fa177c04f8665049e34162b682b89a030aa41394cff846a09320b0c03f02c104060808cfd8826048267cc3e106bd33de16c8cf581ea0e7a675c293057217542db8ce890a32144674c3fb183d339e16d846099c70b641cf4ce183de06c2656c0e1188513b627684f508892e5e0e98b969913148464445ef866632b218cc3190bdd32762358c9c98c309f4630431588b20c5266dc46513f530761558c1c8bef05f42fb414180620502160c05d0581194602886508ac704cc2b14555826615520c7c133031d15be161856e86870b0c1a14cd9850a31d266ac41519a9198614f866099630a24658410380d2040a26ac03509a9054622e815097670fcc5d945a5808e1692186c06d0619335e333841519aa13741de4c7587f231d266ac2a50a712a8614483fb0b6e197408d8aa107651986208866099a70fd460f4ccb882a167c3338121042614e2657c3f9195d330611d824c997b1074158853c8c1b021c016860c990f321c29c4b4d89922d3265ac2a9045132c61fd811c995f027408e46238562188a2fec02b089a17f21ebc05107ad32b62268a7119f901d6032847b00e917be02f85ee828700d422c81428467140c1194cab80aa344a2f8c3370105115e22e85f081b3115c0f480d8995301ac19e4ca38be205540fc839c993f10540914c9d889205fc2414c9b87f60a242974c8380da320a5d5c3fb1755325e03d83bc8657044c095431b86360caa306c60d01d5323627b822c8e2302843884c8b88ce121203cc18100f1321614b82b682a307ec0a84c7581420472636c3c70ea131861f78baa8baf))) (q (q (ReplayFast.packedGroup 6 0x2d4c4f34ab1939e28c402c844d1561381e51181871351289e1f383d906bd11d64d3831f146d0c8651389a3064228d2051c0a3062211d4324c1f905f115ee18880828ab30cb418b8a3688eb11d41918313146911d651583171459028e18880a314e6381a0fcc3e707b2378c1b240a38666156451783df059204dc1ec852907ce09c422f85c514a637345098311021a0be405d80a303f22942051c1df03f6028a0fcc1df07c612bc69681f9014711d451040098c92193430f857b0012028a703ce01134d15661938e06886315642184e078652269c1888a729c0b00ac5004dcd8a52149c1648dcc9baf0fbc6eb4e038a4e149423d850694fb149c2928a7c9c030cb44d14dff80d6031246cc8d911f137f601f81ad197d17fe22684491461009650a85ff004937ee1ab82d28bff014419985fe9bf313945148a1b041e27ca6fbc327065a28b26fac5290a4e04dc163845f088937ce228838706a20b42537c06514dd37c622d8dd89bdf11ac2424ded852e103c6494deb8baa37a62db865d0c160eca16bc45905ad098e13482630451379e0f28de587161eea6f1c1ad0b4932ce23b8cb29aab038414c827d1aa937866a78c2698370a642088c1b1b69377e2db8ace9b4f10346d38bb89bbb105c56346539b9e194a334c6690795371e2068dc6994b10041cc42d7994a0b5a6edc30d09ee34926ecc3fd187135fe6bf824c9baf103413e82990846185430b861d0cce19742b68bb90a5a0adc26e84af046a146a11fc1d3048608fa6eac56d049925fe13d897e95f703bc57d41bd82fe06f26e9c2e11012008242ec29f10b9334613d8cd090cb0a6414a829310c936f61018d498a6608025eec0f5099235245ee497f850a36f2499c97f12760f0c499497f878a0f1c4bf4bdd84922f72668ccd10239037e07680de9ba3116c17942a181720a8244dc1d31135373e00b800d0151373623e84449b9706140bb8bd08337066c2144dc98fda0f1c4034da79b4e19b26e3cc87084537162068bb89b87097c12a82029b8301442ff4dbf881a0a646494dbd851220ba699cd330a1134060898d009b7704340d683689b7310342114db784f604726dac27d1a7d36ce086836881bf0e0406f4dab86e20dbc48f4d899b5636243814db1920602743a64daf853234124c4c98907862612104c40506bd075628c820881bf075406f4dad852e0ae2691c03b05dd23ce1b788f2950b0a2c69141b7836e2fc23c9c90119b220b23c7c7930f1e1e02539c06714df00e40414a6d94e62a145378179030a29b2542ca73030e05f45364a6f94de05fc5c24a7394e62a140ba818114d92a165e08177150929ce5cc8b8d02f629ca6d5c37106d61c126d4c45b09a1355e6ab89149a4f0dc44904c5198a2349c1394da78ba2108a620cc41049931b6636876c9b4b10f421984d0857b04dc09e82bc9a0b09f46828784857b110c21c82bc9b4719742ef4da192220f1c47c478f84761e3a435c37106de21aa6c4c36f0fc1296e14d8a5a9aaf0f0c4884ceb840a129c44dcd5719d5131613c827d0e3912e625c84c48fb30a6414b87a08f97117426947bd91361f2c3de82370fb112a60078d88859b0b3425483e89b3f116c26c41dd895607726cec4c9047d35de14c893c994f05e45494c4384fa14ba2e2c479194d08660e882930a1a171410c45c19aee310a00ec45b0b81006600e80190189366e2778cec9b3333141ce4d978a0633b261dc2991875085e0e88237042d36562ee853a8023007400880aa9b2709ec15c493d84f624f2260c4c10461361662183b301c2361262ac29d18aa2eca2eec2890cd619bc6a285dc9aff35fc2e94d91883633b26c7c293053223ba2b5c56b0499363625385088a7b0aac29e4d8b806e04426c4c00d0189361e15480b089af129c26b85089b0b12bc61c4d83846e23ba6a2c2891a89156607180e70ab113c62788cbc9b03042419f4d7f8b3e327a6bec4f70746320c1df4c999ad20f8464c4d7b807204426bcc491031d35de0f483b2853b0a041fa80e90235040614e81009aeb10cc2694b1b83d22c6a05dc047017535162db865d1886079c1d94d3b84fa235669d82b29137351444d823d11a9351611c823b11451316262844495cf35142e94a8395722a0c0658ae6815b005c00680ac99970a7c66585949ae70a3426784030781191601b8644993f0a9464f40f785ce03dc63443a188020d9c1f083a09ae300ec1b44d6f862213526b6c2ff0679143614982b28883137428d443b888210ec2864d6b86f635a616c8c689acf11ec2864c3b987614ea6b2c2011aae054a6b1c0630185340e2948d029ac30dec20082d9073134ce2938d329abf00f401f82069abb0e041f44d5b84f20ae26acc2a91919355e100845d040934060e98d009aa310141e04d458cce335269fc299057134ee62083b29a5f0d4426a4a7d88f21422406c80d19d129e604d80d2827704ec1394a6d94f229b40c18a7c9a130f4c1cd4d0787c60f641cd4a6981a229a2317c63b0c5d2f2e1448cae95bf2b7c2ce866517952b7e0708acf8512310a109cadf04262b3a0ebc37f09d612ec0eb418f831e156a656c1d30451311604a8c44857b134410140c180c6020c00780c081a732c415e80d283df07bc1394c758b861652622c59b196101a6034890895b7019456d4ba580ca31da431c311090921161568c4487ef) (ReplayFast.packedGroup 6 0xc6e11e824c85eb0dbc21142d7899233d2164c4dd1b890b1e20b83ba857f0c7c199832917f909c620c83e882f70c4c15f414f806a0b5a00dc327152100560bd814f002a006c2bd414f82f60b24163814f04e20b4654482bf862e2a2a138c32306262a3a0a7c17b0652053a0fcc243195907de099813504a505ee36382c9058e0cda0b5c299056d058614485b70cba0fdc658415f88360eea0a7c2c9058e0cbc18f8bfa80ef183c1928a70809b0134067833100ed01e60278078815b113c2414079805201e2051c37b1a122b1a023c03505a900ae23c85f8804b00ac012838302bd00960128a43004a291c01280470c0a275c01580bb03be028c6f189bd148a00b466d862d0b0e03ac06d89ea808f00940518a47008e336c5224047804a028c0158df50176077c524844b08c618b432584b7094a292c23c8a35085627aa01fcb5313c900960568047005637d401f802508f605ec0b0802b017614940b58025029e142c1f183d91699053e01f802b1bea009423d84f508f2053a0b5c02b1bea009427987fc804b05ac0b0802b017600fc63d802507be0f8c3248335077225aa0dcc289175505ee50a817d144505ae1d2816b004a00ac19a862682d705ac1d683ab13e505ae51f83af13d10586015815f83f2015a056c0471499009601f80ad008e00ac22f82c70a520f9c13883df07b204dc51c89a9144637342e28025149902b6023802b1bc626a44e0803f14aa0c6c7038a4c807f00ac0fc803f00ad011e01585a50396011c0fc80570c9237d4132826b007e0cf4056847b045a05aa056c02b008e07e402b803f0176097413580ad1b3a053e1ef82650a4a09ac1f182290776142a056c02b008e11fc6fa4047805607e402b8de30c92011c05d845f058e14a41f3827107be0f6409b8dcd0b8a0cd44cc803f1322269c4cd8c7b06aa05f43f840478056117c16380a30a520f9c13883df07b204dc03886491bc607e402b833d007e37342e2804706aa03443ab4047937e26d44e28dc1136d00fe015845f008e0f641f18ca2805700fc01580ad00e20cfc677402b829e00fc056807105ea289c051815f145e284c015845306a204c402882d30bc217ac2bc816100ee05ec510861314a2293c0dc847103ed06e64e68a1304de099452781c9037221ca0fbca2f08a60afc0358a4f091a187c2528a5308f207da0b0c0ad05ea289c06780d1139a37f44df415f829e02b417a8a270146057c507817f193a18ac064816106aa26e46fe89c90ca228ca0b0c0ad00e2289c051816082bf0bd40a780ad01463814631862d193a0b440c38a0d0c2628640af833885a3028c056814f05ea3814631862d193a18440afc465142d053e52a8a31007e2934056813708ca053c50a8dcd08ba17bc52b414f85ea053c518835313822934056802b144e028c0bf815f1bfa273a0a7c0ad00e20cfc01f80ad144e028c3f08a4d02fe33bc50a403f807e28e401f8a2b146e0bd405680a31c0a318c3168cdb147502b601f814f133e28dc01c80ad137617c401f8a3900c60b444e540ad8072289c0d680ad0be10b4617a803f1456028c30785e50b760dca0a7c14f08fa26a452a8a3108ca028c22684810c5a318c2c582d114ae18144ed42d18146119417a844d090218b46318657070e0b440848e0a88fb29340a7c14f0942293c51982f500ce289c13283d904d60f8c09b83510bc611f46928dcd08ba0e6452e8387061e254464683df07c6325a2f1c0a3142e043c4f785fb144912860a789aa867327ec3168c631be5058619f87e0829f0bd4051814f134e267423281611322183c631833882c30bd44ce80a302c211742f189ac829f053c232844905ea123451380a30bce336c316862b0c72190c31789c91bfa26e41aa8d15033e1a5c250462f894206cc0dc8c83141d179e05185e708ba053c232833901460bd42f183510892289c31c8c631a2a183c0cf80af1385178e2f18df28bcf053c01c8153035a00e40a9819f08920bd405185e713720d5466d862f1a29179e01c8153033e119422482f501460d4468a8639067318b44fd414f80720bd424680a3145e114c1a8814f02a605840cf8339137d053e22e8a5105ea28bc1a884530072289c05183d907c60e641c38df30bca179c31d864f1a2a067c0a781df096e14941c389550a46254c25288ff183619a2309c5270a4638222ffc51714f9178e631862d19b512b608489d485eb29142568a2d148611340518a4719b618b46318dfb05e912b652180a3095a26f45228a2d089a37ec631862d0c2512b651380ae807f289c01f84ad0bc602bc4de45e38bc600fc5218a4508d2028c2ff461399b6291a2ffc44d14e237ea256c19f0bc600fc521844d01462914523848d035a26f41ab833998be37ea17ac1ad137900fe01f82f514a900fe2f1846f014600fc219816105ea29344e0844d14e2183a17ac5e3144e0bd40518338807f178c51382f5014600fc19cc351066e246a01fc5e3144e0bd40518a4d007e27041a9860f1236178419c8ca100b212b44e7816f142900fe51380a3007e06b42378cbf1561178e51780a308d217fc4e480590bc618cc4fd8a3086e70d5406683728bff11a417a80a31c1a267402986130bc618cc2ff84809c1b00e403185f080b301643094dfb805e37ea705c35113b5279e4f384849c13117430281fb1a0e13624f3c62b1942)) (q (ReplayFast.packedGroup 6 0xfc01a805900a200a400383df07c6012c029851b1bb60eec03b8469008e27945128a2316a633c466d405382720f7c1f1845b0a2637341dc805300ef009450f818313f9014e02381031451011e0c18047124d012e02c892a807f01446778015006a016402881390052001c012852907ce149c1ef83d907c600fc30c84690096077c029847b088a111c666862b19422d4c4f0405387c60f9c01283df07b2186402385270a460ee449c851b08b613641c18b8b0795012e01f83e307ce00941ef83d90c32011c003803500b20974135804b09ba0ee449c88ad1a92146a025c01500a200fc1f183e7004a0f7c1ec8619008e00a402c81390a52149c505847b088a111c1114047804a0eb44f0403f800e00d402c802504ba09ac01f853304021ee400a8029089e001c02880590a4e14a409c8035007e116c222853308f6011c02583ab0445012e50f81e313a9011e0258a28807f001c014844f00b200fc0298469199a18ac6508b5313ca07944f8403f804a09ac12e8007040601643dc403580b20144014800700fa01dc2278035143a28ac0c1846913cd00d62278035143e11a424084690c56328401f4035889e149c1ef852507c6060c22a80ad008e17f451e8145006a318c51c8a011469011e22783df0a460f8c4cf89ad062a33340ef862d18c6159402384d502860e0c0d3851313520ee44d78497075624ea056c183015a04620a2c62d191628fc28986068233070c25640ad8306070c2278ccd0c5a318c0848645136237ec4ed4077804a0f9c1ef83d907c627dc4fc861908d2000c0568077132d02b60c385fc80ef1134012864500ee26ca03eccef00a101660148051063a0cb46778a3480a300a403e82b50052001c02c87e900a2038401480070a4a01643f685230fd6153c3f387d304fa0a646f040518052001c012852500b21fb429187eb04ba09941ec826b07c608043dc8051095e01e411587c5053e1f4c11b8d3a80fb001c0148059004a09741ef826504d602b46fb803b0a6e042409382010256153c03e80510f7d02b6003802900b202b42a787e8815b0164012825d04d6042428780ad0402144c02887b880b3009408c805913ed0466012818302fa27d2056c5250fda099413582290f8a0f7c1f183bd1bf21f9203ec52707b2148c1f184d3034e116c1cd40798a26069c662839a80b3060c0bc8a0c80a728f40f28a1e80a3009402889f71412079c4e8405193ba07940f489d2809b250c4598c551269012e0128a0b03c6277a014c0251406001c510826504d6012c4d38181009a284c02883210052294c11582110f8d00a65098025140600a451081810a4e0994292826b08f227b4114820f0a12144c2d38a5080a3001c510804b004a280c4d381810fc5013600a80251406269c0148a21030214a4293813913da013c02680790aea15cc631856519420e345218a5100a237342228a3708c60bea028c0251406116c5178d2f149901364d3832f1485012e0128a03000e288412e826b1486042410089d90062078c02589bf00a233bc08c804c80a327b41ef83e30ab228dc1dd83ad115901364f680251406288413285230a4a09ac1148a1302ea083c44f889d112a0a642d38d04809728840128a0303c627b413285230a4a09ac04a86450452284c107889f113a22546588c4d1b69001e01285bb000e113c2248a04800f0c6402c84750b76171403e800700a20834012804d1bde18ac3198ca119ba014c0258a0a80a7014401285250a2e17fc28583a51966012c4fe404d8b76016423a83190b8a01f4003804d0c5a37ba026c0ad00a616ec02c84750632171403e800708d604c42b2804d0c4102b623a86c480a7016423a85bb0632171403e852509c21fb2026c05908ea16ec18c85c500fa001c29287ed08d6009428e84850c5618cc0648cdd07ae126c0c68a47140e00a40a285f5009a09fc0de4007841a171401289f5142e04bc22785e108ca02b400380530c5a28442ff8a1b0a3218842468a148a33149425284e1143214644a045c5804a05fc0c289f480fb0c642dd847500b200942e28a07142e113c028807c8b8b0c642dd8475004a11942e285bb063211d402c85e1009e278a2f0c02513ea00a42328cdf015917160288d31019218ac2e28c9d14091716227807c8633043c2dd847500b200944d189991356265c22781790632267c2e2805b13291716012899702f211ac056862b019234c410685ff135e33944ca45bb8b76290c02c80251406284c0bb84750a4614943e987eb0fda1c0c6da80d11a4111d623a8a43065e16ee08789a688eb043c15ac3331c01040e1d5892680b311d411a8059148616ec4d382b5020617844e6405988ea08d4012805900061f8c0c285bb134501666778475046a00942dd85c508d20ad408187e30bc6265c4c9844f19e601622f1c025030a271c2f0c0cf0e9d171601283e707be0f641f1899f0c3206143f145bb8c8a0ad6012826f07ce09741ec85230a4a24bc49688f5036220dc14c836510660ad448d8da30ba911d6677810f06430c8423a457b8866141a2bcc29704f60fc42bbcd4f023909661338259040113d6121857689430a646c944838552090c0df447f84f605aa17ac40d05e911f655a81791585117e14b8d9286e70fc41b9442b83a635921b9c27b1bd90ce614a82b8866316dc62c4107804a041a192c27d175d) (q (ReplayFast.packedGroup 6 0x62607a813d87060f846b440d9871600c406c413784ee36fa096c4ef197903fe5c780ff17aa05dc54d40ff830a05e453f40138cfe1afc07f812d0026072c1fd86dd053204f2096c1890db1004e00980ff8a861b52009c0130db9007e1b78c9480271afc0c486d9031203fc6da85db0ba2175432e85b70ba6199c13e8189087204dc33f8521033e0fec49e8acf0766326c07084af08a210c400f8013096207842e68491093218dc0968ce30d861b441b88db8825b04b436586731b8a0e84236861e88731afc33f869f08720fc461586988873062407f86d087eb068c00143e783a2094a021c5a500860e7a1e9c0650072117408343a38c76193206cc0db01b10e8614c840d1b290a6e20c8d9684a309443c2421984ee08620ddc29b03750e0e2008d108333149c0cc4373822621120bdc31f02f50d3e1918df280eb009403a42ab87fa1dd203ec26100f9086611b8218838f14940e3407d84de01f2119c1db0339085e0ec8cc283870fe466841bd84f60a5c20783730572033461a41b984f636fa0dac27b01d237820d0c40d187d063e13d8de08313152436a415b82160e6a09ecc290d3104e61408cae826f0a6414a86a082470fbc18c4101848e35f2044c28904760ada027c2470745007e009838301fe1ab435886af026e007c30a86170b3e16dc32e8c2709da0384257815b0d56102c338812d01121a1414b8123184a015407d81bc803f04dc1c1804f003e12bc09e84ec809f04e40708c27048e02242ca83a30d0a167c33386ab184a04041d782ab08a9007e09b851f07e209ec00f811d0b2a16742cf866502b6326c355840b08460f14352808919c61a143538c25069e0ea42d4401f826e09ec00f859d0cca013c0adc37b187213dc2af401f826e0e0c13d801f027b19c409c812d0cb6167c123808907461a143558297081e048c612805501f6070a00fc247003d04de1f8827b0d460a4c09b82351a0a0ae46f084af0baa176c07085b70cba1744658801f803e013e02786aa826f0a4c1f8827b11aa143466884af0baa02542db8c2701c204dc353840107420b6417d86a5078a1aaa09bc293186e19ea027c3f108160f1421186a507ee338c353401f9b0a0f4c21f8111073e00f45634013889e10e422184d904f604e41f380130dce1ac414e85b70baa0f0c3758233056e08d411b83a30d75004e354801f002603e40274089827204f41238cb4809f31540278695047a022409b8d35184d04de11e8c550cea147c13d8139025a04f409b80e701c606245ce81e1049a174c2ea85b70cba32c464d818f196a1a0435a8c59012e0a4c2e6849102b5063e2cf8675025a1a2c14b840f0a32048c2e6805b036a021c0d08d78831308f40f48c4109d9022609c8137170a2c6c5e1404f98aa19d428f83f104f604e40968137046a091c34a86b5052614340e881b911aa33442e985d50bb2173422884b10b6e19742da81a10112124461385c1005a038c0ad8219042e06245c6804f08ce2f6a0adc15902b6063a1f3c0ff0dda1ab462a86e2856b09ec149850d056a2352119c29705320a4c34886f504661aea15ec4af099503fe07f854f057a08d4242824309a60f9c1dc84af04f6235437843e781fe0af42a784850486134c11a827b0872110c26883e70dce0fec15b85d50b6e046c07084310d3630a434143e78872153c22184d101fe0af4242827b07ea08d412184d3056e17542db811b01c210c466883e70d05134e09484e0890b10e422184d30a2a113e37886af18aa1b9215ec54f057a03fc09e81290db212142278c1d09c112161fd84390886134c13d82b91a0a175424285b709a90af609c854f057a0954656812909c204dc36c850787f609ec15c82b51a0911ce1fa8c2881ff03fc36a4431827a04dc23940ff8a8a03fa15ac4af0baa0ad410340ff8a9e03fa18ac315095e3554103431587f636ba07fc43f0886141c2ac86f30dd2159c20886f107f619dc14c827b025a04a43478c850b7e06e446a831519a2174c07f84510b3e199c287812319aa2fe4357808709c6137c24684308acf04e411a822e857b04f409b82bc8ab31bcc37886e90d72139460d451d846e09f42c1852c8a33103c2df451582163762287c139027a04dc1218cad04aa0af2276c3ef0f0908ce1548139027a08ca270c29705261a1a26acacf099703846ec44bf87de3412198c3310ba912e62e98d5a895b2b9c23f42bd840203d415e44858de21abc25a86e488eb105c1fe837b187214541de4463846e093222accd50d65113e14b82990d25040609c813d020208a435144458832366a0d7c1e3035e124a217c25504510f9e04d869c87b3133c21740d781ae161421143d7802e003405543b981ea3762150c1d3048608120b8c29702e20a821c6c4ff09f200fa190cc2d08fd0c6613e8d3c862b09ec2b3847e85f716dc32e8d84856b03846ef429f8b6e19745678c490a590996040807f004108ae69a8c1e844701ac184420384fa36b20e1c65b0cc6167c2cd8123037b2b3c3068cb0833309ac291825d004a080426c4015802a374a0a2c0151509050e00a8c508233005425c4103802a223a056c015033101f600a8d4280ef00542764059802a31aa029c0151845014600a84be8097005465c4047802a132a01fc0150889008600a80208013002425b403d80ce16aa01ac03d199100a601d82ec800f) (ReplayFast.packedGroup 6 0x10343b5415988321702026c41f009a04aa06ac0d51b210136026837b083e08c40ac81b90b5615420acc04d04620dec2a185d70372229c05884dd055a08240ac42318226100c1478549078215040e580468413088406ac4f30c19013602680d506e224aa06ac0d5009a368206ac1cb009a03542a0828f0462361c0dc84a907aa0f841e08c3d0412143a118c50f0462101426b83dd041214341b241d1919e0a744c340d5809a368406a804d078e258a06ac1cb04f6013426985ab05ea02cc0dc88d903a2217c1ea83e1056e0d942ec809501a90bd62818cbc809b01341b888ab124a31542a4892c809b152402683f10a86194420684230c2e19742fd404d8396150c02682f5078e195c6eb896485eb0f1c31782f51b6a25920dcc41b114e15d41dd404d87e206e4026457d813a2402269c3f109a622bc4988c55127d143e1f88dab09a606e432244d386e2192a0e8c8d904f6217c15b85d50b6e19743328931176622ba0acc3f102b217fc0e88239881a15f20e8c9031152235c43487df0272074411c850e82b30fc40ac840d177219b433785d10ada134c211415990ca19a40ac8c37129e08f43d9415990f623740ac87f48cd322dc4a7885a82b3056410c4665924204e4458457d884615f4643465b914e157c28d837f1b3e0d7a328c9130ca222a232bc04d06e20fc4463888d130e0a540c78d0503ce07a46688003012a36ca328cc5512311936326877089a7107c1b784d318f221aa17ac40d07e2107c2ed85d108460bd42698371051237ac48e433b85c20cea327c28f191d187e30f876c8c9b1cc462a877a8c9736841e388c5026e2612324c1151ab9102613b829d046e1022322c8fb10e2253c491462f92aa244c4a7888c8c0f181c052802088ab09dc22a440f881e1be2065cac51532032c57b45e38bc61e7a316c8a5122e12d4488462b9a3e33bc02746258ede0f1c3a94559848a1562310c3350221157e1ea855e8c3f1ddc25a872e8c37099c6704619829635046a546078c0e0082309c1d30a0a0512308c0571951145e2898517040907be01281ee8afb0a8c42e41d58362099c0ea82588a130dbc4a64127855a049a1ccc0bb0afa0e6225ec301066d011e291841b06f6364426c84bd07d211e428480471b0e0d246ff460d86f6046427582e51949181e025861a8c0b0dc41b7891a8bff0dc447945fb914217ec48245fd83b208a20cec37f033917ee5d9890c8bf30dbc4a545f186de23f22f7c36f1291179e1bd84011699178e25a878c8b7301ac01045b59a9a0e0c09e8dcf09c115e609f854912d515de13d85768017333c005455585320fc461444ab9a1612ac6b3450788a2156a1e5c281023904fe4b6896b0a9e25a4483813f0ec617e40e583cb053225ba09fc969120e1d8c09f85ef07970fbc6148842827f1d8c2f7819f127a04fc2fc85e704fa0ae42ea85b7196202546f080e1097e12bc41d827d057237ac6f085d30cce048c25f84510a0e221c4c086e111860dc4206853b09620f2c24e849b0bda16e2283c3ef04fa36fc1c58980827f09f415c893d0bb617440cf83ef0bf2179c09f857906e2141c0c489268a0f09f46f5897c827f067c49e812304fa0ae42ea8de101c217e425f84af05160a842db8cb1012e17642da85d308a20fbc28f82491542141c0e7813f0b9a124424c86370aaa178c47087f901a208ec61945e787de09f42f385f08bf3150c4b545f5894a127424d855b8ab634522f8cdbf12ad17be14a887e8adf15bc2dc45e987de108c2f485de8b67113c30b85b7179512de25b864f0b6516be24c855b8c7616ba161c2c30ab5002e161800a8aa70b0c2a945af858616ba2dcc2c30b7116ce16185b28bd70b0c30f4561858615822abc2c30aad179e161836f07de21d44ab86c9052a31e42068daf0246174c22886670a7614e424e849b1a2a129461845e39b7e25ba2f0c6170c3a35146ea4579884610344b7450f98ea296a1d1cd15074612da250c50f0a5906f60de857888bf0a246df42038baa080a152c3f9054a070c6658db685870b0c36b430f88f20c3a161c2c30a861b7a162c24b02210b0e360845f058a0b0c2b885d509410c3e187806b0c4513ae27984eb007d173e14b8cd08b8b0dec20e83bc8b83140c15745bf882230ea0cac1950326173a2ddc2d9067d16b631184d900d6024408180c488bf117c36945ab856202c222fc45f0d8116761a2803e857b19742db8acf057a0eca2c2cdcf0611160e20b8cec8737016401082e7073514360208c3c88bf04a436b845f0a1a174a22fc45f0d11143634482c50586151436f850d0a4216a41fd854b0db515d623c820a8ae70b8426645678a0636422acc1d31ab114660e982431839121616c850f0909145607080951931143e25783608a1b105436f44e1868e016226cc41b158d00f623c803c89ab361c31241278206049a269cd2712b1134622784cb98ba04e2242c40111da0ecc0708663188a16b2236cdc31959119e4648983096a262a22ac2951925113e1f682f484f309e46df4443875e0eac5b2443f832e024a21cc25f18a509965b283ab16d5004e0098264871b004c1c6402b802600aa00ac01300290b3600982cc8233004c08c41038026040a03bc01300ed0166009805880a7004c029405180260142218c0130bf1011e0098046807f004c01f40218026008215ac23b0569))))) (q (q (q (ReplayFast.packedGroup 6 0xfc420688fd0846185c2db8bcb1219029e20183d8809b0cdc01d833c80970a2c625402b87aa33e200ac293052a1c82007c41f0256005402381910516037c20d81270292003c05381b0802b003c0a2841f008e00ac095841b0656013400a816d18da012c1dd83d507c20f8c1bf835f02960b6c0d0404b81be0a2c23c8c830602075c09284a903f2012c69941a18552184a0b6c015001e107c023802b0256013406f841b03420eec1ea83e102da0cf41b280a5002505b620d81a107760f841ea855902da107c0ea824906560a2c38381ef03e214dc536810d06bd07c6058806f04be042428b41ef81be0a2c0eb804b0106049432a81ef022106862ac816d083e075406f824906560a2c0f8830103ae012c01081250caa02941a381ef03420d8a0f8c6590e0e36ec5364015801e107c023802b025601340d48c6d0abe0f743208365002a075e06f828b0162181c1308c4a83530efc1ee855f114e037c0ea81a90c820d9400a860683530dfc06f81a908660c141788607018a029424441a98492082c0d480b104be203a0eac28b0292029c07881d48353088401f414b89ba075c39d823b0e15051620f8047001e00ac095804d0b56088465e8145071a0a2c0a582db0caa347419f41458a8631b200ac0a50189003e20f812b008e037c20d814506f603d467683bb08f206a415681270162003c006820b00260054088839f1a0e07b41b941a9883e04ac0a28047035207c46b9855083e3107c0958231008d075e3bc83211b8906ee399836b0e6905160a2804d0ecd05160e58047083e04ac12485590a8621942a48407065601340a281d703761da20ebc24901be106c1458513109e075c0588cbb0c22186425e833709d600841da852901220fa20ebc5130492097c6e1851700ae36020a2c047083e04ac12485590a8621942a481d70656013414580070c4a0a3c05884a9197607c427985130c3214dc0a2861b02210a3e13e82490516097c6a341f18492037c14583bf00d6012c13981f1036106ee68684be805700ac095404d883e04ac0e5804d0376011c6b9841f0aa208c61bd88a709b211e406f828b0b5613e4254806b0caa012c2d6814b085200fa015c22106f603d44538c691a5a00ac26c41bb883e04ac026804703530dec07a82d70492229c26c81a1807a0442026c41f009a04aa08fc29905261e42029c38b1a0901360e5827b033e068402681a900a60ae42e985d50cce16dc40b8949080a0fc46db809512f2371426e83dd06c9014e0d4827b057206a4029834d07e217542db811f184d06a614c82951109047e2ea865d0376047a026c1a104f6011c2d585190166013415c85410ba617542db865d184e06a40ddc38b09da25da0d4c87d11be1fdc0d481ba838716dc40b8948834309ec02385590a86219415c85430a9215644328053069a0fc40cf811f0baa16dc1f88db7012a174c333855910ca014c0d08dc509ba0f742af8364834309ec6f5897a823f175432e85d30cce1b3c4b2896710fa1e14621840d0a76371422885f480a709ec15c827b0baa16dc40b89451bd6252a026c293052a2182023c0470e8a011c3b380470e5a014c026840f0df211142a4876b052e09dc3b485dd0a7213742af82fb1aa50136023872d009a014c1bd83f1023e193c2eb82310ed21cdc17a8293046e1d5c0e1835518c1014e023872d0ec209dc62a829d0ed216dc2ea87670a7e34fc3b540478342014c023804d1216193c48682f511fa13442a1890e8343014c02389050233315448685491215014e4508047809a0464023828f034217bc02982f512ed068613d8963053a072c0afc5b71102175419c4047883e04ac0898119009a0a3c0af81a1008e06844bb89790b660bd44a441a187e2258c4bc81a10539057e20d81130232013429285ab056e0b241bd856708060fa4048815f06020164266833505890b26147841b023214f44b1840911c90ade1478119009a0adc2b3897711ca0bd41498237186e252215bc96318aa25da147c1191179011e14784030396011c1e041bd8a0608ba08cc04d056e0dbc08c81bd0f161e542a4879d18aa0bd43cc41198a9214341b7850f06f611142ba81190532252c2ee82c9114d15d608c85088a1f143c62a829d129616542db85430cce17544bd8dc508fe137411a83dd0cb5143e4a289650a86259c14c85dd1b8a088426e83bf0abe229c1ee82ff06fe0d7c16d803e8a1b09ec1b788b50a86152408c88c1117e22e46f58db482330d8416c82211842046215bc41f056e04aa17acd6115be35aa15bc2b7009a15241f8813707e20bd41bd85d7088a25ec47382930a3a08dc2578c371ac2253217ac54312f631544b342b7809a0fc40de878b056e185c211840d025a230215bc2b707e216dc32e8817184e22d42a488bf0f0a12bc6b088b905ea185433388bf0f0a12bc2a188c1081a0a6467f84d7888214e217ac4230716103427688c10a7e22fa15bc3f10baa176c2db865d0ba2205c6138423116a1034460853f117e1e14257838b1ac222e2026c04d0e8a0adc0268766856f013415b872d07e20bd4231862b0e6d0bd613b85d50b6e36dc14e87610c9e0bd2269c37b0bad0bd632e87690ec20bec1fb84010ead0ade20f8bad009a1d9c026872d056e193c3a783c70ec10ade1f882318df21da462a876106f6175c39b84630bb6174422284230413) (ReplayFast.packedGroup 6 0x44c68180510409064e0c98706898b224469b40f786f603da25bc43708661442252c2870eed0f1e4a883c7123d1286007874b050e1c5224ac985078e2502220c3c310f910f60788110840716dc101407798fe002603b800910cd0e8e21e8d7480ef01dc00488a085eb1cb41b888aa80ef002403b85431215062648a83c511f101de0048077121504961e1876080ef0024487800905ea15e40c480770a921d141f888d1121a198414485b30cd6049447e83c50cba241425088f483131d14206882b188e0f0c1e28405120a062447a42f58e8a152400782a3081a092417a890d1056179c4068905095e049426b437989ca1cea1abc4510b5d027e146809e866309ec1f884cd06320d54649409f899e3542004c09f0012220204fc09f001222f204fc09f00121d9a0b0c2bb099a1d6a04fc16107b2027c0048d73060b0f0c4b141618012058211fc40d109505861f88c2b108d048e3bb871b06ae1d6a04fc0090ece0a5400481cd07b225dc25f8c95095e0dc41b783c31256252467b89628113316442440538816311a004c5490011005614c83ef060a0f0c1b781228013002442c808900ee014c39483f1002a150c198872a80a7022403b83d90a86219404f805307de24f4682887b078a0f0c257887106c22232029c24900a5027e449829904f60fc449e8dbf031e21e41b883c301c221bc09e888a81131c942a18883011204fc0b0809f078a0f0c438818911190586124829900a502261f782490ab221940298c291031014e1f78d051b6a12bc2e9866708823712004c00907b2014c3968543033e0a5445f83ef192a34141b8836f095e0f0c09188c7116e0d84459405380a6002412483f107b2150c1bc83a301120f0c3b8408984fa0a2c1ec840b052a132411f873f0e1e02242ea8c9302c20f143af83f7890a1d521d1c3f1052a0cc612483d91a0a306c2578440824709f420582b91a0a048c19885d286f30f6414a877b04f60de46178dc486f313742728b970e79014e00483d90a86014a198c6670661014e1458249033e014c63c85d50b6e0fbc14a840b04fa0f0c682812308a232541b785db0ba6147c0c78aa11b6e073c04c80970b9a063424c86370c7a0d0c2c4858106f203aa198c451183614ec26f83a280a70a541988053127a257a029c3f10492014c264851b09ba17e46d3433186620f141e189430312261a198c24900a6132467b83c51259014e1e1827b0672174c3338dc50cc213745cb88ea8013014c004402d8572174c1e186670ee2198439c40098a860fc426282950572174c2ea86670b6e1974198871d0cf21c7c6828123031e36dc206853b1b8a0c14228802d0716127424d84a507ee0022198c769052a048c24a83f11a0a114426282b90ed617542db85d30cce0a54206853b1b8a19f424e84a50c1612da029c05309b60ce42ea85b718b2207a029c54300a60fc4615884a80a7014c09f824904f60ce42e986670cc237141e184dd172e0cc463d882686630cc419c4053883609ec19c85d30cce371426e8ced04f60a541f883390baa16dc6158c271092014c42044f3891a156a276c50109f613aa1cdc401073505fe0bf8ad689d70da463e82e50b39061e0c38a77176e05fc5c84329852209ca0c3c18702f20614540418797b205dc54e4181830e0ca40c0818315350ca6543818517e9061e5cd8bb5030e29d20a4c4eb02920ca2275c323065a0cbc54644d995260c74547415b821636640ad442f8a16363423c84d884af095c21741d983b22bea203c02100b2101a266c3f90aed12f607680f1004104d66c188ca826704cc09a85cc88bf0ff41ce429f85120a7a222c3fb18510ca6600832915250b4615f82d08843000c54b8185182d0f9e14183e6854b0274152424599b21c6203bc1d30552044c14588e300ed06fe66c871480ef09144078077037d1066205896e86d70dac1b7874e87db0dbc3b4435987da0d62207c09d0e21102604e80a10e3d101e2018572880b17c43a2411f852e047a1ecc00f0af10bee14482fa81130a4c04441af830606ba1e7c1830b4d0dce14a8299052e1e221b1c5090ed50d7e66c883086af0a541ab409f90f6027c40c43598bd2177c24b83cf06b10d5e24b812286570a546ad42f585ea1d12190c2e100910c161f7845e85eb243447e8c1310550b5e3ab84970e2d066e1a4819a85930a0426d42b792fe0472147c03b05e509c61e3880284c3079c1c58898829f042460386068297052c44040b786ae053a05ac0b7016a158212fc52504e108e620c853c846710dc62b419386e21f8a049c193012508c627e803e83af0dfc0eb41f1860201ba0f7ccef0cb208ba0ebc4fd046501e603c839c83ab006405841a9866e064419e41a183420e1c1c4810916890686601810907162cd20c8c03b1ba105b6001816d030605d45e8416d97de05e45df414b81721e6a0a4c333064e2a2a092c2890295003e0e5800e808f106c093400f801e1d14023812501ea35cc007828b083e05b42a885e7099209241f885f10542146c26e814882db011c092841f046204aa092c125001e242a0a2c37111e904960238543024a07542a4800f028a04040c884dd02d9064606f81a90c82031c303416d87e20524210890510ce24344878289054614e40a5cde90cd5052611c890e828b003c47a83c71209049600787450a92150c007890f0be2)) (q (ReplayFast.packedGroup 6 0xa7c2ea831b02a5056607982e71b1618d20a6c5490ed1046e0a6811b0e7505362a4814d090a1cdc0768153878a1d020a6c74b01da1cf20a3c0f1003616d417a41438ed60fc413c8744825b0f141fb4125803620a4268881a82371de4076874881ff01646b440f796f60eb460640f181ee241408d80f701e21db442083f118562222078c0f1025a03fa08dc0f701e203fc10e896281ff15e4182854301e103de07880f701fe04b448540ff81ee03c413d80ff001204b40af829c82330cac38d40ff81ee03c410e80ff02320a742db85d508c608e4472411987d6006c0ac881f18520a4c44b40ff81fe0a742db85d508c608e439d40f1823203c4482411981e20a343b080f181e2046400d88a081ef0f0c2bc40f18236006c07880f70b6e175418d880082370a640da829907d6006c07f8c29103d03fe00d872c81ef006c46040f1853a1cc4669882481db19846168462814701f4214401b83be006c03b409f905e1c545e5882880f7047c15c405189ee13d2023c56f0ae1010e692817b18ed00b601687aa80730a143d5401b98fe00e42a1801a8073006c20f85630a82006c02880431a3a043c05e84bd00f608e4023809f09fe00dc01d80390cb206e45d280a3091203b41e3816c81db09c43f4407b8af2006c0218d1d017a12f4028810f00f634ac2628629040e31944048103002600dc01d863501da01bc0b640ed878a1fa203dc043021e074c0e28cc280df0dac302875a8087006c2a0801b0c4601bc00d8051017a02fc25e807b1012040c02180ed01ee0dec0578321037103b611a830f014f15e419d83c507e206243a8822b1069010e0fd804280f7006c292806f03be029c023805109f213fc07683f1017e02f425e807b016608d40788c6d1b4225fc115824d10a617542db865d02360ecc1c5884081e3008c02882350a6a06cc16e80af00920b8c1c68c65091603c407f818708a20494202824d0baa070c18a41258006108423e81a3028e1684321849f08ca11c45e840f187e203c4202827b049a17542db82bb023903c638583f10afe1eaa076c2ad022607d40f5814d0159029e00d8051061e15e419e83c5078624c2037c01b0c4602f405f84bd0221014620e82ae805b3164385401b8036074c1218cc302ce00b4084806f1ab2014410385a51a2e29ba028c0510036074c016806f17ba090c6ac84af0af20f0c1f8835e811316dc32e852d011101be0e982430212330c0b3848300de081c01c8629008e346a037c1d30486330c0b38483094e05bc26a402d8036074c121802d1ab22f742bc83c305a20492016c01b048600b40e08110805b10f4023401b82ca092412280a7005a0f04016824502ca029c5ee8249056a03c40a98d410af2146c25b82f3067e01bc00d847f03d901be15683091a4a02fc0e4402d82ca09240378109098e18a412c8bdd0332091402880a70af20fc4156811301da020403f8169017a050c13a81ed06c6101414c8209005905a60e48d25035103b62bc81bb03d901be0b284bb098e091405384190af209241f882ad0226125407680f103fa07cc0ff8103024e340c1ef803f04e6065c25e806f02d20c0c53682051b12108a24ac165056b092408841ed878607b2053cbdd049201441f882ad0162029c02380b301e2044404f8039092906ee2028d890c0a06ec15a8768892b01c42578513077e349424a8363080a18146d78768892b05b46e4840d01ae1c1a23fc6050e9d0c563ad84a50e35070607a81c0848b059412280a704920c541e0c109040e00e40a9431580a205945ee8245014e15e412483c1078a0f0c0a987f708fe24cc47b8315126911fe0a98a6d0813349419e415382a612dc28d43c182ca091412480f11abe081c2d28368840b185c2db86150cce081462c87af0cc21e9a122c05102ca13241f884af048a15e41e1835f85a21dbc3b88daf0e8d0b46482828d92ce1554420424584920ab4058804701e2027c08881b90ca600ec244404781be011a0b2c051083e154207bc80901ee011a04fc08102210146291828d013e074c12181651a02330c0cb8167097a01420f6c40b07e2108c30b85b703da091204fc09f17ba130c053857905a20492122c2450eb10b461af83f105a20d8c202829904110b461af809f17ba130c0538579078607b620583f10846185430b861d0cce16dc2b681ed0cc2201c66082d086bf027c261828d1aa1029e124841b01be049c0788d7b040d027e04f80a706c6101414c85ef02c1029e04f80a70af2102c0e083f101ea133c211839f0c2e18742d285b70ada2ec467f879285a30d7c48141ed91b6205c469409f814e027c0e0c579083e26246ab83c305320fc43b98c291099029e0f683f1014e07041b1840505320584104c36f185220e20e0c23507e20ab405881c105a208243bc84230c2e18742db856d08fe1e4a168c0b3051a0b441e040a783da0ab405880bf017a12f406f80a70222004c20443c786d60f1a204cc6d078e12546bb8da0837f06fc3a142d187e2157c26e890b1b4e15ac204895c83830a3429182ad022607020f6c2ad01620a3429181131aa20b440e0c1ed038209ca168c2ad016202fc05e84bd01be011c08880371ae101be08484bd02d201ba15fcd25174a05ee23d83be80370b4415f817b00351066206841889af0f545c14285850a0fc408d42058dfe19843874051855a) (q (ReplayFast.packedGroup 6 0x11542e985d50ada0c6425f836f0b6e12c425986cd031e32c407380e303c2025c06880cd0b9a063424c86370aa617ac1a1815d05ee0f441d48060806b01dc01a400f814e31fc004807700320f64056829504ee003c19c85d50b6e0f14058894307e2063c28a83ca81631304058400f84ee003c0ef8077067217542db89890a920742058c07712f102b603b890e814f31fc004807707e200641ec840b014e02b422a836f12be15244ae40ad80ee1dec2a480ac814f01dc00c83d9081631fc00480358e9a01dc6d8890307e200d41e540158546147c63c8c1b002a175426f84e3074e0e842b8849b0cba16dc1448cb10766326c0fb80a6815b01dc3bc40a7812e11442b7404785120fbc151840d084632246e38617093a126c26f85b70cba0a7c08e83b306ea025c2598046813f09dc19c408b8ed601de00c81cb00ee150c2a0808a811f003c00c408b92ee006400785790816242c045876707de17bc2f084228117006400785790786258c00c8977001e15e41e284851255007e14a801f08160a0c1f7851f052a31e42e985d50bb60c646828c950b6e12cc258818f023a04cc07380e303c2025c06880cd04a6063424c8637068617ac2a985a905ee05741d4855c81130f6400c4039807210e2037c5bb070604f403f84e080a70fb44a540399c0600e2024c19f003100e613384aa806b0dbc61f402d917a2ecc4b14019803231fa00dc0f9022a037200cc02d006a0ac420e852501e2044c00d80190b560a6c1bd83bb03aa12a42e2806b0b5a0774062825f011e100c1944019805a006401a80b1007210142a185ef02461c9a01cc019006a15e405883f1081600b40048543084600e430b85b70272307c41e403988160fc4211861d0ada185c2db875b037e046420782b6805b00640168405006a150c02980f1017a006c037808b002607642f788e505260582016c035083a150c02980bf01e202f402c80b107e2006c164802d05360dec1dd81b90112043c19a80430b8e05b41cf80030ffe12bc29680490cc61efc2cd81e300710226016805301e200d414d8543017e02f402c801b058901261f8801b0592012404f824d0112175204fc90d101a20aa024c7490e6e1da428e872c805b00d42a1841d055e014c07880bd01620fc400d82910a4a044c2bc840b0092022c08780130b8e2bec13384ab0846185c0b685b70059022e05f8543017a0164088833f05c200840ec824a809300d42bc840b0a8610741578053017e03c405e80590166006405883f100360a440248071021e022c69581c70b8e08940b680d70e15022e6638d23073d012600c80350a8610741578053017e03c405e80590162006c14880af0562149408981110116076428084fb043e040c05682e9073e1f2c024408b8036092a029c6230069006607880350032022c2d54019803602c4148803505621494078811300a6150c65e8623003212a466484ed013d014e00d80b1006a10740788cbd061e150c31180bd017e01640298cc50b6a18d43298cc9022208d405340b18a8200d204fc43b03ba04ea029c401073a0e7c1be82e7024d00d607880530af2106c6768035023602c4079809f06de17c42aa8838813f0fc426e840d0846369c30b85b7188e027a079c03501e2014c2bc80b107e2006c164841b19da137408d80f30ed210146e2866b0cba0b5c29740f3806a03c402985790162106c67684dd02360fc46d384a10e8502c607880530af21524079408b81620dec20d83bb080206e403580c505b2022a058c37b08360eec15680b1037201ac05e80fe823700d4029857901e20d8c3b58137024a046c079c41b19da0dec1dd81130a46100c68780f31b0e07640dc806b0122101a079c41b19da0dec201842f073a03cc0778127039904de11f8136824b00d41b1876b0a92046e04d894d06b225ea01ac0f100a610042bc841b06f60eec08d8d8703b206e403582d91ad20e6c01a834706cd046e07880530af2106c676837b0236107c2178d61037202c412a8d510aa1046e2bc80d58802044c20d837b077633b406a8529068a343a029c0530236049438b836f1071049608d8053024a050c1b7855511f9050e08d80530eae1d9c143854907d9049608d805306c5046e08d80530816006c09b812510421c6c268883c824b0fc4205801b028e0a040a18dbf0249050e14083f10e2a108c30b861d0a92050a0a3c81d0e2616cc2a48822826f0fc400d871f107e209426584228237102c62383f100a6108c30b85b7037e336413c875e80a703c408d8053026e0dc40a388490a9216d441a4147890a20ca09bc3f100a6006c09b8821050221546df882c826f0fc4205811b0846185c32e85b70c2a014c0788401069a006c2a482c9056e025c09b851f193614b414f845106ea16a42478499068618da09bc01b10ae208c09b882e80a7046c078805306e2051c2aa814d0b6a23e20a6c0f10a9224340a2c4850289051e00d811b00a6051c1b880f1029a15242da8940829b03c40a68919090a23ea0a6cc590b3216f404d83f104fe03c4614822b049e06940f181e511da16d44a1414791821554450405380a6046e08d8716828715b438e8d4502d5046e078876b0286051c08d876701e20764154814707e210041238159029a12140a9874504fe148414c85dd1b8a12e426e822d039e17340c583c50e45054e093819307b6) (ReplayFast.packedGroup 6 0x160c05d8cef045e08d41058c6f001a048c26b8dcf039601440c387d506e61ffc02987f680fb33bc28283b7076a082c03e8c6e81bb0d2c1778211072901f60a68149000e01f41ae83d680fb05340038503037204ac21283e9002e14142a680dd029206e402481d70c5607342d282a7039210e40fc807d0452084411a802d030e04d412685d30efe335c40040dd829206e4282850309ba012431581cb01ba0a2c0d58257046a056c0b240dd8092075c315817103a6090c06e816e82e302ec0a181b104ce04dc11484eb046a059602881870faa09342e9859f0172071c37b40b9817207dc3bf40518c3e05940a5815c8093001c09c841700a2160c56385050cb231bc0068149009205360a68a41033226820a6c1a903122692028c1390a9a04e420b80070c56069c6d2814d0212163c02882c704b60a2c1f0837f040200ac05782bb03e607b40d18ac0829b18ac0d38243022214cc0a44139801e04aa096c24302120a84103825514de07e2028c24303a6037409c8b1500a229bc117854d19d5037620b824301ea2b1c0f7813881431c140b88708811f027404d883880ef1d74050871c801f0824037808b09a615e4096824701ba00d403b800f043a087c26e8203029901de0968077047a023a10fc21d09ba08ba10ec411053230bc5dc408b825a01dc0458046828b05145ce421399060eea0bfc631038105de1ff84a28243048403d413d827a05fc0bb4211886a0b9416541b98372361a104c06f09e204aa102c3b3193633a41ab420389a6319a100c38f1b5103de07b83af07562dca0a7c08100fe053a0ffcaf1075a2b4a0fec18914c507ee5308199158507de64f880083eb07d457a81a315e507d60c481a515e107ce0d28069157907b655f8069158502461fe837b158e02441f440c58f9a13944094009823203140048c3683d714c43044027804e03ca0f0c46903bb03cc4ff81b683b70034178414d84ca0eb40a641d98eb61c6c24b877683ab1bec0da879683a325744c7849710a9073e08b81150025071e38084ad0e1d070e0e181a3033a300a0e1cbff031a302a0e0c311090103fe18880fe81e70c4407941bf86220b520ddc31105a506de18882fc80d30c9c03441b586da01a20d4c32f00d1069618e806883470c5c034419d862601a20ccc33300d106261968068807309a401c4147828e062209bc26f026d009612e8024832b152c0964193813e0b320c7c6270291062e2a2818a831b0c8c034418b89de32f4095416b831605ac56a820f15d105ae108816a8317084c571418996ea0ebc60840b98efe02e43d8407389ae01cc1b283bd068a08c20bdca8302f629a4551418582961d9a074c7d701d21eda0a4c149067e01a20bfc355036d024e1f08381012600820bdc0cf019a297a0a9c33d02a601a20bbc13d156e0d4455c4171859e01a2048c0910b7101a6034854f125505be0868dbc82470bbc6f882ec809330f422d8431071e0d14177402d805a258c25a8976805b048c0168129009100b6466862d04fa00b2056c4fd03b633b405640dd850209ec06e4047808e1524037416b842a2b420b4c01f00ed05960b2881082cf10dc2bd4165900612d43df4161855601146ec40bf8a42147c05f41278712049a0afc03b19f505760ae8a6b15c205dc56e415d82ba299c0bc8a6482bb06140bf41598006372c6538a7a82a7054c197832d062e2a420a9c4d906660c7c604414d88862fb20a3c3ab075a2e020a2cbc302f202c20a1c25510a104f65f08bf106a62aea09dca6d0fb504e61218110826f09b40ca40d781ae1eb42a587aa826b1f743db8c550fad00961358025040104b600f80608203080c567405180a2040205bc1a3016d049e1938c5b0b15049624685068013002409a41238012119a08ec0090f79046e00487d8823300246c7411380121ada081c0090ddd03fe00483c881e700241e640f1801223ba06ec0091145035e00487a881a300243d040c58012256a05fc009131902f615e866b19aa13742c140b3830605f45c840b197b22edc0ba8bf680c7018c69c40ad834e0672053c3bb0b260ef204fc5270a5200fa047c0090ff5022e62a800912c10226004894680ef002445d406f801225c2016c2970572175432e802d12ed01a6004892880c300243b2405387e60c92024c5e30f45011e0048972806b0024484401f801201a200cc3790ef100562098170801f25d4004c0190396022400f8015001e002401a8047078a12144364047801e220a01ac00f0a922202004cc7f0012003c01a84d110e500d60078724803f003c03b8884802b1104007c01f001e31fc004804900320f6401a809f0bb61744227801500320f6463f8009013e176c2e8800f089e103415185d30cce14e42ea85b7008e014c1f883cb074e02542b8834118f9014e4a585491291011e1ec83c312c615244b2403580320f6435e84d1078623f4482890b080215244868145008d007e3a28c7f0012003c00c83d9006a007c1e18761078a12143a7401f98fe0024007803500320f6400f83c50ece15240378752803f0f645cf8549003d00d61f882a3081a00d421187670a92014c1988756806b09dc1518c90803f0f0c3b7400f80320f64024803518fe002400780ad003e00641ec852b03be01dc096864c806b31fc004800f05060fbc295851f00ee023c09f8049081600d414a808b0672)))) (q (q (ReplayFast.packedGroup 6 0x26c3f9804b01ad00f613d8783023e0482019c1e30f921ed43e185a70fa20e140ca8daf0f9d00be5818b11163a05d400fc20f0f8d000e0288067000a020c01b80491a4a29cc0848003003d00b64888803047623a2001c069031a012405f836900062d040c6838903c600b455a80b717a500b60ba80a10fde1f2404e820f1559007e0028069031a043c5f74005821e042403183a50102001400f803316562cbc1a8802d159200bc046819f165a11341a881ad161e35bc2f2863b1a2a2cc2017c369154a03343ab402d805a031c1b4802f1549007e002810f00c6007c572802d018e0da409e8ab7005f1d5c0e5808e803f0014087805117be2f842248109164e2d8c06d83a500aa03cc01385ed041a18cc69281c108d62eea002c051039e04241d28005003e00bc5b680db007a2f14107805b004d00f61d2810900a2001400f81cf005e2db406d8067008608341858aeb00aa009a017c2ff00ce0e9407986030c02161c2b280c91a32124c0178ba116de036c2748bc700860f4c1068c051a26079c1c5800101d500be22483a501e617b431986011a32109c0e0817d08ca2f2403383a5008608340178cab16e100be1858aec803f2cdc59c844901e617b431981c108ca2cea002c051039e020417f80670212018c1d28033003e113407986030bda318c31985f7007a022c00281bf1402068400183d3164100161d280f30bda18cc2fb86030c720004002802f01262c1c5908027041a010a049c44d06a2070421684650932067c554808d815202bc04680d481170e94079860318c611345a18b2516322c2c307804307a62a9c1068b4b005a0e1c56581bf00aa0014013403d8306109a00fc3a5010200cc0848b41168e0d4401e8b17003e35ba02ccc7301e500f608483a5010200cc5a08b4700b22d241a88b09039e019c22e803c80b3007c1a7403d968e114c17f83a5020e2c8c107805b01e6180c3008c631a3232dc0dd40338712049c01980ff0c06318c2c381bf088e11642298b7d007a2ed2028c337005500f669481df02a900ae01e8189005500f601e81a3031a2ff201ecc01033a3022015c1a500d22fea00fc59701e5005e00b80bf0212052200bc01706f6037c03f8089005600f400f402b812233b423c8d8d0486331200fc017072e044200bc37b01be01fc04480630122025404980ab01a20384085810919da11e400b83610092001c0a68cef04160d740268a6d0e1605ec3c787bf01ba040405e87de802f024c084837b01be005c02c8301029a014200bc09306f6037c0488ced08f203bc084810b01c2034405580950112022c0318017022e31bc16f809f003e343c1a4808d007e02b4081804d008600aa081c08906f605ec026878f008629b43ea87bf02020372078c963108e11cc48540ed809e045c62740dd91e208dc48b40bf86f6037201ec0e3007a02fa015ca6d0e1500260158008804b0094004401180220022028c0510011039e0bb800881c7377400440df858e002206ec80b0011035632f800881a7117c00440d182c2002205ec0bd001102fe2c18008816711d400440ab8772002204ac2ab0011024e6ec80088123105c004408b87fa0022044c54d001101fe2a3800880df153c004406382520022030c54b0011013e1ff8008809b00241fe8398808f083c0be87c6806b18c4431402d80c6030a00fc009082e0242004c00900c1003e05d8148801301bc01a8bad02d204e4023827d001e007c08e82b30baa19742db85d30b8615242a180bf0116013408180d101e2002440b8acf196233a464d83b301aa0f9c073809708a212c409f8491005a139c102404d82d204e4023827d001e007c08e82b30baa19742db8549009a04fc0768c1b0b7e138c26f8113102e33a464d81250765013609c804704fa003c00f811d0566022c2ea85b7102e0bec2008088801f150c08d800f023100b62db8acf01c60f9c10c821b0922016c24c863b058500ae1c082c6804b012401684170c820efc1ee822f077a320c1c082a700420e4c08883350396071401580af087d006e3df881118aa200a008c0490a9a00b40de8129018e0734008801b004a04440f8804d01ba03e40a185fc809b037c0fc860700ae050a012c07f066a024c163401b802215340de8049039a109411784fd04ae013c20b8337067e0da41da8109026e06c444d80dc8023153402481cd0252031c117850509fa013c0d68011044200fc16d8ce7067e069c0e9814e8023153402481cd035a00b4117850509fa098c02780ab0022066c046803f004a3744236801b01f21882012c4250a9a0cdc19f84611a1e042401281a6805b02040af81488037151c024804d009202cc2a8841702560b1c1ea83e11bba0f8c00d811100fe01c406e8129005a02c406381cd012602540c2881101a61c2a095c4171906084c6ee83bf07aa0f841f18adb0036044206ec0b30aa2105c05687cb017604a4024833f018e0aac05983a5021200b40c28af915de049c56640b38a9e04e2058c145016602c2028c2ab1bb2058420b800701b90126028804902a5048e1c58c70809304e402880490c5604a46ee82c7025a048c0e1802d8a9a00b2091c569005200ec0fa808309ae01f66e7805383960612028c051021e07ba028c13919de01f411782430292042c024862b0252105c1de85830a8e1534028843305e20bac02084d680a3) (ReplayFast.packedGroup 6 0x2ec07a8110801b00042bc80170036000452c807f000e0014000830d06120c1c111800d0866044417880f5072201340b6801101961c2a00dc007000215e400b801b00fe018c0a9803b021214dc04180f703fe0194285816704ae0bc4044804f09ae01e4029842a803700040a9803b05de03dc03f8166802f00040c7802a802329b411780c4800f001c00880631ac607d401b806f00fa020a008c153000f00042c2806f00c6000418686270446072c0d680038ffa06140ae40018122000c024806f0022006c027807f00c600040038017021a007c012804106b602943248153004201ac036802700a60572013c70b03961f5413d807b0ba6167c05c40258022000c00d806f002e01fc012401f8022000c00d806f002e000403f801f004b135c012800d0122029a012c04901220bc411983bc803f01046e782f1090e054a00dc0110006007c00d4023836a02740fd401f80de005a00dc2eb08660bb40068c6f000600440148152802300040a4400f819a033c0fe400380de242c03180030216003c00480110f360a5c0e580f08023018c3cd8063000600240a5823500fe35fc4bc400f8166005a004c06f0ecd000e00081110002054c1808d6d0292018c037801700120f841bf83b500fe009400782db09ae000c0618173030a05ac472400f8292015c2048a6d02761fc440987810f9a0a943854009800205240228153060235b40448091002e002402782db013e03b401084bd022a0d74039800f081229b400d400981220ef40008149002e0114179801f001201fc0008149002e015c0a983011ada022464081cb0ffa06040e881d912160a6407840098012004200fc07f0465007600e801f0352305200fca9b003b06640c48a9480270c24183843303b5002e0058c1903322a62005c18903522a7a004c2a7042e07e407c4003814600fa000c003000a038c00580090026009c0008023003e037c1bf83e507c60efc0878109074a00b415f8adb044e083468f8197003a081c0178b1302462ea2017c02f167a303c0f18030805f06bc0c18b3f03ca1efa016cbcd163e2e2424985a301e5009e2d28057014a039a005c0010046007c001800501c600ec0848049021a30f415f8b89179e2d745e68b1f03060362000c023003e000c00280e30076043c08483a50002002c013810d187a081c0d28b8d17b2078c1c588b8804f0e9400f8001004e2f445af802d08de2f5a016c02f0581009e23480f30c0217b46508633036e01745b084490381002e57f8b2300ba07840d240018046000c00280df06fe0f941f183bf01c6002401d810f02120e9403a8065057e2b6c11380830042083468f8197010a0074103800b08d203cc3008ca1036e000402e8027035e2d5c225802c804f2bf41e78b0c80170e940058b49162e079445e400b80162d5402e80268017078c0058b7f00630e2c462400b80ba036c00540238006001400480230026021400f80df07ca0efc0878109074a00cc5f38bc1165a2d9c03a82bf01b601745cc820d0017344c0978031001500ce00180050012008c009801f01be0dfc1f283e3077e038c087810900662ef45948075057e2b6c1138b951a3e065c00e820717d60e2c0f488c48067000c00280230012004c00f80df07ca0f841ea83bf01c6043c08483a508d200cc15f820d006a06441478447007a2fcc5b48b3305820174323403d88d2078402e802d160100d623d809105b6066c0c94033874a2d6402e81e08047007c0018005021e012415f8bbd034a2f0200fc10f0046007c01981a3034a2fba019c023074a11dc02f81dc803f008c23b805f074a077400f402f80b217ca00fc02300060014071803b021e042402481a5021a30f4103801f16122d545bf81e302ea379200fc20702ae083c00f81750162098458b402380060014071803b021e0424011802f0092043461e82070066011c59e8ba7181e05d406c4033960a2dd45a88b7902fa379a017c0230006001408483a5005e2dd45bb846b02fa112401a80f2805f0e9402d820f005e2cf4013c0db004d00be27481eb01e5008e0018005077e038c01d810f02120e945948b6517ce11ac0118be9089200b45f5845b0a260224632402d871605fc07f4023821a30f45ca8beb02f20362002c03b00ce0cd40414003821e042403183a500a200140248d25000600b45938b631776008c10a865917c9008e02d8a73172604bc06d8067010600dc55b80231a2616342c885570b62021c57280c1036600cc5f1402d800601440338005010600dc01180491a4a29cc0848063074a00bc0168b87169e2abc098805b01b6083c082858d0b22155c2d8808715b203040d98ba3006711c40b1402d80c6042405f8005009201445398d2500ce020c01b8003005e008c08781e300661e3c016803d0f7e1c2c3e680e504b2010c1078aab013602743d5804b0fe1010e0978b5b156603f404b809b0aa616840a04033817e29cc692802f031600cc01ec18302ea2f12019c1e300ce020c01b802314e600cc02187bb0e121f5c1038195095e20141fd803c8087019c04180230066078c097807107160e14021870101d21df4120819501ca17242e587dd0aca02d453c81408087019c0418a7300c2010c38686f70e1e0a24128404380c200dc01ec11f008636bc3e082590079010e6828814807b34946d78783082a00f41078ab3013a)) (q (ReplayFast.packedGroup 4 0x1e9420882990d1a1e8c00583fb1b6a306c0cf83191a0a174c49e84e309be114433384f30a75002e3d184450f0d001e13d82b90ba6167c67e80fb126e104c00283771309001613d82b90baa19742db856d0ba624f428f83fb1a0a33a46588c9b02660f442288099016a123c31f8498800300042bc400380de0004003800500c6043c085800d00fe08d40088003011205242bc84d70026296418380d30746090c00c800a800700040038005046a018c087810b001a00440a4830d001e135c009822301a60b9c0e584570005003e0008007000a08d4031810f021600340088149061a005400784d70026088c069815102ba1ff200ac001000e001411a8063021e042c006801100fe02240a4830d0af2135c0098a59060e088c06980cb074605441218159018900460a4830d0af20be400e8011002a008c41c801707ea07ea00bc00f120209ec49b81d4802b15e40e5801703f606d400a8900802f15e404e857d002b09ec3cb801510ed004600e814905f201fc04487570022072c3a48373099a0d540ac870a80231d5c38b849700ee1bf43a583f90b9d0036002810f02a500160008005031e00ac002c005001a00040318011007614dc0fa807f010601942bc80170a16095c0c280391985005e0c481468023054c002c001061a00143fe8a6d021a) (q (ReplayFast.packedGroup 1 0x9ec00080090016000c10e82970572174c2cf8cfd076203ec49b8413000a25da001c00b052e00040048003131e24f4003848512b9002e03180010012) (ReplayFast.packedGroup 0 0x1bc03f890b0112))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19164 : (runProg 6 (evenMask 217) (s19164,get4 s19164 0) p19164).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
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
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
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
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3947 := (m.poolC true [41] [16, 32] 1 0 (by decide))
  have Z3963 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4289 := (m.poolC true [19, 42] [16] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4617 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h14 h24 h39 h44 h60 h64 h72 h75 h76 h80 h84 h88 h103 h108 h120 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u96 := (R u128 (R u88 (R u80 Z1652 80) 88) 128)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u119 := (R u128 (R u120 (R u88 Z2875 88) 120) 128)
  have u118 := (R u128 (R u120 (R u88 Z2881 88) 120) 128)
  have u116 := (R u128 (R u120 (R u88 Z2884 88) 120) 128)
  have u104 := (R u128 (R u120 (R u88 Z2886 88) 120) 128)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s19164 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R Z5396 u39 39) u84 84) u103 103),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1354,(R Z6372 u104 104),Z1354,Z1354⟩,⟨(R u109 Z2360 109),(R (R Z7742 u104 104) u116 116),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3725⟩,⟨⟨(R u76 Z182 76),(R (R (R Z5563 u39 39) u60 60) u103 103),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u29 (R u14 Z1506 14) 29),Z6815,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,(R (R Z2649 u56 56) u60 60),(R Z4022 u72 72)⟩,⟨⟨Z531,(R (R Z5722 u60 60) u96 96),Z531,Z531⟩,⟨Z1800,(R Z7177 u75 75),Z1800,Z1800⟩,Z3043,(R (R (R Z4788 u72 72) u84 84) u96 96)⟩,⟨⟨Z1003,Z5842,Z1003,Z1003⟩,⟨(R u109 Z2122 109),(R (R Z7386 u75 75) u116 116),(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3395,(R (R Z5205 u60 60) u84 84)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5440 u60 60),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1391,(R Z6512 u116 116),Z1391,Z1391⟩,⟨(R u44 Z2440 44),(R Z7846 u118 118),(R u44 Z2440 44),(R u44 Z2440 44)⟩,Z3767⟩,⟨⟨(R u14 Z267 14),(R (R (R Z5600 u39 39) u96 96) u103 103),(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R u29 Z1567 29),(R Z6876 u118 118),(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R (R Z2810 u39 39) u56 56),Z4418⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z5759,(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨Z1828,(R Z7219 u104 104),Z1828,Z1828⟩,(R u45 (R u29 Z3121 29) 45),(R Z4814 u72 72)⟩,⟨⟨Z1105,(R Z5998 u104 104),Z1105,Z1105⟩,⟨Z2187,(R Z7526 u118 118),Z2187,Z2187⟩,Z3488,Z5306⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5481 u39 39) u103 103),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1439 u12 12) u60 60),(R (R Z6606 u104 104) u116 116),(R (R Z1439 u12 12) u60 60),(R (R Z1439 u12 12) u60 60)⟩,(R u113 Z2515 113),Z3817⟩,⟨⟨(R Z347 u72 72),(R (R Z5631 u39 39) u103 103),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z7003 u116 116),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z2984,(R (R (R Z4523 u39 39) u96 96) u103 103)⟩,⟨⟨Z904,(R Z5787 u60 60),Z904,Z904⟩,⟨Z1871,(R (R Z7266 u104 104) u116 116),Z1871,Z1871⟩,(R u128 (R u120 Z3292 120) 128),(R (R Z4849 u72 72) u96 96)⟩,⟨⟨(R u88 Z1177 88),(R Z6084 u118 118),(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨(R (R Z2240 u75 75) u108 108),(R Z7582 u116 116),(R (R Z2240 u75 75) u108 108),(R (R Z2240 u75 75) u108 108)⟩,Z3538,(R Z5350 u84 84)⟩⟩,⟨⟨⟨Z113,(R (R Z5524 u39 39) u103 103),Z113,Z113⟩,⟨(R u93 Z1490 93),(R Z6723 u104 104),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R (R Z2574 u116 116) u118 118),Z3877⟩,⟨⟨Z459,(R (R Z5681 u39 39) u103 103),Z459,Z459⟩,⟨Z1753,(R Z7101 u116 116),Z1753,Z1753⟩,Z3012,Z4649⟩,⟨⟨Z960,(R (R Z5818 u39 39) u103 103),Z960,Z960⟩,⟨(R Z1972 u104 104),(R (R Z7327 u75 75) u118 118),(R Z1972 u104 104),(R Z1972 u104 104)⟩,Z3325,(R (R (R Z4876 u39 39) u72 72) u103 103)⟩,⟨⟨Z1317,(R Z6240 u75 75),Z1317,Z1317⟩,⟨(R u109 Z2322 109),(R Z7692 u118 118),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3632,(R Z5373 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z5403 u84 84),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1358,Z6392,Z1358,Z1358⟩,⟨Z2382,(R (R Z7770 u104 104) u116 116),Z2382,Z2382⟩,Z3732⟩,⟨⟨(R u1 Z200 1),(R Z5569 u60 60),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u29 (R u14 Z1510 14) 29),Z6839,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,(R (R Z2654 u56 56) u60 60),(R (R Z4223 u39 39) u103 103)⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R (R (R Z5727 u39 39) u96 96) u103 103),(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R Z1813 u103 103),(R (R Z7182 u75 75) u116 116),(R Z1813 u103 103),(R Z1813 u103 103)⟩,Z3047,(R (R Z4792 u72 72) u84 84)⟩,⟨⟨(R Z1010 u24 24),(R Z5861 u60 60),(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨(R u44 Z2151 44),Z7492,(R u44 Z2151 44),(R u44 Z2151 44)⟩,Z3417,Z5234⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5455 u96 96),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1407 u75 75),Z6528,(R Z1407 u75 75),(R Z1407 u75 75)⟩,(R u49 Z2492 49),Z3774⟩,⟨⟨(R (R Z294 u72 72) u78 78),(R Z5607 u96 96),(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨(R u93 Z1591 93),(R Z6913 u119 119),(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u113 Z2933 113),(R (R Z4438 u39 39) u103 103)⟩,⟨⟨(R u80 (R u76 Z810 76) 80),(R (R Z5763 u39 39) u103 103),(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R u44 Z1833 44),Z7239,(R u44 Z1833 44),(R u44 Z1833 44)⟩,(R u109 (R u93 Z3151 93) 109),(R Z4824 u72 72)⟩,⟨⟨(R u88 Z1122 88),(R Z6012 u118 118),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨(R u44 Z2193 44),Z7536,(R u44 Z2193 44),(R u44 Z2193 44)⟩,Z3496,(R Z5322 u84 84)⟩⟩,⟨⟨⟨Z87,(R (R Z5486 u39 39) u103 103),Z87,Z87⟩,⟨(R u76 Z1455 76),(R Z6620 u104 104),(R u76 Z1455 76),(R u76 Z1455 76)⟩,(R u49 Z2523 49),Z3842⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R Z5644 u60 60),(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z7042,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,Z2988,Z4597⟩,⟨⟨Z926,(R (R (R Z5793 u39 39) u60 60) u103 103),Z926,Z926⟩,⟨(R u109 Z1917 109),(R Z7280 u116 116),(R u109 Z1917 109),(R u109 Z1917 109)⟩,(R u128 (R u120 Z3301 120) 128),(R (R (R Z4856 u60 60) u72 72) u96 96)⟩,⟨⟨(R Z1200 u119 119),Z6132,(R Z1200 u119 119),(R Z1200 u119 119)⟩,⟨(R u44 (R Z2264 u12 12) 44),(R Z7593 u119 119),(R u44 (R Z2264 u12 12) 44),(R u44 (R Z2264 u12 12) 44)⟩,Z3582,(R Z5356 u84 84)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5541 u96 96),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u93 Z1494 93),Z6737,(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u49 Z2578 49),Z3881⟩,⟨⟨(R u14 Z478 14),(R Z5690 u60 60),(R u14 Z478 14),(R u14 Z478 14)⟩,⟨Z1758,Z7126,Z1758,Z1758⟩,(R Z3023 u60 60),(R Z4682 u60 60)⟩,⟨⟨Z981,(R (R Z5823 u39 39) u103 103),Z981,Z981⟩,⟨(R (R Z1976 u104 104) u118 118),(R Z7350 u75 75),(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,Z3335,(R (R (R Z4881 u39 39) u72 72) u103 103)⟩,⟨⟨Z1327,(R Z6260 u75 75),Z1327,Z1327⟩,⟨(R u109 Z2328 109),(R Z7700 u118 118),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3639,(R (R Z5379 u60 60) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5415 u60 60) u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1369,Z6416,Z1369,Z1369⟩,⟨(R u45 Z2394 45),(R Z7785 u116 116),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3741⟩,⟨⟨(R u65 Z233 65),Z5580,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R Z1552 u78 78) u96 96),(R Z6850 u116 116),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,(R u49 Z2688 49),Z4246⟩,⟨⟨(R (R u76 (R Z615 u75 75) 76) u108 108),(R (R Z5735 u60 60) u96 96),(R (R u76 (R Z615 u75 75) 76) u108 108),(R (R u76 (R Z615 u75 75) 76) u108 108)⟩,⟨Z1818,Z7205,Z1818,Z1818⟩,Z3051,(R Z4799 u72 72)⟩,⟨⟨(R u93 Z1070 93),Z5956,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z2171,Z7498,Z2171,Z2171⟩,Z3428,Z5257⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5463 u96 96),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1411 u75 75),(R Z6552 u118 118),(R Z1411 u75 75),(R Z1411 u75 75)⟩,(R u49 Z2505 49),Z3797⟩,⟨⟨(R (R Z299 u72 72) u78 78),Z5615,(R (R Z299 u72 72) u78 78),(R (R Z299 u72 72) u78 78)⟩,⟨(R u93 Z1595 93),(R Z6951 u104 104),(R u93 Z1595 93),(R u93 Z1595 93)⟩,Z2953,Z4462⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5771 u60 60),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1837,(R Z7244 u119 119),Z1837,Z1837⟩,(R u128 Z3197 128),(R Z4837 u72 72)⟩,⟨⟨(R Z1146 u118 118),Z6036,(R Z1146 u118 118),(R Z1146 u118 118)⟩,⟨Z2205,(R Z7543 u104 104),Z2205,Z2205⟩,Z3505,(R (R (R Z5332 u39 39) u84 84) u103 103)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5502,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u29 Z1477 29),(R Z6664 u116 116),(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u49 Z2527 49),Z3854⟩,⟨⟨Z366,(R (R (R Z5655 u39 39) u96 96) u103 103),Z366,Z366⟩,⟨Z1733,(R Z7057 u75 75),Z1733,Z1733⟩,Z2993,(R (R Z4630 u39 39) u103 103)⟩,⟨⟨(R Z931 u84 84),(R Z5799 u60 60),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1936,(R Z7311 u75 75),Z1936,Z1936⟩,(R u128 (R Z3313 u96 96) 128),(R (R Z4865 u60 60) u72 72)⟩,⟨⟨(R u29 Z1255 29),Z6180,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u45 (R Z2312 u13 13) 45),(R (R Z7606 u104 104) u116 116),(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,Z3613,(R Z5362 u84 84)⟩⟩,⟨⟨⟨Z141,Z5550,Z141,Z141⟩,⟨(R u93 Z1498 93),(R Z6798 u104 104),(R u93 Z1498 93),(R u93 Z1498 93)⟩,(R u49 Z2588 49),Z3923⟩,⟨⟨(R u76 Z499 76),(R Z5705 u60 60),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1762,(R Z7137 u104 104),Z1762,Z1762⟩,Z3032,(R Z4722 u60 60)⟩,⟨⟨(R Z986 u84 84),(R (R (R Z5829 u39 39) u60 60) u103 103),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z2048,(R (R Z7358 u75 75) u119 119),Z2048,Z2048⟩,Z3347,(R Z4888 u72 72)⟩,⟨⟨Z1342,(R Z6284 u75 75),Z1342,Z1342⟩,⟨(R u45 (R u14 Z2333 14) 45),(R (R Z7707 u104 104) u118 118),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,Z3645,(R (R Z5387 u60 60) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5430,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1382,Z6440,Z1382,Z1382⟩,⟨(R u109 Z2420 109),(R (R Z7806 u104 104) u116 116),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3762⟩,⟨⟨(R u14 Z258 14),Z5591,(R u14 Z258 14),(R u14 Z258 14)⟩,⟨(R u29 Z1557 29),(R Z6861 u104 104),(R u29 Z1557 29),(R u29 Z1557 29)⟩,(R Z2757 u56 56),(R (R Z4338 u39 39) u103 103)⟩,⟨⟨(R u14 Z689 14),(R Z5752 u96 96),(R u14 Z689 14),(R u14 Z689 14)⟩,⟨Z1824,(R Z7210 u118 118),Z1824,Z1824⟩,(R u128 Z3091 128),(R Z4806 u72 72)⟩,⟨⟨(R u93 Z1083 93),Z5980,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z2183 u108 108),(R Z7516 u116 116),(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3455,(R (R Z5285 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5473 u39 39) u103 103),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1415,(R Z6584 u118 118),Z1415,Z1415⟩,(R u113 Z2510 113),Z3811⟩,⟨⟨Z308,(R (R Z5625 u39 39) u103 103),Z308,Z308⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R Z6984 u104 104),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,Z2975,(R Z4502 u60 60)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5776 u60 60),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1867 u104 104) u116 116),(R Z7252 u118 118),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,(R Z3234 u64 64),(R Z4842 u72 72)⟩,⟨⟨Z1167,Z6064,Z1167,Z1167⟩,⟨(R Z2236 u108 108),(R Z7559 u118 118),(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3521,(R Z5342 u84 84)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z5513 u39 39) u103 103),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u93 Z1486 93),(R Z6682 u118 118),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u49 Z2532 49),Z3868⟩,⟨⟨Z406,(R Z5669 u60 60),Z406,Z406⟩,⟨Z1749,Z7085,Z1749,Z1749⟩,Z2997,(R (R Z4642 u39 39) u103 103)⟩,⟨⟨Z941,Z5809,Z941,Z941⟩,⟨Z1948,(R Z7321 u75 75),Z1948,Z1948⟩,Z3320,(R Z4869 u72 72)⟩,⟨⟨(R u93 Z1292 93),(R Z6212 u116 116),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2316 109),(R Z7620 u116 116),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3617,(R (R Z5368 u84 84) u96 96)⟩⟩,⟨⟨⟨(R Z165 u12 12),Z5557,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u29 Z1502 29),Z6807,(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u113 Z2615 113),(R Z3989 u72 72)⟩,⟨⟨(R Z510 u78 78),(R (R Z5714 u60 60) u96 96),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R Z1786 u39 39),(R Z7160 u116 116),(R Z1786 u39 39),(R Z1786 u39 39)⟩,Z3037,(R (R (R Z4776 u39 39) u72 72) u103 103)⟩,⟨⟨Z993,(R (R (R Z5836 u39 39) u60 60) u103 103),Z993,Z993⟩,⟨(R u45 Z2096 45),(R Z7367 u75 75),(R u45 Z2096 45),(R u45 Z2096 45)⟩,Z3359,(R (R Z4902 u60 60) u72 72)⟩,⟨⟨Z1347,Z6364,Z1347,Z1347⟩,⟨(R u45 (R u14 Z2338 14) 45),(R Z7725 u118 118),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,Z3661,(R (R (R Z5391 u39 39) u84 84) u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5400 u60 60) u84 84),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1355,(R Z6380 u116 116),Z1355,Z1355⟩,⟨(R u109 Z2361 109),(R Z7745 u104 104),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3726⟩,⟨⟨(R (R Z190 u72 72) u84 84),(R (R Z5564 u39 39) u103 103),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨(R u29 Z1507 29),(R Z6831 u104 104),(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R Z2651 u56 56),(R (R Z4038 u60 60) u72 72)⟩,⟨⟨(R Z534 u12 12),(R Z5724 u96 96),(R Z534 u12 12),(R Z534 u12 12)⟩,⟨Z1801,(R Z7178 u75 75),Z1801,Z1801⟩,Z3044,(R (R Z4789 u72 72) u84 84)⟩,⟨⟨Z1004,(R Z5844 u60 60),Z1004,Z1004⟩,⟨Z2136,(R (R Z7390 u75 75) u118 118),Z2136,Z2136⟩,Z3397,(R Z5206 u84 84)⟩⟩,⟨⟨⟨Z35,Z5441,Z35,Z35⟩,⟨Z1395,(R Z6516 u118 118),Z1395,Z1395⟩,(R (R Z2459 u16 16) u64 64),Z3769⟩,⟨⟨Z270,(R Z5603 u96 96),Z270,Z270⟩,⟨(R u29 Z1568 29),Z6890,(R u29 Z1568 29),(R u29 Z1568 29)⟩,Z2893,Z4422⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z5760,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R u44 Z1829 44),(R Z7221 u116 116),(R u44 Z1829 44),(R u44 Z1829 44)⟩,(R u109 (R u93 Z3141 93) 109),(R Z4816 u72 72)⟩,⟨⟨Z1114,(R Z6000 u104 104),Z1114,Z1114⟩,⟨(R Z2188 u108 108),(R Z7527 u119 119),(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3489,(R Z5310 u60 60)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5482 u39 39) u103 103),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u76 Z1442 76),(R (R Z6608 u104 104) u116 116),(R u76 Z1442 76),(R u76 Z1442 76)⟩,(R u113 Z2519 113),Z3818⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z5632,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z7010 u104 104) u116 116),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,Z2985,(R (R Z4558 u39 39) u103 103)⟩,⟨⟨Z906,Z5788,Z906,Z906⟩,⟨(R Z1894 u39 39),(R (R Z7267 u104 104) u118 118),(R Z1894 u39 39),(R Z1894 u39 39)⟩,(R u128 (R u120 Z3295 120) 128),(R (R Z4850 u72 72) u96 96)⟩,⟨⟨(R u88 Z1179 88),Z6092,(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨(R u44 Z2243 44),Z7585,(R u44 Z2243 44),(R u44 Z2243 44)⟩,Z3572,(R (R Z5352 u84 84) u96 96)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5527,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u93 Z1491 93),(R Z6725 u116 116),(R u93 Z1491 93),(R u93 Z1491 93)⟩,Z2575,Z3878⟩,⟨⟨(R u14 Z465 14),(R (R Z5682 u39 39) u103 103),(R u14 Z465 14),(R u14 Z465 14)⟩,⟨Z1754,Z7105,Z1754,Z1754⟩,Z3016,Z4654⟩,⟨⟨Z962,(R (R (R Z5820 u39 39) u60 60) u103 103),Z962,Z962⟩,⟨(R (R Z1973 u104 104) u118 118),(R Z7343 u75 75),(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,Z3327,(R (R (R Z4877 u39 39) u72 72) u103 103)⟩,⟨⟨Z1321,(R Z6244 u75 75),Z1321,Z1321⟩,⟨(R u109 Z2323 109),(R Z7693 u119 119),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3633,(R (R (R Z5374 u39 39) u84 84) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5405 u60 60) u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1359,Z6396,Z1359,Z1359⟩,⟨(R u45 Z2383 45),(R Z7773 u104 104),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3733⟩,⟨⟨(R u65 Z221 65),Z5570,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1531 93),(R Z6840 u104 104),(R u93 Z1531 93),(R u93 Z1531 93)⟩,Z2681,Z4226⟩,⟨⟨(R u80 (R u76 Z603 76) 80),(R (R (R (R Z5729 u39 39) u60 60) u96 96) u103 103),(R u80 (R u76 Z603 76) 80),(R u80 (R u76 Z603 76) 80)⟩,⟨(R Z1814 u103 103),(R (R Z7183 u75 75) u118 118),(R Z1814 u103 103),(R Z1814 u103 103)⟩,Z3048,(R (R (R Z4796 u60 60) u72 72) u84 84)⟩,⟨⟨(R u29 Z1044 29),(R Z5866 u60 60),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u44 Z2152 44),(R Z7493 u104 104),(R u44 Z2152 44),(R u44 Z2152 44)⟩,Z3422,(R (R Z5239 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z5456 u39 39) u96 96) u103 103),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1408,Z6536,Z1408,Z1408⟩,(R u49 Z2493 49),Z3793⟩,⟨⟨(R (R Z295 u72 72) u78 78),(R (R Z5609 u39 39) u103 103),(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨(R u93 Z1592 93),(R Z6922 u75 75),(R u93 Z1592 93),(R u93 Z1592 93)⟩,(R u113 Z2934 113),Z4446⟩,⟨⟨(R (R u80 (R (R Z827 u72 72) u78 78) 80) u96 96),(R (R (R Z5765 u39 39) u60 60) u103 103),(R (R u80 (R (R Z827 u72 72) u78 78) 80) u96 96),(R (R u80 (R (R Z827 u72 72) u78 78) 80) u96 96)⟩,⟨Z1834,(R Z7240 u104 104),Z1834,Z1834⟩,Z3158,(R Z4825 u72 72)⟩,⟨⟨(R u88 Z1132 88),(R Z6016 u119 119),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨(R u44 Z2197 44),(R (R Z7540 u104 104) u116 116),(R u44 Z2197 44),(R u44 Z2197 44)⟩,Z3498,(R (R Z5324 u60 60) u84 84)⟩⟩,⟨⟨⟨Z88,(R (R Z5487 u39 39) u103 103),Z88,Z88⟩,⟨(R (R Z1461 u84 84) u96 96),(R Z6624 u104 104),(R (R Z1461 u84 84) u96 96),(R (R Z1461 u84 84) u96 96)⟩,(R u49 Z2524 49),Z3843⟩,⟨⟨Z354,Z5646,Z354,Z354⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z7048 u118 118),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,Z2989,Z4602⟩,⟨⟨Z927,(R (R Z5794 u39 39) u103 103),Z927,Z927⟩,⟨(R Z1920 u103 103),(R Z7284 u118 118),(R Z1920 u103 103),(R Z1920 u103 103)⟩,(R u128 Z3302 128),(R (R Z4857 u72 72) u96 96)⟩,⟨⟨(R u120 (R u88 Z1231 88) 120),Z6136,(R u120 (R u88 Z1231 88) 120),(R u120 (R u88 Z1231 88) 120)⟩,⟨(R (R u44 (R Z2266 u12 12) 44) u60 60),(R Z7597 u104 104),(R (R u44 (R Z2266 u12 12) 44) u60 60),(R (R u44 (R Z2266 u12 12) 44) u60 60)⟩,Z3586,(R Z5358 u84 84)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5542,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u93 Z1495 93),(R Z6742 u116 116),(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R u49 Z2579 49),Z3882⟩,⟨⟨(R Z483 u12 12),Z5691,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1759,(R Z7131 u116 116),Z1759,Z1759⟩,Z3028,Z4686⟩,⟨⟨(R Z983 u84 84),(R (R (R Z5825 u39 39) u60 60) u103 103),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z2041,(R Z7351 u75 75),Z2041,Z2041⟩,Z3337,(R (R (R Z4882 u39 39) u72 72) u103 103)⟩,⟨⟨Z1335,(R (R Z6264 u75 75) u104 104),Z1335,Z1335⟩,⟨(R u45 Z2330 45),Z7702,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3641,(R Z5380 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5416 u60 60) u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1370,(R Z6428 u116 116),Z1370,Z1370⟩,⟨(R u45 Z2395 45),(R Z7789 u118 118),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3756⟩,⟨⟨Z244,Z5586,Z244,Z244⟩,⟨(R u29 Z1554 29),(R (R Z6857 u104 104) u116 116),(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R (R Z2731 u118 118) u119 119),Z4250⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z5737 u96 96),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u44 Z1820 44),Z7206,(R u44 Z1820 44),(R u44 Z1820 44)⟩,(R u128 Z3079 128),(R Z4800 u72 72)⟩,⟨⟨(R u93 Z1076 93),Z5960,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2179,Z7512,Z2179,Z2179⟩,Z3430,(R (R Z5265 u60 60) u96 96)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5465 u39 39) u103 103),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1412 u75 75),(R Z6556 u119 119),(R Z1412 u75 75),(R Z1412 u75 75)⟩,(R u113 Z2506 113),Z3799⟩,⟨⟨Z300,Z5616,Z300,Z300⟩,⟨(R (R Z1627 u16 16) u24 24),Z6961,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,Z2964,Z4466⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5772,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u44 Z1838 44),Z7245,(R u44 Z1838 44),(R u44 Z1838 44)⟩,(R Z3209 u118 118),(R Z4839 u72 72)⟩,⟨⟨Z1148,Z6048,Z1148,Z1148⟩,⟨Z2209,(R Z7544 u104 104),Z2209,Z2209⟩,Z3506,(R Z5339 u84 84)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z5506 u60 60),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u29 (R Z1483 u13 13) 29),(R Z6668 u116 116),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,(R u49 Z2528 49),Z3857⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R Z5656 u96 96),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1735,(R (R Z7060 u75 75) u104 104),Z1735,Z1735⟩,Z2994,(R (R Z4631 u39 39) u103 103)⟩,⟨⟨(R Z932 u84 84),Z5800,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1937,(R (R Z7312 u75 75) u104 104),Z1937,Z1937⟩,Z3317,(R Z4866 u72 72)⟩,⟨⟨(R u93 Z1281 93),Z6192,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2313 109),(R (R Z7607 u104 104) u118 118),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3614,(R (R Z5363 u84 84) u96 96)⟩⟩,⟨⟨⟨Z160,(R (R Z5551 u39 39) u103 103),Z160,Z160⟩,⟨(R u93 Z1499 93),(R Z6800 u116 116),(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R u49 Z2589 49),Z3939⟩,⟨⟨(R u76 Z500 76),(R Z5708 u96 96),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1763,(R Z7139 u116 116),Z1763,Z1763⟩,Z3033,(R Z4726 u60 60)⟩,⟨⟨Z988,(R (R Z5830 u39 39) u103 103),Z988,Z988⟩,⟨(R (R Z2053 u39 39) u56 56),(R (R Z7362 u75 75) u104 104),(R (R Z2053 u39 39) u56 56),(R (R Z2053 u39 39) u56 56)⟩,Z3351,(R (R Z4891 u60 60) u72 72)⟩,⟨⟨Z1343,(R Z6288 u75 75),Z1343,Z1343⟩,⟨(R u45 Z2335 45),(R Z7709 u104 104),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3647,(R Z5388 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5432 u96 96),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1383,Z6444,Z1383,Z1383⟩,⟨(R u109 Z2421 109),(R (R Z7810 u104 104) u118 118),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3763⟩,⟨⟨(R u14 Z261 14),Z5593,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨(R u29 Z1564 29),(R (R Z6869 u116 116) u118 118),(R u29 Z1564 29),(R u29 Z1564 29)⟩,Z2802,Z4342⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R Z5753 u39 39) u103 103),(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨Z1825,Z7216,Z1825,Z1825⟩,(R (R Z3102 u108 108) u116 116),(R (R Z4810 u60 60) u72 72)⟩,⟨⟨(R u93 Z1088 93),Z5988,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R Z2184 u108 108),(R Z7517 u118 118),(R Z2184 u108 108),(R Z2184 u108 108)⟩,Z3456,(R (R (R Z5289 u39 39) u60 60) u103 103)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5476,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1418,(R Z6588 u119 119),Z1418,Z1418⟩,(R u113 Z2511 113),Z3813⟩,⟨⟨(R Z323 u39 39),(R (R Z5627 u39 39) u103 103),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R Z6987 u118 118),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,Z2976,Z4506⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5777,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1868 u108 108) u116 116),(R Z7253 u119 119),(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,(R Z3235 u64 64),(R (R Z4846 u60 60) u72 72)⟩,⟨⟨(R Z1169 u24 24),Z6068,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R (R Z2237 u75 75) u108 108),Z7578,(R (R Z2237 u75 75) u108 108),(R (R Z2237 u75 75) u108 108)⟩,Z3525,(R Z5345 u84 84)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z5520,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u93 Z1487 93),(R Z6684 u118 118),(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u113 Z2556 113),Z3873⟩,⟨⟨(R u1 Z408 1),Z5673,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1750,(R Z7087 u104 104),Z1750,Z1750⟩,Z2998,(R (R Z4643 u39 39) u103 103)⟩,⟨⟨Z944,Z5810,Z944,Z944⟩,⟨Z1957,(R Z7322 u75 75),Z1957,Z1957⟩,Z3321,(R (R Z4873 u60 60) u72 72)⟩,⟨⟨(R u93 Z1293 93),(R Z6216 u118 118),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2318 109),(R Z7625 u118 118),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3618,(R (R (R Z5370 u60 60) u84 84) u96 96)⟩⟩,⟨⟨⟨(R Z166 u12 12),Z5558,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u29 (R u14 Z1503 14) 29),(R Z6810 u104 104),(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,(R u113 Z2616 113),(R Z3998 u72 72)⟩,⟨⟨Z525,(R Z5716 u96 96),Z525,Z525⟩,⟨(R Z1788 u39 39),(R Z7165 u118 118),(R Z1788 u39 39),(R Z1788 u39 39)⟩,Z3038,(R (R Z4781 u60 60) u72 72)⟩,⟨⟨Z997,(R (R Z5837 u39 39) u103 103),Z997,Z997⟩,⟨(R u109 Z2110 109),(R (R Z7375 u75 75) u104 104),(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z3375,(R Z4903 u72 72)⟩,⟨⟨Z1348,Z6366,Z1348,Z1348⟩,⟨(R u45 (R u14 Z2339 14) 45),(R Z7733 u104 104),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,Z3668,(R (R (R Z5392 u39 39) u84 84) u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5401 u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1356,(R Z6384 u118 118),Z1356,Z1356⟩,⟨(R u109 Z2363 109),(R Z7760 u118 118),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3729⟩,⟨⟨Z194,(R (R Z5565 u39 39) u103 103),Z194,Z194⟩,⟨(R u29 (R u14 Z1508 14) 29),(R Z6833 u116 116),(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,(R Z2652 u60 60),Z4202⟩,⟨⟨(R Z536 u12 12),(R (R (R Z5725 u39 39) u96 96) u103 103),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1811,(R Z7179 u75 75),Z1811,Z1811⟩,Z3045,(R (R Z4790 u72 72) u84 84)⟩,⟨⟨Z1005,(R Z5851 u60 60),Z1005,Z1005⟩,⟨(R u44 Z2149 44),Z7490,(R u44 Z2149 44),(R u44 Z2149 44)⟩,Z3399,Z5217⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5442,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1401,(R Z6520 u119 119),Z1401,Z1401⟩,(R u128 (R u80 Z2477 80) 128),Z3771⟩,⟨⟨Z283,(R (R Z5605 u60 60) u96 96),Z283,Z283⟩,⟨(R u29 Z1569 29),Z6906,(R u29 Z1569 29),(R u29 Z1569 29)⟩,(R u49 Z2895 49),Z4430⟩,⟨⟨(R u80 Z758 80),(R (R Z5761 u39 39) u103 103),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1830,(R Z7222 u118 118),Z1830,Z1830⟩,(R u109 (R u93 Z3147 93) 109),(R (R (R Z4818 u39 39) u72 72) u103 103)⟩,⟨⟨(R Z1116 u24 24),(R Z6006 u116 116),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z2189,(R Z7531 u104 104),Z2189,Z2189⟩,Z3493,(R Z5311 u60 60)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5483 u39 39) u103 103),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1443,(R (R Z6612 u104 104) u118 118),Z1443,Z1443⟩,(R u113 Z2521 113),Z3823⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R Z5635 u60 60),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z7014 u104 104),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,Z2986,(R (R Z4559 u39 39) u103 103)⟩,⟨⟨Z907,(R (R Z5789 u39 39) u103 103),Z907,Z907⟩,⟨(R u109 Z1905 109),(R Z7269 u104 104),(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u128 Z3296 128),(R (R (R (R Z4851 u39 39) u72 72) u96 96) u103 103)⟩,⟨⟨(R u88 Z1180 88),Z6096,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨(R u44 Z2247 44),(R Z7591 u116 116),(R u44 Z2247 44),(R u44 Z2247 44)⟩,Z3575,(R Z5353 u84 84)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5531,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u93 Z1492 93),Z6734,(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R u49 Z2576 49),Z3879⟩,⟨⟨(R u14 Z466 14),(R (R (R Z5684 u39 39) u60 60) u103 103),(R u14 Z466 14),(R u14 Z466 14)⟩,⟨Z1755,Z7118,Z1755,Z1755⟩,Z3018,(R Z4662 u60 60)⟩,⟨⟨Z979,(R (R Z5821 u39 39) u103 103),Z979,Z979⟩,⟨(R (R Z1974 u104 104) u118 118),(R Z7344 u75 75),(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,Z3328,(R (R (R Z4878 u39 39) u72 72) u103 103)⟩,⟨⟨Z1322,(R Z6252 u75 75),Z1322,Z1322⟩,⟨(R u109 Z2324 109),Z7695,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3635,(R Z5376 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5409 u60 60) u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1360,Z6408,Z1360,Z1360⟩,⟨(R u45 Z2385 45),(R Z7774 u104 104),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3735⟩,⟨⟨(R u65 Z227 65),Z5571,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1533 93),(R Z6842 u116 116),(R u93 Z1533 93),(R u93 Z1533 93)⟩,(R u49 Z2682 49),(R Z4241 u60 60)⟩,⟨⟨(R u76 Z605 76),(R (R (R Z5730 u39 39) u96 96) u103 103),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨Z1815,(R Z7185 u75 75),Z1815,Z1815⟩,Z3049,(R (R Z4797 u72 72) u84 84)⟩,⟨⟨(R u29 Z1057 29),Z5868,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z2156,(R Z7495 u116 116),Z2156,Z2156⟩,Z3424,(R Z5244 u60 60)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5461 u60 60) u96 96),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1409 u75 75),(R Z6540 u104 104),(R Z1409 u75 75),(R Z1409 u75 75)⟩,(R u49 Z2495 49),Z3794⟩,⟨⟨(R Z296 u72 72),Z5611,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u93 Z1593 93),(R (R Z6924 u75 75) u104 104),(R u93 Z1593 93),(R u93 Z1593 93)⟩,Z2942,Z4450⟩,⟨⟨Z830,(R (R Z5766 u39 39) u103 103),Z830,Z830⟩,⟨(R u44 Z1835 44),(R Z7242 u116 116),(R u44 Z1835 44),(R u44 Z1835 44)⟩,(R Z3181 u64 64),(R (R (R Z4830 u39 39) u72 72) u103 103)⟩,⟨⟨(R u88 Z1133 88),Z6020,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨(R u44 Z2198 44),(R (R Z7541 u104 104) u118 118),(R u44 Z2198 44),(R u44 Z2198 44)⟩,Z3500,(R Z5325 u84 84)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z5491 u60 60),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u29 Z1468 29),(R (R Z6656 u116 116) u118 118),(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u49 Z2525 49),Z3845⟩,⟨⟨Z357,(R Z5650 u60 60),Z357,Z357⟩,⟨(R u113 (R u65 Z1705 65) 113),Z7050,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z2990,Z4617⟩,⟨⟨Z929,(R (R Z5795 u39 39) u103 103),Z929,Z929⟩,⟨Z1924,(R Z7285 u118 118),Z1924,Z1924⟩,(R u128 (R u120 Z3304 120) 128),(R (R Z4858 u72 72) u96 96)⟩,⟨⟨(R (R u88 (R (R Z1248 u72 72) u84 84) 88) u96 96),(R Z6148 u116 116),(R (R u88 (R (R Z1248 u72 72) u84 84) 88) u96 96),(R (R u88 (R (R Z1248 u72 72) u84 84) 88) u96 96)⟩,⟨(R (R u44 (R Z2267 u12 12) 44) u60 60),(R Z7599 u116 116),(R (R u44 (R Z2267 u12 12) 44) u60 60),(R (R u44 (R Z2267 u12 12) 44) u60 60)⟩,Z3589,(R (R Z5360 u60 60) u84 84)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5543 u39 39) u103 103),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u93 Z1496 93),Z6793,(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u49 Z2586 49),Z3885⟩,⟨⟨(R u76 Z488 76),(R Z5699 u60 60),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1760,(R Z7133 u119 119),Z1760,Z1760⟩,Z3029,Z4702⟩,⟨⟨(R Z984 u84 84),(R (R Z5826 u39 39) u103 103),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z2043,(R (R Z7356 u75 75) u116 116),Z2043,Z2043⟩,Z3339,(R (R Z4886 u60 60) u72 72)⟩,⟨⟨Z1337,(R (R Z6272 u75 75) u116 116),Z1337,Z1337⟩,⟨(R u45 Z2331 45),Z7703,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3642,(R Z5381 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5417 u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1380,(R Z6432 u118 118),Z1380,Z1380⟩,⟨(R u45 Z2398 45),(R (R (R Z7803 u104 104) u116 116) u118 118),(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3758⟩,⟨⟨Z247,(R Z5587 u96 96),Z247,Z247⟩,⟨(R u29 Z1555 29),(R (R Z6858 u104 104) u118 118),(R u29 Z1555 29),(R u29 Z1555 29)⟩,Z2743,(R Z4286 u84 84)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5740 u60 60) u96 96),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1821,(R Z7207 u104 104),Z1821,Z1821⟩,Z3082,(R (R Z4802 u72 72) u96 96)⟩,⟨⟨(R u93 Z1077 93),(R Z5968 u75 75),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2180,Z7513,Z2180,Z2180⟩,Z3451,(R (R Z5277 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5470 u60 60),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1413,(R Z6572 u104 104),Z1413,Z1413⟩,(R u113 Z2507 113),Z3800⟩,⟨⟨Z302,(R (R Z5617 u39 39) u103 103),Z302,Z302⟩,⟨(R (R Z1628 u24 24) u64 64),(R Z6963 u104 104),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,Z2965,Z4486⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5773,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1848,(R Z7249 u104 104),Z1848,Z1848⟩,Z3211,(R Z4840 u72 72)⟩,⟨⟨Z1160,Z6052,Z1160,Z1160⟩,⟨Z2229,(R (R Z7552 u116 116) u118 118),Z2229,Z2229⟩,Z3512,(R Z5340 u84 84)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z5507 u60 60),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u93 Z1484 93),(R (R Z6676 u118 118) u119 119),(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u49 Z2530 49),Z3861⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R Z5658 u96 96),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1736,(R Z7066 u75 75),Z1736,Z1736⟩,Z2995,(R (R (R Z4638 u39 39) u60 60) u103 103)⟩,⟨⟨(R Z933 u84 84),Z5801,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1940,(R (R Z7314 u75 75) u116 116),Z1940,Z1940⟩,Z3318,(R Z4867 u72 72)⟩,⟨⟨(R u93 Z1286 93),Z6200,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2314 109),(R (R Z7618 u116 116) u118 118),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3615,(R (R (R (R Z5365 u39 39) u84 84) u96 96) u103 103)⟩⟩,⟨⟨⟨(R Z163 u12 12),Z5553,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1500,(R Z6801 u118 118),Z1500,Z1500⟩,(R u49 Z2590 49),Z3947⟩,⟨⟨(R u76 Z501 76),(R (R (R Z5709 u39 39) u96 96) u103 103),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨Z1765,(R (R Z7146 u104 104) u116 116),Z1765,Z1765⟩,Z3034,Z4730⟩,⟨⟨Z991,(R (R Z5831 u39 39) u103 103),Z991,Z991⟩,⟨Z2083,(R (R Z7364 u75 75) u116 116),Z2083,Z2083⟩,Z3352,(R (R Z4895 u60 60) u72 72)⟩,⟨⟨Z1344,Z6352,Z1344,Z1344⟩,⟨(R u45 (R u14 Z2336 14) 45),(R (R Z7718 u116 116) u118 118),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,Z3649,(R Z5389 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5434,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1388,Z6496,Z1388,Z1388⟩,⟨(R u109 Z2424 109),(R (R Z7835 u116 116) u118 118),(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3764⟩,⟨⟨(R u14 Z262 14),Z5596,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨(R u29 Z1565 29),(R Z6871 u116 116),(R u29 Z1565 29),(R u29 Z1565 29)⟩,Z2805,(R Z4358 u60 60)⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z5754,(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R u44 Z1826 44),Z7217,(R u44 Z1826 44),(R u44 Z1826 44)⟩,Z3105,(R Z4811 u72 72)⟩,⟨⟨Z1091,Z5992,Z1091,Z1091⟩,⟨(R Z2185 u108 108),Z7519,(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3458,(R (R Z5290 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5478 u60 60),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1424,Z6592,Z1424,Z1424⟩,(R u113 Z2512 113),Z3814⟩,⟨⟨Z340,(R (R (R Z5629 u39 39) u60 60) u103 103),Z340,Z340⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z6992,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,Z2978,(R (R (R Z4521 u39 39) u96 96) u103 103)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5782,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R (R Z1869 u104 104) u108 108) u116 116),(R Z7259 u116 116),(R (R (R Z1869 u104 104) u108 108) u116 116),(R (R (R Z1869 u104 104) u108 108) u116 116)⟩,(R Z3263 u119 119),(R Z4847 u72 72)⟩,⟨⟨(R Z1172 u24 24),(R Z6072 u104 104),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R (R Z2238 u75 75) u108 108),Z7579,(R (R Z2238 u75 75) u108 108),(R (R Z2238 u75 75) u108 108)⟩,Z3531,(R Z5347 u84 84)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z5521 u96 96),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u93 Z1488 93),(R Z6692 u119 119),(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R u113 Z2557 113),Z3874⟩,⟨⟨(R u65 Z441 65),Z5679,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1751,(R Z7089 u116 116),Z1751,Z1751⟩,Z2999,(R (R Z4646 u39 39) u103 103)⟩,⟨⟨Z955,(R Z5815 u60 60),Z955,Z955⟩,⟨Z1968,(R Z7323 u75 75),Z1968,Z1968⟩,Z3323,(R Z4874 u72 72)⟩,⟨⟨Z1304,Z6224,Z1304,Z1304⟩,⟨(R u109 Z2319 109),(R Z7689 u104 104),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3619,(R (R Z5371 u84 84) u96 96)⟩⟩,⟨⟨⟨(R Z167 u12 12),(R (R Z5559 u39 39) u103 103),(R Z167 u12 12),(R Z167 u12 12)⟩,⟨(R u29 Z1504 29),(R Z6812 u116 116),(R u29 Z1504 29),(R u29 Z1504 29)⟩,(R u113 Z2617 113),(R (R (R Z4017 u39 39) u72 72) u103 103)⟩,⟨⟨Z529,(R (R (R Z5717 u39 39) u96 96) u103 103),Z529,Z529⟩,⟨Z1789,(R Z7174 u75 75),Z1789,Z1789⟩,Z3041,(R Z4782 u72 72)⟩,⟨⟨Z998,(R Z5840 u60 60),Z998,Z998⟩,⟨(R u109 Z2116 109),(R (R (R Z7383 u75 75) u116 116) u118 118),(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z3385,(R (R Z5197 u84 84) u96 96)⟩,⟨⟨Z1352,Z6368,Z1352,Z1352⟩,⟨(R u109 Z2356 109),(R Z7735 u116 116),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3675,(R (R (R (R Z5394 u39 39) u60 60) u84 84) u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z5402 u84 84),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1357,(R Z6388 u119 119),Z1357,Z1357⟩,⟨(R Z2381 u78 78),(R Z7761 u118 118),(R Z2381 u78 78),(R Z2381 u78 78)⟩,Z3730⟩,⟨⟨(R u1 Z195 1),Z5566,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u29 Z1509 29),(R Z6834 u118 118),(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R (R Z2653 u56 56) u60 60),Z4206⟩,⟨⟨Z538,(R (R (R Z5726 u39 39) u96 96) u103 103),Z538,Z538⟩,⟨(R Z1812 u103 103),(R (R Z7180 u75 75) u104 104),(R Z1812 u103 103),(R Z1812 u103 103)⟩,Z3046,(R (R (R (R Z4791 u39 39) u72 72) u84 84) u103 103)⟩,⟨⟨Z1009,Z5852,Z1009,Z1009⟩,⟨(R u44 Z2150 44),Z7491,(R u44 Z2150 44),(R u44 Z2150 44)⟩,Z3413,(R Z5219 u60 60)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5447,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1404,Z6524,Z1404,Z1404⟩,(R u49 Z2490 49),Z3773⟩,⟨⟨Z292,(R Z5606 u96 96),Z292,Z292⟩,⟨(R u93 Z1590 93),(R Z6912 u118 118),(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u113 Z2921 113),Z4434⟩,⟨⟨(R Z776 u75 75),(R (R Z5762 u39 39) u103 103),(R Z776 u75 75),(R Z776 u75 75)⟩,⟨(R u44 Z1832 44),Z7238,(R u44 Z1832 44),(R u44 Z1832 44)⟩,(R u109 (R u93 Z3150 93) 109),(R (R Z4823 u60 60) u72 72)⟩,⟨⟨(R Z1119 u24 24),(R Z6008 u116 116),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u44 Z2192 44),(R Z7533 u116 116),(R u44 Z2192 44),(R u44 Z2192 44)⟩,Z3495,(R Z5315 u84 84)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z5485 u39 39) u60 60) u103 103),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u76 Z1449 76),(R (R Z6616 u104 104) u119 119),(R u76 Z1449 76),(R u76 Z1449 76)⟩,Z2522,Z3830⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z5637,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z7029 u118 118),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,Z2987,(R (R Z4560 u39 39) u103 103)⟩,⟨⟨Z908,(R (R Z5791 u39 39) u103 103),Z908,Z908⟩,⟨(R u109 Z1906 109),(R (R Z7278 u116 116) u118 118),(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u128 (R u120 Z3298 120) 128),(R (R Z4852 u72 72) u96 96)⟩,⟨⟨Z1186,Z6116,Z1186,Z1186⟩,⟨(R u44 Z2253 44),(R Z7592 u118 118),(R u44 Z2253 44),(R u44 Z2253 44)⟩,Z3581,(R (R (R Z5355 u39 39) u84 84) u103 103)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R Z5534 u39 39) u96 96) u103 103),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u93 Z1493 93),Z6735,(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u49 Z2577 49),Z3880⟩,⟨⟨(R u14 Z476 14),(R (R Z5686 u39 39) u103 103),(R u14 Z476 14),(R u14 Z476 14)⟩,⟨Z1756,(R Z7120 u104 104),Z1756,Z1756⟩,Z3019,Z4666⟩,⟨⟨Z980,(R (R Z5822 u39 39) u103 103),Z980,Z980⟩,⟨(R Z1975 u118 118),(R (R Z7347 u75 75) u116 116),(R Z1975 u118 118),(R Z1975 u118 118)⟩,Z3331,(R (R (R (R Z4880 u39 39) u60 60) u72 72) u103 103)⟩,⟨⟨Z1323,(R Z6256 u75 75),Z1323,Z1323⟩,⟨(R u109 Z2325 109),(R Z7699 u116 116),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3637,(R Z5377 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5411 u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1368,Z6412,Z1368,Z1368⟩,⟨(R u45 Z2386 45),(R Z7784 u116 116),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3739⟩,⟨⟨(R u65 Z232 65),(R Z5578 u60 60),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1535 93),(R Z6848 u104 104),(R u93 Z1535 93),(R u93 Z1535 93)⟩,(R u49 Z2687 49),(R Z4242 u60 60)⟩,⟨⟨(R u80 (R u76 Z608 76) 80),(R (R (R Z5731 u39 39) u96 96) u103 103),(R u80 (R u76 Z608 76) 80),(R u80 (R u76 Z608 76) 80)⟩,⟨(R Z1817 u103 103),Z7204,(R Z1817 u103 103),(R Z1817 u103 103)⟩,Z3050,(R (R Z4798 u72 72) u84 84)⟩,⟨⟨Z1065,(R Z5872 u60 60),Z1065,Z1065⟩,⟨Z2170,(R Z7496 u118 118),Z2170,Z2170⟩,Z3427,(R Z5255 u60 60)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5462 u96 96),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1410 u75 75),(R Z6548 u116 116),(R Z1410 u75 75),(R Z1410 u75 75)⟩,(R u49 Z2502 49),Z3795⟩,⟨⟨(R (R Z297 u72 72) u78 78),(R Z5614 u60 60),(R (R Z297 u72 72) u78 78),(R (R Z297 u72 72) u78 78)⟩,⟨(R u93 Z1594 93),Z6949,(R u93 Z1594 93),(R u93 Z1594 93)⟩,Z2946,(R Z4458 u60 60)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5767 u39 39) u103 103),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u44 Z1836 44),(R Z7243 u118 118),(R u44 Z1836 44),(R u44 Z1836 44)⟩,(R Z3182 u64 64),(R (R Z4835 u60 60) u72 72)⟩,⟨⟨Z1138,Z6024,Z1138,Z1138⟩,⟨(R u44 Z2199 44),(R (R Z7542 u104 104) u119 119),(R u44 Z2199 44),(R u44 Z2199 44)⟩,Z3503,(R Z5326 u84 84)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z5500 u60 60),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u29 Z1474 29),(R (R Z6660 u116 116) u119 119),(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R u49 Z2526 49),Z3847⟩,⟨⟨Z360,Z5652,Z360,Z360⟩,⟨Z1723,(R Z7055 u75 75),Z1723,Z1723⟩,Z2991,(R (R Z4621 u39 39) u103 103)⟩,⟨⟨(R Z930 u84 84),Z5797,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1927,(R Z7310 u75 75),Z1927,Z1927⟩,(R u128 (R u120 Z3307 120) 128),(R (R (R Z4860 u39 39) u72 72) u103 103)⟩,⟨⟨Z1254,(R Z6152 u118 118),Z1254,Z1254⟩,⟨(R u45 Z2303 45),Z7602,(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3591,(R Z5361 u84 84)⟩⟩,⟨⟨⟨(R Z139 u75 75),Z5549,(R Z139 u75 75),(R Z139 u75 75)⟩,⟨(R u93 Z1497 93),Z6795,(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R u49 Z2587 49),Z3886⟩,⟨⟨(R u76 Z489 76),Z5701,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1761,Z7134,Z1761,Z1761⟩,Z3031,Z4705⟩,⟨⟨(R Z985 u84 84),(R (R Z5827 u39 39) u103 103),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z2045,(R (R Z7357 u75 75) u118 118),Z2045,Z2045⟩,Z3340,(R Z4887 u72 72)⟩,⟨⟨Z1341,(R (R Z6280 u75 75) u119 119),Z1341,Z1341⟩,⟨(R u45 Z2332 45),(R (R Z7706 u104 104) u116 116),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3644,(R Z5383 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5426,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1381,(R Z6436 u119 119),Z1381,Z1381⟩,⟨(R u109 Z2409 109),(R (R (R Z7804 u104 104) u116 116) u119 119),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3759⟩,⟨⟨(R u14 Z249 14),(R (R Z5590 u39 39) u103 103),(R u14 Z249 14),(R u14 Z249 14)⟩,⟨(R u29 Z1556 29),(R (R Z6859 u104 104) u119 119),(R u29 Z1556 29),(R u29 Z1556 29)⟩,Z2754,(R Z4289 u84 84)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5750 u60 60) u96 96),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u44 Z1823 44),(R Z7209 u116 116),(R u44 Z1823 44),(R u44 Z1823 44)⟩,(R u128 Z3085 128),(R (R (R Z4805 u39 39) u72 72) u103 103)⟩,⟨⟨(R u93 Z1082 93),Z5976,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z2182,(R Z7514 u104 104),Z2182,Z2182⟩,Z3452,(R Z5282 u60 60)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5471,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1414,(R Z6580 u116 116),Z1414,Z1414⟩,(R u113 Z2508 113),Z3810⟩,⟨⟨Z305,Z5624,Z305,Z305⟩,⟨(R (R Z1629 u16 16) u64 64),Z6982,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,(R Z2970 u60 60),Z4493⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5774,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R (R Z1865 u104 104) u108 108) u116 116),(R Z7251 u116 116),(R (R (R Z1865 u104 104) u108 108) u116 116),(R (R (R Z1865 u104 104) u108 108) u116 116)⟩,(R Z3233 u64 64),(R (R (R Z4841 u39 39) u72 72) u103 103)⟩,⟨⟨Z1161,Z6060,Z1161,Z1161⟩,⟨Z2232,(R Z7554 u116 116),Z2232,Z2232⟩,Z3517,(R (R Z5341 u84 84) u96 96)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5508,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u93 Z1485 93),(R Z6680 u118 118),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u49 Z2531 49),Z3866⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R Z5662 u96 96),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1737,Z7082,Z1737,Z1737⟩,Z2996,(R (R (R Z4639 u39 39) u60 60) u103 103)⟩,⟨⟨Z936,Z5806,Z936,Z936⟩,⟨Z1943,(R Z7317 u75 75),Z1943,Z1943⟩,Z3319,(R (R (R Z4868 u39 39) u72 72) u103 103)⟩,⟨⟨(R u93 Z1287 93),(R Z6204 u104 104),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2315 109),(R (R Z7619 u116 116) u119 119),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3616,(R (R Z5366 u84 84) u96 96)⟩⟩,⟨⟨⟨Z164,(R Z5556 u60 60),Z164,Z164⟩,⟨(R u29 Z1501 29),Z6803,(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u49 Z2591 49),(R Z3963 u60 60)⟩,⟨⟨Z505,(R Z5710 u96 96),Z505,Z505⟩,⟨Z1785,(R Z7150 u104 104),Z1785,Z1785⟩,Z3035,(R (R Z4768 u72 72) u84 84)⟩,⟨⟨Z992,(R (R (R Z5835 u39 39) u60 60) u103 103),Z992,Z992⟩,⟨(R u45 Z2084 45),(R (R Z7365 u75 75) u118 118),(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z3357,(R (R Z4901 u60 60) u72 72)⟩,⟨⟨Z1346,Z6360,Z1346,Z1346⟩,⟨(R u45 Z2337 45),(R Z7720 u116 116),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3651,(R (R (R Z5390 u39 39) u84 84) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5435 u39 39) u103 103),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1390,Z6500,Z1390,Z1390⟩,⟨Z2435,(R (R Z7844 u118 118) u119 119),Z2435,Z2435⟩,Z3765⟩,⟨⟨Z263,Z5597,Z263,Z263⟩,⟨(R u29 Z1566 29),(R Z6872 u116 116),(R u29 Z1566 29),(R u29 Z1566 29)⟩,(R Z2809 u56 56),(R (R Z4390 u39 39) u103 103)⟩,⟨⟨Z724,(R Z5758 u60 60),Z724,Z724⟩,⟨(R u44 Z1827 44),Z7218,(R u44 Z1827 44),(R u44 Z1827 44)⟩,(R u45 (R u29 Z3115 29) 45),(R Z4812 u72 72)⟩,⟨⟨Z1095,Z5996,Z1095,Z1095⟩,⟨(R Z2186 u108 108),(R Z7523 u104 104),(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3460,(R Z5295 u60 60)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5480,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1437 u12 12) u60 60),Z6596,(R (R Z1437 u12 12) u60 60),(R (R Z1437 u12 12) u60 60)⟩,(R u113 Z2514 113),Z3816⟩,⟨⟨Z343,(R (R Z5630 u39 39) u103 103),Z343,Z343⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6993 u104 104),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z2979,(R (R (R Z4522 u39 39) u96 96) u103 103)⟩,⟨⟨Z883,(R Z5786 u60 60),Z883,Z883⟩,⟨(R (R (R Z1870 u104 104) u108 108) u116 116),Z7262,(R (R (R Z1870 u104 104) u108 108) u116 116),(R (R (R Z1870 u104 104) u108 108) u116 116)⟩,(R u128 Z3291 128),(R Z4848 u72 72)⟩,⟨⟨(R u88 Z1175 88),(R Z6080 u116 116),(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨(R (R Z2239 u75 75) u108 108),(R Z7580 u104 104),(R (R Z2239 u75 75) u108 108),(R (R Z2239 u75 75) u108 108)⟩,Z3536,(R (R Z5349 u60 60) u84 84)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5522,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u93 Z1489 93),Z6720,(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u113 Z2558 113),Z3875⟩,⟨⟨(R Z455 u75 75),(R (R Z5680 u39 39) u103 103),(R Z455 u75 75),(R Z455 u75 75)⟩,⟨Z1752,Z7096,Z1752,Z1752⟩,Z3011,(R (R Z4647 u39 39) u103 103)⟩,⟨⟨Z959,Z5816,Z959,Z959⟩,⟨(R (R Z1971 u104 104) u118 118),(R (R Z7326 u75 75) u116 116),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,Z3324,(R Z4875 u72 72)⟩,⟨⟨Z1307,Z6228,Z1307,Z1307⟩,⟨(R u109 Z2320 109),(R Z7691 u116 116),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3620,(R (R Z5372 u84 84) u96 96)⟩⟩,⟨⟨⟨(R u76 Z176 76),(R (R Z5560 u39 39) u103 103),(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R u29 Z1505 29),(R Z6813 u118 118),(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R (R Z2626 u116 116) u119 119),(R (R (R Z4018 u39 39) u72 72) u103 103)⟩,⟨⟨Z530,(R Z5718 u96 96),Z530,Z530⟩,⟨Z1799,(R Z7175 u75 75),Z1799,Z1799⟩,Z3042,(R (R Z4787 u72 72) u84 84)⟩,⟨⟨Z999,Z5841,Z999,Z999⟩,⟨(R u109 Z2121 109),(R (R Z7385 u75 75) u116 116),(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z3393,(R (R (R Z5200 u39 39) u84 84) u103 103)⟩,⟨⟨Z1353,(R Z6370 u104 104),Z1353,Z1353⟩,⟨(R u109 Z2357 109),Z7738,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3691,(R (R (R Z5395 u39 39) u84 84) u103 103)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19164 ok19164)
