import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1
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
private def s31985 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 95667712712728) (lf 1153052362060709992) (lf 57349)) (node (lf 860197) (lf 8265042150715703230492) (lf 860197) (lf 860197)) (node (lf 44535388872717) (lf 1130504672680280102) (lf 44535388872717) (lf 44535388872717)) (node (lf 1067481769849749676) (lf 7231952420594004721684) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 10268778629) (lf 123158389948512) (lf 10268778629) (lf 10268778629)) (node (lf 103915996881045) (lf 918844286823923784) (lf 103915996881045) (lf 103915996881045)) (node (lf 64327135158341) (lf 1098987171132375110) (lf 64327135158341) (lf 64327135158341)) (node (lf 9372058511608756486326) (lf 1153051257046138902) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 99516071190675) (lf 1008916280780783688) (lf 99516071190675) (lf 99516071190675)) (node (lf 2056347) (lf 698134917183275016) (lf 2056347) (lf 2056347)) (node (lf 1810643) (lf 7305586267904576503816) (lf 1810643) (lf 1810643)) (node (lf 3449251) (lf 1153029267886997542) (lf 3449251) (lf 3449251))) (node (node (lf 101715094446217) (lf 7822230218754297856024) (lf 101715094446217) (lf 101715094446217)) (node (lf 8412670172895966150788) (lf 1071941932995690510) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1990819) (lf 1153052355618258952) (lf 1990819) (lf 1990819)) (node (lf 3457359) (lf 8781587035567761784900) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1335443) (lf 963877532842246168) (lf 1335443) (lf 1335443)) (node (lf 8633859947400709554314) (lf 117659422523478) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 130306155323533) (lf 140748629696550) (lf 130306155323533) (lf 130306155323533)) (node (lf 909421) (lf 8560226080294565445652) (lf 909421) (lf 909421))) (node (node (lf 9887797112474035109892) (lf 105565196410932) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 101717107957927) (lf 864791196093300788) (lf 101717107957927) (lf 101717107957927)) (node (lf 990909030104334484) (lf 129752774836312) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 140753864818872) (lf 8707691955289546227748) (lf 140753864818872) (lf 140753864818872))) (node (node (lf 7822122132367603810436) (lf 1144030862041055299) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 9298023808193998979228) (lf 1130517864806744072) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 6510321741) (lf 9002749773083725561864) (lf 6510321741) (lf 6510321741)) (node (lf 3162391) (lf 9076861025044543668262) (lf 3162391) (lf 3162391))) (node (node (lf 990878240020267148) (lf 8265042148516679974936) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 48933166964805) (lf 1044920335634071572) (lf 48933166964805) (lf 48933166964805)) (node (lf 15906676901) (lf 6051207674188580175886) (lf 15906676901) (lf 15906676901)) (node (lf 3359067) (lf 936857580050448454) (lf 3359067) (lf 3359067)))) (node (node (node (lf 11074117765) (lf 105563585798172) (lf 11074117765) (lf 11074117765)) (node (lf 855780147877691534) (lf 138551351410812) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1504262753647902734) (lf 1130538758749208632) (lf 1504262753647902734) (lf 1504262753647902734)) (node (lf 68727329300533) (lf 9076536757075279380502) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 112711552966797) (lf 1008906378532118582) (lf 112711552966797) (lf 112711552966797)) (node (lf 3825655861) (lf 8265042165009354391606) (lf 3825655861) (lf 3825655861)) (node (lf 12618104419557713690646) (lf 1130538761970434152) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 9445872513900345131196) (lf 1153030367264423972) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 118209782145171) (lf 864776900562878488) (lf 118209782145171) (lf 118209782145171)) (node (lf 140750441922748) (lf 698139315498287116) (lf 140750441922748) (lf 140750441922748)) (node (lf 16980353229) (lf 8707691939896383438856) (lf 16980353229) (lf 16980353229)) (node (lf 3162407) (lf 9076689898154307928120) (lf 3162407) (lf 3162407))) (node (node (lf 1368227) (lf 900814493943660572) (lf 1368227) (lf 1368227)) (node (lf 48933703852041) (lf 891797948437413910) (lf 48933703852041) (lf 48933703852041)) (node (lf 16577847527) (lf 1153022669206519822) (lf 16577847527) (lf 16577847527)) (node (lf 3375473) (lf 8781713137456840015942) (lf 3375473) (lf 3375473)))) (node (node (node (lf 9597689991) (lf 1144000075715338268) (lf 9597689991) (lf 9597689991)) (node (lf 64325255864371) (lf 1144052855360962684) (lf 64325255864371) (lf 64325255864371)) (node (lf 123159329734856) (lf 1098986071620747332) (lf 123159329734856) (lf 123159329734856)) (node (lf 9298262528114529304756) (lf 891795195497594902) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1543675923) (lf 123158188548192) (lf 1543675923) (lf 1543675923)) (node (lf 499763) (lf 1008923977160851542) (lf 499763) (lf 499763)) (node (lf 53332287348809) (lf 140754334695542) (lf 53332287348809) (lf 53332287348809)) (node (lf 141304359002337) (lf 1153051257985663012) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 31337759301641) (lf 1008900884732313624) (lf 31337759301641) (lf 31337759301641)) (node (lf 97926681115943860034904130) (lf 698140415144149006) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 140752589668560) (lf 936823495189987336) (lf 140752589668560) (lf 140752589668560)) (node (lf 3342661) (lf 8781713129760258621496) (lf 3342661) (lf 3342661))) (node (node (lf 1035927981531652258) (lf 1144009973333737500) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 936859236700815496) (lf 1130504672546062372) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16040943819) (lf 1153049057485979662) (lf 16040943819) (lf 16040943819)) (node (lf 3416479) (lf 9076861048134287851600) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 77978150488493595035746308) (lf 819738699561877528) (lf 1153056760375722092) (lf 77978150488493595035746308)) (node (lf 466953) (lf 7896161312436369653788) (lf 466953) (lf 466953)) (node (lf 100344237589254090412032012) (lf 1130512369261789222) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1957999) (lf 8707691946493453205524) (lf 1957999) (lf 1957999))) (node (node (lf 900803497552822404) (lf 139651064365182) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 9002857885867424759956) (lf 954875282866208844) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 64327403610133) (lf 138002668650576) (lf 64327403610133) (lf 64327403610133)) (node (lf 17249001705) (lf 7305658340891777351716) (lf 17249001705) (lf 17249001705))) (node (node (lf 117110136283283) (lf 963882476215304259) (lf 117110136283283) (lf 117110136283283)) (node (lf 8389107765) (lf 698140414741495816) (lf 8389107765) (lf 8389107765)) (node (lf 1827027) (lf 8707538817509052563464) (lf 1827027) (lf 1827027)) (node (lf 3178761) (lf 8781541983078813581350) (lf 3178761) (lf 3178761))) (node (node (lf 828746454143238280) (lf 7896026202248525037592) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 56630687899719) (lf 698140415546802196) (lf 56630687899719) (lf 56630687899719)) (node (lf 7047258181) (lf 1153022669072302092) (lf 7047258181) (lf 7047258181)) (node (lf 3391829) (lf 1062957271447437380) (lf 3391829) (lf 3391829)))) (node (node (node (lf 872488965) (lf 1134996726496591896) (lf 872488965) (lf 872488965)) (node (lf 846771849111306380) (lf 105565197271092) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 8117504253868195217548) (lf 891813891691561016) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7315726417) (lf 140747421188116) (lf 7315726417) (lf 7315726417))) (node (node (lf 11610988683) (lf 918833285130903604) (lf 11610988683) (lf 11610988683)) (node (lf 135802102669479) (lf 1008911881727639604) (lf 135802102669479) (lf 135802102669479)) (node (lf 1098999269653250196) (lf 134150821412952) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 2089211) (lf 7674728330355460833316) (lf 2089211) (lf 2089211))) (node (node (lf 7822230220957885309060) (lf 1135024762163740739) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1040447) (lf 1130531058946473992) (lf 1040447) (lf 1040447)) (node (lf 8389369941) (lf 7305658325498614562824) (lf 8389369941) (lf 8389369941)) (node (lf 3490077) (lf 7305793459875714990136) (lf 3490077) (lf 3490077))) (node (node (lf 188431) (lf 8265060162915189489688) (lf 188431) (lf 188431)) (node (lf 57729796874311) (lf 1071941933398343700) (lf 57729796874311) (lf 57729796874311)) (node (lf 9003074085041038983332) (lf 7231862345302922264590) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3490139) (lf 9002947965552190685254) (lf 3490139) (lf 3490139)))) (node (node (node (lf 13221798021) (lf 918820090991370268) (lf 13221798021) (lf 13221798021)) (node (lf 1071961176664227982) (lf 1008916279237279816) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 663629) (lf 891820486613844036) (lf 663629) (lf 663629)) (node (lf 16443662549) (lf 7674674279463350894614) (lf 16443662549) (lf 16443662549))) (node (node (lf 11745222791) (lf 109964049014856) (lf 11745222791) (lf 11745222791)) (node (lf 1405154423445291032) (lf 954873085050912840) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 135804653068487) (lf 1099008061853302892) (lf 135804653068487) (lf 135804653068487)) (node (lf 2089087) (lf 9002947946860493013028) (lf 2089087) (lf 2089087))) (node (node (lf 963870386017198226) (lf 7895909108658213191704) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 565315) (lf 828747552983023628) (lf 565315) (lf 565315)) (node (lf 17114603743) (lf 7674728314962298044424) (lf 17114603743) (lf 17114603743)) (node (lf 3424565) (lf 8707800052675719594040) (lf 3424565) (lf 3424565))) (node (node (lf 10773348927598900822020) (lf 1008900885000749084) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 99135754527527676485877768) (lf 137998776336406) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16577781927) (lf 8707745986390446866446) (lf 16577781927) (lf 16577781927)) (node (lf 3309941) (lf 1153052359779008582) (lf 3309941) (lf 3309941)))) (node (node (node (lf 10134610055) (lf 100067101401142) (lf 10134610055) (lf 10134610055)) (node (lf 64324987297813) (lf 1008905284255219764) (lf 64324987297813) (lf 64324987297813)) (node (lf 5704933395) (lf 140750642962500) (lf 5704933395) (lf 5704933395)) (node (lf 13798732086116386390102) (lf 936831191771381782) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 14161191059) (lf 138551351337084) (lf 14161191059) (lf 14161191059)) (node (lf 1548459) (lf 1144052856703139964) (lf 1548459) (lf 1548459)) (node (lf 53332287332377) (lf 8559928836122088685576) (lf 53332287332377) (lf 53332287332377)) (node (lf 141304358772929) (lf 7305739406784581795878) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 3825410069) (lf 819750799894036504) (lf 3825410069) (lf 3825410069)) (node (lf 97926681115943859833552900) (lf 1130494775464869902) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1892581) (lf 1062924286098604040) (lf 1892581) (lf 1892581)) (node (lf 3293511) (lf 1153052358839484472) (lf 3293511) (lf 3293511))) (node (node (lf 319525) (lf 8264952078723155656732) (lf 319525) (lf 319525)) (node (lf 630859) (lf 1130512369127571492) (lf 630859) (lf 630859)) (node (lf 7315742797) (lf 7674521155976508391444) (lf 7315742797) (lf 7315742797)) (node (lf 3359103) (lf 1062977062656868440) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 1335429) (lf 900809545872900120) (lf 1335429) (lf 1335429)) (node (lf 1400875) (lf 9298167905236374257692) (lf 1400875) (lf 1400875)) (node (lf 100344827939109294114897932) (lf 137999850078246) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 140203773452463) (lf 882786896731209748) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 11476770955) (lf 109962841055304) (lf 11476770955) (lf 11476770955)) (node (lf 1499191) (lf 963886880167477332) (lf 1499191) (lf 1499191)) (node (lf 102762974726248130400632852) (lf 1130533262801600592) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 17248985273) (lf 8707610890496253411364) (lf 17248985273) (lf 17248985273))) (node (node (lf 99516071190661) (lf 1144026463994478659) (lf 99516071190661) (lf 99516071190661)) (node (lf 12953559197) (lf 1130494775062216712) (lf 12953559197) (lf 12953559197)) (node (lf 1728715) (lf 6789140484234552836104) (lf 1728715) (lf 1728715)) (node (lf 3178765) (lf 8707800042780114944038) (lf 3178765) (lf 3178765))) (node (node (lf 1269907) (lf 954868684320047128) (lf 1269907) (lf 1269907)) (node (lf 127008023044231) (lf 882790749048438804) (lf 127008023044231) (lf 127008023044231)) (node (lf 7852564517) (lf 8560181039900245147660) (lf 7852564517) (lf 7852564517)) (node (lf 3408215) (lf 8707908145663846449220) (lf 3408215) (lf 3408215)))) (node (node (node (lf 4630618117) (lf 94568940011548) (lf 4630618117) (lf 4630618117)) (node (lf 8707709974640019669132) (lf 1135006073687605300) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8707854109071898083468) (lf 101165472350264) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1657385143260479568) (lf 9076861015148939018260) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 112711552835723) (lf 1008905279020490804) (lf 112711552835723) (lf 112711552835723)) (node (lf 135801968320663) (lf 7896161325630509187124) (lf 135801968320663) (lf 135801968320663)) (node (lf 65426915254343) (lf 17181925464) (lf 65426915254343) (lf 65426915254343)) (node (lf 14020088513050675347548) (lf 8781532974780047196196) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 47832447000599) (lf 1135030264486920288) (lf 47832447000599) (lf 47832447000599)) (node (lf 12819292335) (lf 1130534357481406472) (lf 12819292335) (lf 12819292335)) (node (lf 8389369885) (lf 8707610875103090622472) (lf 8389369885) (lf 8389369885)) (node (lf 3440927) (lf 8707746009480191049784) (lf 3440927) (lf 3440927))) (node (node (lf 794649) (lf 8265105198911463276568) (lf 794649) (lf 794649)) (node (lf 57729259986953) (lf 140754333892628) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449927719) (lf 8560027918612425900046) (lf 7449927719) (lf 7449927719)) (node (lf 3408225) (lf 1071965570348023878) (lf 3408225) (lf 3408225)))) (node (node (node (lf 2617319431) (lf 954870333855924252) (lf 2617319431) (lf 2617319431)) (node (lf 12282405043) (lf 1144026467081896012) (lf 12282405043) (lf 12282405043)) (node (lf 53331750395977) (lf 107762542116932) (lf 53331750395977) (lf 53331750395977)) (node (lf 16980549845) (lf 8781478923887937257494) (lf 16980549845) (lf 16980549845))) (node (node (lf 14026924169) (lf 112163071557699) (lf 14026924169) (lf 14026924169)) (node (lf 106115288719513) (lf 1144024269400817736) (lf 106115288719513) (lf 106115288719513)) (node (lf 999917328870719638) (lf 140753327317100) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 14093884496544902529086) (lf 1062939679261392932) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1253401) (lf 95669055586328) (lf 1253401) (lf 1253401)) (node (lf 1614019) (lf 936833944040112140) (lf 1614019) (lf 1614019)) (node (lf 6510288977) (lf 8781532959386884407304) (lf 6510288977) (lf 6510288977)) (node (lf 3391803) (lf 1062950674377670712) (lf 3391803) (lf 3391803))) (node (node (lf 1026919682631049378) (lf 819750800162471964) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 128107132035271) (lf 1071941933532561430) (lf 128107132035271) (lf 128107132035271)) (node (lf 860233) (lf 8707754993589701623822) (lf 860233) (lf 860233)) (node (lf 3277175) (lf 1071971067906162768) (lf 3277175) (lf 3277175)))) (node (node (node (lf 13355901063) (lf 13087801516) (lf 13355901063) (lf 13355901063)) (node (lf 101716973740197) (lf 1008906383766847542) (lf 101716973740197) (lf 101716973740197)) (node (lf 16309215443) (lf 108862053744710) (lf 16309215443) (lf 16309215443)) (node (lf 16577880247) (lf 1044917583902081046) (lf 16577880247) (lf 16577880247))) (node (node (lf 1220629) (lf 139650862661699) (lf 1220629) (lf 1220629)) (node (lf 1564843) (lf 8265105225299742343240) (lf 1564843) (lf 1564843)) (node (lf 12691760790363645214744) (lf 6789068426640514777096) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 17248821441) (lf 8707691956389057855526) (lf 17248821441) (lf 17248821441))) (node (node (lf 48932092846101) (lf 954858788715397144) (lf 48932092846101) (lf 48932092846101)) (node (lf 117111478853765) (lf 1130511268139532302) (lf 117111478853765) (lf 117111478853765)) (node (lf 1876131) (lf 140746615881736) (lf 1876131) (lf 1876131)) (node (lf 3391821) (lf 8560181070686570725444) (lf 3391821) (lf 3391821))) (node (node (lf 466983) (lf 918839887569453084) (lf 466983) (lf 466983)) (node (lf 13758980235) (lf 1130531060825522212) (lf 13758980235) (lf 13758980235)) (node (lf 139104127639725) (lf 7305649324896429572116) (lf 139104127639725) (lf 139104127639725)) (node (lf 3473791) (lf 140753058463832) (lf 3473791) (lf 3473791))))) (node (node (node (node (lf 1335431) (lf 954852741401444376) (lf 1335431) (lf 1335431)) (node (lf 15772000427) (lf 12886327468) (lf 15772000427) (lf 15772000427)) (node (lf 130305886871693) (lf 1071947981182058534) (lf 130305886871693) (lf 130305886871693)) (node (lf 139654017663150) (lf 891794095985967124) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 7453250302387237781643) (lf 123158389964896) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 65424633159703) (lf 1144031964774252630) (lf 65424633159703) (lf 65424633159703)) (node (lf 117112149942421) (lf 1130537660848177232) (lf 117112149942421) (lf 117112149942421)) (node (lf 1153056760913526968) (lf 7305739405685070168100) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 117108525670533) (lf 1008922871206674499) (lf 117108525670533) (lf 117108525670533)) (node (lf 16980091061) (lf 1130511267736879112) (lf 16980091061) (lf 16980091061)) (node (lf 1663131) (lf 738665111585325064) (lf 1663131) (lf 1663131)) (node (lf 3293453) (lf 140748629147686) (lf 3293453) (lf 3293453))) (node (node (lf 10478164998020038557708) (lf 1144019868669952024) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 8486466154191170060422) (lf 936833944576983060) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15638241477) (lf 1062926485121859596) (lf 15638241477) (lf 15638241477)) (node (lf 3178841) (lf 8781713136357328388164) (lf 3178841) (lf 3178841)))) (node (node (node (lf 10000343173) (lf 107214061928476) (lf 10000343173) (lf 10000343173)) (node (lf 105015105872015) (lf 112163072344140) (lf 105015105872015) (lf 105015105872015)) (node (lf 7449665551) (lf 1062950677531951160) (lf 7449665551) (lf 7449665551)) (node (lf 9224480056519836713138) (lf 7305649325995941199894) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 11611119757) (lf 105565331415094) (lf 11611119757) (lf 11611119757)) (node (lf 9076626847213796245654) (lf 954868686333313078) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 65426780905495) (lf 1130534363923857512) (lf 65426780905495) (lf 65426780905495)) (node (lf 114852565098911132447113276) (lf 8560181053094384680996) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 118207768879251) (lf 1144052856904466556) (lf 118207768879251) (lf 118207768879251)) (node (lf 141300197728441) (lf 1130538755527983112) (lf 141300197728441) (lf 141300197728441)) (node (lf 15101304989) (lf 7305739390291907379208) (lf 15101304989) (lf 15101304989)) (node (lf 3277089) (lf 891813887195267128) (lf 3277089) (lf 3277089))) (node (node (lf 319523) (lf 95669055619100) (lf 319523) (lf 319523)) (node (lf 57730333745221) (lf 828747553654112278) (lf 57730333745221) (lf 57730333745221)) (node (lf 16040927463) (lf 8560036925811680657422) (lf 16040927463) (lf 16040927463)) (node (lf 3195235) (lf 8781695123058330501190) (lf 3195235) (lf 3195235)))) (node (node (node (lf 4764852231) (lf 1008895937198424092) (lf 4764852231) (lf 4764852231)) (node (lf 16308953267) (lf 1135024765385277526) (lf 16308953267) (lf 16308953267)) (node (lf 123709085556937) (lf 1062957274601717828) (lf 123709085556937) (lf 123709085556937)) (node (lf 16443416757) (lf 7674728322658879438870) (lf 16443416757) (lf 16443416757))) (node (node (lf 13959807116) (lf 116561320345684) (lf 13959807116) (lf 13959807116)) (node (lf 12953526453) (lf 963886881375436884) (lf 12953526453) (lf 12953526453)) (node (lf 9076798001593970114710) (lf 140754334629998) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9445881521099733975230) (lf 8781695104366632828964) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 48929945346069) (lf 900814493675225112) (lf 48929945346069) (lf 48929945346069)) (node (lf 1613893) (lf 1062934733606715404) (lf 1613893) (lf 1613893)) (node (lf 1153045214564942032) (lf 8560181037701221892104) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3195205) (lf 140749837107256) (lf 3195205) (lf 3195205))) (node (node (lf 10847144912192639614982) (lf 954858788983832604) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 114912455598217) (lf 140754333909014) (lf 114912455598217) (lf 114912455598217)) (node (lf 7315742763) (lf 1062927584633487374) (lf 7315742763) (lf 7315742763)) (node (lf 3187075) (lf 8781695128555888640080) (lf 3187075) (lf 3187075)))) (node (node (node (lf 9740205143286557491204) (lf 116559776604244) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 103916265447573) (lf 116561118871636) (lf 103916265447573) (lf 103916265447573)) (node (lf 1744981) (lf 1062958374113345606) (lf 1744981) (lf 1744981)) (node (lf 16577781975) (lf 8707908120375079010326) (lf 16577781975) (lf 16577781975))) (node (node (lf 46732801155093) (lf 963880282359513160) (lf 46732801155093) (lf 46732801155093)) (node (lf 1466523) (lf 8265096220299510841420) (lf 1466523) (lf 1466523)) (node (lf 761931) (lf 9002677715489687502856) (lf 761931) (lf 761931)) (node (lf 3285391) (lf 7674728331454972461094) (lf 3285391) (lf 3285391))) (node (node (lf 48932092846089) (lf 1144009973065302040) (lf 48932092846089) (lf 48932092846089)) (node (lf 8412670172896167502018) (lf 85221681332238) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1892515) (lf 8781713103371979554824) (lf 1892515) (lf 1892515)) (node (lf 3539277) (lf 1153030369411907652) (lf 3539277) (lf 3539277))) (node (node (lf 7046897703) (lf 1135012669683630108) (lf 7046897703) (lf 7046897703)) (node (lf 59928551710789) (lf 1107975678689460260) (lf 59928551710789) (lf 59928551710789)) (node (lf 130307497500845) (lf 9002749779680795328532) (lf 130307497500845) (lf 130307497500845)) (node (lf 702645109250031640) (lf 140753461166168) (lf 702645109250031640) (lf 702645109250031640)))))) (node (node (node (node (node (lf 155653) (lf 107214061895704) (lf 9076870070726705397868) (lf 155653)) (node (lf 3825508361) (lf 9298059818845317169180) (lf 3825508361) (lf 3825508361)) (node (lf 59928820162573) (lf 882796796832153638) (lf 59928820162573) (lf 59928820162573)) (node (lf 1135037413930401964) (lf 7674674278363839266836) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 13490004101) (lf 138550009159804) (lf 13490004101) (lf 13490004101)) (node (lf 134702322458773) (lf 954873083842953288) (lf 134702322458773) (lf 134702322458773)) (node (lf 64327135158293) (lf 1107994370387132486) (lf 64327135158293) (lf 64327135158293)) (node (lf 17249001717) (lf 1153052356557783062) (lf 17249001717) (lf 17249001717))) (node (node (lf 117108257235091) (lf 1144024264971190339) (lf 117108257235091) (lf 117108257235091)) (node (lf 9224227824150015983770) (lf 698136016694919176) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1810635) (lf 7674521149379438624776) (lf 1810635) (lf 1810635)) (node (lf 3482023) (lf 7674737338654227218470) (lf 3482023) (lf 3482023))) (node (node (lf 828746454143238280) (lf 8264952076524132401176) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1630279) (lf 1130534357884059662) (lf 1630279) (lf 1630279)) (node (lf 8929278100447367282850) (lf 1153055654153191432) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3490127) (lf 9002947964452679057476) (lf 3490127) (lf 3490127)))) (node (node (node (lf 1597587) (lf 1008895936929988632) (lf 1597587) (lf 1597587)) (node (lf 130303739125925) (lf 123156980662368) (lf 130303739125925) (lf 130303739125925)) (node (lf 130306960629957) (lf 140754334040102) (lf 130306960629957) (lf 130306960629957)) (node (lf 7449944145) (lf 1044916484390453268) (lf 7449944145) (lf 7449944145))) (node (node (lf 1207006482449645572) (lf 107215270084660) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 105015777091751) (lf 900825490670551092) (lf 105015777091751) (lf 105015777091751)) (node (lf 1098999269653364884) (lf 138004547862616) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1024123) (lf 8781478931584518651940) (lf 1024123) (lf 1024123))) (node (node (lf 7822230220957885309074) (lf 1144030866671910996) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1564735) (lf 85221278679048) (lf 1564735) (lf 1564735)) (node (lf 8389402717) (lf 1153011673687425032) (lf 8389402717) (lf 8389402717)) (node (lf 3277079) (lf 1153051258119880742) (lf 3277079) (lf 3277079))) (node (node (lf 990895282651873428) (lf 9298059816646293913624) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 57729259987013) (lf 1130531059751780372) (lf 57729259987013) (lf 57729259987013)) (node (lf 16443547845) (lf 8707538820807587446798) (lf 16443547845) (lf 16443547845)) (node (lf 3391835) (lf 8560226107782356140102) (lf 3391835) (lf 3391835)))) (node (node (node (lf 13221601413) (lf 107215269888028) (lf 13221601413) (lf 13221601413)) (node (lf 1071961176664260774) (lf 139650863038590) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1712209) (lf 140749837656120) (lf 1712209) (lf 1712209)) (node (lf 68727329169461) (lf 1153011674626949142) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 7527046286980775231620) (lf 1008913531129298998) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 31339772813337) (lf 8265105215404137693238) (lf 31339772813337) (lf 31339772813337)) (node (lf 135804116164807) (lf 140754334580840) (lf 135804116164807) (lf 135804116164807)) (node (lf 9445872513900345000124) (lf 936838888352776228) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 118209782145159) (lf 7379400274593406222360) (lf 118209782145159) (lf 118209782145159)) (node (lf 140750441922744) (lf 738675560435449868) (lf 140750441922744) (lf 140750441922744)) (node (lf 14832738461) (lf 8781478916191355863048) (lf 14832738461) (lf 14832738461)) (node (lf 3244331) (lf 1153030368606601272) (lf 3244331) (lf 3244331))) (node (node (lf 1400995) (lf 918828892453175324) (lf 1400995) (lf 1400995)) (node (lf 57729796874249) (lf 1130512368188047382) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040911047) (lf 7305793436785970806798) (lf 16040911047) (lf 16040911047)) (node (lf 3457393) (lf 9076861042636729712710) (lf 3457393) (lf 3457393)))) (node (node (node (lf 10134560903) (lf 1144021518205829148) (lf 10134560903) (lf 10134560903)) (node (lf 31339638464533) (lf 105565197287476) (lf 31339638464533) (lf 31339638464533)) (node (lf 1728595) (lf 1130537660042870852) (lf 1728595) (lf 1728595)) (node (lf 2023543) (lf 8560181045397803286550) (lf 2023543) (lf 2023543))) (node (node (lf 10109185075051545919507) (lf 123158187999299) (lf 10109185075051545919507) (lf 10109185075051545919507)) (node (lf 11585104751533025017898) (lf 1135024766727454806) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 53332287348761) (lf 1152998479547695112) (lf 53332287348761) (lf 53332287348761)) (node (lf 141304359002305) (lf 1153052357497307172) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 48929945346057) (lf 1135001674298916888) (lf 48929945346057) (lf 48929945346057)) (node (lf 97926090784102505085681668) (lf 738675560569667598) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 140752589652176) (lf 8560226073697495678984) (lf 140752589652176) (lf 140752589652176)) (node (lf 3162439) (lf 9003074058645175894072) (lf 3162439) (lf 3162439))) (node (node (lf 1035923583015338118) (lf 864790094971043868) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1044945627757707400) (lf 882795697320525860) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 15772246187) (lf 8781713106670514438158) (lf 15772246187) (lf 15772246187)) (node (lf 3441021) (lf 1153051260938453072) (lf 3441021) (lf 3441021))))) (node (node (node (node (lf 1106053) (lf 105564056256536) (lf 1106053) (lf 1106053)) (node (lf 860217) (lf 8265096193911231774748) (lf 860217) (lf 860217)) (node (lf 100344827885064449117683724) (lf 936839992360697894) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 909419) (lf 1153022669609173012) (lf 909419) (lf 909419))) (node (node (lf 1006739467) (lf 98967724777524) (lf 1006739467) (lf 1006739467)) (node (lf 9002839869819446395028) (lf 963882482120966220) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 64327135043605) (lf 1044949473161969744) (lf 64327135043605) (lf 64327135043605)) (node (lf 17249001657) (lf 7674593222366639472676) (lf 17249001657) (lf 17249001657))) (node (node (lf 86321931657349) (lf 1008918473160097859) (lf 86321931657349) (lf 86321931657349)) (node (lf 8389107741) (lf 738675560167014408) (lf 8389107741) (lf 8389107741)) (node (lf 1827019) (lf 8781325793804024987656) (lf 1827019) (lf 1827019)) (node (lf 3211529) (lf 1153030367398641702) (lf 3211529) (lf 3211529))) (node (node (lf 101165338640520) (lf 8264961083723387158552) (lf 101165338640520) (lf 101165338640520)) (node (lf 98531217821732469624815622) (lf 1130493676355878932) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7315693637) (lf 7305793435686459179020) (lf 7315693637) (lf 7315693637)) (node (lf 3424597) (lf 1071964470836396100) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1409359877) (lf 1134990677303123992) (lf 1409359877) (lf 1409359877)) (node (lf 1062952877763674276) (lf 918833291573428276) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 8707800064226900869260) (lf 1130512370469748792) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 893033) (lf 8707908119275567382548) (lf 893033) (lf 893033))) (node (node (lf 13758472331) (lf 954862087988478004) (lf 13758472331) (lf 13758472331)) (node (lf 135802102669463) (lf 1135012671294242868) (lf 135802102669463) (lf 135802102669463)) (node (lf 1761367) (lf 138005084799064) (lf 1761367) (lf 1761367)) (node (lf 2056435) (lf 882795692824231972) (lf 2056435) (lf 2056435))) (node (node (lf 1237015) (lf 1144031961552699459) (lf 1237015) (lf 1237015)) (node (lf 12953575607) (lf 1062934733338279944) (lf 12953575607) (lf 12953575607)) (node (lf 6241820701) (lf 7674593206973476683784) (lf 6241820701) (lf 6241820701)) (node (lf 3522845) (lf 7674728341350577111096) (lf 3522845) (lf 3522845))) (node (node (lf 157234323701774) (lf 9298077831044803428376) (lf 157234323701774) (lf 157234323701774)) (node (lf 44535120453641) (lf 1130534358286712852) (lf 44535120453641) (lf 44535120453641)) (node (lf 7986815079) (lf 7305649321597894688782) (lf 7986815079) (lf 7986815079)) (node (lf 3539291) (lf 9076734941847163109446) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1105927) (lf 918841536836894748) (lf 1105927) (lf 1105927)) (node (lf 8781505959233624260750) (lf 954875282731991116) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 6510223433) (lf 1130512371275055172) (lf 6510223433) (lf 6510223433)) (node (lf 16443662517) (lf 828744800714293270) (lf 16443662517) (lf 16443662517))) (node (node (lf 95667109314694) (lf 109964048269379) (lf 95667109314694) (lf 95667109314694)) (node (lf 106115288719541) (lf 963880284305670216) (lf 106115288719541) (lf 106115288719541)) (node (lf 122609976533143) (lf 1130537662727225452) (lf 122609976533143) (lf 122609976533143)) (node (lf 1720444884832141422) (lf 9076734923155465437220) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 7896026202252887867526) (lf 8264843990133075312664) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 581699) (lf 882790748511567884) (lf 581699) (lf 581699)) (node (lf 17114587351) (lf 882780299661443080) (lf 17114587351) (lf 17114587351)) (node (lf 3359031) (lf 8781587028970692018232) (lf 3359031) (lf 3359031))) (node (node (lf 99517413499013) (lf 1135001674567352348) (lf 99517413499013) (lf 99517413499013)) (node (lf 114912455614661) (lf 1044920335768289302) (lf 114912455614661) (lf 114912455614661)) (node (lf 15503777959) (lf 7674737325460087685134) (lf 15503777959) (lf 15503777959)) (node (lf 3342709) (lf 1153055658313941062) (lf 3342709) (lf 3342709)))) (node (node (node (lf 11208351879) (lf 12886310947) (lf 11208351879) (lf 11208351879)) (node (lf 93089501971846011145191444) (lf 1144013273076580404) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 14430150867) (lf 140754334285892) (lf 14430150867) (lf 14430150867)) (node (lf 13798700558169410289718) (lf 8707800033984021921814) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 12013723795) (lf 138551351017539) (lf 12013723795) (lf 12013723795)) (node (lf 1548443) (lf 8265060189303468556360) (lf 1548443) (lf 1548443)) (node (lf 48933972287513) (lf 5534689829625983565832) (lf 48933972287513) (lf 48933972287513)) (node (lf 17249050849) (lf 7674674288259443916838) (lf 17249050849) (lf 17249050849))) (node (node (lf 5972893717) (lf 105564794454040) (lf 5972893717) (lf 5972893717)) (node (lf 117111747322053) (lf 828747553117241358) (lf 117111747322053) (lf 117111747322053)) (node (lf 1925349) (lf 1071931485487562760) (lf 1925349) (lf 1925349)) (node (lf 3375433) (lf 1153055657374416952) (lf 3375433) (lf 3375433))) (node (node (lf 3825524773) (lf 864791194482688028) (lf 3825524773) (lf 3825524773)) (node (lf 7181279307) (lf 90170356072484) (lf 7181279307) (lf 7181279307)) (node (lf 7315693645) (lf 675621313871790100) (lf 7315693645) (lf 7315693645)) (node (lf 3383707) (lf 1071984262045827160) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1597573) (lf 918823944382414872) (lf 1597573) (lf 1597573)) (node (lf 1342130965958639626) (lf 9371954881531346681884) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 114912724082829) (lf 1044926383417786406) (lf 114912724082829) (lf 114912724082829)) (node (lf 139654017663206) (lf 8560172037099036901396) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 13624254603) (lf 116561320198228) (lf 13624254603) (lf 13624254603)) (node (lf 31339772698647) (lf 1008922876441264212) (lf 31339772698647) (lf 31339772698647)) (node (lf 102762974708232082422267924) (lf 1071971070926241872) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16443580601) (lf 8781397866791225835556) (lf 16443580601) (lf 16443580601))) (node (node (lf 117108257235077) (lf 1144026468625399884) (lf 117108257235077) (lf 117108257235077)) (node (lf 16980123837) (lf 828747552714588168) (lf 16980123837) (lf 16980123837)) (node (lf 2056403) (lf 7231862342004387381256) (lf 2056403) (lf 2056403)) (node (lf 3195149) (lf 8781587019075087368230) (lf 3195149) (lf 3195149))) (node (node (lf 1269899) (lf 963875883574804504) (lf 1269899) (lf 1269899)) (node (lf 1035945575462789314) (lf 1130511268542185492) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 6778560549) (lf 936825694213242892) (lf 6778560549) (lf 6778560549)) (node (lf 3424599) (lf 8781695121958818873412) (lf 3424599) (lf 3424599)))) (node (node (node (lf 4630683653) (lf 94568469520412) (lf 4630683653) (lf 4630683653)) (node (lf 1062952877763625100) (lf 105565331488822) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 7449747527) (lf 138001058037816) (lf 7449747527) (lf 7449747527)) (node (lf 7986913395) (lf 1153052356423565332) (lf 7986913395) (lf 7986913395))) (node (node (lf 10537246853) (lf 1008913530995081268) (lf 10537246853) (lf 10537246853)) (node (lf 7010591510958326464662) (lf 8265096207105371308084) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 48934106488855) (lf 1062977065811017832) (lf 48934106488855) (lf 48934106488855)) (node (lf 14020088513050675347516) (lf 1153029267752779812) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 5838921751) (lf 1144037459110920259) (lf 5838921751) (lf 5838921751)) (node (lf 17114325175) (lf 1098963530357309448) (lf 17114325175) (lf 17114325175)) (node (lf 15101305045) (lf 9002758780282980319240) (lf 15101305045) (lf 15101305045)) (node (lf 3473695) (lf 8781532985775163473976) (lf 3473695) (lf 3473695))) (node (node (lf 6509797401) (lf 9298122867041077215256) (lf 6509797401) (lf 6509797401)) (node (lf 48933703852101) (lf 738675561106538518) (lf 48933703852101) (lf 48933703852101)) (node (lf 7986798663) (lf 8781388847497343172622) (lf 7986798663) (lf 7986798663)) (node (lf 3440993) (lf 1098987168514900038) (lf 3440993) (lf 3440993)))) (node (node (node (lf 4764803079) (lf 963859940924637212) (lf 4764803079) (lf 4764803079)) (node (lf 12148170899) (lf 1008922876307046484) (lf 12148170899) (lf 12148170899)) (node (lf 5436448841) (lf 138001863344196) (lf 5436448841) (lf 5436448841)) (node (lf 16980549813) (lf 9076626829067826954262) (lf 16980549813) (lf 16980549813))) (node (node (lf 14026907785) (lf 112163273834572) (lf 14026907785) (lf 14026907785)) (node (lf 12953526455) (lf 963882483328925772) (lf 12953526455) (lf 12953526455)) (node (lf 1108007568553951382) (lf 1099009161364930670) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 141304358953199) (lf 1107975676206186532) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 1677910037) (lf 810742501127651352) (lf 1677910037) (lf 1677910037)) (node (lf 1630403) (lf 85221547114508) (lf 1630403) (lf 1630403)) (node (lf 1585320401323098192) (lf 1153029265873731592) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3350935) (lf 1071957873766629432) (lf 3350935) (lf 3350935))) (node (node (lf 1026915284114751620) (lf 105564794486812) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 114912455614601) (lf 1098963531296833558) (lf 114912455614601) (lf 114912455614601)) (node (lf 15638257865) (lf 936826793724870670) (lf 15638257865) (lf 15638257865)) (node (lf 3309943) (lf 1098992666073038928) (lf 3309943) (lf 3309943)))) (node (node (node (lf 13356032135) (lf 112161730093132) (lf 13356032135) (lf 13356032135)) (node (lf 101716973740181) (lf 1135007173333450806) (lf 101716973740181) (lf 101716973740181)) (node (lf 14430134419) (lf 138001997561926) (lf 14430134419) (lf 14430134419)) (node (lf 17114783975) (lf 1062931982679998486) (lf 17114783975) (lf 17114783975))) (node (node (lf 29138736029715) (lf 139651064529022) (lf 29138736029715) (lf 29138736029715)) (node (lf 1564827) (lf 9371909869724328706120) (lf 1564827) (lf 1564827)) (node (lf 12691792317210438467608) (lf 666607517547266056) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 1157564759124213952) (lf 8781478932684030279718) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 3825410057) (lf 963865987970154520) (lf 3825410057) (lf 3825410057)) (node (lf 125908377247941) (lf 891797947900542990) (lf 125908377247941) (lf 125908377247941)) (node (lf 1925351) (lf 8707908112678497615880) (lf 1925351) (lf 1925351)) (node (lf 3440973) (lf 8707755023276515573828) (lf 3440973) (lf 3440973))) (node (node (lf 319497) (lf 954868684588482588) (lf 319497) (lf 319497)) (node (lf 15772246155) (lf 1062939682415673380) (lf 15772246155) (lf 15772246155)) (node (lf 130307900154029) (lf 7674584206371291693076) (lf 130307900154029) (lf 130307900154029)) (node (lf 3506559) (lf 1071986461069115480) (lf 3506559) (lf 3506559))))) (node (node (node (node (lf 1597575) (lf 954846689523949592) (lf 1597575) (lf 1597575)) (node (lf 11745452171) (lf 109962841129032) (lf 11745452171) (lf 11745452171)) (node (lf 130306155323589) (lf 1130534359494672422) (lf 130306155323589) (lf 130306155323589)) (node (lf 139654017630382) (lf 8560181044298291658772) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 1155085) (lf 139649654702147) (lf 1155085) (lf 1155085)) (node (lf 93694038668630720082395158) (lf 1135030263077634144) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 121510330671253) (lf 1130538760359821392) (lf 121510330671253) (lf 121510330671253)) (node (lf 140753999134904) (lf 7674674287159932289060) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 117110136348821) (lf 1008922877850550356) (lf 117110136348821) (lf 117110136348821)) (node (lf 12684992669) (lf 891797947497889800) (lf 12684992669) (lf 12684992669)) (node (lf 9224371956932425629850) (lf 8560027915313891016712) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3391763) (lf 8707908129171172032550) (lf 3391763) (lf 3391763))) (node (node (lf 103914386137229) (lf 7527172385566955733016) (lf 103914386137229) (lf 103914386137229)) (node (lf 1035945575395639430) (lf 1130517865612050452) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15638241445) (lf 1153049057351761932) (lf 15638241445) (lf 15638241445)) (node (lf 3211609) (lf 9076861041537218084932) (lf 3211609) (lf 3211609)))) (node (node (node (lf 11074084997) (lf 810737553593761820) (lf 11074084997) (lf 11074084997)) (node (lf 131404458746023) (lf 116561118855252) (lf 131404458746023) (lf 131404458746023)) (node (lf 1504262754050588742) (lf 1071957876786708536) (lf 1504262754050588742) (lf 1504262754050588742)) (node (lf 2007157) (lf 7674584207470803320854) (lf 2007157) (lf 2007157))) (node (node (lf 13758603405) (lf 105565330628662) (lf 13758603405) (lf 13758603405)) (node (lf 9076653869361651826838) (lf 963875885588070454) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12618104419557713788998) (lf 1099005862830047336) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 141304224719085) (lf 8707755005684329529380) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 100615582834823) (lf 774704908015468568) (lf 100615582834823) (lf 100615582834823)) (node (lf 106115624304824) (lf 140747891343368) (lf 106115624304824) (lf 106115624304824)) (node (lf 14832804045) (lf 7674674271766769500168) (lf 14832804045) (lf 14832804045)) (node (lf 3227941) (lf 8560181064089500958776) (lf 3227941) (lf 3227941))) (node (node (lf 352291) (lf 810742501396086812) (lf 352291) (lf 352291)) (node (lf 48933166948361) (lf 1130504671606538262) (lf 48933166948361) (lf 48933166948361)) (node (lf 16577798375) (lf 7231952417295469838350) (lf 16577798375) (lf 16577798375)) (node (lf 3228003) (lf 9003056051943247773766) (lf 3228003) (lf 3228003)))) (node (node (node (lf 2617434119) (lf 1008892084880957468) (lf 2617434119) (lf 2617434119)) (node (lf 16308920467) (lf 1144031964640034902) (lf 16308920467) (lf 16308920467)) (node (lf 14027432137) (lf 1130533261996294212) (lf 14027432137) (lf 14027432137)) (node (lf 139104664461493) (lf 8560172038198548529174) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 13959807112) (lf 117660630409302) (lf 13959807112) (lf 13959807112)) (node (lf 12416622745) (lf 1008922877649223764) (lf 12416622745) (lf 12416622745)) (node (lf 53332287348821) (lf 1108019659154571380) (lf 53332287348821) (lf 53332287348821)) (node (lf 9445881521099197104318) (lf 1153049058962374692) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1677910025) (lf 918828892184739864) (lf 1677910025) (lf 1677910025)) (node (lf 46734412161093) (lf 1071941932861472780) (lf 46734412161093) (lf 46734412161093)) (node (lf 123709958095056) (lf 8707754990291166740488) (lf 123709958095056) (lf 123709958095056)) (node (lf 3227973) (lf 8707908139066776682552) (lf 3227973) (lf 3227973))) (node (node (lf 100617059360903) (lf 963865988238589980) (lf 100617059360903) (lf 100617059360903)) (node (lf 128106595131529) (lf 747687708499165220) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040960235) (lf 1071934784022446094) (lf 16040960235) (lf 16040960235)) (node (lf 3219847) (lf 1153049061915164752) (lf 3219847) (lf 3219847)))) (node (node (node (lf 10268778631) (lf 116559775957059) (lf 10268778631) (lf 10268778631)) (node (lf 101716973625493) (lf 123158188638304) (lf 101716973625493) (lf 101716973625493)) (node (lf 48933972369477) (lf 1130533262130511942) (lf 48933972369477) (lf 48933972369477)) (node (lf 16577781943) (lf 8781695096670051434518) (lf 16577781943) (lf 16577781943))) (node (node (lf 46732801187861) (lf 963880277192015939) (lf 46732801187861) (lf 46732801187861)) (node (lf 2056371) (lf 9298113888429124780108) (lf 2056371) (lf 2056371)) (node (lf 680011) (lf 1153002877594271752) (lf 680011) (lf 680011)) (node (lf 3293443) (lf 882796792335859750) (lf 3293443) (lf 3293443))) (node (node (lf 84122774184073) (lf 6715425574329711493144) (lf 84122774184073) (lf 84122774184073)) (node (lf 7822338331541218279556) (lf 1044920335231418382) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1990891) (lf 9003074032256896827400) (lf 1990891) (lf 1990891)) (node (lf 3359055) (lf 936856480538820676) (lf 3359055) (lf 3359055))) (node (node (lf 7046750217) (lf 1144019868938387484) (lf 7046750217) (lf 7046750217)) (node (lf 42336231399437) (lf 140748495478820) (lf 42336231399437) (lf 42336231399437)) (node (lf 139104127393965) (lf 747678907909849108) (lf 139104127393965) (lf 139104127393965)) (node (lf 878287699444989976) (lf 8781713156148537688168) (lf 878287699444989976) (lf 878287699444989976)))))) (node (node (node (node (node (lf 155655) (lf 810737553325326360) (lf 1153052362329145452) (lf 155655)) (node (lf 7046897701) (lf 9371846795140289593372) (lf 7046897701) (lf 7046897701)) (node (lf 59928551661581) (lf 1130511269750145062) (lf 59928551661581) (lf 59928551661581)) (node (lf 9298226494919463764140) (lf 828743701202665492) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 110511187370117) (lf 138551552737404) (lf 110511187370117) (lf 110511187370117)) (node (lf 6936804533563976614036) (lf 1008916279371497544) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 64327403610181) (lf 140754334302278) (lf 64327403610181) (lf 64327403610181)) (node (lf 16577896681) (lf 6789149506826970382372) (lf 16577896681) (lf 16577896681))) (node (node (lf 99516339626131) (lf 954875276826345539) (lf 99516339626131) (lf 99516339626131)) (node (lf 1548349) (lf 698139315229851656) (lf 1548349) (lf 1548349)) (node (lf 2056413) (lf 675614716802023432) (lf 2056413) (lf 2056413)) (node (lf 3514795) (lf 891803991590617126) (lf 3514795) (lf 3514795))) (node (node (lf 84122707067016) (lf 9371756720948718764056) (lf 84122707067016) (lf 84122707067016)) (node (lf 5839069255) (lf 1107970730014720014) (lf 5839069255) (lf 5839069255)) (node (lf 1876069) (lf 1153011673955860492) (lf 1876069) (lf 1876069)) (node (lf 3539279) (lf 1153035866970128452) (lf 3539279) (lf 3539279)))) (node (node (node (lf 7158066364012550996100) (lf 1008889885857701912) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 130304812884133) (lf 138550143451260) (lf 130304812884133) (lf 130304812884133)) (node (lf 130305886822541) (lf 882806692436803640) (lf 130305886822541) (lf 130305886822541)) (node (lf 909417) (lf 1062930883168370708) (lf 909417) (lf 909417))) (node (node (lf 1207006483456303108) (lf 900818892459933748) (lf 1207006483456303108) (lf 1207006483456303108)) (node (lf 105015777091735) (lf 954868686199095348) (lf 105015777091735) (lf 105015777091735)) (node (lf 1098995421161226388) (lf 130852286480472) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1040507) (lf 1153022670682914852) (lf 1040507) (lf 1040507))) (node (node (lf 7822230218758660702340) (lf 1008923970718318659) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 516151) (lf 137997836812296) (lf 516151) (lf 516151)) (node (lf 6510321693) (lf 6789149491433807593480) (lf 6510321693) (lf 6510321693)) (node (lf 3326231) (lf 1153052357631524902) (lf 3326231) (lf 3326231))) (node (node (lf 990895282651873420) (lf 9371846792941266337816) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 40136939708425) (lf 1062934734143586324) (lf 40136939708425) (lf 40136939708425)) (node (lf 16443547813) (lf 6125057700878335901710) (lf 16443547813) (lf 16443547813)) (node (lf 3440987) (lf 8707800060372300988486) (lf 3440987) (lf 3440987)))) (node (node (node (lf 11074183301) (lf 900809546141335580) (lf 11074183301) (lf 11074183301)) (node (lf 1071952929991475342) (lf 918844286689706056) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 5436448841) (lf 140754334187576) (lf 5436448841) (lf 5436448841)) (node (lf 13724904574675183108148) (lf 8707610882799672016918) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 1171471) (lf 1135007169977540662) (lf 1171471) (lf 1171471)) (node (lf 3825655833) (lf 9371954895824997842998) (lf 3825655833) (lf 3825655833)) (node (lf 118211661586583) (lf 1071986464089030764) (lf 118211661586583) (lf 118211661586583)) (node (lf 9445872513899808129212) (lf 8560226089090658467876) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 819738705199775878) (lf 7526974227183351070744) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 140750441906360) (lf 747682759690207244) (lf 140750441906360) (lf 140750441906360)) (node (lf 16980353181) (lf 1153022668803866632) (lf 16980353181) (lf 16980353181)) (node (lf 3375413) (lf 936849883469054008) (lf 3375413) (lf 3375413))) (node (node (lf 1466531) (lf 954857689472204828) (lf 1466531) (lf 1466531)) (node (lf 57730333745161) (lf 936833944711200790) (lf 57730333745161) (lf 57730333745161)) (node (lf 16040911015) (lf 882783598196326414) (lf 16040911015) (lf 16040911015)) (node (lf 3482023) (lf 1153051260267364422) (lf 3482023) (lf 3482023)))) (node (node (node (lf 11208302727) (lf 11678351523) (lf 11208302727) (lf 11208302727)) (node (lf 64325255864357) (lf 900818893198131252) (lf 64325255864357) (lf 64325255864357)) (node (lf 5839167571) (lf 1107993270875504708) (lf 5839167571) (lf 5839167571)) (node (lf 69826975031351) (lf 8707754997987748134934) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 10134659219) (lf 123158390112352) (lf 10134659219) (lf 10134659219)) (node (lf 1564861) (lf 1135030264285593696) (lf 1564861) (lf 1564861)) (node (lf 48934106505241) (lf 6124958618387998687240) (lf 48934106505241) (lf 48934106505241)) (node (lf 17249067233) (lf 1153055656032239652) (lf 17249067233) (lf 17249067233))) (node (node (lf 48932092846103) (lf 1144008873553674264) (lf 48932092846103) (lf 48932092846103)) (node (lf 97926681079912863791333380) (lf 1130493675953225742) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 942181) (lf 8707800026287440527368) (lf 942181) (lf 942181)) (node (lf 3211591) (lf 9076861034940148318264) (lf 3211591) (lf 3211591))) (node (node (lf 1035927981061849222) (lf 7379508363183486566428) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1044949476249747592) (lf 1130511269615927332) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 9224444023324234301610) (lf 9076861011850404134926) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3473789) (lf 1153052360450097232) (lf 3473789) (lf 3473789))))) (node (node (node (node (lf 1138821) (lf 105563317362712) (lf 1138821) (lf 1138821)) (node (lf 860169) (lf 9298113862040845713436) (lf 860169) (lf 860169)) (node (lf 100344827939109294114947084) (lf 1130517866820010022) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1040495) (lf 7305793440084505690132) (lf 1040495) (lf 1040495))) (node (node (lf 2885787659) (lf 12886327459) (lf 2885787659) (lf 2885787659)) (node (lf 9002857884217955877012) (lf 1008918478394753100) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 102762974726248130400632900) (lf 1130531063778312272) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16577798329) (lf 747687704002871332) (lf 16577798329) (lf 16577798329))) (node (node (lf 99516339658901) (lf 1008918479804039244) (lf 99516339658901) (lf 99516339658901)) (node (lf 12953559221) (lf 1130493675550572552) (lf 12953559221) (lf 12953559221)) (node (lf 2056415) (lf 1153003977105915912) (lf 2056415) (lf 2056415)) (node (lf 3260681) (lf 936839987864404006) (lf 3260681) (lf 3260681))) (node (node (lf 101165338624136) (lf 900825488791502872) (lf 101165338624136) (lf 101165338624136)) (node (lf 127008023060679) (lf 747682760227078164) (lf 127008023060679) (lf 127008023060679)) (node (lf 7315693605) (lf 882782498684698636) (lf 7315693605) (lf 7315693605)) (node (lf 3473749) (lf 1098986069003272260) (lf 3473749) (lf 3473749)))) (node (node (node (lf 4630585349) (lf 1144003925751349272) (lf 4630585349) (lf 4630585349)) (node (lf 1062944631225090188) (lf 954862088592457780) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8707854109071898132620) (lf 936849887965347896) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 893009) (lf 8781695095570539806740) (lf 893009) (lf 893009))) (node (node (lf 95118293049483) (lf 954862082686738484) (lf 95118293049483) (lf 95118293049483)) (node (lf 100617327796375) (lf 1144019870549000244) (lf 100617327796375) (lf 100617327796375)) (node (lf 48934106587207) (lf 138005219033176) (lf 48934106587207) (lf 48934106587207)) (node (lf 2056427) (lf 8560172045895129923620) (lf 2056427) (lf 2056427))) (node (node (lf 3691192343) (lf 1144031966183538774) (lf 3691192343) (lf 3691192343)) (node (lf 12953575599) (lf 1130533257969762312) (lf 12953575599) (lf 12953575599)) (node (lf 8389369933) (lf 747672310840082440) (lf 8389369933) (lf 8389369933)) (node (lf 3359007) (lf 882806687940509752) (lf 3359007) (lf 3359007))) (node (node (lf 237593) (lf 7896161310237346398232) (lf 237593) (lf 237593)) (node (lf 57730333745223) (lf 1130537656821645332) (lf 57730333745223) (lf 57730333745223)) (node (lf 7047274567) (lf 7674584203072756809742) (lf 7047274567) (lf 7047274567)) (node (lf 3318163) (lf 1044943972181147718) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1006706695) (lf 954852741669879836) (lf 1006706695) (lf 1006706695)) (node (lf 1466419) (lf 963882481986748492) (lf 1466419) (lf 1466419)) (node (lf 663625) (lf 936856485035114564) (lf 663625) (lf 663625)) (node (lf 139104664576181) (lf 8560117995003019984918) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 9597722761) (lf 109964250579016) (lf 9597722761) (lf 9597722761)) (node (lf 101717107974297) (lf 1008916280579457096) (lf 101717107974297) (lf 101717107974297)) (node (lf 135804116066455) (lf 1108015261108060268) (lf 135804116066455) (lf 135804116066455)) (node (lf 1720444884832141374) (lf 1153035864822644772) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 963870386017198214) (lf 9297861658262689251352) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 614467) (lf 891797947766325260) (lf 614467) (lf 614467)) (node (lf 1843297) (lf 8560172030501967134728) (lf 1843297) (lf 1843297)) (node (lf 3424567) (lf 1153035866164822072) (lf 3424567) (lf 3424567))) (node (node (lf 125906229502117) (lf 1144008873822109724) (lf 125906229502117) (lf 125906229502117)) (node (lf 128106595147973) (lf 1130531059885998102) (lf 128106595147973) (lf 128106595147973)) (node (lf 9076870068535266164902) (lf 891790797451083790) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3211639) (lf 1044949469739286608) (lf 3211639) (lf 3211639)))) (node (node (node (lf 13355835527) (lf 12886311075) (lf 13355835527) (lf 13355835527)) (node (lf 93091568025198314593337364) (lf 900819992709759030) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16309199059) (lf 936857584546742342) (lf 16309199059) (lf 16309199059)) (node (lf 17114783987) (lf 8781587010278994346006) (lf 17114783987) (lf 17114783987))) (node (node (lf 14161207443) (lf 138551552901244) (lf 14161207443) (lf 14161207443)) (node (lf 2056381) (lf 7896161336625625464904) (lf 2056381) (lf 2056381)) (node (lf 53332287234073) (lf 6051198663690790535176) (lf 53332287234073) (lf 53332287234073)) (node (lf 17249050817) (lf 828753596807315494) (lf 17249050817) (lf 17249050817))) (node (node (lf 31337759285257) (lf 900815593186852888) (lf 31337759285257) (lf 31337759285257)) (node (lf 125907840344261) (lf 882790748645785614) (lf 125907840344261) (lf 125907840344261)) (node (lf 1990885) (lf 1098953083654438920) (lf 1990885) (lf 1990885)) (node (lf 3408201) (lf 7674737355146901635140) (lf 3408201) (lf 3408201))) (node (node (lf 2617548809) (lf 8264961085922410414108) (lf 2617548809) (lf 2617548809)) (node (lf 5167996939) (lf 137999715860516) (lf 5167996939) (lf 5167996939)) (node (lf 8389501005) (lf 8707538824106122330132) (lf 8389501005) (lf 8389501005)) (node (lf 3408255) (lf 1099005860212703320) (lf 3408255) (lf 3408255))))) (node (node (node (node (lf 1138823) (lf 918817891968114712) (lf 1138823) (lf 1138823)) (node (lf 11745468587) (lf 98967724851252) (lf 11745468587) (lf 11745468587)) (node (lf 130305886871749) (lf 1130531060959739942) (lf 130305886871749) (lf 130305886871749)) (node (lf 1144045712696983726) (lf 8707745989688981749780) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 13624270987) (lf 123156980588640) (lf 13624270987) (lf 13624270987)) (node (lf 65424767508519) (lf 1135023666007867476) (lf 65424767508519) (lf 65424767508519)) (node (lf 102762974726246480931749908) (lf 1130534362313244752) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 17248886969) (lf 9002758795676143108132) (lf 17248886969) (lf 17248886969))) (node (node (lf 117110136316053) (lf 963886874261880899) (lf 117110136316053) (lf 117110136316053)) (node (lf 12685058221) (lf 1130504670667014152) (lf 12685058221) (lf 12685058221)) (node (lf 1728667) (lf 7305649318299359805448) (lf 1728667) (lf 1728667)) (node (lf 3244301) (lf 1044926379995103270) (lf 3244301) (lf 3244301))) (node (node (lf 1286173) (lf 1008911879848591384) (lf 1286173) (lf 1286173)) (node (lf 963880284776317062) (lf 891797948303196180) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 15906709733) (lf 1153035863212032012) (lf 15906709733) (lf 15906709733)) (node (lf 3473751) (lf 9076843027138708570180) (lf 3473751) (lf 3473751)))) (node (node (node (lf 4630814725) (lf 95668451639324) (lf 4630814725) (lf 4630814725)) (node (lf 96218744414351) (lf 1008906383632629814) (lf 96218744414351) (lf 96218744414351)) (node (lf 5436399631) (lf 1044936279022436408) (lf 5436399631) (lf 5436399631)) (node (lf 16577896691) (lf 6125057705276382412822) (lf 16577896691) (lf 16577896691))) (node (node (lf 11610988677) (lf 1135006070465912884) (lf 11610988677) (lf 11610988677)) (node (lf 9076653869361651925158) (lf 900825490804768822) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 65426915254295) (lf 1130533264412213352) (lf 65426915254295) (lf 65426915254295)) (node (lf 14020088513050675216444) (lf 7674737337554715590692) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 84023517546404981246148614) (lf 1144037463741677664) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 17114325167) (lf 1130537656016338952) (lf 17114325167) (lf 17114325167)) (node (lf 15101305037) (lf 1153012773199069192) (lf 15101305037) (lf 15101305037)) (node (lf 3490079) (lf 1153029269094957112) (lf 3490079) (lf 3490079))) (node (node (lf 158336117080088) (lf 9298167903037351002136) (lf 158336117080088) (lf 158336117080088)) (node (lf 57729796874309) (lf 1130493676490096662) (lf 57729796874309) (lf 57729796874309)) (node (lf 7986798631) (lf 9076536752677232869390) (lf 7986798631) (lf 7986798631)) (node (lf 3490145) (lf 140750776631366) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1543626759) (lf 963856087936163868) (lf 1543626759) (lf 1543626759)) (node (lf 16308936883) (lf 1135023665873649748) (lf 16308936883) (lf 16308936883)) (node (lf 6510223437) (lf 1044942876092203076) (lf 6510223437) (lf 6510223437)) (node (lf 16443547861) (lf 1153022669743390742) (lf 16443547861) (lf 16443547861))) (node (node (lf 9530605704) (lf 116561118781524) (lf 9530605704) (lf 9530605704)) (node (lf 12416639129) (lf 1008918479602712652) (lf 12416639129) (lf 12416639129)) (node (lf 1108003719927611542) (lf 1130537662861443182) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 9445881521099734106334) (lf 140748494929956) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 13745439023113) (lf 819749700382408728) (lf 13745439023113) (lf 13745439023113)) (node (lf 1663171) (lf 1044920335097200652) (lf 1663171) (lf 1663171)) (node (lf 141302345490641) (lf 7674737322161552801800) (lf 141302345490641) (lf 141302345490641)) (node (lf 3547567) (lf 1098979471933505592) (lf 3547567) (lf 3547567))) (node (node (lf 1026919682161262724) (lf 900815593455288348) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 128106595147913) (lf 1130537656955863062) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638241481) (lf 8560226076996030562318) (lf 15638241481) (lf 15638241481)) (node (lf 3342711) (lf 1107999865461997648) (lf 3342711) (lf 3342711)))) (node (node (node (lf 1122313) (lf 112161729380419) (lf 1122313) (lf 1122313)) (node (lf 99517816152213) (lf 109964049104968) (lf 99517816152213) (lf 99517816152213)) (node (lf 16309182611) (lf 1044943975603830854) (lf 16309182611) (lf 16309182611)) (node (lf 17114783959) (lf 1071939182068957206) (lf 17114783959) (lf 17114783959))) (node (node (lf 29139004497941) (lf 918844288233209928) (lf 29139004497941) (lf 29139004497941)) (node (lf 2056383) (lf 9298167929425630068808) (lf 2056383) (lf 2056383)) (node (lf 12691792317210304249880) (lf 8559955857719852957704) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3162371) (lf 1153022670817132582) (lf 3162371) (lf 3162371))) (node (node (lf 5972893705) (lf 1008901984243941400) (lf 5972893705) (lf 5972893705)) (node (lf 117111747289221) (lf 1130512367651176462) (lf 117111747289221) (lf 117111747289221)) (node (lf 1990887) (lf 8781695088973470040072) (lf 1990887) (lf 1990887)) (node (lf 3457357) (lf 8781541999571487998020) (lf 3457357) (lf 3457357))) (node (node (lf 860199) (lf 963875883843239964) (lf 860199) (lf 860199)) (node (lf 1053954476615417994) (lf 1071946881670430756) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 139104127590605) (lf 738671708655091732) (lf 139104127590605) (lf 139104127590605)) (node (lf 139651063988259) (lf 1108015258624950360) (lf 139651063988259) (lf 139651063988259))))) (node (node (node (node (lf 1204363) (lf 963859940656201752) (lf 1204363) (lf 1204363)) (node (lf 15772016811) (lf 112161864384588) (lf 15772016811) (lf 15772016811)) (node (lf 114912724033677) (lf 1098969578946330662) (lf 114912724033677) (lf 114912724033677)) (node (lf 7449976937) (lf 8707754996888236507156) (lf 7449976937) (lf 7449976937))) (node (node (lf 42333143932933) (lf 819754099167117364) (lf 42333143932933) (lf 42333143932933)) (node (lf 93696104730989123407855638) (lf 1144037462332391520) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 134704470204565) (lf 127553751547992) (lf 134704470204565) (lf 134704470204565)) (node (lf 135256306679992) (lf 828752497295687716) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 117110136283269) (lf 1135023662652096579) (lf 117110136283269) (lf 117110136283269)) (node (lf 16980091053) (lf 1130512367248523272) (lf 16980091053) (lf 16980091053)) (node (lf 1810525) (lf 8707601867903835865096) (lf 1810525) (lf 1810525)) (node (lf 3195157) (lf 1153049059096592422) (lf 3195157) (lf 3195157))) (node (node (lf 121506572181645) (lf 7822320290746845429784) (lf 121506572181645) (lf 121506572181645)) (node (lf 1646665) (lf 85222083985428) (lf 1646665) (lf 1646665)) (node (lf 16443613413) (lf 9076861010750892507148) (lf 16443613413) (lf 16443613413)) (node (lf 3277145) (lf 1153051260133146692) (lf 3277145) (lf 3277145)))) (node (node (node (lf 13221568645) (lf 819740898585133084) (lf 13221568645) (lf 13221568645)) (node (lf 131403384938639) (lf 117660630483030) (lf 131403384938639) (lf 131403384938639)) (node (lf 1504246260973486094) (lf 1130534360702631992) (lf 1504246260973486094) (lf 1504246260973486094)) (node (lf 68727329415253) (lf 738672808166719510) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 13758734477) (lf 107215270101046) (lf 13758734477) (lf 13758734477)) (node (lf 9076653868811560468630) (lf 1008911881861857334) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12617969311018801217558) (lf 1130537662458789992) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 141304224653533) (lf 8781541981979301953572) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 118207768879239) (lf 783712107270209560) (lf 118207768879239) (lf 118207768879239)) (node (lf 1153027620231151800) (lf 140754333794312) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16980353237) (lf 828737104132898824) (lf 16980353237) (lf 16980353237)) (node (lf 3309861) (lf 8707755016679445807160) (lf 3309861) (lf 3309861))) (node (node (lf 417827) (lf 819749700650844188) (lf 417827) (lf 417827)) (node (lf 57729259970569) (lf 882790749182656534) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638257863) (lf 7674674275065304383502) (lf 15638257863) (lf 15638257863)) (node (lf 3309923) (lf 9076843028238220197958) (lf 3309923) (lf 3309923)))) (node (node (node (lf 4764917767) (lf 1008913529384468508) (lf 4764917767) (lf 4764917767)) (node (lf 8929043885775664726162) (lf 1135030262943416416) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 15101206733) (lf 1071964473856475204) (lf 15101206733) (lf 15101206733)) (node (lf 139104664330421) (lf 8707745990788493377558) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 13959790728) (lf 117660629778499) (lf 13959790728) (lf 13959790728)) (node (lf 12953526425) (lf 1135023667215827028) (lf 12953526425) (lf 12953526425)) (node (lf 48934106603593) (lf 1130538762775740532) (lf 48934106603593) (lf 48934106603593)) (node (lf 9408965512754617893054) (lf 9003074047650059616292) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 3825410071) (lf 954857689203769368) (lf 3825410071) (lf 3825410071)) (node (lf 55531042086981) (lf 1098963530625744908) (lf 55531042086981) (lf 55531042086981)) (node (lf 140752589668572) (lf 8781541966586139164680) (lf 140752589668572) (lf 140752589668572)) (node (lf 3260741) (lf 8781695115361749106744) (lf 3260741) (lf 3260741))) (node (node (lf 127005875364007) (lf 1008901984512376860) (lf 127005875364007) (lf 127005875364007)) (node (lf 128107132035209) (lf 1130494776941264932) (lf 128107132035209) (lf 128107132035209)) (node (lf 15906726091) (lf 8707908115977032499214) (lf 15906726091) (lf 15906726091)) (node (lf 3375485) (lf 8781713142954398154832) (lf 3375485) (lf 3375485)))) (node (node (node (lf 13490004103) (lf 123156846370912) (lf 13490004103) (lf 13490004103)) (node (lf 134702591025317) (lf 138551351427196) (lf 134702591025317) (lf 134702591025317)) (node (lf 64327403610195) (lf 1071965573368102982) (lf 64327403610195) (lf 64327403610195)) (node (lf 16577650871) (lf 9076843001849941131286) (lf 16577650871) (lf 16577650871))) (node (node (lf 83418980840614172431630340) (lf 963880284506996808) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1400987) (lf 9371909876321398472788) (lf 1400987) (lf 1400987)) (node (lf 1558312547454173258) (lf 6051207670890045292552) (lf 1558312547454173258) (lf 1558312547454173258)) (node (lf 3318163) (lf 8560172046994641551398) (lf 3318163) (lf 3318163))) (node (node (lf 101715094462613) (lf 864790094702608408) (lf 101715094462613) (lf 101715094462613)) (node (lf 8412634141899923931268) (lf 1130531059349127182) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1925315) (lf 9076861008551869251592) (lf 1925315) (lf 1925315)) (node (lf 3408207) (lf 8560226106682844512324) (lf 3408207) (lf 3408207))) (node (node (lf 466981) (lf 7527172387765978988572) (lf 466981) (lf 466981)) (node (lf 59928551710733) (lf 140754334023716) (lf 59928551710733) (lf 59928551710733)) (node (lf 1135037413930598604) (lf 8707610881700160389140) (lf 1135037413930598604) (lf 1135037413930598604)) (node (lf 94568939978776) (lf 9076861061328427384936) (lf 94568939978776) (lf 94568939978776)))))) (node (node (node (node (node (lf 548871) (lf 819744752580083736) (lf 9076897092324469669996) (lf 548871)) (node (lf 7046733833) (lf 8265060165114212745244) (lf 7046733833) (lf 7046733833)) (node (lf 100344827939109294114947140) (lf 891803996086911014) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1135037413527748780) (lf 8560117993903508357140) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 13490135177) (lf 139649520484419) (lf 13490135177) (lf 13490135177)) (node (lf 9002857885867424759972) (lf 1135017068938100808) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 48933972254741) (lf 114359611883600) (lf 48933972254741) (lf 48933972254741)) (node (lf 16577896633) (lf 7231871364596804927524) (lf 16577896633) (lf 16577896633))) (node (node (lf 117108525670547) (lf 954875284275494988) (lf 117108525670547) (lf 117108525670547)) (node (lf 4094074909) (lf 1130484879457419272) (lf 4094074909) (lf 4094074909)) (node (lf 1810587) (lf 8559964864919107715080) (lf 1810587) (lf 1810587)) (node (lf 3383707) (lf 8560181054193896308774) (lf 3383707) (lf 3383707))) (node (node (lf 101165338640532) (lf 864791194214252568) (lf 101165338640532) (lf 101165338640532)) (node (lf 6912811079) (lf 1130538755930636302) (lf 6912811079) (lf 6912811079)) (node (lf 7852597349) (lf 8560117989505461846028) (lf 7852597349) (lf 7852597349)) (node (lf 3375445) (lf 1044942872669519940) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1089541) (lf 1008913529116033048) (lf 1089541) (lf 1089541)) (node (lf 130303739076749) (lf 139649655079038) (lf 130303739076749) (lf 130303739076749)) (node (lf 8707854109071898132676) (lf 1130511270958104632) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 909393) (lf 1071938082557329428) (lf 909393) (lf 909393))) (node (node (lf 10537246859) (lf 918833290969448500) (lf 10537246859) (lf 10537246859)) (node (lf 101717107859607) (lf 963875885453852724) (lf 101717107859607) (lf 101717107859607)) (node (lf 9003002017000365523092) (lf 138004682096728) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2072827) (lf 7305793448880598712356) (lf 2072827) (lf 2072827))) (node (node (lf 7822230220957683957892) (lf 1008923977362178134) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 8523341879) (lf 1044920334828765192) (lf 8523341879) (lf 8523341879)) (node (lf 6241820749) (lf 7231871349203642138632) (lf 6241820749) (lf 6241820749)) (node (lf 3391773) (lf 1153055656166457382) (lf 3391773) (lf 3391773))) (node (node (lf 8117414155484147122316) (lf 7822338305145354944536) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 48933703852103) (lf 1130533258775068692) (lf 48933703852103) (lf 48933703852103)) (node (lf 15369543845) (lf 6789140487533087719438) (lf 15369543845) (lf 15369543845)) (node (lf 3473755) (lf 8781587036667273412678) (lf 3473755) (lf 3473755)))) (node (node (node (lf 13221666949) (lf 900805692213452828) (lf 13221666949) (lf 13221666949)) (node (lf 1071961176664260750) (lf 963880282963492936) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 6510223437) (lf 891820488761327684) (lf 6510223437) (lf 6510223437)) (node (lf 16980549875) (lf 7305739397988488773654) (lf 16980549875) (lf 16980549875))) (node (node (lf 11745222795) (lf 1144014369366499382) (lf 11745222795) (lf 11745222795)) (node (lf 3825639449) (lf 918844288031883336) (lf 3825639449) (lf 3825639449)) (node (lf 135804116164759) (lf 1130534364192292972) (lf 135804116164759) (lf 135804116164759)) (node (lf 9335178535360133824700) (lf 8781587017975575740452) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 963853893275631750) (lf 7822122132363240767512) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1597507) (lf 1130494775330652172) (lf 1597507) (lf 1597507)) (node (lf 15101321431) (lf 7305793433487435923464) (lf 15101321431) (lf 15101321431)) (node (lf 3391797) (lf 8560226100085774745656) (lf 3391797) (lf 3391797))) (node (node (lf 1351717) (lf 963864888726962204) (lf 1351717) (lf 1351717)) (node (lf 99135164195684672269221896) (lf 85222218203158) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16577781959) (lf 8560172033800502018062) (lf 16577781959) (lf 16577781959)) (node (lf 3195253) (lf 9076870049835984470086) (lf 3195253) (lf 3195253)))) (node (node (node (lf 13355786375) (lf 13087654060) (lf 13355786375) (lf 13355786375)) (node (lf 64325255864341) (lf 918833291707646004) (lf 64325255864341) (lf 64325255864341)) (node (lf 7718215763) (lf 1130538759554515012) (lf 7718215763) (lf 7718215763)) (node (lf 65427854778423) (lf 9076689879462610255894) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 12013707411) (lf 138551351017507) (lf 12013707411) (lf 12013707411)) (node (lf 1548467) (lf 1144037463540351072) (lf 1548467) (lf 1548467)) (node (lf 53332287332425) (lf 7231763262812585050120) (lf 53332287332425) (lf 53332287332425)) (node (lf 17249067201) (lf 7231952430489609371686) (lf 17249067201) (lf 17249067201))) (node (node (lf 1677893641) (lf 810743600639279128) (lf 1677893641) (lf 1677893641)) (node (lf 97926681115941660810297348) (lf 747682759824424974) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 106994141370981130044981282) (lf 1044909887320686600) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3260743) (lf 1153051259327840312) (lf 3260743) (lf 3260743))) (node (node (lf 8486322024707295297670) (lf 7896017197248293535772) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1044949476249731208) (lf 891802896575283236) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 1941613) (lf 6789077440436839301140) (lf 1941613) (lf 1941613)) (node (lf 3506557) (lf 1153055658985029712) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 1204357) (lf 107215269855256) (lf 1204357) (lf 1204357)) (node (lf 7046897673) (lf 9371909845535072895004) (lf 7046897673) (lf 7046897673)) (node (lf 100344827939107644646129676) (lf 91269867700262) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 140203773485231) (lf 7674728321559367811092) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 9597722763) (lf 12886327363) (lf 9597722763) (lf 9597722763)) (node (lf 9002857885867424645268) (lf 1135019267961356364) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 102762089264516544363790356) (lf 1062963871671484496) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 17248985321) (lf 8560036937906308562980) (lf 17248985321) (lf 17248985321))) (node (node (lf 117108525703317) (lf 1135019264605519939) (lf 117108525703317) (lf 117108525703317)) (node (lf 12953559213) (lf 747682759421771784) (lf 12953559213) (lf 12953559213)) (node (lf 1826971) (lf 6125057697579801018376) (lf 1826971) (lf 1826971)) (node (lf 3326217) (lf 8560226090190170095654) (lf 3326217) (lf 3326217))) (node (node (lf 1286299) (lf 918839887301017624) (lf 1286299) (lf 1286299)) (node (lf 118210990497927) (lf 1130504671472320532) (lf 118210990497927) (lf 118210990497927)) (node (lf 7852564549) (lf 891789697939456012) (lf 7852564549) (lf 7852564549)) (node (lf 3359063) (lf 140750642413636) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1409392645) (lf 1143997876692082712) (lf 1409392645) (lf 1409392645)) (node (lf 1062952877763674252) (lf 1008905284121002036) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 8707854107422429315212) (lf 1130517868027969592) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 860241) (lf 9003074038853966594068) (lf 860241) (lf 860241))) (node (node (lf 112710479093899) (lf 963869287243235380) (lf 112710479093899) (lf 112710479093899)) (node (lf 105015642742935) (lf 8265042163909842763828) (lf 105015642742935) (lf 105015642742935)) (node (lf 65426915254355) (lf 17180876888) (lf 65426915254355) (lf 65426915254355)) (node (lf 2072701) (lf 8707745998485074772004) (lf 2072701) (lf 2072701))) (node (node (lf 5838675991) (lf 1135030259721961539) (lf 5838675991) (lf 5838675991)) (node (lf 17114341567) (lf 1071941932593037320) (lf 17114341567) (lf 17114341567)) (node (lf 6241755165) (lf 8560036922513145774088) (lf 6241755165) (lf 6241755165)) (node (lf 3408159) (lf 8560172056890246201400) (lf 3408159) (lf 3408159))) (node (node (lf 794653) (lf 8265096191712208519192) (lf 794653) (lf 794653)) (node (lf 48933166964745) (lf 140747891441684) (lf 48933166964745) (lf 48933166964745)) (node (lf 7449927751) (lf 738668410120208398) (lf 7449927751) (lf 7449927751)) (node (lf 3375457) (lf 1062958370959065158) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1543577607) (lf 954848888547205148) (lf 1543577607) (lf 1543577607)) (node (lf 3691421747) (lf 1008918478260535372) (lf 3691421747) (lf 3691421747)) (node (lf 794705) (lf 1130517868833275972) (lf 794705) (lf 794705)) (node (lf 16980549861) (lf 8707691947592964833302) (lf 16980549861) (lf 16980549861))) (node (node (lf 14026924173) (lf 112163072270412) (lf 14026924173) (lf 14026924173)) (node (lf 12416639157) (lf 1135017070146060360) (lf 12416639157) (lf 12416639157)) (node (lf 1108007568553951430) (lf 1130538762238869612) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1720444884832075838) (lf 1044925280483475492) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 963870385950048390) (lf 9371648634557661675544) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 680003) (lf 1130512367516958732) (lf 680003) (lf 680003)) (node (lf 6510321753) (lf 8707745983091911983112) (lf 6510321753) (lf 6510321753)) (node (lf 3277113) (lf 1044936275599753272) (lf 3277113) (lf 3277113))) (node (node (lf 810742502000967812) (lf 810743600907714588) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 110514274869385) (lf 1062934734277804054) (lf 110514274869385) (lf 110514274869385)) (node (lf 1908841) (lf 8560181040999756775438) (lf 1908841) (lf 1908841)) (node (lf 3252619) (lf 1062963868517204048) (lf 3252619) (lf 3252619)))) (node (node (node (lf 11208417415) (lf 12886310979) (lf 11208417415) (lf 11208417415)) (node (lf 93091568025196665124454420) (lf 963870387493060662) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 14295916691) (lf 1130517868967493702) (lf 14295916691) (lf 14295916691)) (node (lf 16577880279) (lf 9076734915458884042774) (lf 16577880279) (lf 16577880279))) (node (node (lf 7748434236364146507923) (lf 139650862964862) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1564851) (lf 8265096218100487585864) (lf 1564851) (lf 1564851)) (node (lf 12691792317210438565960) (lf 6124985639985762959368) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 141304224555201) (lf 8560118003799113007142) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 48929945329673) (lf 918829991696367640) (lf 48929945329673) (lf 48929945329673)) (node (lf 112713432342661) (lf 882783600545136654) (lf 112713432342661) (lf 112713432342661)) (node (lf 1876163) (lf 1107960283043397640) (lf 1876163) (lf 1876163)) (node (lf 3375437) (lf 891820484265033796) (lf 3375437) (lf 3375437))) (node (node (lf 7046750245) (lf 900825489059938332) (lf 7046750245) (lf 7046750245)) (node (lf 15772262603) (lf 1044925283906158628) (lf 15772262603) (lf 15772262603)) (node (lf 139104127639757) (lf 1153003977911222292) (lf 139104127639757) (lf 139104127639757)) (node (lf 3441023) (lf 1108013059601662040) (lf 3441023) (lf 3441023))))) (node (node (node (node (lf 1204359) (lf 918841536568459288) (lf 1204359) (lf 1204359)) (node (lf 11611234443) (lf 100067236479030) (lf 11611234443) (lf 11611234443)) (node (lf 112713566560397) (lf 1062940781927301158) (lf 112713566560397) (lf 112713566560397)) (node (lf 131407344877742) (lf 7674737328758622568468) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 13624500363) (lf 123156980039747) (lf 13624500363) (lf 13624500363)) (node (lf 65424767508503) (lf 1135024765519495254) (lf 65424767508503) (lf 65424767508503)) (node (lf 102762974726248130400518164) (lf 1098992668690514000) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 140753999134952) (lf 1153012775078117412) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 99516339626117) (lf 963886881576763476) (lf 99516339626117) (lf 99516339626117)) (node (lf 12685058205) (lf 882790748243132424) (lf 12685058205) (lf 12685058205)) (node (lf 2056395) (lf 7674584199774221926408) (lf 2056395) (lf 2056395)) (node (lf 3260685) (lf 1062940778773020710) (lf 3260685) (lf 3260685))) (node (node (lf 1946329101) (lf 1135012669415194648) (lf 1946329101) (lf 1946329101)) (node (lf 1035937878814244998) (lf 1130512368053829652) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16443580645) (lf 1044912086343942156) (lf 16443580645) (lf 16443580645)) (node (lf 3490135) (lf 1153049061109858372) (lf 3490135) (lf 3490135)))) (node (node (node (lf 9463472261) (lf 95667981148188) (lf 9463472261) (lf 9463472261)) (node (lf 131403384971431) (lf 109964049088584) (lf 131403384971431) (lf 131403384971431)) (node (lf 7449747471) (lf 1130531062167699512) (lf 7449747471) (lf 7449747471)) (node (lf 16577880275) (lf 6789140491931134230550) (lf 16577880275) (lf 16577880275))) (node (node (lf 13758472325) (lf 1144013272338382900) (lf 13758472325) (lf 13758472325)) (node (lf 9076653869361651925142) (lf 918839889314283574) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 65426781003847) (lf 1071984265065775208) (lf 65426781003847) (lf 65426781003847)) (node (lf 14020088513050138345532) (lf 891802892078989348) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 100615582834835) (lf 1144052852273938499) (lf 100615582834835) (lf 100615582834835)) (node (lf 1144019871287656622) (lf 1107970729612066824) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 16980386013) (lf 7231952413996934955016) (lf 16980386013) (lf 16980386013)) (node (lf 3522847) (lf 7674737348549831868472) (lf 3522847) (lf 3522847))) (node (node (lf 303139) (lf 9371954879332323426328) (lf 303139) (lf 303139)) (node (lf 44535120437257) (lf 747682760361295894) (lf 44535120437257) (lf 44535120437257)) (node (lf 6912794663) (lf 1153011674090078222) (lf 6912794663) (lf 6912794663)) (node (lf 3514795) (lf 8707908146763358076998) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2617368583) (lf 963877533110681628) (lf 2617368583) (lf 2617368583)) (node (lf 12282388627) (lf 1008923975818674262) (lf 12282388627) (lf 12282388627)) (node (lf 6510223433) (lf 1130531062973005892) (lf 6510223433) (lf 6510223433)) (node (lf 16443547829) (lf 7305793441184017317910) (lf 16443547829) (lf 16443547829))) (node (node (lf 114358739894408) (lf 116561118134339) (lf 114358739894408) (lf 114358739894408)) (node (lf 106115288703129) (lf 1135019269169315916) (lf 106115288703129) (lf 106115288703129)) (node (lf 1108007568553853078) (lf 1130538762373087342) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 9445881521099734106302) (lf 8707908128071660404772) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 31337759301653) (lf 105564660236312) (lf 31337759301653) (lf 31337759301653)) (node (lf 1728707) (lf 1130531059214909452) (lf 1728707) (lf 1728707)) (node (lf 141302345474257) (lf 891787498916200456) (lf 141302345474257) (lf 141302345474257)) (node (lf 3178821) (lf 1107986671322464312) (lf 3178821) (lf 3178821))) (node (node (lf 1368103) (lf 918829991964803100) (lf 1368103) (lf 1368103)) (node (lf 128107132035269) (lf 1130538756467507222) (lf 128107132035269) (lf 128107132035269)) (node (lf 128108541542600) (lf 1044913185855569934) (lf 128108541542600) (lf 128108541542600)) (node (lf 3449251) (lf 8707908152260916215888) (lf 3449251) (lf 3449251)))) (node (node (node (lf 4899151881) (lf 112163273670732) (lf 4899151881) (lf 4899151881)) (node (lf 103916265447589) (lf 112163072360524) (lf 103916265447589) (lf 103916265447589)) (node (lf 8929188018558074372242) (lf 1130531063107223622) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 17114783927) (lf 140747555405846) (lf 17114783927) (lf 17114783927))) (node (node (lf 46731190542357) (lf 954873085252239432) (lf 46731190542357) (lf 46731190542357)) (node (lf 1466539) (lf 9371954905720602493000) (lf 1466539) (lf 1466539)) (node (lf 761939) (lf 8707529810309797806088) (lf 761939) (lf 761939)) (node (lf 3260675) (lf 7305793449980110340134) (lf 3260675) (lf 3260675))) (node (node (lf 5973155865) (lf 1135002773810544664) (lf 5973155865) (lf 5973155865)) (node (lf 125908377182341) (lf 1130517865209397262) (lf 125908377182341) (lf 125908377182341)) (node (lf 1892547) (lf 1153049057083326472) (lf 1892547) (lf 1892547)) (node (lf 3490125) (lf 9002902928456405270596) (lf 3490125) (lf 3490125))) (node (node (lf 3825524745) (lf 1008911880117026844) (lf 3825524745) (lf 3825524745)) (node (lf 1679437) (lf 1130537657895387172) (lf 1679437) (lf 1679437)) (node (lf 139104127590573) (lf 8707601874500905631764) (lf 139104127590573) (lf 139104127590573)) (node (lf 734172511369134104) (lf 140753326932056) (lf 734172511369134104) (lf 734172511369134104))))) (node (node (node (node (lf 1597579) (lf 963853888912908312) (lf 1597579) (lf 1597579)) (node (lf 15771984011) (lf 116559910895700) (lf 15771984011) (lf 15771984011)) (node (lf 130306960662733) (lf 1130537658029604902) (lf 130306960662733) (lf 130306960662733)) (node (lf 7449976913) (lf 936830092259754004) (lf 7449976913) (lf 7449976913))) (node (node (lf 1206980094170578948) (lf 105565197197364) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 93696104730988573316399126) (lf 1144052855495180412) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1098999269653364932) (lf 138004279394392) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 140753999036600) (lf 8560118002699601379364) (lf 140753999036600) (lf 140753999036600))) (node (node (lf 6641530511650192507012) (lf 1135023667417153620) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 16980091037) (lf 936833943771676680) (lf 16980091037) (lf 16980091037)) (node (lf 6510321749) (lf 8781388844198808289288) (lf 6510321749) (lf 6510321749)) (node (lf 3277077) (lf 9003074048749571244070) (lf 3277077) (lf 3277077))) (node (node (lf 846763051944411276) (lf 7896107267041817853976) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 44535120453701) (lf 137998642118676) (lf 44535120453701) (lf 44535120453701)) (node (lf 15906676933) (lf 6051198666989325418510) (lf 15906676933) (lf 15906676933)) (node (lf 3293529) (lf 1153052359644790852) (lf 3293529) (lf 3293529)))) (node (node (node (lf 10000375941) (lf 105564056289308) (lf 10000375941) (lf 10000375941)) (node (lf 131404458745999) (lf 123158188621920) (lf 131404458745999) (lf 131404458745999)) (node (lf 1504262754050588686) (lf 1130537659237564472) (lf 1504262754050588686) (lf 1504262754050588686)) (node (lf 68727329415221) (lf 8560027923010472411158) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 112710479093893) (lf 1008906383028650038) (lf 112710479093893) (lf 112710479093893)) (node (lf 1515577) (lf 1135012671428460598) (lf 1515577) (lf 1515577)) (node (lf 12618104419557713788950) (lf 1108013062084804712) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 9445872513900345131228) (lf 9076689887159191650340) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 118209782161559) (lf 6641530511643681980440) (lf 118209782161559) (lf 118209782161559)) (node (lf 1153027620231151800) (lf 698136016963354636) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 14832803997) (lf 8560117987306438590472) (lf 14832803997) (lf 14832803997)) (node (lf 3326245) (lf 8781541992974418231352) (lf 3326245) (lf 3326245))) (node (node (lf 1351843) (lf 105564660269084) (lf 1351843) (lf 1351843)) (node (lf 57730333810761) (lf 1130511268676403222) (lf 57730333810761) (lf 57730333810761)) (node (lf 15638257831) (lf 8560117990604973473806) (lf 15638257831) (lf 15638257831)) (node (lf 3285391) (lf 1153049061244076102) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4765048839) (lf 1134992876326379548) (lf 4765048839) (lf 4765048839)) (node (lf 1482805) (lf 1144037462198173792) (lf 1482805) (lf 1482805)) (node (lf 15101206729) (lf 1130534361507938372) (lf 15101206729) (lf 15101206729)) (node (lf 134705544077493) (lf 7674737329858134196246) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 1204243) (lf 117660831973462) (lf 1204243) (lf 1204243)) (node (lf 864792845495992472) (lf 1144030866470584404) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 48934106603545) (lf 140754334679156) (lf 48934106603545) (lf 48934106603545)) (node (lf 17249067261) (lf 9076861023945032040484) (lf 17249067261) (lf 17249067261))) (node (node (lf 5972893719) (lf 963864888458526744) (lf 5972893719) (lf 5972893719)) (node (lf 46734412128261) (lf 140747891376140) (lf 46734412128261) (lf 46734412128261)) (node (lf 1153045214564942032) (lf 1153030365385375752) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3293509) (lf 1153049060304551992) (lf 3293509) (lf 3293509))) (node (node (lf 819750800901554310) (lf 1135002774078980124) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1044949476249747652) (lf 828752501791981604) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 15906726059) (lf 8781695092272004923406) (lf 15906726059) (lf 15906726059)) (node (lf 3391869) (lf 9003074071839315427408) (lf 3391869) (lf 3391869)))) (node (node (node (lf 110511187370119) (lf 123156845822019) (lf 110511187370119) (lf 110511187370119)) (node (lf 134702591025301) (lf 139650863054974) (lf 134702591025301) (lf 134702591025301)) (node (lf 48933972369429) (lf 1130534361642156102) (lf 48933972369429) (lf 48933972369429)) (node (lf 140204310192311) (lf 9076861016248450646038) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 86321931657363) (lf 1008916274136809539) (lf 86321931657363) (lf 86321931657363)) (node (lf 2056363) (lf 9372081019704308629600) (lf 2056363) (lf 2056363)) (node (lf 1827037) (lf 6789077433839769534472) (lf 1827037) (lf 1827037)) (node (lf 3350935) (lf 8781532975879558823974) (lf 3350935) (lf 3350935))) (node (node (lf 101715094462601) (lf 7379508360984463310872) (lf 101715094462601) (lf 101715094462601)) (node (lf 8412670170696942895236) (lf 1062934733740933134) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1925283) (lf 1153051256106614792) (lf 1925283) (lf 1925283)) (node (lf 3440975) (lf 8707800059272789360708) (lf 3440975) (lf 3440975))) (node (node (lf 303113) (lf 7896107269240841109532) (lf 303113) (lf 303113)) (node (lf 59928820162629) (lf 828753601303609382) (lf 59928820162629) (lf 59928820162629)) (node (lf 1135037413930598572) (lf 9002758786880050085908) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 107213927677976) (lf 1153051262549065832) (lf 107213927677976) (lf 107213927677976)))))))
set_option maxRecDepth 524288 in
private def p31985 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1da43d687d30cd618cc89951119d36444488ec1f11d15444688e8eb51c76444476184b31d3605942e981c103ca078c8ab833122b7264c81b895ea23b021c888ce3b1d3605748888e8b03e23a6a888ce3b1d6a07042df81e5223a3b0c8ab9110a2b337cc74d8ec90516099c4bf511d8b7e07040f28eb522ae38ec76184b311fa16fc0e081e503c60cc40408187223a031c01280e715960adc3448342a2af19f426a515582d63b0a8a9c15f1d850dfe1a8837ea2a305dc761514f8a7e06828a6c56b0c2d452e288850b099d452617b8240a28f0cec8a2c2e904811c863ec8720a2830d44021914084e709e41398302a28715dc2bc8024a28310941be513f8986146a89ec13f031544ee2ed91398c2644de3368582a26b014c890512da25a3b12391c1630b661c8a3afc1c103c91bf637e875ea25b0824896472380a60d2c259838b0ec61d9c3ec87bf0e121c8c001c079000604d2899cec90d1e3b32898c5db0c010aa615481e4a25f176c30b512d9d3644ae34a8ecca253087418151278336049a892c02d09ad448e2df90a2a23f447c7655121869616cc258838aa23f1a24766511d9c76446e0d48daca23301846d68063035238ea88bc50b084d135e1a4858f090a0d9a26ac4d50a12135a83ec07320f9445623584d2a227121c1b3461b86a2186a888c4b3133d443e2d984b907150aee031808885730ae417782baa21b003c0058144a217002c0a3439386a60e4a884c7bf0e45441e0368396851f19d433b814885170a3c173828aa20b14cc881c5470ab5416603990588f9b043c29f84a28f73116430346698ace19a43dc87db0f99053628284ff06661b620a4c14d002e0522850c677214144060df8041039d43fe16382c1130d43f6072811e8c0f14cc2ad46038c0e15ac30150fb8342039481150f98d06128a87bc4990a3543d619882b2a1e703940a350f18ad215ac30a50ef8ee21f843be50ed82ee05ac70150eb8b3e410a874c0e50249438608390e083cf17240f350e78de21582872c32d0821158e1a885330a6a0e022b0c56309fe1582871c7ef0e9b1f5c3a650e18a7e403a86fc2ab09a14376158869c834b063c0d250db865a1852236c46d0c711f1e3b287db0f8d1b4e3698612a1b3070c10b8024a1af0cb419d50d58032160a869c34b00be0e2a868c2eb05fa08a2867c1c10b8a160a866c5c500ca078a865c06101b1432610a8240a18f30fc1318baca18b1234861c7e30f171f5c3c5504f836e413c0e450c18a461ac21b2c34906c942fe3ec8762a17b06c449e50bb8a0e146421446b38d461aca85cc16702b605cc6f346b18d461ac285bc197128d42d60b58487135d42ce0728120a1630fa42908408a15714ec1b5842889f315248554411842a091a205c40b09f21042857c51f09ce154a856c6a70a7a194436350ab8d521ba4362c32f0db518d62a086c482531a9c36186c50c6a16742c141238246003c0944345837e00ec2d2827d03a90d0e1a282e506854226023837a800f17841fa4001800e000484450a9866a1b72853c59906f142962cd85d6a147070415381e4a1430ccc36b509f838216fc0f1509d84b20c0a84dc6590d3942661a983d10b7a0e6284bc25105691e7600e81468df31be43ce84f08dbb1aa436e474f8f7e1d3a84ac351037e012401247c98b3e108c1c0471d842a08a2002c00500021c7237ec6fd0f912e065c18b810a35424e2d3804906f942463d6875e8e3b03f438e84f0a11f0f44846c5bd210d422e243899c8e7f039c18146ff8dfe1cfa04cc19301314226278904906cd41563df879c8e5b4154396439586a60e52843c353072d42162e190838b96090a83ec35320f91cce21e87030e65407600e81448f0340743c050818bb6184a83fd05f0fb941f62e58396a0f717240f250798382079a83bc0e5028941d622c855aa0e70c6c0d1477b8ef61fac3d750718232041c012506f8206044c01241a38a7e068a836c53b09410e6e1a9839aa0d70d4c2e5839aa0a7063c82950698382172c0f3506786220d02832c53508b210a2831c75b0e2b1f3c38a506186260d02828c18f20a1417e3f5877a8e3f1efc38f50478a6a10a238ed0470e39417635386c4a0b71f6c3ac50598b9607923c7c7eb0f1d1c0e3818780a0af1f7c3d850558fd61f723cbc7b70f2d1c063808792a08b063c82250538a86414618881a4a09f1d7c3d6873ca09b0c3c818504b89e241263ac90478fb61e6a060c543018141162a290448daf1aa436b5045863e0692821c5db0bfd41063a487d70fc540fe10a8242a07b15d42bd8612a07715a42b586128f871c0c3e150398fd21f72365c6a50c1a1b2a81bc30f067540d616b9010a067070c0e28302a063085411747418e821f643ab502f8d4e0c742fd86c6a0431a8c81047278fc21c9a3a3c7e10e8d12fe23284bea05b0d4c2e1902b80e20e5a814c251204f085418a8302a04b0c5c086900ea04706940d083170249408629886b4a03f04540c6461b8b460dfa30cc6190ae6186a367c6a50d9d40763e287f0a0370394012501988d6128a3efc7e10fbd405e3f5872ca02b1fcc39ac7b70e691fa63f587e8a0270b9c15a47078fd21fc438387030fba1e0435b84f9087d4046186833a8e530c5411540c1831e030418d81a48e0b1c1439441a3831e043c0d1500f831e068a806c3ef084d402e2f282fd0a35) (ReplayFast.packedGroup 6 0xbc05081b50e721c5a3f5c6e50ac11f8629c81a08fb31f643edc435086636ca3eccdab086e3af23dec7bd1d6e0ea476747d78a12128a3e8c20b03e23a3a3e7c5c503c51f163e28eb7073e3aaa3e2c3b3074e3a9a38fc62f1d71002638f80088f7f1a3c1a147bd877e0e9c75c47bb8b960e623dbc5bd07311c1e35187068f6b063c87d47ad831e408a3d5c6ad201508ce1a882328f530d2c88747a7888e42c235cc6a30d7107260db81c886c30d241b0436386920d8a1b4c34906d107660dc81d887170d2c1c546d18d4a1b42366c6a50d991ad635186b48d6f1a8c35b4755877243da39bc7550e6d1cae3aa872a8e371edc38d47838f6e1ed23bbc7b70f051d4e3db87768e1f1d4c38746fb8f5a1bea38cc7ad0e311dd63e287748e931f5c3a446f78fc21bda171c7e105c5038e3f080e28ee31f843b847438fd61d0a3a5c7eb0e951e963df87d08e731efc39c42138f9e084a389c7db0e251bd63ec86f48acf1ef42b347a38f76159a27ec7ab09f91e863d284fc8ea31e9c27e47438f4213f238dc7a909f91bde3d184fc85c71d4417142138e86084a071c71b01c5002637b80088deb1bd400446fb8df60022883c57b0bfd429e0c7914ea147170c1c95093875e44d2844c353220d11b6355846c800f0d5400346358d4e18d283dc351211141a619690368d8b1aa436247c986a21f22817c351214d408603790a29d8b16fc85240ef832203ba31cc6ab0c7108860e182208dab1aa436a46d98d521b6236dc6a90db5078e0e081e283c307040f043f586aa0fd20cfc18f033d06860c781a0834f063c0d341d5837e07520e8c1bf03a1074e0df81d283bf07040ef437b86a20dea1c0c3510701179635685e48d871a9c36146c18d4e1b0235fc6a70d7d0e661a9839884bb071412e447786ae11da0e7c1bf039d1b1e35386c69d6b0c2c810437d86a20df21bcc35106f13a6e037907a899b171c2664e8b80de448a6d6c07320d1345e1a890928ec715048174233883a0df20f2c2f705e20ad2001c2331d6a1d8c68b8dad00be3a2c001820b1d360a9c03181c103ca17147624ecb804a15dc0f14e3b88d6133a119cecb1d1636b47549112845b08b417482329b5b000c71d911b00aa36b48ae8d170382019402e8eb50b96457c0f1511b9c76345c8ae81c10ec601942e581e322364574001915f847a3b128aececb1d15454e26b904909e94546033839aa283171c84350f7806643da896c067223f170c84350cd8bb617f23b1cecb0ec540a62cf91409be70cc481447639d161d8c8968df322a2345c032815122a6447c71d4ec980ca070486685c5046e08ec76451518ec6454474d51558b8a184a896d1550ec53b0e03282a88ec7345c3b18ec30302444a761cec31d9707d40014ec78a02133a761cd171d16019475a8ec30ec6444c1548ecb0962447c26a8d1700ca0704001862513263b1c16985c503c9447e15390769d9b0fc42164ec983ca1e6615083028ec73ad476191131be61d8c765868b1d991d8e00183ad096244843b187d90f3213c42448ec8a233152c85451139d36082c001507b83820ac483d42a983820aa23c4c7e10f1143de1a48589222540ae1a5902aa0b301cc835449b893643da1b3c34906cd079e03781c10562079a68bc003041a345a754c1c11d513b2676486911d9940ae259838a9d8b1894763479389fa1e4c3eb87a49d530a9c82c47d580da0e6a392c7b10aa50aa62e482a88da7176c36945b58bba146a001cea900060e7476285bd06a640ac88c8ec50d263b243468ecb0c66447c2da8ec31d52000c1ce805b096a0a6433587d50ea61c948ac8df3225a345c03384a8a2b303840ac813489530604254513f899244fa899c5bd073a421a815d02b1c7513361a98071099a0e6288fcec51d5216f41a98003073a447c745512b8a76128a1cbc353072d44667548ec50b7a000c1ce835322320e5e0338396a23344ac88c8e8aa2573b1475485bd06a6000c1ce911f80e60e5a88ec5b90bad3aa6762912b1d6a3b1474d8ea90b7e4472754c0031d860e847548ec5073a16642eb47238b1e122c32244a980720222001cec50952012c391807300e2019c7458e3b1a2e447c34686931d863b2c7648163053216d425a86330cd61f443ea87bf0ea61c343928002a23f01cc74580672233345c0fb8e9a91fb03840ac8487006603f2391cec5095244ac88c8e9b1a2e23f474d806f1c763ad47618d170e46447a888c595226123f60fb8e8a8fff15ec30b4723852e1c8a2b2c34902e215923e9c3490ac912a68968d171d8a12a43cfc3530b7a0f541cb479b838241623b4c67d05711d660bd8088895344b468b8ec522563ad488891330ba60f6c7618ea90eb23a2c761915d1d351296252850109511d6674d8177038207941588ecb096216cc157829103c623f41a585651be6039401c8769071601646d680c7004a203c81b87fe8acb121c01984f10f361e7c3ed87ad0eb21f4c1b385650cd544ce75a911111fa3a6c761915f1d16022401c8df302e2456434291331d95457e7618eb5038216fc0f28089056200f401c8ecb1d5237cc258848702e226744cf846b094213fc26748fd9d363b0c47e8e8b22bb447c899c5b700be12c414a8769224123f6761834b038216fc0f281e305220ac409b813f1d9616cc2588769071601646d6808711fa020406380248ed3)) (q (ReplayFast.packedGroup 6 0x1f6c5b249ff862a40c23edc79f00a91f4e09c80ee80ab01547e180cd01a61f6c6f24055948e015476f803b1b3a1f4c0ea8315216d1f4e7fa8fc313fe3ff41d685ad0fa6015476f803b0b4e16947cd90070d3a00c426b8757217e08ec8ad8e7ea16f291c818822f13fe3ff43e980551dbe00ec85b917983ea3c8285bc2f105ee01940ef808903c60b3415b8577026e43624ffc7d31f86015476f8ff50b3627fc1d38fe101a237942eb85b90872400a4ffcccd199e015476f8ec91e4200ec2cd81d50fa645e46f28061019a022485b8d9d148e0c543e98fc300aa3b7c7fa827b02fe38c40cf8e7f09aa065c25989fea2f3333466780551dbe3b24790803b0fa606a40f88e7f1eca456e031817f01113b2601d80651b6939062cd81d2948f1f4c02a8edf0076073c0e9859b0b4a291c04482db0d39291e031806120551f4e7e180551dbe00ec6678ccd073a021c3e98e411fc2034406983dd1bca36747fe808b148e073c21c9003041607d47b28f2104ee3b22523c5ad1f36367401880551dbe00ec7fa8a4703aa169480384d70eae1d6c85f87150476027c73f8195032e43f47184a479b3a3e6c02a8edf1fea0c548ad834504f6401c71884a5033e122c523515b84163d92720cfc30fa601f402a8edf0076333c666844307be36d42cd8f2103aa074c18a8e41216f07c47b24e418fa63e6c04380551dbe3fd41a2827b200e38c4252848b086a3794066819f1b3a291e0b590b68fa70f6c7208ffc80ab01543e980d11fc2291c1ed862f1ff9291e3e980d11fc2015406681c7045a45e4523915aa2f301841e7911f1fc2189c80147d38fa6456e8ad8e7e948f04ac7fa8fc309aa12cc1d38a4680ab06dc7fa8f9b22b639fc10081e903fa3ff47908f6500ca45e406880d307ba37946ce84a90d2601540458e31200e09a447e5179a2b639fc7fa8f9b02be071c7f083b3035237940668d9d045a10ac8bc8401010e29128bec5090ab545e62218f9b038e3674116842b0802256a8bbc48706cd39061ec8e40a2e31964252515b840207a40fe8ffd1e423a2c7b24b6596ca3ff2815c7d31cfd2d963128b649da73ff4720c62f1fc136d62df859b1b631d7c0f181d51be6074a6d7c5a703a936ae187833b1b4f0bc41174da58b4e074a6d0c23b09661be637c87669b3f00ec0e74b65a23e400a47ec0330692038400488fc8fb710d47f047d3835237923cfc0670f3d1f3e0868431862e150c807442b8856140c218471f806645e2279c23d0f9d09e672084b31da508ee02e902a8443191c2c1419b84421c7c279839d000636946d591710fa6368402e8daf096608ec7618db50f521d9c88487db16ca2d8c03285c51d921d7c14891591b3e00e413c80d902be066c09a80df023d08ee1108da51b561f4c6d08daf0966000c38f91711b4e05943ed80650b8a078c11d915a9b5318cc26b866b0f4a1d723e9d171044236946d5871f09e6000c6d78e9b1b6a16cc032839d096245f46d885bf07b63a2c3af8da91b4e0a440bb87d322ed45f603287db0b8a1d7c153820b1b4d453e168833a867b0cac19e506b8b92078a74cc21d0b0536de2ce86a08f7b03bc01242218f7a088224ec49d07010d8e2b985fc844313cc1b1906b1b6d0246048822086c71c7c8358da51d72453c1b18e98a29f3a2c8a743639b4a0d8c8a7515d8d1215821b1d06b000613cc2a88da502ee45c438f8eb900ca0f6c1b18ea6a0d718bc0014e399d7e38e26dbceb707aa3b3a6d2c71f00ca41aa38fc0030e3e36943178db11b6e1a540f88da6a26b196424f471f8f7a1c7a831c5b9225d3a262c5808b0062028c83183648e3f000c38f8e8900ce45724cfc50909411c7e279871f07aa453c27991710e3e0f5475b8063226a05ac4cf513580c613cc1ea83db1d4e3adc001913506c70e741b1899fa1e637c21b1c487006611241b1471f80061c7c03381f5133d45ee243815909e10d8e27a904906c545e62438362a2ef43cc6cf5175a07a1a028b9c5370d7d45c604384f2a2df09fc24f516d8b860e6a8b5c533094145a629a8426a2bb10dc1cd85c31d25267e21b839b0b863b623dec43500051ce62c7836689e745743de8da10e7213cc8918dab22d2267c6d0516982be36ba4cfc99f096636ba8b3c03d22cb16641be4af18622403a279d12322ba36ac3de8da11b5e12cc279873900061544578856121621f6a279d1230e7205443de800322ba36846d884f31b5d3b4e25c8ed29c8338f42588e40a2c71a4c25147d18fa23a7c0fa8e84a2c3150c0d0515f8a16156a75fc4b3096a3afa279cdab00ba12cc2d6838b0ece41542a884f2a2bb448c3de8003086a453e0d48e38a26b154475b461b893a186a891c0670729446e03387b6a22716fc2eb510f87e202625f4cbe717d2146a87dc293052a390287bc5950bad404e03181468f7b1ef40078063028e02043dec063072a1ef4001808902fe369c21a8e98a01718bc3138ed89d7b404c19e47d98b3e0df23dec06300060e543de900b1d7a15843ec90b18b72175c372903a9d7b0e5475e84351b5e154457881f10962369474d8db49d7b0afc6d58eb7086e15445668ebd068616e42eb86e72075402e8058002a047082c75c47c5a07644723dec0030f7a1f142cc911d0fb1402e38f84350c5e36c26d9c0a700491ce622680028e2f1bc41a141b58b724202050c08b032e) (ReplayFast.packedGroup 6 0xc7437585370d85482e183863b049e190c2988ac90a662a1c24f83592416110c22e8ac70bda0fa435b91b5a36a101a905c533064a156c882854915962b4409991f18cca0a74871d0e30d992a1e35185092416156c3ee845d23e21ada3a2c2bf05b62a8c127921d0e8a0c1418e831b159e27bc3518531208203c407d8ac90a661ad43ee87e50eea482c90b4745857e0b6c551824f243a487c56786eb0a6e158436191c10aba11743288acb0a922a1c5638ac908ca2b444f7852f07d22bbc35283070e861d1290fc2bf05b62a8c127921d0d460c2490f8ac920e614cc4f785310d6a41043f280f10eea485c90587dca42f14cc25184a10d220d6490b8560a4430fa4203521f849e2bbc2949040a43b2a8c542921320e62b3c564852915de486e3219040a433045425151a3862a468c54246e18a921b842ae52178886117456383e9242b17b42035213863a2a142a291ae95df03c407d89ef06362bba820c30920821ad2398c74d0e6148462d1837ca41f14e4807520d86362a1a905c4630a121d0c2ad83e9241311745634a839286279454152058a92156a8fac46f01dd47ce0ed80c904812bae30686ce950f14e48d74a8395062632542d1f313dd2a0e16a8ab494db02e40cf9209045d2996903822893ab0cbc2a4833f0d0e1b624a1c94315d64814834830f06860cec37682f1065629b45428a87035e148c4ea81a3018202e45418a81033e08a42f680f1021a071c532824f0612190c8fa86b6a41308a408592078b420752902c2dd128547fe18791cca3f311ac26851f7817241128fac7e30e9209ba8d1c10d15df02e40cf4aeb92862b06378896c955f14dc8e049a587d210fa4d1d15f0859268608a8288933b01ac012499b8ada468a4b6c2dd0685250e4f2830f155e26840d78943235e030429f8545133626744d185ed12da480c4d2496d8652183436787ed0fbe4304321897f05b241a44b64aaf93ca0c3c37891cd12d91c1e38386ce940b01840654a038fce27f63c1855293cb05440d681b123ee47d44f280c1140628024f2c9e513fa47fc57549e5940a2abc19489e5235e280e37891cd13a9279628e85390a6e280c2f6860d0d9e1fb43ef86b7061247644f24aaf940246bc05c851d0a7e15140cf8aef15ea03c42f68aaf20d22a12557c2bf05a60b645608aaf049e0c2432190410d6d47d68fa91f90a722b32502ca0515ee480e19786e7068148060389076940b477450291ff817246628bac5c122e947f619591fb85a60cea8fcd1f7235e47d28fbc30f063647d64f781ad131947ce0d78acca3e317b456351ef865647b6169833ea3d70c4c8e651e98b8e0e4a3c0c7810875479e04d81c704511cce09983850e6606aa820d04104d9178e3678781087d025e11780970bc60fd28f2c2f70455478e235849ea3c30bc411551df86b2477c2f38406a3bf0d6468b8409013608b28eec32f0dd20d028ecc6f123b1476e08d900ea3b30b641a151d78ea61fca8eac6530d85474e38d87f2a3a31e2c24651cf8ca21b0a8e6c32d0681472e1968246a39314e457851c78cca1b328e2c6f12379470e284849ea383151c2ae51bf81f606628dec5330ab90f261c283c8a37716fc0f051b98f2e1fca8dbc5c7072d46d63a987e6a367375c0d48e70a3630fd428d51af817206928d6c229235708642fe51a9893e469e02387d8a34b065c70851a38af617f2808c32b059640428d0c2d30685467e02281cea33b0b4c38b519b8b3607428ccc53920a1465e0388394a30b0cac168833ea09705ec879436782e2121c019904b06cd45e62cd911b8076074a815c3d52235406e01f8127031e067428d4ffd80d2406a7b2c0e900493c863c384949b6b039c12e4d7d8a921b6239cc06d223d04d6245873880ab36d409a84f300aa3c82279c06b09e5015602a81f31af91d163a2826c8fff15d43ff4db59b6a3c8402a8d7d1ffa07dc7b250098082074a7fed00920563ff27fac5a71fe940ae6da91789dbf011476f4db5a30a3ff46da8f651d1640aa8cac00b03a9449e01f9126a327169c0248db0a323078c6f9875ea31b01142d2828303a9462e3c884baa30f010c1bd44cb89960e6a8c0c5a700920e02801c093000d3fd6024837e9fc30f2c1194fc38b320f5c119461b808e186a119c04304651d4620687750ea13e6e2cc91869dbf166c73fc27b03a938c6038908c9b3b16f48c64ccf84a20ada38fc5bd211104d680180551afa333c8c28ffd231604d46ce8041230104d68c28ffd004e002c02a8d7d03e608240ff8f211eca3b7c2df8e8b009201143af8e7f1f3638c4148804f02aa038403c870b0e12416c390813509561c7c7f090991f8612cc7fa471f88661c7c7e1518d87a2422238fd08f1fc2100438f8ff4a317462c76f859b2319463e2df82cf03c146367fa839d00aa35f41d78fc30b7a175a8c5c0551afa0e7410381ed1ffa3c848c58fc300e642328c5c0551afa0ebc7fa518987a2175a8c3c3cd06f9402634a9008a30b01541068d7ca307172c0f14ccf80aa35f4667918183fe3b7a6f2c39d0bad333e02a8d7d199e07cc7904db580aa08246be4ccfa00601546be8ccf199a08347fe8db500e601ac7e184391bc945fe0328088a16f022c0cb809e9da71e2c3d04a478b4a07523edc25106620ada02ac055148e0f4c3ed8ed2a00f13fc2694b658ad2421a523c05500ce))) (q (q (ReplayFast.packedGroup 6 0x166c2df82a90b064aae945863897530bac17e822f10ce18845d452a9891609a45164ba98a32063c2838b5b165e00f401c842f17523172953d2a7009200f458552a7962e00ec5f152a3854e443294ed2a30c424a72952d28f01a94a765fa820103d24a72951c86705d60bf411785190322063c2838193212a0114217862118ba2d6c5d4cba9080a4a7e0cb89c2a53b306484f8cb690cf0bac17e822f18d2219a441c6251965219e44182eb05fa08bc0c882f303264a744398867048e090c0e0802525464a7c3108b5aa53f101494f52a386a22d645f98c590802323c06892a183fe2caa765c1c11d954a7e1a8862118b94a7644182eb05fa08bc28c819105e6141c0c9842f06a200940e0824310cd4a3e0c980ca98d306440c981d3037e15bc012488385d60bf4117928f18d2141c28c842f10e6064417585070326220c01285770afa184c2f6888520ba1b8c438488385d6141c2bc857f0c2617b4441905d0dc621b2439c191032621cc43b8024a5374a6c20183ff16954a6e5a8840518994a4e0d687fc98d30bac17e822f18d206440c9909525264a6694b83db17b72f6c0f481ff161d2f6e5ed81f316154a5e94b820103ea2f6a94bcbef03d2304a949c2eb05fa08bc0c9819106a200942b885190a0e0df4949842ca52b19d42675293831e064c0c88351004a20c422e9291835e21f2947c2eb05fa08bc63481910326305c9478025037e4a42947c2eb05fa08bc6348c17251e4a460f48bf2a51f15bc0e94c698a3206442838193038200941a8856f085e31a45ac928f03a62fca947c35118b215bc2e288770802323c1008cb303fe175c1ee8b2a98d3141c28c8351085e21dc634928f0a0e14641a8842f10ee31a417585ed25222d7a634c35105d6141c202862b18aa17b46349291910a1a3c363528f8c562d52433c1910326219c946c86500491be625886f922414a2e13e81d0a5130d5c1a984d0a50f167c2ce849ea2e31ab42f0851a823b04748b85285a08a00fc92a52838436091a940c35106aa109a32dc52108191936326865b0b0549fe1f383e10b7a0e6a3cac7030f2949f6288850b09a549ee29f86eb0ca249d2248c5290c861ae48618490a4f317741fa52778a72157293ac31f0d8549ce53a876e8923119426f8490a02b0ca480a51a38a8a468a92ac54524a949c668e8ed703f63a42937c57b0cc1496e2a2925aa4db0cd4124c6750a961b62122c24905e20912935c10f214d48fe18b923ea4d311943a15267821e1282932c47b0e85498e09e818aa4c31524372925f866a1b6a92ec5392049496e0869254a4b302ec82252578dd6158292ac31f201d256618f9045084218d2137c95904de28da929c0bb0341491619786e9248949461968242a49f17240f0426d8c8609b2926c2dd067f1bb419f49d58dd20c4c29b89d50d85492e18986ef2309477e16e91dea4930c4c82e52478a721ba491e5245861a0b5c19f524380d6077a6eece79035237724c6c98d0fc5490619486cea47b15242ae4a4988ba158250dc32f0dc60cfa4acc95904de48f450d8a488e0f18343834a1b85ba0c4486b8a1aa47f04340cf4a49949206bc4e0523d9582256291dc32d206948e629686b6a46b0a9c0379076a02b40540d5495984de48d43788959036229224f2c32913c948d613792350622473450d523785b20cfa91ac26f12b209bc0d689c0a45f19dc36c522d8a664702909c31101e2067a904c32715d5477e188833ea0a702ec82951d586261bb48e651a3863e41728a7c5490dca1572577c31f03452b2e3c18ac9889e154a563c0f1091d10361f4840c950f151c2af49ef8dd647524f2c6b7245a1f724c6c78b0921250e195914e8e8b111c2a943f98612190c35a426f93ca250c3a2898d119a27bc18d80c120e62b1c5648a87159a484c8d18acf15462bbc8d780b90a06067c08580ff20f62b4432183090d46149c0c5826f1596136c23284910f0e1e2c3a187e30d720fe41fe8d8c95a30c6c05c819f01fe042c03d90d914d909be18488cd119204ac09e813f004a436455a8099064a093c06281ab0e5e1d1c3ef826f0d72071c2f38230950f48344f74a858fba29d63f4923293df27bc5428a8724122b3c351830b0a621ad43ee905f0fd248cc9178ad10dca29d42a491bd23bd29d6231923315a2151c53a86750706133a918c071031548be3f492330e862b441f48549158e48ae22e85350ab5489e05a922a94eb48cc5688a75088611242ad8535158d29d627d843d087603143048a75042a0cd412352098a6e489c3708ac715a214bc1f486a524661fb437b8537242e1bac32891c123bf2b242328aca950f477c567830b0a622a1c2f385ed245e2b1a543c6a30d6e1f743f287e90eea48cc5688549150e14d42998ac7159211241f487430902101a543c6b70fca1dd43ee86a3150e156c9189208a4670ca457552318c7611241f48743080e0d6491851df8c760c7429b92270dc21b1c5638ad10bce14bc22483e90d4a0ca430686cf0fda1dc437b840723be118c918c481093e2b22917c45d0a6a02f44d1522d8fd22baa915c0a9004948a63289216a44f117405e85fb1345489621492238b3e0dfa90fc71b0fcd4876127921aa4171c2c03c4a83889218c2359c5ed0d651d1654182bf128627944c682db1546093c90e87450c76485c5678643159241cc90589eea42f) (ReplayFast.packedGroup 6 0x180c0db82c9009a0bf417980d5251e090c390869317bf07fc1048bde8deb3674643826e836f1654283851508360f5c8d381b706f10b2602680270b2a0b2430185ff0ae61bd2164cb170b2a0bf417985070a2a0b243908243197e4a2c76f8b33160a129c2458a1e997f2cec35d8ca585d60be48cd8c69008a0a22390c2eb05f216fc8cd8c690ebe194c02282cf05110b261758507161607f458986950d261b0a026c0270bb6013439082c89753184c36f922e8e4316542ff85b905d6143c17985070c261b7c36186850db10b26013804d0b562c9c2ed81f303fe08246098bef186a07042e285a118d22ea40098582809b16ac17e819105d6064c1149095194a0b2489c8b5518aa00a464e81f304124a7c6098c35197e1714279875f20422dec1488bcb009a058c25a80790e161c2482d872109ae456465d918d17414a9e1f1826ea53f07cc1048c13055230d28a1c5b90c2544e62dc80270bb6143c1799139253e16e401385db0c2616e401382eb05fa08a42d085db0dbe1bd42fe51398b72009c2ed82eb05fa08a42d081930322425428382f90a2a1a34342849f2272075414491330c26062c33a8677029d44e62dc81bf002644e2164c5ab004e176c17582fd045216846528193032242540df85070a2a2c5c59385b9211e2c6c59182c9004a160c02281cb160a128424392a7161e017c3a78b231636063c2878515166e133c8a152a796462c6c0c7850f0a2a1d7c279867116062cdc2678059228712c437c8ab101ea2822164d08f163616e42d0801322862c3c3af81d509e60b3c12f8b0300b20b243a7c68916750b26589829116462c6c0c8850f05e60be428a8b37099e0adc89081470ece05443a782c8a287004c5918b1b0b42143c28a81d522862cdc26784b103e2237c16c8b12a2871a340f88b12994b064c0c89095073a447c6438b1b162e0e845914c87990e0e941dd8c70990f311c1d78c508b57009c17e819105d6064c2d58ca5190e4a9c84a822922854a9e1ce911f254e0f141de8c50a54f2c6c1d18b16990f16ac6438b1f077e2c8a643c5ab078a0f0c6434ca58b564a9c1e28ca4a1070bf417981930196420c8444ca58c4a32928a1c59f228516ae10685aaa54f189459745ab8b562c8a94fc6d90c2516ae0c881930b56083458b909525370804585516f808e43f28a1c41b226116ae10685aaa26706440c78045024116ae1058b01162600c410081f516162c3c2d5875509ae2c148c68b328b570aa459b85ab0a1e14543ab90bf0c4a2cbc2e290211612134c11d839b163542de2ed90ce983b0d441a983e297f306440c785070a2a04848b7811e975f167c4414b5f85522d76269839a969315cc3004b41839608a2441c41b06f9219e1ee826e8f5712c448b471988521802388c1910326450a37ac45b0bad163617e82f3032616e42df82430195098e1ee85d6836f180c32884a281e70f04137409f86b20e74955904f06c9009e43382eb05fa08bc28c850704c62d642c6842f18b21eac5958883010631e40138b7f01a2323c200839f1489009e63c803b17e6164c0db8039174a0d24013818f011601640cb809f01021c4438c893b0dea1cf407981c89107098c43387ab1656220c041911e9107098c662888304c61eac5958cc52266189465983d504dd1eae13182eb05fa08bc3d5820d19651eae0ff8bf30b3607cc10481d1182e30e42df873b859e1d7a2c6c049007a4a845f9426390ce0bac17e822f0f562d2413180830a0e00f401c8519085e2d042c6840516ba2e7460e911f1729163628a8507007a00e42508027254e31445c8858d2536291452584eb0102256a2c6c58d0c56315439d81c903fa09a4612869318c11cee39d871501a242dc5b6426385d60bf4117886716922d045d78b5f080a4a9c58b804717f20fdc2838515205e098c2514b5f96921eac43382eb05fa08bc5d7911f16362c8c60e8b5f254d3a2604580a2983b14642838359074210bc5224baf90ce2d2417582fd045e2d0406e85190a0e30741ac8405085e2eba60ecb1707ae2fe63158b26975f0bac17e822f01ba063c4e1845f25592d7e0e380d5251e08f45ed4b5d831e4a7a5a0cb01007a00ec01c862b16aa2d043478b5e96832d045a18b4b05d6141c17c851516ba0a3425392a896932ebc3d5862b16aa16e45aa82eb05fa08bc0f981ff04122d145a18b490ebe166c16781d0975f1eac43382eb05fa08bc5d78bf9183a3a243158b7b251e08f40f98c129d1318ac7448c5500924abe0ff8bee9d130e947444c1d983a18ac63a4c1d8a32063c28385c3210e0f2c217845f183a10144e192ad835e293a60ec20d18a92fe603a80dc975f07fc5fc426387ee40bc175868f0d2619648568c1d1886098c5d752ab831e270c283851501f612845254c1d8bda28c25fdc69517f52fe65fc807517b6219c17582fd045e14640c885070a2a064c84a80450b3610bc10492ab2516129c0f98c03171a3074202848b14954aae0f98bfe97f308243d585b905d60bf41178191032613cc3af8bf9212a466c76282cf073a2dac6128e89880a3a225fcc5b90ebe0bac17e822f0a1e14545ef8e8b05522ecc5fc8beb09a612d40b182d512bd4a76325828897530be428a82a925551eae433801100260bac17e822f0a32143c179850705f214543d5929d04862ea40ff820d041218845fa8cb71876)) (q (ReplayFast.packedGroup 6 0x2ea45a2845f010e08a40ea8b5d16961cec19d8b988e77141c28a834504f6127c39d819716a606bc85a473b8e762e325a5cb4b184a065c13d8b90975307d41058711011209bc5f181d517de0e8c6018ba918492fbe6038ba918512f8e1008b5107462f9a5d4c2cd0ebd2d162be856f08b61802449c04d168a21cc4494b458b1a2c160df81c1252d224e2c68b55013e0134013889301a22dec5828b4516bb0bf40c8818f05e6064c2d0803b03aa1c44012883910860904808875e968b4a5c5f785c503fa06a461a902117952c160c88193032e2e8401c802506a615bc63a80390bb631540c8818f0a0e145458280890242047c22d849f0cba17f2582c08704de2c061d08c9c91271634026802711262c1417e82f3048e2c02582c09f01a20132580c58d196e027c02680d123062dec21c8c749127315417e819105e6141c28a81931826090c94b81f10b4200ec0ea8c35004a0d1413d8cbb094e2e8424588928b1b027c026802705fa0bac28782f30b2a0f742eb85b90b7e16ec38886dd007608a417e82f30486289c3068bf503d23062164c6ed0681027e02680270a32141c16481c110e610a42c685c5013e2c146458b010ebd2c1602682c9013e16342e280270ebe2c142d0803b03aa082c1678c2c960b027c522c2010005027e317802705921464283804d038221cc214858d0b8a1d7c58084f3160a0bf40c882eb032631542008031168a0d4c012803b007208a45f78ba10b26027c52283b319392d165bd8b43886a31d2580c5c50bb6143c1798b00960b0b242c685c5004e176c28c8507009a070443984290a1e0bcc3af862f16aa2c062ca8ba90bf916362c68b01192618946454b01809a0b240e08873004e06440c98b430b4200ec0ea8711004a1d7c1a99011168a2c042008b0496030d4c5804b458a32141c21488d296870134164858d0a32141c0e088730852009c17e82eb04522d0c5a285cb0106421a5a2c5190a0e10a45a24b5198aa08045f14b45960a2c042008083148a0e7c1da8c7496032c046234b438322064c012856f0afa180259fc03b18d1214604385d68deb0b5409f867d056d163616485bf009a1d7c28381c10322143c0c9858d010600942ad88510dea22460d788e490a30bac17991fa8deb063c421458d859216fc87b8026892303e424842c98b1a0bcc17e824105d6214411488650dea2144026887305920e7494b85190a1e141c28a908d112121ce0c8819306a200f401242c990e60bf437a82eb10a208a402685190a1e141c28a8429252e0b241ea88919122301a164d2970a32143c2838515211a0b24448c1e917d121ce4288b4503d22d0a38cc6df0d851bd65a8858d167e0bcc17e858d0482146438c82eb10a208a45a8804d0a0e1bd4448842916ba100443980831489224617982fd04821bd40c88193007a22440124c4d886a2d8a448d29911211bd60c88193073e2d7401e928c8b1b214437a858d252d2db6041826e8b1b009c17582fd10a208a402685950b1a444485d83db0bad1bd617e82f30de91c6617582fd10a208a401385190a0e0d442b7857d0e312d7621a8b6c967f10d459f485196a2064c0c890950a32141c21481bf009a00ec0128b5d004e21445a5839f04de021c0c7850f0a0e2d4c2ad855111eb209c0d6885c90a3064c0c881bf0076009484a85a111ea300c01d818f0a0e1454626834518c2075413d8b91094e065c428848918a131360f88c24973306b440748f5831e10041cf884b11ea205e04381ad102d2d761a9804d05d6063c1798b4d188e10044258197035a2e5440b88d303020cea5a8cc0b16a201340c8818f0a0e14540c981f503d207c46458003185a06fc84a803b1dbe0d140128c4d1732325c253848b032e21425adc18f252620c2599c3a304dd2cbe30986950db12c165a6843316b52c062198c5c8b57191c36145658b2a0be428a85db0b061a4c3468638809b013406e42c99816300c2008a44809b0b242d5804d164e143c28a81f304124a7c6098c350b963aa45ae42c98b560134593819103260b2484a92ae859331d45938c55074a4a9a0dbc20918690136026802705fa0bac2ca81b704520b245808c8123122c6c59785af0326064484a8b1700620bf4179843916462c0c94782430ebe0a442b2874f166d15962eb839d096236a45998693231a2c4c2b28b049903064c0c8909505fa0bcc2df85bd0b761c441218045160a2cdc58d8b170a1e141c28a8b23099e128424384b115210b26164804d190216fc2de8c6499030b2417e804d05e6091c01385952312078c632c1f30e433064603843916cd0b2617582fd036e08a402682f305920e7476286f584864a3a164cd9d0326064417582fd036e08a484a86f5009a0bcc94782430b7e1c841648053009e2f048108bd3841230a2164c5bf05921c2485f8bd318ba311c62885af224208ec6328e9b17792f4e2df82c90e1242fc385905b195244945e98c8099531c2c82d8ca9197e3b7c1048c3097a744948908cd319b616bc74d823b17a51c862df875f0322143c17982f90a2a1a4c342918d056e133c0c681468deb00a40168b4a859301e4104815b02ea2f1c8108c30836f013401381b705921c8422d82fd05e64a9437a8246a27328fc652c1af137d1c8601382eb0a0e180c39086c30d2a1c8401381b7059232945ef4cbf826a44945ce4721804e) (ReplayFast.packedGroup 6 0x2cfc0a381450556129a59fc5150a0e1284287855b178a2ef45e38b890aa242d2597d29720422ecc1008bca961f089c59f4b0997961594441c43917a1129e287851507aa133a028c051001600dc02643d18322064c441409f894e027c47e843507a2301a47ecb7b03de2d9a253c50f0a32141c28a8003189a2fa2052c3a904dd027e60581ef19150146253805111fa027c030806500ce04ac28785150149027e47e84a700a204ac28785150112027c0668b09252e0f54052c4d117f202940f4819a96131c4409582fd0322143c17985150326070415481e3004a091c1a9857d09b2066c1008b2f161123f6253805111fa022443981c1253123f6095850f0a2a01840328067252e159434684d9033607a46058b0f16cd129e02885a103a6089c865804c80a3034c026807d00ca129c2d081d504f60142253c2eb0a0e434494b85950bae1a4c34a85730d8617fa028c0d3009a019c032807d01a21cec15f85070a2a16841a281d5094e0bcc17e8241009a012c095818f0a1e145426880a5037201445ce8b53032e054c49e405184be01445b98c47172a2d3404588fc80a301445c88b2b874209ba028c4b3031e05640288b4b12910f4663a81ef17cd029628a85070942143c09584d1181e301c6018b8d00a312cc24381591359009e0288c8f014a009c5f983d116560f741008cb287a32dfc62c80a5073a2d7c385905b0e1242fc1e88c7900ea32845a283e296bf0f4463c805316fe31640138bf3006a02941ce807902ea32825a2d12521262ffa1e8cb5f004f0f440058041004d0f465e7918d014a0e745a28cb300a2323c65083d118f20f745958053179e2e940b78b7f18b2121c34286f900a92f3e0288c8f014a2d1465983dd16560f4463c8b7f18b232842cd839d05d60be466491250eae42fc8498ccd179e07543468288979f02940288c8f19420f4463c83dd16560e745bf8c59199244943ab90bf212633343ae9055090a1454283849f1dbe44cc61c815103ee13c460b84b317dd2d160df8b7f18b202940288c8f0322143c283851503262fac59583d3194231e45fa8cc9093e1214609913300fe05ec0128bcf25122d12609c051191e02945f58b2b19422fd45bf8c5907a631e42d68589037e0e740c882eb05f2064c5d2803322ee1d5c85f823b179e018c012856f03aa0a240bf82cf02892fd60528051191e2fac59583d318f232845bf8c590b120e741a28c39231a2e941b381f9096212cc60b8ccd17df3a6c5e74beb8b9e2fbc63c8353184a2faa5f7cb7f00ea173c052838307c52dfe0528051191e0f5c1ec8cb3041a2caa052c0a504de2fd45bf806d00c22fba5fac26f014a06a45e7806300e22fbe63c8bef1655029601380a51966014464782fd03220bac0c7819301a62cac13783bd18b24254021841d18412d661de826e814b0144647908f014a31e45958b59004d2fbe1d78ca096b33f0c62c87a9874a09ba052c0d3004d01463d48b7f182602940288b5900862fd41e7806717dd2ffe664868519992fd65fa87a917fd30960c88193038201cc01240a58f522dfc60980a50886141c28c842700a22d646128bf597ea2caa612c2fd05d6063c0c98037184308ac0614bf5814a2d7e5f981ed040e080c60b8cb316be30e23d4c0a517e601445ac80cd254102960288b59014a305c3d480cd03e62caa3d4c05116b2064c02081910f5206fc012835317fd1ea66108c790f5201845fa4c2180ce2fd65958bf5014b0294035807317ff304c5bf40a580a22d6402081bf0322064c012835318f202943d4c43516fd02960288b59032601040c881bf004a0d4c63c84f308663312028c09b18422dfc5ff8c35184a2cac02881d7185a00a46108b7f03ee2fac61c8edf174a0294036806918f22f3c0aa80790e1242fc3d4868d199902966168edf174a309459580290322064c84a8c590802065c0b380790e161c4c0524c2d98422dfc04d8c2d186b305c035804c985b2fcc61281ed16552ffe6128bff165530966108b7f013601840134c218322064c6108b2b184a305c21b8435198a31e41a985c300ce421c1ea8cb3010600940df81ef17e530966108b2b013601940134c2181362fd4026807318252d7e74585bf0a1e14540398b5e983301bc15381de982710d463c4bff878232825facc1703ee2fac61c869519a12fbe388908697d7305c0fd8cb297c7002c0654ba980d6032a5ccc53106161ada5b6c1f318412d7639d806711252d460c8819304de020c0438025031e2d0e41f81ad10152cde0399182961f10dc21a8c7c96132dec5a18c8a960707cc1068c128e9f08245ff458d809a002c2c68b0300d62c3c17582fd0e9e08bc7208bda8e9f2c3c026858d160601b4035806905fa0bcc59b82430e9e2c2259bcb0f009a163458185db0b72032430b45658032006c2dc8564961f01342c68b0300d62c3c0fa8b2696132c245878b1b0a1e0bcc17c8515166e0af426c8b05897203f614c8a6e8013002407e458d818a0352026c027009a027c39d858c907306bc41c4b0184de224e580889307460ee46384b01988e31541d68c5091272c0463a48838ade15c4012473b8b3e00f41ec88828b1b1634582804d0e7600ec449858d16a22db40264b5196a208041dc8bea968b12cc48b473b9126064c0c8802503ea082c2b783530e22163404f804d004e0bf417582f301a2)))) (q (q (q (ReplayFast.packedGroup 6 0xc643298718992f194c36f8b2e992711cc28d4c8f991640241424c8b850a16941444c838c761a82640c2870b422f1263ec039024131e629d8426840b349468782051a5d31d62898505094131c6078818c98d30184032824098ab089c0d34271862a09c462a4c6587024604021822898c3082410681f31ddd31760f88d2698b309441594c5584460c0a628c7e916a9313686186b0988f2c541058b289877018c0a24c3985ee08a261ac275060530b6078818898533bd469a82031d2d30967ac8e7702c235c2610c0630295305e12382410b8a304e032875e98070cd46014c0f890a3cd208dc53f0235302e9278dad03be01bc26a4b6784a2195c6f986ab16cd1b7633f86dc96cf09446f983310d5a2d9a603c659022a0a2a601c6110c1e2eca0a6c6df0cee05343614bff808612825fdc79b09a92fe609e838f09a92fd61ad840a885f1404288842e97e707145db4bef8d5a08641814657862a073432b828697d711ac3e64be98322094c8134be78cae1a725efc1cb02220a2a5e9c63301f9045e03781e2820b041408b8024970b14ec5c24bd18ad245325e7c2f705d20bf45d04bcb826626c25e3c10100492b0e4c5812f158504d612a863881fb03f409a4bc5850e0a245e0c04503a52ef62968531140d2ee633a9118976f094c0124bb3862a409c81982550b052dce29d836b16e6127a5d7c243172a091a5d2c04307cd2e868198e9906052e760208e40972b01ac3af423184620a325c8c04307012e361f3915107bd2e2603281de970b0dac2134b81839608b25bfc2710605046e08d81a696f709ec1164b798c22160a5a2c31716892dce288842696db17b491c4b6b822a12925b3c58316ce077415a423185ee08c25b3c6710cf6160a5b1c317201d1cce192873295a32c0c5684b6187ba444a1b2c3bb06c91246184849096bf0c4c9264b5d88d6499a32dc4470cb500ce0199176842706ec1094b55864e471a4cec31913390fe629483f894370c4c50d4b538776449209ac0330269132e2e184ca96a305f491a4b4d80c6412a5a5c31b235d2d1629f91da8dc314dc3704b3f8622068a24ec5a309392cee0248da4965f151493a4b1387b6459a3ddc0730f752c3e68b902904512c2e2a483330db12c2632c84a2960702e491f402f817649aa004c08b005e002225fc4db097d13f61f4852709f92c0627f850914df196490c499d8ca61b0247ec243048e023c4ce4895862a479414348918cea1a6a439c543034920d62fd8634884719cc89b4415882a108c28d474f8b4208940e9449d808e1272391c0650b92464a390c721041a07cc6dc472199ca07d467442f98322064c17c47118bb61bf62e186128da7106c2fe464b80d2032a2c6c895035e20d22b2c0bd0bf9146600d90d48a2b0f5c5d744a7835e25021b2c16f21150be60df8041004906de1f3826e80a316241b2404b879600ae20d8d16804f009c15480511606129c1e8804d00e60aa402884a70b420f44026800b036e075413e827b160601ac037804b003608345d08b5517962dec0158155011631d42d082eb0a0e0be428a8439086a32dc64585db0b8a433c31c86d30d8617f41fb841b0146321c389920a894f08349574051855201442c68b2707a24a6a0dbc20d036d0aa62ca82a9037e0f44026801b0a3216ec89d82a907a201442c68565094e082461d44a780a20aa41e8858d0aca0134253807317a601ac21c820916d5159634685198a32014415483d10b1a0134037807100d2129c2b28c648a33146415483d100a216342df84a70d2a2db228cc2a907a20134005859503aa01442c685190d2a15941678b6d05fa0bcc035824703c114662ca82a907a2013400581d5003601442c681bf05fa0bcc17c8515056e129c03581e1048e176c2c1864b0c71129e0f9874e87a301041e842a980a2129c585805103fa0aa458944a783fe2fec5ef42a98d2a2cea07ec6fd0e45027e2e8826e80a3014415480fd00c2027c5dc81a916d5027e07e806100ca027c0f88b66813f03f403282a90352027a1e8c5a1044e074a07ec2f300a20bac19d850f0a0e013401b80fd01120e74069855b031e0aac5a840fd809a00dc1e88711161e06440c980fd004a0704428929681fb0134179805105d60cec1a980d3010e09bc07e8385031e141c46f91030557224442140fd80a203f461442a98322064c031804d006e2c3c154929703823a6c439802506a60aac1a980630322143c28a84cf028d0aae0438b008553018c026803703220aa40a38145011219f425342a980c6013401b83d10e22214207ec5190a1e141c28a804d03fa2c3c5f4409f83e22eda028c50f0a2a01440bf809f01fa0704154887309a60aac04387bb16010aae2df82d50ebd03f604f80fd019a013207ec09f00a203f404380810e2243da07ec09f00a205fc07e8b0f009903f607e8bb303522d8a07ec8fd01fa06a45db40fd83de06a45e5409f80a201fc137805102fe01fc030806500ce03f400581810a0e14545ae8893013e488c1a284a284970eb413740fd8a1e145426882fd05e60be42b2868d04960af4155872101fa320c6388883853212d453740fd8a1e1464283851501fa06a45c040fd88722de45c284b301f90aae5b088831781014602882ab00c201940338063176e2d845e081f516110aae0288191009a00dc044871101a62c3c59783db17f2) (ReplayFast.packedGroup 6 0xb9c26687bb05654cbe21c8f32a65b14cc24f4d379a6e0e8469c4d15800635841018f449a27344c1d08d14a6374c6c6a9532b87760ebc79482031d4d4ca69948d2303d63512994cc291aa61eec1d08d5ea64f0c4495a53258a22140c24f53238a8e47e22acc5090ab13f7e7e78fdf090a3dfa990d3211a3a35040f58d30a6434c8410181f71d214c8675081ed1de14246344868d06851cf601a81eb26423c9c39e848521220da2990c1c903d609947934f0b9d823c2c0f58f42a63f1754137531d8a76127a827c035090a0994827531b9d66080c79a4fe780063e147f39319006a1214827d04f06d14c660018fe704ca3d3298bc06503c54c567b38ee103d63c8a8a9c48522a54c4e7ac8ed5040635c274cc0171d314c4629991e2a61f14cc24f85090ab93b0676083a11d654c3637786c2a50f14cc80c45b5a50e17f435685b4a3f7093c8fd530b86261bbc1a052498dda492294dc6ed25354c2619a86d6a60f16f41c9498d87f2190c4c6406b80d6427a933c329035546560f081df0ad2465262ac18f04e2141462a50b58a7e499a841c73921051b0618e86c0977b0c9485a44758a462ef212dc25b08e9132e03884ca99a30bf401385e705d608ba47eccd111f929b618d8a6ca60b08040f48f0e8ff706bc0d887fa9ecb19f4267411d8cb2412c08e91351eca1292981cd4b076a359a980c13f22ad4bfe2a682aaa5fb0b9415b41e783ce1a72603c2db180d4bee00a800b01853b9e27084e7122d1f4e08087d298bb317477381f31a6d31761048c5ca5f301bc87952f78b96160a54aca9509b62a5a97ac04306f92e462128b90a5e73a6c26752f1840e07b4787423184620dea62ac31504f6315296dd2d91a964b6c6b352ef8a22140c25152ed85de0b9414352eb821a063296fc1bf25bd4ba62a286c6a5cf0c3486b52e58616290208dc31702354b8e237814ea5c30ef47bd4c47988e08241068c36a5b34b647c383a51f594b7e0e1822aa5bb4b646a592db8746355a96cc3b1077a3dba3e9c4730fa528de51b835b1475438e2cb859b050d415e2cc837e853f0c9c871829e9a7f415c35a4231809208c2326c3190c9a1b1a630cc611a7e07d41058d249a7f318469781f11a7d4b5e96b8d2d03d2346296bc1ff03e63a3205bc0b700491f4e12987d2a5ab345c2508283093d4b4e0d7883e941b148c292851f14194b4617780eea59f00dc06c52cd9f423f341d88d60a59706bc4f844a78362129a62cc59f06f12e462cf8b90978f00e45e3808896ff04dc62c427784ee2dfa74fc18504f6062a102ce9f259a4b2c0f7820704094b3674f820f03f20812965cd1103f63a1274fce9f259607ac1018204a5973bbc0f68d3e9d3f3a7c74781f71a354b2696492cb03de081c69652cb9a3207ec74652c99d9e359c0f68f1484630c54021804704614b1e129810101dd40ce034806b18b12ede8198bb706054b1603380da90e702ec4394afb8a46148428f8afaa58714fc5a552c1802e002c09350b5826606aa324c6492169471e29e91c69b0f361c0cb8e06a57f167430052bd845e011490352bba0de063295cc1ad12c140e681c8b6ca56f40e435b526f8b3a49bc2fe42b98276076c15c4bcba202467c0cf4ac397962b0a821c59520852d7629f8b5ca56b14fc0d252b380de41e25e5c12d17954ac629f84a0892317b424852af8cda108c28c8021029533e632180fb19f1479619791e4a29b16e48a646c18bee193c36052ad866e0c0a8dfc3070a5646fa0c1c1df171201bc0c152ab8a7a127a954c59d0cc102fe2a1810b017d268632c89a0a31304cc8c447318e6206aa953c1ef1ac533361938ccca43703d490d52a581364112950c67d028d4a7e18991ed865647b294dc313239d02fe05f81a0a53311cc07782fb0a352b16192832915891ae618486b8a52f49549428124a52740ec8664a4f94ba17b45274835863a20d22d5c31d0b554a3e18e8302a51b08a4945c5db251316842fe52758cea44528f3d1e704d50a76161829ca3df1b9c8f7524f8cfe4452926c331207d11d623a8638a4731284251865506f948d62bc857f0c2548be321852901f24102641cc831d69486e07c8a0aa4330c245b651ed8dda47b28e7c53d239d482e3068a9ca3f704c48c451f184ae0ada8f2c30f068117d62a085f48dbb194434d463583ae09022fac5f50c9e1afa2f7c3330db908862a086350d8617bc2fa8220a3b716f42c151c78ca21afa75ec32b0dce19dc75e51af83ae03141205189864e47c28c1c22922ef1684899516783b609028a8c257060544ee10a90310456010489bc59b03a911b612c864908d944ce01d81d4a25319f409f8769166e1352892c59b045909b607d826ca23319543248b78a22716fc5ca50d58a6203ec90d437386e60752868c6730bad432e0248daea1772af41608aa8a16b19542c15095845e08ac0208a46a117142c214504b86ae0d4424f5009808200fc142433f86320b6419f4b798c1e2de274cc00b0241197618c865d0a7a1b1a6dcc3171b7139de645803b050936e60868c8f247d36a655e82c5132936960fc8d3499d310d46e04ce5871a0f9266dc595197e43da669c59b0b2e0a2a668c1c30382090a645c2851916074a666c6650da133263569128998b11ac29d836b093d32fe2b985fe997732cc03782409967091c1208ca98b8a1d7a650c5410e33)) (q (ReplayFast.packedGroup 6 0x30245a78b7518962e5c0dc80570692121c0044b65874230140f88c26877b0e7401d80890096141428983bd219629bc7fa470f98e6327c1d4870e877b0ef45b28c73073e32225b2c3b3074231ba1decc4b189e0e9c629404b873a2d94025803b00ce02241a982ff0a2e06fc1de80d301a202640128c290fa6448a614c2ff05da073c0ea85a1045d0ef61ce83bd16ca012c7218c29073a0ef45b2804b1c861cf42e1862f181d390e6f282ff05da315c59d873d1a2e170c05e8cb9045e1cec7214b65877a37945b28c5712ff37944bf8b3a96cb0ef41e28fcb16ca1cf27e5cdc10c4a317a025c3bd16321cf42e18b31073a3794594862316422cec2d382ff05da012c6c4c233045d0ef66c483bd077206fc35586ad06a6160c5b2c5c30c4a329a1decd8907720ef41ce8b6500ce2c926c4cde5073a3624594806716ca37946c48b29073a019c01d8353037e3c2c0ea8c151ed632347cdc3b3193d3dae0dc825f011205441a482ff0a2e03440698b7d16ae026402b8025178e037c5d18009090e327a6f2c1bf0b3637927a6c62b19213cd62e5807307ce421a785c6ad0d560d4c97b4ee58d52184a76accc10d06330a369c6ad0d4e18bc3158b210da62cb2760c68b198525fe39e85c319723b045ab822712fd3b0639e85c319720bfc176809b045e012c721c627191938a659c86891679379635686ab06a6476a6e0c6ad0dfb1aa437e4da1875a2c926c4c3bb193d36161e28c729a6f0ec41374d15993e0ec45924ce999d22c9463983a518a533a66748b19075e312a674c3a107762c72614cc2918a60ed46444c2987720efc6274c21894e26540d689f6981f189464a4c038cf2133a4f7c9ef07460eb462949ef98e60ee4625497f8c4232d23b0cc2b00be30023accc0d00be31ba3a0c3d304dd1cf635686ab037e0d442d385828e27189463f470f99461cec64445898b12161c631470d86264c32385c01507e91c262d192868cd70c440cf45f5890a163c32245b7896216cc33545b18d52300a2d7c3190a6e27ba20ac06300721d62070c0e1082a357a2c2c39d09e3016c2db44c9899235c40b88cfa899305e40b68e28882f30a40fb81eb1a4510567bc83bb1f6903860708d71074a3e3a070c3a1075e354a03cc3ef085900d607080088053016c2dd8de50d121a3401a80291a8a016c1ed85b6809f057c6d040298d121a347ac85851caa058c02784171b1200a403c86890d1a3d642c28e55082a3d0c2598163006a1a147b5805b0e121c3485f905506c208ec2788ef50b5e16c47b483d71e9a13cc67444178d121a3420a8f43006a3f0c7a68ce90d121a3401a8fc31e9a07cc77a84f30c4e3da220ac6890d1a00d434280750b0a3d6472a8163079a17d47cd83f7009e016c20a8f4d1fc236746c48dc10052022c03c870b0e26028a20ac6890b761a14346805b006a16141e680751eb239540b185f51f36110c387837f1886311420a84170992126a20ac03500b60f3434486850d1a01d42c28f591caa058c2fa837f0b763e6c38784990a76310c622873d082a132626483928e7b016c2dd842d23d242341f7866f0a311c3e03a8f591caa058c2fa837f0a7640641c945f59ed6011c024828b0312382c752826912fd16c623c848906fe011c70545858d121a3474d81f31de913be0b184b309e100d6344868d1e6a3d643428f6b006a35145a987610e1e00b42c281f31dea16c402784ee8b6316c403c45b78b76175a2d8c16309df3a6c72a40358d1a1a247ac85b11e9a154401a43618b6e434a01ac6890d0a1a347ac8c0f1ed63cd42c785850b623d3401a8d8908020d843ae90550062016c2dd915309de0544255862d0c4e40ac7b38f691e86176c25986131caa19dc9578023184100d6344868d0b623d342c286851e6a3d642fa8f671ed60f44752803503d23bd474d8e550aa2057c8a945f58d121a342d8862d1e9916c602d85bb04c5161634686891e6a3d642dd839d266907667ce83a11f89016e98f85990b36175434685bb0d12345402d931b26260eec1d093291a4619f40f58c291abe01cc3af405b8d12016c68a859b03fa3b5202dcd150b32166c344805b03fa3aca02dc5f51a6e17b468a931f0b32166c2ea85850d1a1a142dd868907660e847f38ec10cfa304c785873d1d2e133403380d3223e3b946c28e4300b63b8c01882930b620da43a081d89d830e842c2902b1d82413c7e54d37a63e16642ca859b0d1a16ec3448f9d262a0e84032875f1f8a19f48154d15a63e166434686891eb23cd41dd8d45263e1a243468f590b323cd41d085d50b764cca689c3851aad17d62fa931f212216642ca859b0baa1a3434286891a26290453e8895045a085489d8aab017a0b9456b84531a2a034c98c4d159a2a34dc067907d0481344e2fa931f212216642ca859b0baa1a34342820903fa290453e8895045a44ec55580bd05822b5c55f84530cfa000c99880d31a26346268acd151e560eec69d53399a7a4cae0af8cfe9a6f4ce469b8f2d074a34f269bd32b1a6d4ce679c8f29077634e20e4c03503913b967598ee5090a3b522fad31f212216642ca859b0d1a1a14344899d238e1b042fa86bf0a6e28a451d8a3f1472139c1ad8f8d1e5a099475553378a6a453a607cc0f1ed54cd61d083bb26693b062cc859b1daa3acc76083bb2056348a99acd4526670e5c7a1533185ca) (ReplayFast.packedGroup 6 0x30bc606803b1d86135c6148c9b052e2e6a37cc365000a32441b385b78c5632322d6c20d04162c841a28c2e86cf0014213859b00960d940028c9106ce188464a43678d5a16e477243658d5a1aa41b29143000a109c08e83670b1318b465a4367800a109c08e836505fe0bb435484ef06ce026c1178589007640ec0e945898c52013a277c6ad05fe0bd435486130c321714120436789e60d9c0fa820d019a2c421b3c1f5168d0d962198005084e04743168cc6852f097c5e94189800a109c35686a7052e315c2cd8189052e315c0028c4f0d5a1aa430f914318bd0a5e0028c4f086610d462f8b7109e607d460241898bfa316a0c1d2891921047635686a7251100161b3811d0706002435586a7000a0f8c0c18c571652014c14b85a5231a31d45d1866106ca05bc243827d03121be461b8cc103ee3a6c60a4297823a060c62b800516520d9c0048cbd090a2d4c3ab875d217e415484984ef19822f3474d8c1503ee3b0461b4183800a060c1068b188307047400286ab0d4e311c0c1823b8b4a463413e8c750cc1060e08e8367000a0e0c1f180090d561414289849f030616841068b35090a07d447b8b11216e18945984183800a18ac027c20d165900161b3811d001200ec027918d068a291c12f80050476060c1058b8e8477002408e83670076013c8c68345148e097c48380048307002408e83670076013c8c685a5068a291c12f800518ea1d542438757217e060c11d8683188908ee1c186ad0d5614343548513099e31042589121122e2bf43b090cf0c1a30f20c1c009023a0d9c01d804f231a0d14523825f0416001662b8ba3186e121c76a81710962001437c404f80760d9c08e82ed0a0a0bec289849f009e315c65e823b052e2f342c4828903aa073c2d081828b1300ec176850502f642cc06981a4852f12141c182ed0a1a0bd4289812b0966134419d8ad88477163c0048297174600cc3ab875d217e415411d8bcd096645ea11dc03b00120bfc17682f50a0a018c489817f182a0224069836108be069461484ab02920b2c610404f86ce002417f82f50b5a16240278c630eca08ec5ea85b7122607d460f45b7809e16da3b2c0090eca416c0198bad052e16de1058c3e852f135c13d85a10306467a027c04f052d13660fa820b18010a5e17f82f50d520344120861903ea13645b4404f86ce16b42898505093e0474004804f10ce08ec3b387a5123e12142448c67172618cc2db8291052e304c613856909ad247e259850d0706144c267800915da247c34e48678a1a0e0c1b385130a0a127c02784cf023a002417f82f510ce244c5eb8bbf09621214576891f923e1a5a000c4b100021be248fc03b0d4e1aa422f80d30de60b64614491380ca0a9c0688cb31711219e027811d0d39013e1b38ec30b5a00244338907090a013a483c20b184d219e74d8ec304162eea1b3c36710ce082c61943b183ee30521b3c367195a1a2c658436786ce0ec2433c11d193d0d9e1b3811d070600243548c9f18a6329c1f1803b10ce0d1465586332076135c0ea8b9f04be03f2433c6ad0d5230cc0fc91551821135e0228e7e86cf04743128c9e823b1ab43558505037e166c1b383b108b6012c2e985830a32007c0099137023a135c35486ad0c26329c0df86ab10ce160a26bc1bf0d561ab42cd8583003e14642828013226e0474354861309ae244c48388678c1a219a483c6a718be331c24289070bda247a489c9130d121a1466f491399ba1a3c67044d78706143435485130cc612c426784d70c1a24b226bc00918be329c6638cd7005a162c849876520b6135c0198cd5231a2eaa433c6a70d52244c49c89230bda316c6518487090a2e9c8c68cca8763002413743678012219c2cd83670096116c7628b1103e20ec21b3c3bd06ce2cb21ded17903070bfc176818286cf2c642c583671c522cd458c859b0706002435686ab0a1a141428981bf0cc6127c59284cf090a12c457689170ba6160a1d8cb150d2a2cf21b3cb19001246345838b250d261a1458a8b3909620d9a025c6ad0d4e17f2004c3b116ca1cf42dd85bf21960e747fa80090096143417a82fb0a260ef476f8115056a133c5bb898916720ebc656498997062c9458a8b11096205dc14a898897070ebc61981f718212dde58e8c0903ee30aa5b2c009009633a2213c5170a0a10a41e88426877b14142898b0887630ec4004804b165231dc1d78d148763012c00483b11b422c721d8c3b11b09060e069822e8013012c004818305ea0bfc030806504821aa430c83bd18de2dd421b8c7e877b0bd417f82410d5218641de8b77160b10cc5c143bd8d52186421c84351929060e004806100c6012c17f82ed01a6060c1de83ad07462f245828b3b0e7608ba582c1a916e10ef6025800900c2019403180d303060bfc00d82ed077a2f348bc822f0e762efc1d08bc8877b060c35686ab037e0ef460a8b690b36160c2dc84d98872306a1dec18305ea0bfc12086ad0d56143417d8513037e06a45be859b0b0616ec15e84d9160a2e1a0c1cb7503522f0a06fc1a917990026025839d00120d442b7857713de175c64f8c770742315a004c2ff0a2e00241de805781a6034404c400980760e74044815100960bfc17682f505f6144c0df802501be0ef406980d11852097c5e380ef02fe04dc73b8cb3045e060c39d8009186607c4608400996ca))) (q (q (ReplayFast.packedGroup 6 0x34c38680050ade15dc1a988931b6202240ea825f02a20d1c1d18f151b2e375c0dc805f03e23d3c0bf834504f639c47f68e23091600d23aed1b302f6388a3adc0130e1a001400d856f0aee0d441a988931b623eb40fa8f048e1b0e742bb856f06a61c343ad85d71f591d6e1a9870d04023ada386c39d0aee15bc2eb870c8eb310e46e9470d837a004c00d839d06a219a406880890e1a3b3c0fe8f4f02fe46ca389c39d0aee15bc2eb470d8746080475546698cd23dec1d18fcc8cd30ea41cf8f86837b0e742bb856f06a60d440de85d70c174b641d783c507763dc2213c3a1075a35320dec35306a206f43ad92dd0e1a359a0dec759037a15f42b783530c1612ac33483a109c21d042138713121a17f449885ed1ab51c4e1a88357255519a61a98d130c171d6c305866906a20d4c07086e711bd19a6496857d0aee1c4a305c5770eb60d4c6b68d570eb215f41ab875d1ade133c2a586131ad618cc2d9858f068e18343fa860b0cd11d763ad835106a64b742c28d668eb715bc2bb839d06a61d641d083b90bae35623acc35106a60e742bb856f1a8e352c1d685d71a991d06773892709ba246a386c68f01c113be2a584ee874b0d44472880f09c2139c46f88d916ba4bfa0dec35106a633a41d281bd0e1a0e841d78b170e811d561dc8d588e1b0e940de835106a633a43868b1b0e811c361d281bd06a20d4c6748c8707760da47bc43a586a20d4c674870d074a1d061b480e08e2b14dc2fe47138c2618346b543a586a60d441d28d4b1aae0e7c6b043a586a60d441d283ab076e3dba1d2c35306a23dec1d28fa08e1b0d4c1a88c8716451bf61a983571ec91be61a98357099e1eac02a46d386a20d4c1ef83e10046004c04380cd0f5a1a3c82546458a6a4a021b4c35506ae15542ab851a837b06f41a9835106d2351c1d38d4886d30ecc1d08d54837b0eec1b441bb837606f417145b78a6246d45cc45ad8f8618c22c3c60d1fb913be1a98357252912de04383e0884f14ec82543d988ca12dc365892287af1dd420343bd861a0d021d8c35106ae4cb21b4c35306a20f041d78f6c86cf00dc5d242a385461e621b2c5db0bbe091a14bc569169107e603284a883072e4424e81a680a71c543ad8368809f18b47f4404b88de4b42015c1fd1e8d002629b870c800b012c0158009185e00141058c8c800b00ac0258005001230bc39e85bf03e23032004c04b0056322400290cb04be1cf42d3800904fa135c64c8b9b0912014c6468587181e170c2e285c118de1d640278c9a80a70014865827d0b4e135c282851309463fd42e9873c805700ac00290cb00a619640c14189a19619647fa4053800a014c2d384d70a0a144c251818880a7001402981899fea060e22d918080a7001439e90cb04be002423c802b07b20f5c1e58183162a30dc6198c3f1856161c029804f188217240fd8c008307001401583d707b21cf40c185c90312083c0fc8b108313001439e85c907622ca20c1c00500560f5c0c1402b800a0bb42d38b3b05fe00ac6c4411d879e448a028c66500a9012e317804a809f18cc89087c70c89012e028862d000a1cf486585a71676143417a85050a260a5c02783db196a31dc64f83d116ae012c1a284d718aa32f42518ba3091204742e08cc1099e12c40cb8a08823b189c65c404b80a2001402783db052e31dc2d383510d5a1aac61b81f1182a433c0254061a1364602027c051052e001439e90cb00923fd4027811d06ca0454044806109de06221b2c2ed05f61964144404f800a3fd468b80510b4e144c1a2804e852f00141ac83cf1c85014602880050e7a18bc4bf811d98ee16e43138c7e80a31ab400283510d56169c02890cf0e7a16fc317804a80a3001439e85a700a21b4c3138b290b722cc2028c62f0c4e0144002873d0b72047211dcb3b017a345a0c4c4351609060e84d90ca80a307cc60d404f89ae44aa025c433197100160258443009e01d40028de51e6a01440028de5009e012c314811d83e63052028c189000a379465a862f009500160028050809f00140278de500a3012c22184270c5a047463d404f809600140278c77031218a463d404f809e01440c181890d5a1bf466341898096110c213811c8307188c0254051809e0d4c0258443084e002435682ff0d560bd42828513037e32d462b8b2907a216845ab8f0b0b06100460a85c304862a041c6808703e2327c545896f186e137c028849f1511013e1a9804b0886109c35686ab0a0a144c0df804f0306315c65c83ff0b86160c2d28cbd193e127c2428c9f08861434282855b0aa22be20c1c6290095013e30f804b800a060c02585e7031208ec14b8c77009e2ca214bcde5077a2c7211dc189000a08ec63b82970d2a321214bc005041230aa11dcde50312370465c81830c42012a0c4c1830c56012a028c6ab0d4e08ea027c0090e81012e002804f189631ec0258c770e260f445a78031009631dc004811d07ee01443ad87151d122dd427981f51811012e2d0804b03122c740f98c0908b63b120c4cb61181207c464286951855013e0df83531bca013c62b8cb50b423c2c60a81f3165200ec03383d31ed60752027c1bf03123c2c2d0907d07a6013a0c4c00903ea08343a08b1083071ab43538427030600146378de50b6d0016002818906ca0d9c64685ad19321be400483d10b42083410581f51642) (ReplayFast.packedGroup 6 0xf6637683b1037a116c04382630afa15bc2ff8355032a1c4c1ec82dd111218346bc82091ec122f61d8835508c112de0bf84d487630d4c1a881bd096e0ec41aa819520a61fea451c31112850ec61d881bc90ef3f743128fd687630d441a983df0afa15bc30088a3073a0d4c1a883e122f2000c1d88263117a3e947bf8fcf0d2a1a3c34485931e923f7c02a817700010ec6451857d0ade1804376801306a2007c8d18fe301860ec443b48bd8afa15bc30082631fc522ce0fe8d3a91470d542278194913300145f68be5090a2fda410c2ff1041224e05e8428910b14a423280f9131922060ff81e9040234ba433ce8503e63442431c2d120d121760f88f0e867b0c3419e48579db607d474b484ba56e4902421c6e320c1098e1318884904f0c3c8ee4821800a08aa40bc32d228d203e24086f68e2715f42bb87130c251fd618890d70d2a47323e3c31106751c4e1aa83d903291c36043846087b300d41ec84ef8362203a1ecc6e7006a0cbc83387fa833b0cbc33b82d3056e0b9c8f7403587b225b41ec803504de0d441a9808707c2116c277857d0ade4bfc0ce88df0e1a1c4c5a588d911da17f413184db1fed0f6601a826f06a20d4c04383e108b6110c37386df25fe234c476870d07b21f1a389c57d0ade1b7c38947c78a42154c46c87b110e21f7c58183f911451dee19786e723bd1d061c2843a8e2b1dec2a9402b840200aa0cac8e5032a21743a0831105ba1c523a0c7411166209c472819510ba0c441a8835723fa230c12782c30f8e1fd43768931245e246c29f849e8feb23940ca885d06221fd23e3c8e5032a217418887c70feb0d0419688988f8f209c3a088b311ca065442e831123fa230c16183530046006c3738683126a47ec493814509a91d063a088e48f5700146d846598cb22daa3d2c8730e2747dc389470d821e1c323b2cb7b1b551d868fb86008eb7026c206c44908191b363009248832b22640ca834305ba06b44134195832a0b4c3ad419591861d0445982c1049e0654366802300260d4437689310a624354820891b0c761d6c16e811f09491d6e83488808e830b641868715a1ae2262366c7410e2a03c43668827123603e44598317033e02e444047418d9a0d1a38ac0f10e191c4e30091a28e1b0d441ab92b0834f0c7c0d3433d85960cf237ec1ff1c6d1be62a192528da73a540f98d208d9b03c401a890111ca0b74322c0870319161e29e84a087633e142028d9486d307cc6bf42b386560aca0cec355033a23b42a282aa833b0d54472835106ae0da40ce83b106aa13fc4728369033a234c2f6857d0ade1abc2fe835306a20d5c27784cf0dfa1bcc4798663117a3e7419386cd0fda1f7c8608b99090a210c29f88d887b30d54472835106ae13bc1d8c8df09b6138c46c880f216a4bfa1b4c35511ca00d4466835306a2150c42181b3101e116c25b419d86d20d5447286af0d4614742be856f06a2234c2fe85ed1f123fdc37984ef11be154c3d787b10fbe43045cc88430a7e2364232848b0e8638941fd819d1b310da61aa844f11c90d561aa86eb06d215821aac35506d21faa1aac35506d300d422f826e86ab0d542b086f111d90d560de85610afa15dc309856f06aa14e436983690bfa48341a982630762183444443b19fba3f0421a8de286d315f42b78645018217fa1aac57d0ade0d541a886f906d2191421480bd0bfd0da61a98351037a0f842be85770c2615bc2fe870d0bda0da42c3886286d31be42ad854706d215840de835306a20f84386852d0bda15f42b785fd0d462e643ee87e90de21a3c46f83b107d211243a183d91f491c3640b884a8df315841b4857d0ade13fc29985350bfa1bc4344868f11a617b4224835306a23e947e78fdf0df1161e2248586883f151c267436986a60d440de845f07bd098e2f6887683b308040f48f14837b09bc01ac01b00260e740de80890e1a06f42bb856f04c6076420f80350e260eb41d0870d037a0d4c1a8889318ae0da406883431b8e05fc3b2441f806a1d6c270841f0e821c540ec8b3f035e215a3adc41f0f56249a38ac715104e1394493471589c213b4410441f83b21c341ce846120a60d1c0ec80350e260eb41d0839d0aee15bc1a9801b06a20b7498085d70ebe1d6c1d2c1f11df9076601a83a50e261c541a9841f0e1a00d41a887610aae14dc29a88ed11a617b40ec476186ae0d4c38987a5099e00d41d683a106a21d842c288928ec30d541a883570a36161462b441f806a1c4c1d683a10e1a0d4c1aa835106ae1d8420f87a50f56237c26785851126315c28d47ab870a1c4a3d2c5470e2b0e1446f441f8afa15bc20f87148ec300d41d2c8e509da0e92389c71306a60d44449876106a20d4c7b88c4b0aee15bc00d801304023a9c6d881f51ded1d861a98035077231dc1a888930aee15bc00d80130ec23cec0fe81f11d7236c47834799865a43223b0c03507721c340de839d06a603443b0470d806a0d4c389870d07420ee41d98fa28ecb06a472d47619b9e0d4c009915b0352398a3adc3510eb60e841d68f2e8eb70d4c1a88f3b07723ca2386c35306a21c347b883bf1ed91c361d683a71ef919a67c584391b890d1e3fd88f4806b0e742bb856f0bae00d20dcc1f11e1900d638680050026006c2bb856f06a60d444498db1006a3e1c0fa8efa806b06f4009801b073a0d443ad866901a2)) (q (ReplayFast.packedGroup 6 0x4c85b46ff802641ba319c01320e117d600992268b67004c5684593802643622c8c013219d04a600981288b07004c2c14025802600922c4d0870ae60fd22b7c54b0cea1b5228cc4371bb610d47d84437886610dc6e644d9859e425a243c465080714a44c642fb807a0dea02bd06b056e077a019c26f00ae00cc17d803300ae100c83e85cf18e63454315870e88070f141d683bf20fa2c74637873b0c5631ea17dd07d13dd015e019805709b10bd620d91a6852746dc26841f9877209ba06fca310bda28aa02fc3bb04dd00ce0198057000a017c58a81fd1619017e00281ff04122f82019c05f00ae00cc00282ed05f6037c347828681bf00cc02b805f03f21a3c17685050a26037c2cc803d16260dfc251817b10e643f206fc68900c61a3c06f85130a0a127c17a82ed06762a9444c82f505da0cec551850d0a2642342678aa709ba07f461941f98d4e00cc347805701be0bd4176833b0a1a141435482fb0a261a2415b84d30de6156c0fc849f155a2a845518aa7154a199426e8cac83f3117458940df84be1a3c0fc803905da1414289868901be05ec07290fd024a21cc589849e81bf1a9c34782f505da0cec28685050d520bec28982b709a640ac379855b0392144c28684d305f60bd415b82ed0676001406f829317da2ed45ee8ebf21f62aea06fc5130a1a134c17d82f5056e2eec06880de8527144c28684d304ca32ac5ea8c1f19ba0a4c25a8aba83f300140fc8be117ee099c5c541f9a18e09941348b8e839316fc60940df85fe0bd41208c411866220c600405f80ae00145f881fd186d015e02f81c903f2121c2018b2901a231dc2018b29000a0bfc17682f50a0a1a9c3548b7d01a608a40d2826f01be0ed422e8c9f0c060e8465a8c5700ae090431086191971037e0bf80de890f07e402f800517e241f41b04403800a07fc5f84401875e09ba1dac195257227220fcc1f90533001410081f517b907e60e481f9000a08041068b0c83f307e40bf92a322b507e602b829904dd015e00981f900ca070417f851705ea0bec289803d1226015c3de4299853227ba1c5c3b504dd0d8610081e918290a6628685131d86134c3dd41c980be072414c83610b1232321b0c2990c5e3d3214cc2990d5a1a9c2cf85fe8533001417f82ed045240a441041c980be072462b8c8d1f3609ba0e4c0050c5e291202fc695006501763068a98806700145fe856f039232142438cc308022ec402e8c6b0b2632c41d080330eae42fc2018c2307160d8202ec013039232142438cc30ade16643468ce10b6610045d8800517fa1ab4355850d0a2632c426784b10a32017447c87670b0644242df8c2303da017c59e803d22b62f6414c91588a3332c42438cc30b3210040e48c850ade141428983af167a00f48b1837e87171a3467084b1196101761b0838b184601747458bd8890f0724642850d0d52144c65883ad090e336428c8ce1099e12c43068af28a3315bc0028bfd03de081c6118ec31679121e2b7800517fa146461184871d86081c59e448780261aac35681c9190a32c428c8c23219e17140e083ad0b9e14342898ce1099e12c434b86490b462bb4635848708022ec228cc00503de2ff20e4c00517fa072466181ef0e2507262008bb10a3233842b7800517fa16f43498cdf04d21f6c6358cb10c6616442fa87cb0dfe07223edc013176200145fe8cdf04d20bec176828d0d5a1aac28285130b32160c65884a3091222aa28cc26f0fb6330c65885c722821ab435580670a322cf42cc83bb18d51f6e2e387db072e2cf23edc005040e2ff2389d07d184515be622800503fa2ff2201d07d19623214137801303821ab435583ad0742330c63585bf0b32160a200c00517fa10040fe8c44880300145fe81ff03d22cf40fc8c2287ff004c198821504a237cc5f4819319a24024012903322cd01260248b3b13fe36ba05bc013015602da1aac013016636ca1a9d0b919e2054c67f43518026168485b42f980260be402642ab801e442a131c2630556364c1ff8d8c8557100c2028f7a84c73f3c6cc84011f1106f69658ad4832b06bc0d8893a806b0b343ed401b95961fca009c26300260d540ca801b006a23ca00dc01306521b240de835504c6021c1a9835107c20f8c00d844308b6173c57588d30fe21f0c155856f0c6115f656392548aef1e2c3b9456f802617b447691f710e113be2a486d484c7004c1aa84ef0329006e009860d11e5004e009826306aa1c4c362801b032a1fec131857d0ade02e482991f70cd617f46d584d70459004e1318355032a15f42b781b11072200c05c905323ee17f400942cb8dda25b2009c2630ade004c6d5822d05ae0752011c6ed1069007e19582ca8037098c389857700360cb410a8863175d006e011801b0026007c76546c5865a40fa1ecc0b904510d1e37186c484c7098c1ec8355068d1b3671981671b010ec6376899c85970b2c66742638afa15bc131854520a61b32131d05304c50d5e1ab8ea1041234721abc1fd03fe3502131c3550762118418891fd04c60d5c1ec83b10aee15bc1a980230036004c1a888bd07c6034c33581d30ebe049416c87d0917b15f42b785ff0aee006c00983dd1c821d7c3dfd3210d2a3b840ff8d7e86af0ec429f905101a6414c1a88357117a127c60e86930f7d1f463e881fd040207a477743d987b225b2444c32f0dad) (q (ReplayFast.packedGroup 6 0x1fde19c83110fed1b4e369833b06221ff41a185790ae21bc442881b28ffb07040df87d08da707040e181c5037e1b4c5ed83028da70c441868019252220c22c0c5810da51fde00c896d036720c443e81b30ff91d8674681f51d9d14560e081bf10ad108675081e91de10ace7048e2f04ca37da148c291031a0064159888b0fed0ace445876085230064409851508420a4416f82b30ec306bc41144218ec206cc21082d3117d1d8640382d31015145600c88130fee216428a84e90ec1204e16e8805a5a623823b0ccf3038206fc6fa81ed1bf516060ff81e91a65108647081b3107d00663b0882d0ae21604210884d0cc200640088021024a227c40288191052190c0e081bf102614d457887f719f203ec6fc81ed1bfd204e414857f0ae207040df85fd102617b478f8edd03da35ea00cc011003220ec044489f8ec220b442680110042049441d85790ae207040088019037e175c04492c9038206fc446c16b02ea33b467a81ef19dd222e445816b02ea05dc678488b911634f40b48cf2911705cc0b38e04856721e400c802105660b4c0a2487990f2222c0ad81671bd5222e43c8cf302a63412159c01900420acc0a2835390f242e41a9815d1a0921e60b5817502be33aa429c17302b6392a426c019105a1bc49168579073615843b08571002220ec22e826f01120df4070484586fa128241dc45f21cd159696f8565045120b6416920d10d920b641681ad107d20b63b0880a903b038413748118a6a268a3b0c421102215e42b880110032207416e883b0ec2117c2b0869507ca0f9c2b1910307351d862108811103a0b7444f883b0af215c400880190b02175c46485d1105a1b942a4914f120e46f42b18761107e421c33088d50c1633e241dc57f0af215c40df80870bae23242e8882d0dca15242b0855f01a617f4116886c905b15fc2b888ef105a117491a88cf0bfa18342f68ffa905b20b4464481d8af215c40e081bf103a021c445482d91de48d4306844d1fb120762bc85710382006401081c5037e062c0c682050bae117c2b090e70d121d84881814f056a0cc44464761802200843b04811958223a23b0c5330a72049a36ec54724551566299914e8567070400c8021038a0cac51581c1038a0aca14ec6650539145607b80f91075108637585370a2a0c7c8d18561034a108437591a30afe15c43b045158a2a004401086dd023e15644228811035a2062408c6eb0a6e20b440884eb09be47042b0845f11f1204641686eb0a6e47042b0881d08be1374408482d81f614dc0d6914f115620b2422c02100221b7408f85590a2a1bac29b80190fee213407c88452382214c0a3812f1bd5156637585370ca2128c43c8558908b13ac26f884510a6117c54348798dd6229c43c48aba46a183471348798dd621e2453d1c70ca2106c25248798afe15c48e791c7063a180236ec5370dd6229c36e82d5249621e400c91c10af20e6c2b088b71e8521e637585372382236a36ec537229e1bac8e086dd05ba236c37585372382453c36e82dd0af2008400c814f0736158400881c3037e22ac43c9217063a1944093818501a608a2455c8ab116f117c457c38504dd22ae7308133117121e6375856108ba117c137897f09ba21e213cc2791c723ada453c2bf114d1b762bc8011003200842c0814f0d02061c36e8126914f1bac2bc8571038206fc2b0845f1117175c3e84769827e1da228ac88b057e1bac29b80112382453c2b088b7114e471c328930f0a2a1a82453c5370d4a158422188af11561194544831f234606942f3809b0842229c2938a9987d21d42544ca89002200640108127030e053c925889e95171fcc5754a8980422a2c402488b8042222c4028a8915174a5c0d6883a95131bac29b80110042194493d811f0fad22963758aae913b194480c488ba4ae1bac29b8579003200842c091c1229e22bc44588b705aa0e6c44e8681029e19940998e67070a2292445c6eb1512473c4559257115e222c26e88a588be2292445c8af15121a9c0e180190042071461883031516222c0a74a8b83861a9c54481c518620c0c7258133113a222e198888a95130c4c44f4a81879e133a522c54b24e928c622c856094574a8415a429d849e0a724d2c449134927be123870f048126362138d469313196468b8c0692ff14cc32886eb0d7e1f5c8d3930e92731a8c29486f6926b102427d848e92631b94483492d8dd61572472c8e50db10d4610a8350924f08542088351848240c41a8822892470e1425e491f8a921ba419786d89237179c8564917894645bc24f491386b6101a486c54523462cbc47692be920f14e491e490188be158247ece8b1d520f7a47bc2a7171123d61118225060502162a4861880ff021403f802491e7023c01f801291db0c742d586c120ba17c42c148e58b8241742ed812891bf19dc58548d9842a40fc172822a91a716e487b48cd80da0e52461c5db0b86160a45ec5471c75157e29a845d0abd0b2618982c88faf1f5c8de4899826e04ec05b488380862e441c088718b461b1a431c5dd01260fd2009c0131ff91936009864c9073004c5f9482180264aea401c013176d1fee0098bc6820b004c082464980261922110c01304411f6e0098b788f97004c88c45b1802616c23dec01317651eee0098ba08ecf004c5e7475780262d9a389c01311f9108e00984228e1f) (ReplayFast.packedGroup 6 0x11044658349069e0d348a7851d0a6a23442298afc9093241459f88148b6f151c2db85390aba1bc458685b78a8e1b74424844106920d3c1a68b430b6e232c46888f108a61b8447586a315f916de2a386dd1686070448888610b6e2d1c49b45b7888216dc4814b438a8e1b745a14b478a6e1bbc2ae4b43909211045a148498a3a21242ae4b438c1a1a941a5834d14da1df421d8b3d889a09ba424c8490dde210429788d09093212442f852f121d2c6e1a7834b16352ce637f802506ea128246dc0bf11b52cd6019851a96630e4c1ca856900160df2596c349069e0fe432190c4964b29b48c54b239da6123a590c6a5069e0d348e98b548b6f17b41a4834d08a616da58ec4490bc52c6e536879109792c6622f87ea92031bbc480444192021bac2204b1786960d342248781a46618343c04b15901a235c577884095170d3c1a684df12722a2a220c9010de21104588c1ad10822c36906886e95171e443b047b98a72156a220c44115161164873844115162bcc2a483f70d460d3c1a6880d11e20ca457587ed127229b446b85310f712a2e351834f069a117c3f5883b11a22a2c4784b0b8d460d241a7834d0a5a1d0c3b785ed081d2a2e2968a8a960f24e43be4b0586920d3c1a6852d15fb1d0c57cc76f24292bce29a9074955f021c0c2444190562abc2a4893708be021c2208aed818a036a220d2330fe21c0c1a5834d0c1a1102563c6a5069e0d345454aaf955e117c2b08ac711d52abe28e8aae8cff19fc26a4ac7869e0d343748ac6909314c4296884895a317b45cc4acb8bda16da563c9370d4a2a2e194871b15151ee63dc8849167e23423dcc4590f720dac8738509216a2102557c45f0ab52ab6468925910812a8e3c48349069e29b4351891d11d6123c0d680f12392217a544d1d10f411d861a7834b025e12f227bc63b0011125e22185608927124c27b8496829b0c64329814c83b307643b041f79ebe35dc0fb8f1c94db0d341a786f68f6f01b43db4a2b8a6e1b1a501c0ff06a9150620d8c58838b0cbc189854103892136426915a934712d42588e4683db086c04c41eb83d634f40f68e9c83d707ac0fb8d1884073a341018eec9343009408f8125015a4ad24bfc045226d249e29482c12439243669c81f11a5123e619a903e91eb47dc92c8297234516b62d687e491131b9c44448f38dca13ba477c60d2009227e7238e530962392a008c011113d218e0088862905b0044416483f802220fa0e2c011038923b600888f280ff004403f489980222262461c011118523a600888ec91cb004448643ff80220ffa1aac01106a902de00880b680270044009464d80221932410c01110411fee00887fa820b0044082464980221922110c01104411f6e00887da8f9700443e54571802215c2211c01108451bfe00886fe8c67004431945f5802217d2094c0110251160e0088582804b004401248e18f4a074a46fc3350666078246dc5350ab6142c01780bb244a1fda46ac1ff1a69233e0f98d22919307c40fe8d0e840f116c06e41efa4e207bc78d81ed1ae507be10381ef1a610cde19b8802917f0c5c43948b99d46350c0f68ef2916f0bcc28786da882f105c77a8ea503da3512455c52314060fe2453c24f05c5204e19a8812913f192429f8633203122763cd92f290fb1bac8b9486d839620e2433c065007616943d542af855e0ab4181486581360352431c039082a009407484d290b3169c26b45858d361614350485788b231e2428c31f25d11afe2cb85950d7d2136007800b02950a8615382a101dd20fe0c885f519a120c639580f1033100ae0158002905b0cc410a824103b61a9c18e882d0bea06448a8482d863a1a9c198821519a2427449348298a9619d436f83350db1201e043818a8ecf152c3b34805960629b23d2c00511e9109e1d784268ed30b0c8fd4767827e493a391c0050e451d5e16a87688e7b14f444e42ff85e20bfa32cc06d210516360028ec88aff1b9446f44198832218a2bcc59b22650f4e1e9912c84633164118426d861609b2138c00504e115c616787568acb1cf48c94277800a09da28ac2db13410d1e1698ebc85ff0bfc3b341c58dc623941a341c38dbe473a0e0c32f0dce09220dfc46f094106ce6038b3b0cb1006612b813721e900460d98565038606fc176880500324b7c0e085e7004e004200cc315003100460e181c5002214522b2c30f0b1a070228ac6a7251d0f6619a830285db0c6c1ec41b3836621b2148c32f21b507062bf8571038606fc2b24021849e4622008c2e50b1a0bb43d28b430af215c40e091cf0bae1e942c681c5037e021c46a80110ca60b6c14340118022008414841c1838214540f482011e390bb6172857f0ae20bb4403854523ee21cc30086910d8d201e2c6880710090bb62c681c1037e1f44347880705da2012411c86703d207fc69242ed8a8a47dc176458d8dda47ac18987a5100e1632148c12705211e962bf85710f49206632987629027152436d480b88ee46c2403c5af00311ff616a91288fef117440843618c0e14cc8e142ed8afe15c418f86c710e6180214cc24f245d069e2a281a6836706cc1968864836706cc176834106c206cc34a829886c306cc176833a853307040df829906c22fc2369c2d9067506ce36981c3038a06cc16b830d16b60c0a0d9c6d3038607143fb83030682063c37882dd0365)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x60c0e285450c8e249438ac1c111c5191e32388dd0ef606c440f46478382148c351834f069a1d0c3d7855308aa21bc06088d08a8b24a40e088ea891b0d2c1a6843a838b0b442208183126e00d449985230d460d241a7834d11e21e843c581c520a219ac29f80f1091e24820e2c0b9110d060e3b68183038a496448841c5863e473c0c180350a8a123428f8497124a0714471448d863e473c2a28b2f0c7600d41a4834f091a1e1c82f83d70ade0704304849311c51516482891511ae07162a581c487af2374829890883070c7c2a2803506920d3c1a683f70eda468c59791cf0bce18ec0c184970e2a191c49283d712291db637686df11e115f62908349069a15f495284088afb0d241a787730f1615f238ac3f7092e00d41a4834f069a24cc49083d7891a11541eb878c8c8f191c2ce8349069615bc4618f6e8883110419487150881124e1a5834d09251c5601a885b06960d3430686cf0fe21c0c249c44f08751106168885510c2070442043c786960d3421e42d18882210424983c705a221843528b49161a0b7409581330cc620f419582b705ce250a168c44110820cbc24983c70e2a04ac099883d05a2286c42f86a3161a198c15b82e70dce461238ac4411082124c58d86a310be1b8c65746af8dbe32ba249c4411082110401a885b0a3e124c4274441878e110459f85b7a0e621ba2bbc13702760d5224bc0350f022464293890a88830f1c3b68349069e0d2c2db87150aee125c220890f0d5e19ac04d8793097a1e443b887a68f2704cc45188c48d5f03c427b86a50ef624da220c7150f020d241a7904524aa11040788a03091e1abc3c344978aee1db41e387150f0216dc0a88349069a2474424904524aa110404d8a030d5e1dbc24b46af869e0d2c1a6878f0e861abc25e45778eda0f1c38a85770f03147c29089048aef0f1c3b685b702a215dc3c388eb06920d3c92a80f1091e2c522bbc7150b6e0d3c1a5834d0f1e1d0c25e87810aee23423c0d04511d515de2bb925511d515de04d80f114061abc22084470aee2472357c34906961aba38ac5b7006a0d241a7834b069a24bc48c890b208a49542208527140603c424787870f1e1d0c25e86af989206a40368b6e8b6f1a8c2db9025160614745868b1b0cc604ac099886f003e21a22dbc6af0d460d241a7834d0f022bec38a874306221e1c3ee8793091e16dc07888a9033e026c585479382a222b490c88488f0300d43c0476d878e150c017905301764094822876c8f0324642db88b08edb1c544754761818a10f238ac8d7114216de3518349069e0d342948643151113de1a4834f069a147c59143c7806a0f1c41287f909ee1484291881524b220aa27bc035104a0d2c1a784f70cc612ec38087b30b6e154a27bc4f710561d8441786df0e291d8635287610dda20323b0c31f06920d3c1a68b2f239e18ec544881a8e2b1c54197880c8e2b468c2f3831f0a8a0d241a5834d0dae18242db843b0efa1dc40d28407017620522dbc035089e209227bc4f710121a8c1a7834b0b6e04cc25e44f789ee20bc406831123dd16de1a7834d0f2513de01a882506960d34306844f0e2a10ea1e3c1b1078d125e22a84088927148c94d885e878f0f1c01a885b1232124c499812f11c60c44197803510e6242c24b892f0dc60d0224bc6a316ad124e352853f006a04bc58d88e320a202ec485852d125e00d494d88e288830c7c2a28883034e011c24e83810b3e21421e3c76115161e443c483c7006a0d240d8893310b6238c49792550dc603c4597863b09250f1e545812f006a2d240d8852710b624bc92c890a806b13dc22083c70f02125c01a889b0b6e218429c919915e20c4404d80f10aee21cc488457786920d3c1a685768b6f110424b8795006911061e387810eda226c22084f709ba240c4838846878f0f1c27bc5b7006a1e0449589d5125213e4304849711360d3c1a5834d12721df421d43c78f0222ec45a84f7078e04bc41743c7806a1e0445d88b509ee04cc463832b0256226c295876d05a2461492582e7126e0f1c15b44f7913614ac01a8349069e0d2c25e8b1b0f221a8c3c4893709ee123245ac89b0a5600d423c8349069e0d2c4ea891f0cc612ec58687910d461e24551882b091e491407d88b49177226c220888f89ba09ba3cac4f90f2a247a3b6c6f10069125e01a86f1092d0f1e3518663161900d6588880d111e00d42db88dd15fa23c4352889b0882232c26e8349069e0d2c1a6856111761bdc5a48b050eda0f1a45dc89b0a4e14ac29488d110822564475488f88821134465403595fa23c42db88dd0d4a2c44406889b0882232c26e86eb11d614a45968b49161a2c84450812b0cc622ec01a888e878f04ac0998787078e22ec247807505aa30b23cac6090cc61e52582c34f069a1a943a14aad955a23aa44dc89b0f0223c42ac88d691371e0444d8b05164a21845ad8ac1105d2d6e22089030b6e24ac272929b126e1a8c298812f16352c962a491c48f2b0d3c1a5834d08761e5425d4b0d869e0d2c5924b058f0224844ea891d0d461ba42a490e70886157429a8b051209226e3c086f10622241c8e6889a8f031e042208b0d11951e06378856108861e025abc52d16351e061a5834d0f012d3e38187f124652d263528b1a96871bbc41a45778a4e10242bb848e961b0d2c1a6844d0f012bf637088eb0d46) (ReplayFast.packedGroup 6 0x3baa102cd170b3208123d1c22f045a01142c947a180d241da3cac5e10f2702541fa479189ce22aa3c6d30120fa1d5a2fcc5f916b91e2e28090068bf348445f545f38bf217cc2c146fb8df60092107c20f03ed1e1e341868b05111e060028c348ee7164c04c476d8ba617542c147459eb239540b18d448e2b432c523849e8df7164c8874639a0fa1ce481f447188e218e2360c01d08e646c22d5c13d0b551ae63438b2e8cdf11ac29d8a6e8cdb1a8c2f683f90c8f22ac3ee87e50eea101e1f49265080d18de0128bf90d1601fa2dbc451215d16ae09c802480ff009403f92628adf08a4116859523550a6616182988acf235474b415582aa382a2a8c60d0bc5153e22c836b07c1151618e91ce8a871b04211452b8dbe1b0447485ab0fb619cc98444f78cda1f6a276c63701da11da12ed03d04b9125e2b691068927093c86a448d86b61022207c2dd20d10f1e1e3840e841f083c6d2444181de009201ac0350f45103e01a8566878f00d437d438f81ea03dc55843518a52190c35c434f87be171c5c6434da30e41ec3f0434b8dce47fa1a4c31124050ab619786e7246d0966818822906a209643d24249865e210a110c6e712d9052e15680eb00de052a0d3c6630c761a720d1c2d925cd02b60439086806b02b40d78034830719e43378582806b00d44718035030624640d18035034e24cc35280ad069e0d34298871b0fe64824460887f038b0c3c8fe41a3a53624ba0c1c0ad006a07140568035044222c407d852b034e24cc0c18643125e1bb40d14221806a0b7418690d7112d07160d68824834f00d447186e7034702b401a81ad12da20920c1c349069e2c1479040ad806a068c42d8183069e0d340e28919034e24bc35185290442249426e84df11fe20943a187dd049224cc59083f9118222c416a8251062e043491f8187031a323c09b80ad00fd092601a81a310b6071448c81830442249426f82491049088601a81a304421c544994221834600d40e28919034e24bc2948ac6834f068c01a885b24b200d40d181c51232216c0c181a7124a137c4128221126609263bd88e2844300d40d181c51232060c0d3892509be209424b885b069e0d34352871b0fe61b2c5aa86631182225c16a904524aa0ae450141a7834600d448581a70dbe2c5c49941a7838a125c0d180351216246442d81a7160a24cc1248335112d069e8d185e7165e18ec1a4834f069a1dbc3c3840f092a026c07881a6838b071401a81a310b602e443f41c5806a068c42d853f20a2238a0d1c1a30a9e060a0d1c1a3038a124c3be822110c221040d1832f069e0d3437b86a31086217a110c6a514d907160d186090c1a218441b8841038a217c351844f03460d3c1a686f70efa0f1c06290e5106507160d188410dc647aa0d1c2210d4a13b40d181c5123a147c536877d0696243c82988ea8697111c306848c838b13b40c181c50696235c274880c869747dc18f86ed239a2004274887a838b13b40c19255208a0e3c0e28a030dda0b7403d923106950e3e822925523ee280c03d813d03160b74437422189da068c0c184f70442248427484e709b620bc481892b071e1db41a5438f871e0b4692a8a03208908860c181a309da13dc22082d10dbe15bc8d185c304410b4616881c484430c7c36f856f0442176c47244418dbe0d2a168c2d108810d2e8d18349069641145c88f7889ef24dc48e84db0a8913b60d1818309da150c49b855109ee20aa2a8c4e30a89150e18f81c3253623c2276c4790346060c2a1929b162a138c276831f215a194494d853f208a16dc46e8cc50aa116de81491e311f5154658b88d08a87191c27bcb3f11d5110622084e909c624840e08914888320bc40d81c109b6207a1ebd0c309290b460e2877b1256136c49041a38306068c16883d709ee136c27185230aa2150c22088488a8716dc46b44f789c6148c40a855108810f5e16884db09c6414c05d88d724d62032168c3d70aa213da0e2c8dd09b6235a0d1c1c50a461a8c1a7834d05a2068c5f583050c76487c35a42d1838a060c2a182d08afb04343e9923f06aa04f403d81848a87139c291855104de021c2a1857d021a1f4c91f8185027a0d522bec5230d460d3c1a687430fba0fe445045438d460d3c1a690530a861d0c1a4834d0ede1f741fc92151151150e16b92ea85a3148c351818306920d3c1a6855111ae1d0c3b79053242a24120e2c1b105a2071440a84f78a4611063518349069a2be41a7834d0e850b460e2844710290716829880c830711040c182d109ee06c40e2854306360c4443745438a460d341a786a50e861ebc2a986f9033e02e42238874838b1a9407885430afa071446b457d821e20322a1c0f10a461a941a7834d20a61d0c0e287af0e8a212227bc54303060b44220857d0ee61a9492a80f1036213dc94d881a8ee7150c1688647836220aa2bec8eb05a2110432388d10a420c7c1a4834d08aa15f42a988d70f621dc448d84068c8f0fdc556454383060b442208543021e03c43528349069e0d3427b891d11ae414c8228781120a026c32345438d4a0d241a7834d24aa23ac578866b0a3a150c04d890f0c8f1d0c3b787a685a311040c1803510fe00d447186a501824b0c05c921305a1123e178809885a300d41a4834f069a246424b8b22838b0d3c1a685291da60d241a78529091d060e22082d1006a)) (q (ReplayFast.packedGroup 6 0x1b1a424c547168d1b1e0e08964890708c40e384830d8e0c3c378883b038a47fc424826e904f209c4b748498de20d04191860d12e625bc13587030fe2263436848278c1a49043f687df11a91f8e184830b127d1b1e24182310d8e071a3a0c84311dd1b1e4ad86f10d8e180c3a0832d077a0d0c15f82d312be254c3a4c02112a91d0642186c90c3223ba363c6c712a1120e11881c70906178e41386f123fe25e2241c231038e256c4b2883b04de275427c8549123e491c14e86030c1247148f4812312c61a8c29690e70886210c24185e30e921d044af4749935a1034877826a8e83119454c45e3832e257c1c28e1c890725244a3826b08ca0fa45834231838e08c44ab447d87d2183458e4231a41a178c4c789410a5a17b4185823113ca2662118c5e3241a2504185898f0bda14b435185490dca15fc8de899107d211243f5845f04de0d6c910876f0ef21dd43a1872b0fca119435989930906190c23e8675238206644be8849046246922f1c98f132e1b844cc83290a6e48344a083e9089218342f180c5035225ac41686eb0b5e47042a2897d024605244c880fb1bdd123629383e9088a1232135c3e9088a1d020e3c99512c20c3c4d48975065a08548348829057e252c29791d5136a17b41858ad1004e1f8c3f287490eea103404d8197209a09dc1148983038e09ac3d249ab881a1dd43f28b9893431b9c485498d92d219944b949778a66128a4acc5f5045924de49b8392834b0d540d246c78dde47aa32ec31d0d8e197484a43bb9efa3f341dd8d629273421c84492c4926f233449449339f0e3e5425a8e5a925f4b6c305898c925725044c880fb12f924a62e1907d0489229e18488a6851b217c17b828c924b063c18d83d892431b94936491d8cea23ca465c8cb2465243e10d802492170c448e64841862247b21d8c84107610e3e1c789e701f22822482c30f2405240e18791ee86bb1cfc09240e381c60d7247dc4651271238e62887ae90532414485435f862247f212ec25d06be06c44c744a78ae20c04487435f86be09740d888fb065a1f1c16c890b12b50d7e481825d91f6097441488fb04ba06c41af84a71772183c48c895686bf070412ec1b104ba0d7c25391f712ad0d7e47d832d059209760d8825d094e26644ab899725860d7c4c8425d91f60cb40d8825d0f8e0b64485896512c6254c1848707950a2db212ec1af0a9a238c4a6832908aa17b41da8027061e068c8fe893f04ba0c24383491b94ea1eba48cc31b017240c42fe89158636085405c884685db085417642598662063c18d8215017215c41768259033e001402280c90e7e268208cc119020e244606380c9004909ae126826a84b30cc40c7831b042a02e412c8410921f0b3c1ff490b842a2382484c311264e43841aa4905817209da383c0c50e0d23ee46381c111f5240e0d881af128923ee47d81b112dd23ee47d81b112f123ee0d881af127a23ec8fb895091ff48cc8eb865a91f706c44a881b112ee06bc49e92c312e20d7e2f684550d4a14841f492330fda1dc43ef835e91e314844fe48eb835e24fa472c1af1299238e0d7894e91c30c4405c82ed257a19aa32fc65f0949235e46b8f0e91bb171408b48d783e23d1a442d2fb01a9210e2f6896290830bbc6404679908621021c8c679072121860c89298909b05fc42648578b4223823c0c62d10c10a0614087808a871b7c2a1480f86d6215a156c4df110904c61938130853b0c341564277a0d208541968cd1061e09da000c3a1000104c6098829c8faf14cc3eb43ff862a0ffa1afd221101e430208dc0b902350d761af835d078d235649e8ad112ed234607b8aa491970c2c81c48c7836225aa462c5ed14c1230e34584d491831a2c8a548bb8d16134a42ac8551dea07cc6a24855841221523fec7fd181522d69828002916300f41c048ad9a2e2c3c11548a9834a43f20aac1551ca9176e2ed85b90c290a362ce828c8d7b1af42f891b084ef09dc114467f827e19fa2c3c46b0b0d228e0b08e6891431654892489b89fe445a44bcc61166e0f92443c2f701de164a0dcc1b91e891ece89787b28bdf152c2f748839e8e07d4775442f885e4c7243fc21701311e8e35d87a2900300f401c84a08f67200430b479980c6019c8fc4591845e211c2fe44c98c423f42107c7b304121e62101c50109fe300a0fdc18d093a0f8a0f5c59103d6080a0fbc1f7041e35140fd8ef482df13246a2816f1eb121ee10a830f14ca4132396c72d17310d8e2b4836290eb0b4c345902117f521be878911c90d321dc430c6210c563f6239fc1910e7d217e8d6822c908b1954422416f82de382a42dc5230a4226aa3ccc1f11a5516460f58d2c84bb0cb418790e50f32097481e903b1992164212ec32d042a32cc872801704b90e461c8806309a921560f88d34909f34b40f88d3c909314043c59201099d211e11785a10451210e59b85bf022e455a420cdad0d1216fc95984d4907b0f141dc8d48906f2ae455b835b156920ce1ef803d07c908c61bc85a30461111e23584cf00e2445221ec3e9088e10f2417c46b0a7a0c74328873d215a1d8c8d4482b8a4a147c4f9482589a6133c09e911e903f3fd4116481b807a1f6240acfdb0c3a3f8a406c1911925202601e8047030917362e685f28df71bec05880249003086411743d98d5208541ec47f9a0fa3c323d9cd3b03e6) (ReplayFast.packedGroup 6 0x2ac04c499388b61d1c06d80dd019202da2bbc0c90aed263e6348088925f172426a475598260912309d00d0c25083667f820d1c99182e2f6840c884f4b6c497860b084e1d524c6c6df133925be84287d492cf0eac7d641579ade341425c8d5682ab05540ab495ba1c62f124aac60d15bd243e4878cb2928f39a425c8fa09237416448d8244925324a431086251fd124a67f9862b1fd5246e120903d2076170c17f4913842a0c545a048e38dda0d0a082c105033d1f3e2b685690d011ac60d881af129119c604086d88b6f23b40c545b181b2281406e4571835e27d2274c0810049138e857826e82db02f411641118362264a086c10d14c606bc4e7905314ce05b43bd8a6b0652044405c85b30ae1044650a810d82da138c186829d035e043458181c513c2274481a82ef0a2a276408889db034f2d5433281330ce104460868b03035e138c186903505de14544ec82db0cae0bc414e89e1065213a43e7852311c6275c63285ed022209bc27385b706b61ebc3d88f890fd21f7c1b186cb0d6243dc0d341118fa60a7458189e105b6021c32281110b6215c62b880d491c7043458181af09c60c3481a82ef0a2a276414e89e1017a178c1378457123642ba2f1c087040d04360d789b909c60a743e782db021a15f42f1864504de288451384e10a46115c2a988e3142d1f3e27484e3053a0b6c54f81af13be1f3c59f8b030afa178c5478a95152e29cc22a8b5511e21fca274c2cb09c706bc4e98b03143105b60b681b112cd05b646381b102da09744b789730a4211540d7829d127a25e45a284e30aa61ebc1af87e909d105b60d881af20a624f20aac15502da05846f744178fa2367c63041579a1a35140ab8cfa83ef105c8cd81f689d32d544b444e39226138c2748a90922725c426d897291f7085c8874671a37212fa236c67108d9184601f803901a900462a58bb90cea184422380108e5b152c5dc86750f961cb247cc2ff048523be29d8b3891ab0c445e54441810206042204849a29a4472421c3330cee0b5441ec13723e1209e3ce8826906b003c005814e8f3b1e7441e83ba8f3b0ecc1df83c11a9901a6034879d0c9520c66b192cd075a3552413d3031ac1011e023837c8fff34740ba8ed08cc31ffc5e88660903335cc0ba8fe88ec300345f14747810601f40124467816a2e020d5c46723aa1d848fb874703551af6005811e812f146c35e809688cf06ac0a8846718411d8e09d81370be906ae3b081ab103202f42fd8763106a1a443278827045a20be8c681d501020632413c761035620d437689948357071c16581aa904b15a481d8bae873f0e7c137465d80de062a29ec53d0cb9119e8fb8760878f119c1e347e3a5f61f8a402c929210d1f8e06186ff17fd1ef606392828f0b095c08191f4888b281c2228a00876344046cf80d4867f0b64189833f0ca60ec23b3c76702e6057468547679a86056c7284761947e47545114747835a2772389c1870316040c089807b004a086c389474185aa44f239ec2d503151cde22d8b728e67116c1b5927e8e5b3314412471382061bfc05b910e8e0f114c48946b3a2920af22f8c2ef0aef0bdc12a89ee8a8b08544024307859a178a0d5cad503560c1c57281c70e0e0c241858aa913ee2c0c51f452b8bda2792183c1ab038e28fc53d860d065215dc10a91f713ee14bc18e92410fda1fc43e1852b15c217c41838adb0a7a1cf432e882f0206044c9038229015218dc2a245f1842a0c7432982db0fa62f7c2d89031108e179c2f881830d3a173c54145b1815217d42d5807b03150c1e3a38727157a2aa485d8307049e46fc07d91e68a572af42d88adb0a562af455490bb004116c61f486a508ca474c66645778ae220b2136c2d504d915c6062847c84db15dc0c541ab838e2b9c51f85b115ca14b42f683e90892009c53d8215066a20144fb830b0ae22af438986b3057e0b6c55481ab04da03142798bb915c21cb45de426d99660354037809b081a061441887788357093c1928335042a23e41208609018a26943be87850e8e1cdc13681ab177a2b6c0958a4515c11c4e55e8335042a01ec040808719662b3431c80c5018e1ccc57086750b561352359cae50bda009c53d8215100a27dc185852d07d211242b886b306ae1d043b0809b081a1de439587128ec31e6c06e80d5009211845ca85bf07c51d0619a86a911f23184308860f0b361ef4397c97f03191ace55e872f0b4216542cf8c6100561e6c1f184608ae311241f485ed0a5a19dc16a857105722aa4359921915b61f743f2876720be1dd4570840d01361d040438acd08c20e143b080d88e83035406388208e5f0cd457285fd0c1e0d945dc80c50192031c5708821177a2b6c47d872e8e2731c40cc45b1947e2b9c1188a7a839b0c7410a822b20620cd43548be9039a1c4c308860f0b62141c32646b38cee0fa429686a30c861acc3ee874324d2118c570854b027e134a36cc07b0049178e1288db88a87467c6cf818c8a57262416d8087203d08c619a86df0461120e2298bf4820304040888024846314ac27f925f0db2183c2a141c78bc6120c11881c70e8221244ad920d0fc51d062f181c7090608c43a0920d10921f8e37891ff104d1d0642488430e820cb437883bd2382242c4b187e30a3a27923a0c8490c061b2430c86f10e811b1e185884a8bc7120c11881c70bc6))) (q (q (ReplayFast.packedGroup 6 0x1ec37f401b835e006a1ffc5110a06211497743c788d20f1a1f5c6850f150b3606a822d01020752118c2cd07fd040e60b80d48037006c03f8103021b2c0c16e87c705e22382081c3eb00360884290810d0462040c4ef848b13c10fde274882087d701fc00d82dd04420434118810313be27844eb8523061202f46d5825f8bce2792086c10d046301fc207801a82070b2c00dc103003601fc8fb854520e62d2c28e810d14ee115453e866d14f1006e4e981032596006c03f83e907d61154290854d046227e435185ed24321f743f287e720be1d0c3ba87830cb6154c04d825f018a10fc21e8609095a2ee44fa43eb80fe278c00d89d305b61aa410a833509c60ffc5f48911182e32ec0c541cd8d520cd42718be9039a24442f385f70be2009c813401b93f60ca435281032596148403f854d1352006c3f683e908fa1dc437b80c513a6085412f809b0f4e23fc23d85e70bda27cc29e89f886e702a410a84e30fa617d42d5807b1d3e1ca212fc0d50e1a0362081c10300fe03044e9410386e60fdc03f80c10206148c05e83d90bc60fac1378309089e112c4f9840b0ae224dc27083850aa61ec43ef86b70d6a179c315863b045a3eb412f913686e70fdc03f80c10206148c4d489fb089e006c30687ed0fe61f7c3c1807f0182148c05e85e304de138485789f513e611ac337853b07d60c2442586b50bce18ec116825f06e6127a088c25d0221139e293870684b3151412c402f805e1612271c0b51225136e18890d6890f0c3c4a1433f90b6071a0fbc10d14d102c605888fa83870644360414d88ba236a081c1af0a9a06f44fc807f0bf602f418e903113a501fe081814d03ee021c03f81c3167e06bc4e189cb0bda136c11089cc83ef040c0a6860300fe070c59f854d089e11840fb81af1386272c2f686e71fc507de0a6807f03862cfc08181f701c606bc4dd89c3139a122c4e541f78a4a14844e14103835e01fc0e18b3f05ba038c4dd814d13960c242278103139a070437389c7067e09bc1b58087090e116c1f0807303ed040e03f81c3167e0b7407189bb029a272c18489d90a7648cc30687ed0fe6212c3ef87830bce1ad4564863b0e6e097c4e084e1138e406408189b9133a24442d5871289b70ca423e88ff018a219222bc0d1182d09b60c5806f213d044e0c6818b0226040c4888cba83bb109c13741c3838601fc0ee831105ba435c50f41dd838606bc4e241c384da115c0e1807f05ba0c4486b81dd20a6287428f8a2509170c24295445784da077403f905303861dec28f8a6114a2231435183f908aa191a0e1c07f06220b740e1426d835e01fc27181c109b6122c16e89cb04da271c45581b308ae03c432289c089c7136c24581af139a272c54283f889b701fc5af832d035e26e2245c0e3035e26ea241cf2d1eaa122c70244518b6e0632203c0870b6e1912136c4db07f21f743f482210905077603f884100fe49548228a0300f6038c18882dd0dda435c47a81e103ed0536165807f994a138c0a68585147628e403f8a4101c628a41fc87e50eea1f7435185210bda115420388aa829b01fc52084e3147214840718a29194a17b422a92190fca1f9c3ba87830aa6276c087875b214d01fe2718a390a4232945779255250a411451d80f101fe026c0538a0308a201ec137826d07d201fc51d8a3d13b6053436a84650f5e290c3578742815b1d5c980874100ca1ff40ee80ac80ff17e403f44518a4211441ad84e70e4a1dc43c489348bf3495407f928517f218dc35c4585821e2d748538043014e17e42d58aae8897112c3c844e3994a02fc37c80ff017621cc174802f1476496452080e314520fe43f3878309c61614488844f194a00bc53c879104de329405d85e289c7110c22d84e28b0b443c36c80d68afb062c07281268aa30ca42a844bf826e1e12243c0870e65120e9198a0e881711ac396401b803626a21f6c09b09190fae0d789e286eb043c29f87cd0942195497a433f8a4613842c289ad0aa50c1e51c85ed14810b867378fd509663eaa12fc11306ea12920d9c4db090d05364ed8ac881c7038c292851f0a4205340d988bf0d3106ce0d88945168a269a0a6c1b301c614748128a0d067e20aa07ec99d1325038e0d8865312ae194c34c8b451476053434c923f01362d1432988bf04be21ac51c83070afa28cc51e89db0266119435184550bda154c47887510f5e1ec43f383ed07d6405c3c7877116da43045de84bf097a120c20582e10c7a03f4333805901c50536329814d1481194e14e81b10ca6255c34c8b450ca628ec34c8653148615f418386d59466069c51e4699994a194e186825f05b2070e86b810c829b214464b88510dc60c640d7854d1842194c38c81c30dbe32840a6898d05b613fc4f98891259627ac4fa84550266136c2a987af0f1e12fc331869922221b52371c25f0dc647ac086485183620cfc4f788bf24b62d144cc825d1322214408881a7130d27be2a6833f22710c9e193847c93cf2b8c0998abe918b231452849db9476136c51e49d98a4614944e549d1808648424e7c79b0ebe16fc1f249ad8c7634fa497c79b125e1d7a2bbcd8303e63c9a1ecc6a9066a2fa418a80bd0aee33441ec4577862a085405e899d122608bc42385770049214632988510632094416782870b420b3c128865306322f124d4d23313f5267610d80c707e2) (ReplayFast.packedGroup 6 0x2fc574805915c604fc232855915b904fe00d805915c62b9405f8ae90a9248ac56b80d7159e09ac3bf8701070a12f4089c57f13cd02fe00d80d7159e113402c8ae3070a2b943068329017e198c3328abf05aa2d3c1358ad708ba29f40ca8fa0817f1b443f787f10e021c0c0d984ba80b3006c57280590a8e157406b8acf24562b5c0898add06b602fc4cb84eb070e3e3a05fc01b15ca151c9158ad700b215841f4855d0a02110c06b8acf02262b741e389f914fa0fac05f809b091a1dbc3bc905f0e5610ec8df8383155613443e9813d0bea290205fc01b00b22b942b080d7159e151c9158ad702262b742ae850114fa0fac281844306b60f1c4fc852f027e1df43b892210bce290405f80d106e502fe27089ff042a035460b82cd082202fc81d413f87d2269421d80c507060354268808100f604fc09c890f091e16aa1f5c01b15ca1824306881315d10dce00d8ae50a8e2b3c2f38a4109c208b431c8d17099e13c4213405980362b942a380592456044c56e86e515d22b5c06b8acf08a60fa491985510fda031406c877107d9016600d811315ba2b942a3922b15ae035c567844307d20dcc5748a4114fa085491985510fda1fcc062877100b2139c246878d0bce026c1f3c4e10205044e53e801b15ca151c91583c713f2181c221922d0dca2ba4520860d15ae0fa406b821524661fc4381843b070647e445e867d0d061a2c9889287035a22b44cb82e502f6044a1e3c01b0a3e2b921b9c01b0dca2b9206bc01b15ca035c29c84aa85ff151c57940d793f2035c0d6899681af006c57284ab0a662b7429a8ad70a3a021c22f82ff15c611241f48a4109fa035c23d840d0812179c1ac8373078e0f9c1318481016a02a47e985ab07d511ee00d80d715ca117c255853913f214cc56e82ff15c6290404387790e5646fc53e8aab0fa6138c1fe43738036035c27e8ae50956147429a853913f214cc56e82ff15c6290456b83e908920f1c23d847f08121de439591bf033229f4555830506e640c206bc01b15ca117c255853515ae0fa42248561010e026c06b80c50aa2137227ec01b15ca117c2b086a509b90f1e00d8ae508be12ac29a853913f214cc56e82ff15c6290456b808709fa1cac53e80dd01360dcc8df8aaa85ff006c572845f0ac20f1c26e424785fe091a26ec6e515d112ae00d8ae508be440c571855b0a922ba41e3c60d248212ac3f9438780362b9429a853323020e748c38c59045a290204ec595219901664cb801b0d4a2b7456787770ea6239c57284dd0886117456b852706b612341f4860d244210ec4d285eb148217a402c8387011648344fc809d078e1c6a26ec01b15ca2b3c56e84eb09ba2b8c88185350a722b5c4fc835b08a603dc7bd907b1c3d13763cb812f09b912ae39a84ab0a46021c292812b0e7a279a292c01b010e2b9422f8aed24cd148e00d8ae50a43265c0d689f90a3f483452044fb8d561ab42c144e98dca13a427b41118a6e044227bc3351af913a627b926089c30b946d344dd88ca137449144db8a722d8a256c6e90ac1122e00d8a7a81bf14c435180de835f04cc80b874b035d11a67c78c591fed04ee16a845d097e181c2078509027623ba22ad197072a448c96081848897034c8c1443f8a62279221ec06d22d9107629a889287fb244406d40df81f611941fc87dd0fce1d0c38280df237d0fee1b58b850d76127a05fc5ef07a619fa057c10f17d649ac5ae89d1017e06148b080af0b550eee413879d07f60eec1db8f8687f70f0c97040ff81fe04e40c243d794ca36aa1a8ce7b0352377a19fd12b094a142420e855a8043008455f41b1959e137456e41af977a46bc14d419585720e52088c6eb11d1038e2f68a4a81bf14a432183fb07fa0f5c1a8407f8bda28e2028cdb52559006e0d781110036065419f90bd00fe10fc02880df01c501fe0d8893b00fe253c18490bd00a2148c12f844e867f112c0cac43d0362006c02880c112ad00861608020822304440ca801b067d0656088819523aa006c85e41958896044621e811100360652227c0bd20990d2e18d903080ff0d2c03f844b8a9a006c610434b80a2006c03f80c10362255a0cac1b1132d01fe03f834b00a2414c00d8194887f06c4475407f8362241421e807f035e24f221ed05300a10dd6880919f03410d264398c20867f06c4472428185ce4bf213bce3503ea38fa12ec92b11a203e607a80f913e509668918395049301b406a41b389f610ea0d3c37524d5044692c805081bf02f413b405180a2044406f89a101be006c08880510dce47fc0ca40df8222006c0288349035e42f2028c111003609740d880510d6225cc414895e80a306cc08881b10036092418881a71216136c8fe868b05b220a43018259130a25ec06f805084b30afc0d8801b12ca06c43a441a7834e006c0d88950834f092408881b10036071496181a6849306bc00d81b103660cfc088894d129e251449e848b034624fa0d9c111049204448ea8111003606c40d982592536069e4bc8969034e25c212cc01b036209744b941b3a53e044612c801b036215346108111087a0cd44ab818f0036085405c831b05da06cc0cf828112f906ce00d91f70366265a12cc1b1003615346108999087a255c00d811103624b0c12c8987034e264221ec01b118d06ce00d80b906364b0c0cf899101e206ca207c1870316)) (q (ReplayFast.packedGroup 6 0x4704280889d04861f143814267865a0d0417483bd0686419c00081230a6648b441d8937229e158422e8825008e4c3c349845703b909860ad8cf6842712b406888788377048c4454001a33a00020ccc4fb0f7502362448087006b04c406d400186be0714000901105a600d4014867d065a0cec1da84170562062c043933104de17442928e4d1e7612cc7a740358ace0cb415f833b05d20ee418290690f8e14dc0008663202219ec33b867d0a8613c40ca83290d961fb403b87df07f21a8c0dd8727035614c475a8b9904c2099c132863f0c8217ac1718199133a1764046809b0426178c292847b006a09bc1cc86ff071237c22b3c2bf20d20cb43e390110b6e0b1c1344537835647f4187848088e303f405e800f10f50ec629b81aa86af159c0f488ce80030b4c000431385560222000c00121ae0ba48e580c506620b9c15b812b05660d0c378800120d222240ca42b3a02a48ca000c00106850796238825b028d000619887c721ae0b9c18782b5056e08f4000899d0de207941da4269835a0f1a0f2c899107a19c406a40018de207941dc90d706260c3c30185eb00aa404419882e7056a08f41d882b7000218a40fe820b1dad00061ab87c70d1e00047508f63076a13c40bd82690565000658981fd1d5e3b74768858f02ee12140e380010dea3aec84c819a8c533d6c1008ea087730cc48f941e5846e07921d6c3310d650e8e0b3815b1bdd097667d81531a1903e612e80f913c50e861d08e0d1c360ee470c43a18746388c1d08e1287470eb41d1462386f23164438461f8c52205430f86231ffd0e8e1d18e1082c73b1c2ae416182c219b471b81631a2119b60b2817919f9058671e8e9d02c23462293c5271cc23ce40b08d568a4f149c72381631a71149e0b281791a010a66260851f0a560a6429e44dd85321532233c57f0cda149a146c0f709b906ce35286a30365072e18a846703960a34114472d8a5a1b7a2d6c5ad17311cae2a8920903611226043845f01b9044e7248d3b02c63d12078cd210c7603c41458d191a22122408945e18bc210b21d4c3c30752359a394c00325e24a9c69543c3875e0f041df83a71ab10f061e183c112cd0ebe41892cd078a0ebc7d14725835a274a38dcb1921a223ca20ec45d0839035e06b844913e11c6636a87138e2605dc0ae8e748e273d4c0af8e508e1b17b453b47078a0245f2382d2230fed1c0e44692c88e0343fc4be46f793463d02376c4b1096639f2229c45304dd1b8e0d689f08dbf17b44d546dda11a38c400b800b0316061416d81268db3168c5154629a00a40043148fe48dab183453f46d3a45206aa368c50322bd16463c5910287e714d4845922a866f04dc19b4217842e02a404c83f30b211b1e03d808101a603443b986708d831bac8e746b98bea228235bc4f1032a16dc292876909190c3618686d28d63482429e46af9f8218ac7dc46ab8d1e4bb2248d337038d103662c881e87931b740e34131819a114203bc9bf00ee24ec560840c80ef103403b8547137e1bc48e0922d168e14d44e289cb1386180c2f68ff709d620ec4e040778922273420689bf138e20ec4e084e500ee1744098876b081a20ec4e086f10ac2110c1e44131881a1bc43a586ab137604c48d089bc8d570c3416c90d7137112464df81c1138e10343728549137e157c4ea91c5053a270c4e589c5092226ea34ccc130cba1d7a342c0e314a916763068ed8850f1674143467f8ad232fa309d0810c2519b62b88551053207da333c039006e19aa32dd0690c3217ec7a54303862a0c0c401886d016a11021d2c3a51e5d19561b190f68ca71e0443486270c5e3fea323c5ed0709190e74781f31a3511061738c3887d705fc220413f867e0fac363813e84ab095416d929c8c7b01ec0f1463787b600f41bf45638a92158c2ad401b8036486a222c01b088917ee00d920a8357006c0d541c78036071a2fcc01b22a517de00d8ac28be3006c85d45ef80362b122f5c01b149d17a600d8da88143006c05045b7803625822c2c01b144515fe00d89748ae3006c54d45538036284227ac01b09e9154600d8a708a9b006c4f6453d80362af2297c01b135d14ae00d8ada8a4f006c54945258036295a291c01b15c1148600d89948a3f006c57244fd80362b52278c01b145d139e00d898289bb006c55944c180362aa225ec01b136112ee00d898a895f006c4db44ab8036252a247c01b1369123600d8a348903006c52e447f803628fa23dc01b14a5103600d89c88813006c4fb43ed8036284a1f5c01b14010f1e00d89e8870f006c505438580362a321b9c01b13b90cfe00d8af484d7006c57341b380362bfa0d8c01b1539065600d8a5e827f006c57b413b8a661fdc37f833e8227099c0b8898081af006c0d681c6817f3fc47c783a31f69016610a928d2061008600d8ae500b22b8c06b80bf036214cc56784e5132e453c57483290c1a044c2848b01155604fc53e899d0276008209fc01b15ca06c42998acf09ca265c8a78ae90d4a2b5c0d383e904d627e43be87030a5e1fc437b84af0da102fe00d8ae5017e1482089c01b00b22b8c06b8acf15ca48ac56b8b4f04d502fe00d805915c6035c567838515ca02fc574854924562b5c09f819504d61dfc38081130981065600d8ae50c12498453e413f80362b9405f8ae90a92198c09f8609215229f209fc01b15ca) (q (ReplayFast.packedGroup 6 0xc7422e845f07b2038413783b105964174361855d0a1202fc189817f071e085411180850daa29dc53c835b1e6607f4758438f8832105c0d583b105960c7482e85af08950c4e03d8081030e221c23840bf8356105c20c83b105960c74361905d0dc20344070845d038e0c4c1c780bf03921a4c21881b5048902fe0d5841708ba071c20c82cb063a109c22f83d904de483405f438f862606ac20b845d038e10641d882cb063a1b0c21386e108be0f6406880e104de483441684310d2602fe2d780be862706ac20b841908be0c4a05fc3a1071e139405f431380c60c4a218c6190e31109e0d5841708321b8418e845d08be0f6406980e10762109c25284a1037e161c35d85110d8e40c411681c7202618641a2871887b300f41ec4427a0ba157439d899e88330c740d586c1083206ac20b845d241a0c740c684270b5e15f40dd418d831a222c0e344198356106490b40e981d203b413e441983560c743608418884f0114218861088330ec40d5841708be0c7422e8623241a09fc2a3826f0b5e1a4c2138395232e1154142ce9905090b2e37581aa84ff06ac1d8892c84fb0614142411f88320fd404a80d481c306ac20b845f08ba48341d8831d0012238c98582f1115a11c413e80b505964c2c19580090dde09bc0e3855d0a8e052443c827f023e005c1ca80e088eb11d40ba815f1a1511d673a815b1ad509f618e841703560024471930b05e211c41cc822901aa09f43b08a4688e3034c1a2822888c7003c00b808888a317d448880d8889b3d743138f46812f33441d8831d0d4e0074237809687cb0f940bc88a2888b04bc02e443f803a005c0654431816a1c743b0442988a203721ddc901035506de1dd81b6882f495c0d544079cd2189c73a43eb8c5e18947a543e59ac2059468143d98fb21b641be43d78a2211cc43f8024878700ec03391230a8e0f0c18a808924561f4c01286eb042d0f0e1cb856922650f06378807e877b4b94010807f087e290a1a3c1ab0de6122c197c1cd08fd03e600080f8833b08840ce91e50b6d0676197906723ca099a07cd0a1068e23740ce40f782a203e207ac0f501ee28b21bfc04904590cfe0fd852086531f3c5f3410d87ca043217ac35b04dd0b5e23585b4851b1524374855e83cf0de462c81e6802b0e5400a801710150a1643c81c684cb0b1455042558a1615720fdc2c70981006e00d84ab09ce03ec297401b80360a341e341f7835a27d20f5c6eb0ca2471c3eb930f05ea15820f3c64f10f900d6153806f006a1d7a0a2c37d0e120dea01ac145006a3a2c67285cb0219051601a8e8b054e01bc0bf88f7195240842b48145113a13fc2a3910d20ee456c47e81e705b22c241c084311841079e0d585730ad20b7c0f388b109461a442fe861e83cf06ac23881e18cfe194a0a2c2a700de05fc0768144827f3f3c0ba8d64821b0ca41374035a0b23a2c08683e5006a09ba086c2a702fe052201ace8b054e0e744268328805b00d4016923b090e01ec0ef8087010240d419782f105de0b5c4b6830f0c32043406980d108c208bc88786fb02021f4c14482550f0e096434785cc821b00d4040802d206a0bbc16b896d065e06ac32b8087061e14541bf923b0bf61864243807b03be0bc408681e1045e03642f380cb012a04fc32d81f11e2504fe0f384290a3a113409f41e7889a111419f8531027d07860548101050a0a24113868f077900d601682d703c2110c01a41e183ce00b416b9035065e06ac243923b03c231842e785fb03620c8c36787f10f860ee431841e7805a40d416b832f090e48ec0f08c61031a173c2fd80bd0eca03742f384430c621f043f4872a83c336b48dd924303ce035405e81e0805b00b41e082dd061e435c24391950e5e31820f0c1e108c1079e06e80db01522ea20f0c1fb03ce062a01ac03501b900b64b682dd206e0cbc0d582f1061e08a405e822b06c6435c2fd86190782121c0a881e111720f0c630839d080e1a3c0f580db0b023f0c0fb826518ba347c01685f887830b7481b82f1061e435c24381ab00f6020404381df07ae02f406983c104560f0e32a87d0878315e48bb81d517a20ef659e88688773191c2b843af8e4222040d4827686072994270408d88be02320e6c1cd075e0e6401083d9039a0cd427186a917d22444208860f12320ebc1cc830313e21a8c1ec81cd066a138c3548be9122210443078919062a0ebc1cc83030a92016404d90030a5a17b422480271532118c28d853313e6119449089f486070ebc27186a9066a2fa44888215048207341ec8315042e0c0c037807318d210440d680db038e117c13788ad1d3e109c469822a875f138c354833517d224440e683d9062a104402c809b0c1e24641d781a30a3e11d436f81bc875f138c354833517d224440e683d90822183c48c81a308110c0e41f83028753021c1cb84b6855b0ab428f41bb8376071a1ccc6f105610e264b7891a86bf01ec1f54329875e0f0c1e083a91aad0ac64b6821284cf06b403b421384ce0cb41a082e9000220ec10982b10ac211740e38305221a21e2182c37d06f6168c3eb42b1807a263a109c32d06820ba48ff930b0002084c29a845d0abe226c902867f0c262eba109c267065a0d041748001038e0ac441281c1029221e41098c16856313a48ff832d077a07440e3883b04ce0d0417480010ac2115c43c81490a8e) (ReplayFast.packedGroup 6 0x12f4238848723fa12ea243c1c720a612ac2578b550fda1f7c5cc85e7089e15fa23dc30d09cd0d7610a83311be60d72238c6c9033b11442488451033a1b9c290419d833a1482228c999038e12bc22e85610de212ba226c2e52289112e0d586eb1492071a224c66b264e0492223c53d0586130221fc5471ec90dfe1bf842a85c30b844a384b50962397a21dc9f305ea27c2132c70121fe0992213cd7703f2354a211cd5103f235d2209c413084637541d38dce88470d6c1258dca8827374c6e680a51bad10362068dc51b9a2ccc6eb440d8816370c0fc8dce88172cac1258dc687ff0ffc6c68b331b1d0ffe12581f91b150fd694392e312ed0efe04983be87e740fc469822c878b1b9427b43bf88260fd21cec48516a641241ce43bda246233406d43b3913e0ecc79c84b91ead0ece25986f68607151c299855d08d64a1c25085a30d221a0c0c68a810605055e1d681568453094418a8cd1042a138c4ff833110ae08a21afd2d702ea057c4408cfc860b2cec8b483d1208d077e5c4865d03bd0c0e1be861b1002063217bcfa516563dfa173c4592155087e178918309c1012e16e804a83031e2c8e0417f807a040c1bd4145828a05fc7c18b2b1fa505fe1d3839f1f1905167d98f77015a3ea2081c533247102667678eb916563ab2025c04b028a021c1e2810307620b2c02b817f013228f20bfc6930d7e21f414b85d68133012c0a2809905aa040c165856101a2021c0bf809f22460c747619175048a1b541a8410380960b541af82db028a021c1e2817f03020afc01081030ac21c1c34586950d2225dc17d809f05ce087c891831c843f2a9c127821e85cf20dc4998aba843f27d486a8ad88207012c16a809906be0b6c0a28081010e0f140bf818101a6034408183ff043e19c436381ed077a274a10fc53308de06fc25186910609040e06880d300420bec10f810300fe027c17341038606085408142e785ce09143e2903b219a3772173c1c918260d8c6ee421fa246034c0108b890c321b5453b85ed13a6087c1739207013e0efc0ec8b2b07650b9e4948ffb03f23e6210fc6550af208b41de409985b6021c02586e10dca156410f80990d1a23cc27b8848843f1b9434388f309ee198204cc0810302021c1e2804b0dca0c148a785030a020fcc06880d305b61b84010854902fe1a5c7618673013203bc17382ef05ee1b6c12087b3225e027c03f8ddc8133034406986710d8e02646cf8603043e16a421143f38fd6012a0a2c011010e012c0bf829307e6021c02581810a8e01ec0bf908f236e41f493e878b10c205121f9c04b0a8e05fc2688501118647021d4c315045d05160bf804b010e0a4c06880d30ce20f140c08081028a01ec93e84d507521b1c1f9911f0ad2074c36a81d906a207e410081f51d0d0a4e2a387070526164212ac50304a90fce48881ec878b012c22e856124561524284807b0102021c29a817f03020b5434a869109460f141f5c705071d0f1605b80cd01de0bbc17b8c170c321b5404f835086bf012c0c08539201e0b9c3f080d3014e1c1c1af430385e20b94181404b85aa0b7402543bf9e0e07a475c43b7894a11ac8958b1287673bf40f48eac8097122c16d81ab004211fc2d9817f03020afc017804b017a267429d8671037e47d486584408097085403d8081010e05fc0c083ff009611448fa82e705de22b465984a5019a0d14220404b842a05fc0c086c70096115a1cec39d09e909be1db826e875b139413743ab875609ba1d3c3a704dd0e8e1e2826e86b70efc137431d86b60c721d0c3eb089903e637380f884bb0e8c12e438f88ba0fca07bc0f712550e0e02b891884271bc4109434b8a5a182a14cd1870819041618b8104849b02e41a5421b876219320fdc4c709d907062cc86368343169441741638a721f8401c87ac8283005c35e401182c60042056c3b304dd00460e08011184202b40e0801118420e3c0d0840b028106860e083a1084e0e3c5dc86090a9619d40a08e3b0706130427e844907d2486483f843a8283004421383a1038217c4017c4c10a7a14ac249840880230e3c1d081c10282004401781438a8a11fa017c1ab05321482008cbb90c1e152c33a802f222a111c80e80108283109c1c783a1038202b429084c103f609342958bb90c1e004410d80c70cea050c2a5911502820682126d22f049a249423f4143828603240ed83ac83430d5406a80d907a6452c26780990a021d1c43181a0884f06ac0e0851e88330b6c61043a182c6070419783a087b31d8421f812082270f9408943a182c60e3e0e0848a82c7247437286752382058c58c902d0f150e16275826e86b71bb473884b91fdd0c767318fad096a3ef2189c529189a12520b1c54702c5039e30689e081c3466405d81c6817f4b9c1c240738b9601cc2a3839a812f23b444540578356105c22f841900ae2294891405783560c7436080bf0832025c5a681ab082e1b8418e845d08be0f6406880d301c209bc1d8827f0a16155443f905d062601ec0c086c70202039c22582f1042a1b5402b808514ee29e41ad8f3303e23bfa189c1ab017e48342d78122812f106405f8039082e034406981ab08be48342a3809706263a640444313807201ec0bd83d709a1025e0d5841708320ec42a3855d063a117422f83d901a61e6498880970f4502fe0d588a5084e06ac20b84190dc2))))) (q (q (q (ReplayFast.packedGroup 6 0x7cc6bf8d711aa617ac1dc848523fe14aa0f9c1f31e323c040ba839c86d31a5411d83570b36345c2eb85b90b7a12441b4423b86ae166c22d84030bae130c2dc85bd08361a5411d84918c42124211dc23b2196012416c848a88370d5c2cd845b0bae16f42018855098e2cec11d8ff5219603046d5901f18410d5e1ab86950813208c10488c88807165422d83d10bae03742de841b098e100c6b88f8f03e61022263c69518ba131c10481f30f523ba2263c90d1656213a261c7bf08b60da63df84c306d23c8a261c59b0bae16f434a8321167608ec8658dab068d0ee60d583b888b7116c06e80bd1739112e0f88f0287f33cdc0fe82090416000c6aa858d1f450ab60d58521055a148a1f3c5bd1271050e25c853d04d6050c08e830b0a620fe429181330916183446582b3109644e427e80c50bce085405e83e687f3050c135844b0972130c29584b902860474298830b04d61ac430688cb0fda212c23f84fd0fbe179c05e83f9098227fc24544c3823a14c4185846b098614ec33786b10c1a1fb4425847f0fbe179c0b686b50c76432c24f44c3823a232c27e44bda19625fc0db41438896050c245444b84d61834610848b0bd206ac379847f063602e4060844b00b23da225cc1ab004112de919826a896b415c24ec03d09390a7e062824f0cca0a7c0eb82410b090f4e1e98d04896705d442944af8b3e22c2256c00306b602b475644ab8746017c7cb4427884e35c2251d03b0ca5128607983a7015a351a1ffc3ff1b2d127602180dc892703443aa4481862a08bc2708b7f0b25112e05c831b05da245426b819e8893085431c8240853704ac65d829b018a1cc21c3c527070e044c1d583d382ba34f2156c52b055a130219cc8af1f590bde06e8b91036d005600a85750725069629f90e103490a460fe808900963d42126c24d05ee02b41d38f72849b3f3c7c4839f1f5d03ee0f881fd1d2103e606880d301f616e41ee90a5045a112422580f90096175c23f856b04420a448a3886e81f303ec06983dd0b724294116844907a6112c12685d708fe016c07c84d5004617dc19c86951d01112e0e480f908fd112607d83dd088716e4221424d81f60f742dc824d0887175c3e290b100b6026a19cc42102ee112a126c0fb0356034c1ee85b9214a08b42e784430c121054126866b023a16b424040f987ba000407c886e849b03ec2dc83dd01a64294116847e81f7124c031849d010e117c07d85c5094103ee06983d30926018c24e80870106117c22d81c708923fa47ff824d02d605dc7158f5b20ee43cc19c80fb202222a2224c08708b6071c22f808300c6034c12681f51e2e05ac6fe80e520ee404422490fc893b0f4c0964495835a0472249c3d301a21274251849501a2124a251c5c500ca021c22f84a19826078c000824c893b034424e808708b6071c25184a11cf2057c7f444a39bb2057c6d144a1835207d4722449d892612566ee8b331ba206a473244939b9206a472e43c3872e15a489180670076446c0ea808907861f4c12a86c6849b11fc245824d184104b6249812d0592092c7b944939f123fa45998fae89233e7c7e487a91b01121e3108ff91f922cac7cf446d85ca4782225ced103d23c5a204cf050f5234b2201c4030802017c7bc44039abe2cac6a943f787ee3dec6a484011ed90fde1fb805f0f523e821fbcd55165635821ddc54709860d2c93b88848697155c59a409b89de13dc5e840098a722d2c49883f707da414404d800914b6293452c92730695002629c905115e21bbc00488e311ea12741dd85610726034c34981dc87ef414c1f6c539169628f21e3d0450c050e1e7308e69075634121b9c1dd0fb20cca181cf8b1eea10046a8417d8a8e0c0c916846b02fa22ea199c09f0665079e0f581e6866735cc7f484011f6d0ca61948d691a9e07e46b9432986523e241d18f9086532d6402f8fe886430c846ad8d691656353a190c3211f1210047b9432180be1ea47d74309a11e1a2426742e78ff60c8439f42e39b3e45e4194911a859304b47c842c385f61bfc0bf426184c2059c0a98d0884c309846f642b9835a27ca146d18705f6037204bc0cd012d09a671281691ea106f60b4816b02a6392a07ec1150cbd03ee27f850121be133a06fc0df0916129c23f40df8022148c0d5851f1842210c08e848b098206f429580df01f6119427e840301fa223a0dec6771842122c16a82b90356147c4218333023a11b413481bd0e5a11fc04d828d0f7a0fda146c7cb0fb6228434e426985aa0ae44ce83f6823b10241b9828d023a09a2146c2690612068c1e34269865a0b242a9411d84d215343518077005a47fc25581a30dce0f1c08e83ec84d300041b9412d83f22cac7db411d864a04b4161824f15d60acc3f687ef018a0b8c3a6837304220a6c1968634803706ac00d8269023a06b41c3411d835a13742a9401b803612ec29784e7124e123a070c57b1b6a2fba011c023038e0a34228860d08ba038429a92410fda1f7c08e894912be2d0c1cc80bd136616c45cc85e71d9904762258023038e0a34228860d24821fb43ef845d0a6a04741738399017a03642d88761012a3b3420e883b24450b9e4b1895d23b20fe44a9411d8046071c14684510c1a0e6430c895108ba02f406c85b101ba025420e82e7023a11c64578b3d1f4d008e2db81c708e2008c2474471861e) (ReplayFast.packedGroup 6 0x15ec0d6811d020a067c5a582830a0213fc05f84d10d021a7205fc067049102c616c806b0092404400d8151016203543d0818c8163006c0178063020a1252035c02d0172007a02cc049005a0c540d5822d08820a1c42f404980d60122017c02f00b201ae829801e80b300bc024c02d062a006c0a88348805f00bc245802d062a0b6419d82d9005a0c5402480c5017e0d0a024c02d035602c410b402f8346042a016c01f0b0a11fc000801b02a200b419687c712161b9c16c86b6805b06ac23f90530c06161419687c712160004016801b02a2004c18688d500920164333802f00d607640af816b018243a413b82011cf103060098dfd03ea38aa035c01b02a221d43cd892f040643a45784059805a006c009881904021ffa024c58508fe242c0d5832d061a23543e3869120a6180c0168013121214fc23590190192127c01780db08c20f2c4618b5103dd00be0338063118500b60d585eb003e414c23f401f823a06b400dc01f0a4200b400d801f0a8a122a016c47f003f006c82981c706220b7486b8221035600b430185eb002618642fd8f6104163fea00dc01b003e0b5401781f301be12e408e8013096e1fb43ef8c82805f00b40008584803f006c61080010afd006e00d801f033a008c3648142803f007c024802f044200b4196923b21ae0ba4292848d032a2d543f98735026613c414f8bbc805f007c085801f02860cd425c811d0be200ba024c01f023a0afc16e82db028612e419a802f898214f4291802f049e44e41928215035e1f745688b991d6a13f42f3863b017a05b4024842e803f007c16e848a803f007c016848a803f122c009822103be1f441718c608037006c008814305ba00b4009848d0bde007c196923b21ae13c4174824f0a860b043e881d70f361a642e4829b09a9007e0088143005a161200dc011028606ac0d9811d091e071c0ce84bb061614c42f785b7061e02f400d801f109649042f387ed045e138410888a708f5007e30486c50afd006e0d5848f0a620c2c0ce825f038e02f40088143061e113c2708dad068240dc60c88c28027004c00d85bf00b201ac195800105a64c5c0f181170f8e007c0a080c102aa15fa060c5bf022e4c5c33c80c10045007e19e8689003d01ae02c801b23760cb43fa830d003616fc3af806b00de072400981410b6e0974060c69506a501ae00d85bf0ebe002c88991bb00b206ac18781a321ca21ec89d80bd01390166245801302360cfc00d85bf035600a4095847f18420c6c05c806b0182016446f86d680d7046c2458013067e01ac23f8c2105da25fc2bc831b042a3114621801b02860abc0aa85208257004c08d833f0052122c035801b03561bcc008905908fe148c1d9814b029224940f9411b8916042e23f84a7039a050a035c06b02160b3c1978142821701ac8c7801a80d711fc245806b0026006c76282ed184101ae00982df0036076c41f82150b7e175427d82a306363082009c11b05aa07fc062806b0002031c0d880870c8a062c009810b0256037c159826a836306c4035c01b00d607fe00d811b05aa07fc2df863d04d907fe08d82d503fe201c0d8c01b02360b540ed8331000216fc2eb805b107a06c20ffc11b03fe000404380d50ec611fa0ffc01b023604dc0ed80010b7e175c0d8c6b908fd046e00d85bf02360b7434c4133891a04cc292411b88fe050c00d81c90b7e046c15f8695204246ec3cd875f039a002c89b8011005214f4291813304f207fc686411b8286006c0e485bf0236085419a81cd22261d7c65d800b226e00442f8853d0a4604cc37e8cfe8237006c0e485bf0cba41e200dc11b003615e410f829d043e046c00d8579061a0cb40d8802d00760b6411d8089214a0aec4378391044a008a11dc11b003615e410f82d9061a0bbc0d8831506861a3c1448689065a4044016879f07ba01f483b84d5004617dc30c8713080e189c0bb8e48843f06c408d801b0af2087c253848a843f06c40a181cd0915006e0d8811b04ea006c10f80df1842021c3e2924d0915087e0d881c5003706c4154830f064e006c34a91cd0bf6186477181e91e49006e1a3832703620aa4016830f04ea046c1a19069206e1a3c10f846d003602f42ed823a868f0aa418682d90d560d0a193c1b1120a0aa60d882750236050c61080870916085419a8241019a0fca13ac1ab063602e4060856e8477071c112c5fb0e2507ce0d580df0de5006e031814920ee0a2c1db801a836311fc0d8896d03e60ed20d8c22508fe046c8bc81ab0d2a06c411d8ea10b2a410c2ff85df24a2161211dc62d0006034440b85848363046c0d8862d0b0a07a477580d1102d06c60d581e90b0a3bc41968595036108960f9847f044a1b9c0fe811b22f206ac1da80870476336c07d423b823645e431081f10f8a3a4a112c2bf068507ce23f811b22f206ac82985eb0c0603ec0d5847f20a6180c2f5811b22f2108434a8f2303d23b820d8c67f2086125c47c411b86ae166c11d811b10aa06345e0897f03620d1c0168dab038e02e424a41b186ae166c11d811b10aa06345e0897f04ea011415483d110ae035406280bf868e1b9c19680bf038a06c41938550823708ec1ab81ab0d2a1a4c76f857702360da432a860307a208940cf81f3023a33ec0cb8ce282372cec8c090cb02360b6420c436986d21a54349857706ae3b7c11d81ab094a)) (q (ReplayFast.packedGroup 6 0x86c16082fb03e20344106840c84373fac5998fb0841b189421c8fac830f021c16082fb03e2034c06880c1030e004c334815502da0bd453b824514723b1411641f181820b04043820d032d06a679c8f45073e3cb20cbc28d02ca06c410b8b3d02aa13247e7416582ca3dec7b780a51f0d05960b28fa116663f320b2c39f07163eb207ec003073e3ada060c2c1010e03f41d3824b165603040d8820d051a3df410b8f8105820a340aa86210499030607e81650582012c06880d3032e03041a1807b010e012c17d804d1656092c0d48087002607f40f8821b048a3a1c77f859b061e1b5210dcec51d6506a634f86a101320e942e48866818308bc0b28087058203f406880d3032e0bec0d182cb0042030459581a90026055410d807f1f3210e46e4421b810e055400982fb00f6013411684e10b1a10440f886d51dfd06a60108b2b0496102c21c8f930c3240ec94982c900fe27fc166419781a6020404380fd16560e9c160926b028a08bc45789f515a60fa456581eb004105161a9846b02f6040a07ec1650582021c040807b028a034c026818701fa050c39d820b03e2026478385a10f5503f60b282c1028a061c069808701a20e64206812d01fa065c04c804b0a86446c2b4856b0b4a086c1058f711f76121434241978096021c1128dab035218ac731817b1ee2364470d8197087503f616080d3030e0e64043808101fa08b408a8a47037f037c992846f0d8d04560ef8087022a4b540df85110d8d03f602580990a8603f488d409983fa082c04c4399810e345c0fe90228027110c00943918786004a1c7d15d00250e0e1dd801286970d2c009409b8136004a1b4d17300250b0e161801286c30fb400940098012004a1aeca49002505f60be801283cf079c0094353a646004a0c0c18100250c1618280128207040c009417f82fe004a1a6d16b00250d2621f8012868f0fd40094341878a004a19fd337002501ce039801285ff0bfc009416382c6004a149c29300250cee8238012866b45a4009432f92ee004a196c3eb0025095612a801283d707ac00943278732004a046c08d0025084e109801285630ac400943258ab2004a18dca8700250c463dc8012861f1c6c009430d871e004a185c70700250bbe2b1801285db1b4400942e38912004a16ecb1900250b66452801285a7136c00941118222004a09dc13b00250b069158012857f107400942b3869a004a157d1d900250ab65a3801285531fac00942a395e6004a14fc80f002505360a68012853b204c009429b9022004a14bc7f700250a561b08012850f20ec0094283923e004a13bc90700250216042801284eb28c4009426da392004a135d1c50025097e92e801284bb440c009424fa332004a124d1c1002508ee9168012845f2b040094225a41a004a110c7170025087e3f08012842f42c40094211a20a004a106c6070025080e873801283ff13e400941f3a0ca004a0f1c5470025077e299801283bb152400941db8dd2004a0ebc45f0025073622e8012838b116400941b38dca004a0d8c561002506be2ae80128357156c00941a38aae004a0cfc5550025067629c8012832b14d40094187802648ac009808702aa110c025871701a602040688187237a15640f58989004244dc11683c1148618347e041878026021c0aa844300961c5c040916502da061c7208a3905ea07f475341878026021c0aa844300961c5c040916500f60134450822d09c20b342eb871b0b1a104424085bb0daa3dd47848fc7052a20da0b6ca3b14f213842084145802648ac02580870ac2181c146816d015a07e47d1871721623e9c34781450fd612144aa416d851a2cf47b64165802648ac025808702ca05b43038f37051a05e60568f2882db05b4794873b16263cf43158f3a82db004c0fc8f3b08863cfc0aa86211e790596009922b0096021c1d3824b1656059406880d302da3cbc6dd8443265d05b612582fb0e762c4c68b926b1b7e08b403b8d8702f606a472641658026012c0438607051a3caa0aac14321ed052e0c3804b0309050e14b805706c5047e2ee811e8267173c494832907461874211412b887a036a08dc0130b8a14d438785e10b05008e009812b038e117408d802312d6255c02b80bd06fe25044cb85e7061614c400981c7266e2794228412b8026071c829920d12ad0476009845d01ba036c086922b036e01b42a3842522da194a08dc3c90025045e00985350b72418c80686168217004c29a85b90c250416009845d01ba0f6c1c740e18de2004a06fc0130a661c52064c41f002503068a78012817f004c28685050aba145c180851308be0d2a05ccc250e8a05e40b28d0c8163483c009406b80ce45b2017c3e303b900b6016802e808b25fc8c686a0805f12cc1e9402d82ee006a00fc54f0025006e2599338802700b40178013061e006c1968001003e063c05c905300d619aa00dc1ab005e004c016801b02a206b40e2811d2586119a009c48b005a006c0a88c21063602e40cf8b4b0a0a063c961801302860bb4022835c80d703841c14013805e00b400d81510026240c06f801125860ab202cc5c3009302fc8434013805a241400d8151002205242fb802f005a004c223848b042a0cd416f8e4d0c5e392422b820c805f046c16c81ab053a0c34177901101620124017802d062a006c009865700d6016427083630bfa) (ReplayFast.packedGroup 6 0x78c0508087002e421c11282d101fe02bc0a183550566093c1838328802f010400c81e30142421c2b98143002e04e4262805112b2077c11d8091012a03543f183bf03260d2a04ac6590c9602541a54091900a031c32c85890695010600c81e301420102028c13900321334038800100a2010683e90870ad2050c0ea81d10082035427084490ec101460f1911f20fa421c2b4814306f20ca44ac805106520ab41418133118a22042ce405185b20c1a00bc017003200040a5807f20f60ca484385c70302026401f8611045a0144193876080a30b2c1834017827a052c03f92c0802b01fc00080190296062c06082db072615cc2ba83950016005c12c8937024e449c0c7819d044a02fc00a809103ba08bc028407f800200640a5818b01960ca4087817d072a24dc12c92fb00ae08bc03f40cba0f605f459840c18032000406d80dd036e01b404786ff0519026622a812703c603a4269408784220a340db4081906a053c1bd80e9020501ee19989290c5618847dc84011ae9006600c800103ce00ba00cc001005e00640c6818b008e186c2b4820521ba1a6200cc001005e345c0868019053208bc03d8373066620241bb8043219a0d8c81085fd01aa217c2ef82e504861d8203dc2991a2e179c11680cf0466179c2368325004240ec2f6841114ed006611780010c060c1c199400180f6021c02580a10a1213fc0f18395008a0004112825f029a0dd404080190566043c0bf401982ca12b40fe8018810301ec0008087029a011405081e3072a14240409165013242d40cb4099810e012c03d80a103c60e540228001029a02048b2822105a200241128509111e008430181a701c6093200cc0fb0351000602280870096000403d80a103c60e5406080190c12032c0b280fb01320f4432940cb810e40a432940c1800201140d88087010201ec0608b132052415c055868f02750306043804b00320004098804500f602840f183950182032c0cd81fd01f703ec1d3817881f73cac5958f3681970284025800102620064110860903ba143c2c682450da9030621b87591f4100660008045036202840f1804b00320884043821700f60e5404080c122ca2cf47e88fa716563e02060c07b010e0e5405e847114790066025804500f6021c05081e3072a077404f903b003232a4060911b0fa10306025800102620284042807b003232a42268045010e078c1ca80bd042a22b40b28b3d11ae082c12581f91e51006605081dd20760214022804b0a1a021c04080c10462075400c40c18142077481d80450096021c88d8019967a00aa000c04501b20004063807b010e02840f1839503ba021400c809f04061b5204fc09f01823f441258fa681830d6c0528fb0813f3fac7dc83a71fb1006600c804501b2000406381b1010e02840ee804b0b9e088434782cb052a2c4c36a8021052e179c4e98b3d0b59006602280d90002031c0d8807b010e02840f1839503ba0204196828d010a080c165801902aa093403fc70d0041006636a8b3d013e3f62000c07b008a036406586710362021c025808100020c3419684bf081e1bfc1a3868f03121f4411e83a1005607f4805400180f6021c05085090586011406c80cb0ce206c40f183950a1e1434025807f00020cc400c8257026e20f411e823502960b2c1c782e70ca60e843d2809880ff01ec04380a10a120b0c02280d9019619c40f183950a1a012c040807f25ce20e408080c101f62fa44ff8239047e19541d08b3d013e217207dc603060e0932060c0570632322a03fc045036208bc165808701422cf4022807b03c60e540ee804b0102008403f80c1034200aa03fc01302aa072489b824d11b201fa060c69d0f9e075401540458142067c02580c1008a165c02d869a808b021c050819f039a0204060916500260554025834301a603442eb85bf048a011402b8a18808b077412280210daa142408a8a771602040c2f6804501f63d8208ac6d5004205b453b82f50bda3e62060c04b0142067c1a180d3010203440e6807b03ba143c286850b0a1203040a19081022a051498b87d1223645dc3a782230d8e21fc19b92c6828b07340a1849306620d942088600822b012c6db40c1809602840cf834301a6020404380d1039a01ec0f1839503ba142c28480a906fa05fc161903b02f607b449486d506a2092c35740a9825a18ac7df8ff116563e5a050c04b010e01ec05080a901a2423c83e83910fa102a605082c1010e02a406c87390182194c043814481831e7c05040a98152030405040a983560ec416080870142020403d879f072e04542b48573015218143294145828624e208ac3950b560a4a060c08700f6447a050c04b044207c406082c10096021c0f580a1030e3d3c39d862b1ea102860f58081010e0b04050814503e2034c06081150e76345c116820c822b07ac04380a101020b040a281f10182012c1068099022a06840df420d841a28f20f5c087014207c406980c10582020403d815503d626240109137045a01fc1488ed0841b082c19c40a184fe021c02582c101820bec0c3822f0141061e79c8f2d16663d3c00981551ea618847a840a1810e0b0417d80c1030e02847c3862b1f1218940a184691f1606cc84040a1810e0b0417d8187018207c406983ff01a210340a8820d04360284105875c84371014096928b0131083604380c1030e))) (q (q (ReplayFast.packedGroup 6 0x26c01d8143017e010c3128092817f073486680572261026e0eb809b0c5603e4194409b8c56075c05f892880ff1894802401181223ffa003c0072076004403f80910ad2075c04d90011ffe1504021804180823efc06880cb8872378204dc625000e40ec008807f012215a40eb90050a82010c049cf9f16663f22048c62b0c42400203fc011002a16542cb88a106d2024403f8007039a005445085950022165c1b48091118a183481d91a1045e0abc127802302460452048c011000e40ec00a8093234208bc157824f0046048c04881148127165400881d7002a22842cc81cd1f3a28dc51c4011800e40ec2b48015039a075c01d80430022016c45086950596038403f83210002118c011816318fa01dc66980f51c3a38545958e2480ff0734183405b925204b4310862b01822cac7c940078ad615a40ee80070366026c36d82e500b60ec4094405b800e06cc04d88b7002a077436d82f105ca211c04981d700b60734301807e812715ac2b481cd03ae42241cb91e9210e1c2c1c1407f8152004681782fb00f5001e02c800717a207340eb81b300220d0413b82b100b600bc0008023057203b4371838505ea3dba003c1dd002a07340eb902f05f641ec1bd800d0016001c026911f00fe0d2c04d8127051e09f203fc1d7039a0dec007856d002211da038c3252075016600a81d700b101262378130808700540eb8048802f078c0ef846b026100560eb80d3008600540f1819f002e4c1c40e4017802a067c00b4015802a068c0ef819d0086034c0e681d700e220748468e310dba0a12038c1a3002f010c06981d7084e12ac7f88b591f1d005600b80148083037c7df8f7916b2357a00bc1cd2006034c08f804303ae005c016c3210c42032a00bc255077e15cc0e6900301a6047c049804303ae16241c9807124fa1a24194802d0082071c03f80168083034c020402d81a6062c01186210ecd005606981d7002a06bc34a80cf1c62062c0168022819f034c0678015035e010c0eb83210c42075c0698043042e032e06583031656038a061c1cd007f0c1c11286e30bda008200ac0150046033c061804301a6075c194802f007e465c85180418c4211d201fc1d70086034c017907d039a03a4011846b098a09f401f8125005a09f413d835e802b033c061804301a607340eb802f002a11ac262818b002f0b6c0208016802b010c069802f039a075c8cb873d0029037e0878b331a6e354a067c1cd03ae00ec0d740c383ae04c401385e703ae04c40c7804301a607340d780c3005e033c97d8132819f033c17982fd03ae41f412080e105d6063c06981cd107e02d411580710206062c74f88bb01be1152061c1af03ae04c41808191031e064c02180d3039a1a54347818d093e00fc80d81210dba030c44a8ec5098d04ce17c802f20fa2f6a098c34b035d010e7e181d7039a04c402180d306e618ac06981d7039a3f0c0989187046615ac1df81270046033c0998d591ace2c9c59483ad02d6057c67a8d07093603940f1819f0292051c00480ed067a0502099c175193a375c7d68c9f02ce388c24d843903ba40ec7f54131846615ac1df85692052345c8c390871662078c11d846b0696063c17582fd04564bea093c1cd03ae0062087cd770f523e5a048c1510c42049c0488725053a18340d6810e81230734169809105be09947b3412784da07fc0d6860d020104560eb81510d9a118c61d8e8302a638ca087c101033a054412481490362087c92a86f9044a034c04888c504c104060a889e1042627ea076c8af03ed02661b081f6803b007405381628123089492a860280c7189c7c94045844a0f1a01dc2cb0bce00cc08081a30132043c01d8063008a1a5400c82ab06e50116165899b0202179c013819f0076047c1a5810f01da018c23b8033034602640c684990089018e08085e7004e00ec01982cb034602640488c59008b1954017403b8bce009c080810f01da0b2c301822506c60384069804501a2018c0e39013012231f408a81fb07ae00ec0e5815524de1a7415c9021070a076208ac101021e01142f3802701da404c01982cb034602641a48c3a81db067c00e80ed24f20d2a087c033059604040d1809903664a4c301822506c603840878045038e049c32a8114824f03840d991571186124c218411583ee0eb44578fad0c4a3ec2087c033059604040d18099033e179c0138603044a266c08f834b01d2043c23b827d022a12642ca802e822b09f4023802f0d12038401786950316071c259815703ed043e01982cb0202068c04c85e7004e024426a8c590d1200ba04cc5e7004e180c1128363072e0e4c843811f0122002c038913f050a062c0c282db0131040e39281c682030b2c1b18939020103fe37182b901fe114c37141018206040404a4103893a1f62080c2cb0ca903fe17a83851ef5025604a8164818f0fdc25083f7018e352c1cf8d5681f740ac3db80da81c71ea46b540cb9f620c0c02f8d5c818f0fdc1d5826f1edd030635786250c423eda05fc1f90c4a3e62027c62f009d028634484d4812b02841ad8094814302841d380ad1ee102860508f7c815f3cac7a381f91e8902865958fa2812b059412581f91ed902460f181df05ad023e0f180a0810f1a540d8405185c6023c06d4041827a052c96082250082002c0e7404183c6028409e801900da41f41d740178032) (ReplayFast.packedGroup 6 0x3c005803d065a0a6c06c81b10022448c00080e1004600cc0768fa10c5e3eb2019c00b000e06c407082cb067e00448918013001e089437c90eb02321b5404f4019800e0c7431782e08027004c005801100322d3400580010046004400381b101c21a2434a87130132002c008902b000e189c170402f875a07da00cc00f0016070458980190a1244ac003802d8d1e06c200cc00f00160b0458940118016003c0f1801105820bea008c0070421002e00380db001e001c24e80dd0022002c0869165096a0c2c0d886950d1e10a4895802311da149c08983a7070d00460ef8195230d003e003802d03620c2c00780c701b6037407d800b03c60654344869509a623b40c6400f800e06c400c802d001e0334186803b04c60044126862d099216e485280e1045a28e2008c00707ce00b2007c007003200b4008879f001d006600381b1005a1a540178007036200dc01180330032037404b8112806f00b4003800100321a542144033805a004400380ad01e600bc063871f19cd00b60088007012a00cc01680ad06b6371c39c8062805b00cc00381b70002008c04a806702ee05ac05784a9005900ce0038095002200cc6e98fcd0e7200da019c007036e004401c80cd03620c3401940399bae0e2c6e24011800e00440d840338076013a008c011000e0254005819d03be065401980010046001c07080fe802300cc3cf80108063001c0d84011807200c400884351edd00460038041214a00c400881e901f9010601c8031018a16f42dc8518807300c40038039008216f42dc8fa108723f42020c039000e004485281e9000500e60038031006602541cb80071f9a170c01bc6251fa100ce06280188063031400380db005f00c401980370002008c00380391c1e05c40174039806200cc01b8b2b0002008c0b580070f3e385a01bc03300620004011800702d600b2019c0310002001c01c8033012a019c0444033800e1e7c01b84151cb22cac72f4031815a0e9c01880330f3e00dc20a8e56806f00040af8022806700c401c835b015a000400380950046002c0af819d03be42cc72d403186b602b40008023006205ac70940318002008c0bb80ad005f0004011801502d6380200ac007010d00460628007002200540178031015a0d6c1d38efd0f3e3bda018c007005e3be40fc8b2b1e1e1e7c781402f805e3be402f8d2a805f02b40798d26802b005400c402d9c1e07e471040158002001c967917e8023001c00887f9002200541c5802d20fa3c52016c0c500221e7c00cc00701b50056008907d1df500460038095018e000400a80111df5005600a8007018e000404a839f00223c1200ac007018e000404a8f0d002316fc032909f22fe175c87b8213006e228421582631471003e6e28dcd073e374a006c19520da200407280248017001c0d581e30779001e00381df002a075c005800d04b246dc04781e308d6445440082ba801b002c00381cd03ae0034589803d0e760df400780710021003e003800b039a0034589812700461cec0eb819f0066003c494817702d6057c01680270182092c7158e7900323d6a016c00f0016003439d81cd16260304003800b039a0034589812700461cec007892903ae057c0bb8033033e092c3108cb7017e3d7473d8019893623045a6400f801a075c0e6800b007a0df40388006801b002c00a81cd03ae003401d80010046003c02d812c801f00340eb80190026003a00cc00b0002034400381d700ca1a3c04486110949003e003800b001a003c34a80010046067c0688245064a09ac34784a5002f2d3438c400f833e11ac3cc8308801b075c00680a9039a075c0aa81d7001a003c00580d1002e2ccc3128f9e802f032c800400f9f7e18947e4400d801a001c00581cd01f2050c1929080801b002c068800f001a075c009400f8bce001c23c80150136366c6f08f9701161014018858b00a6028a006c5e703ae02a2005c015039a075c06a80190016003440e803b005900360038015039a075c02182590cb215cc3c98016801700640eb800b0ad216642cf804300f5002e00c8007039a075c023837d001a002c007858924f200ba008c011012201fa017c25525de1a3c03d400f802a075c0e6837d001601340238007002e063413e800f05aa0202007c1cd03ae011c003801506fa002c026800f002e051c13e4019802a035400381cd03ae01643ca8013024e008c00c802f008e0df4005804d002e0aac43c402f839a1e5400381df03ae0ddc81d8bd1122207740c88048803301640eb8013005d001e0eb8019002600640eb81cd02aa006402080930032075c0e6800706f20054016800100461a5406780d30c42030c79e40d39f6205dc79f40cf805a030c06786211ea22cac79840cf9ea62cac79940c382ee05a406786210e26030c71340cf82ba05dc1348e73018700e407281632165024e04981d7039a001c1bc80a9890e3f147ce8b2b1fed024e00c8041802a1e7c6ce80d480330064020809303ae07340038379002a01640088929033e068c019804304b215cc0e180a9011e008c0b18c7d017e18840b58e2a817f05ac71640a9865218847c9805f1ae9006602081d7039a001c1bc8015025a006401180a900b7016c05f80c300ae411413340bf83b60c9c30c4041839a050c02181d7039a001c1bc80bf0076024c02090008127075c0e6800706f2)) (q (ReplayFast.packedGroup 6 0x840058027000e00341ef836d06d620cc0098195004600bc0d582ef010a194c21280d900d20f6401e815f02d600646f4403d880e054c2228e26805f02ec00e85b0801b002c0258007005e004c000804b000e00840ca80cd03560c2c0d8889b0d120f440cd807d0176008c05580b7213e00f40a48b4d001a03ac3478695056a010c195809880870ad419581fd0572137c241403d8002004c0258007022e06540d581dd004602ec00a8713035a039a010c1e305810066313862f1cf5004e005800100460c9c029803d004e004c0ca836b05fe010c010809909be0ae405d87b5003100860298007008600ec1b5832706b2004c02680210ca5013602982c10a1a0004003830b0362010c01d899d0e8e0dac193802700260b2c026814905be094c077885903b2016c11c80d9084a194a02dc1d918262fa40f0404d86160cc4167805b03b200d41508123001209e4100831c804306c400080230132179c34e82cb0c764aa445f82b900420e8423281690625010e01d80010046014c0098007009a091406681b100be432c59d822902921a2c38980430c4e06e2021c1770085017e34587d0809b00ec0008023000e01f4026805300261c8c74d8ec30056189c389403b8002001c03e804d133a1d1c029836d0046009c00981950fb6018c032833104ae016c01d85c10b0642040cc83ef085a0334226819b1d363b0c10081fd008a3d3a01dc053133a1d1c198805b04ae0654013836d0002001c03e804d00c60dac193801300be1714279811b09f6066c05d820103fa00ec5a682a71e9e05ac703405f857a07645a686f900be0262032c195004e014c4ce836d0e8e01f402687db00c645d4193801300020524011802700320262031c1e308e645c40c180c880b700148658be9167500ee0038ca9046e095c15b830b00760a82029c0270026001c1ef800a8027001c009804b87b6002a009c0130096014c12281c90b7e0cc41234053819a00ba009c5950025012e3ed810a8067028418d402f85da0cea013c00b004e00cc0058027038a0bb40f94027801607140258027017a00bc031805b00a5018e1e781c5032a000405d802304ea0a8c17f82ed061601cc44d8b8d03b219fc0fb83fb00bf137c15c402f805e002a025c00b004e012c02dc0730545012e3cf81c5010e1022013c027167602f40254059832a160c2f980788097009c005803380b2081a013c00b00c6016c0e280330ad20e3426b805f0bce0f4401381f30a220fc40db804b22361d1c8bb825301de09c4152814880bf071400940338016071402f81950b061684019405f832a017a031c1c5032a16f41e6859b0b06017e1f7900d07a20cea02dc00b038a017c05e805b112e0f3c186405f85da0c1202dc00b038a02f41bf85f30b96318417681c5060a0f3c15f405980ce0142029c729110218bc321404d832202dc0264051879e00f4000808880930f84063402d8bfa1b4c3004001800e000401681b700920b6c865800b01b6043403682d5139e0b8c0288b910e5218b40f740518016001c016800100a2036c086806d061606c402486ff0d220cba024c08d00150116259932b000e0c2c02281e309a21e7c0af8052808b001c259932b008a01241d9902b025e014e724862f1c990126003804903610116014800702be12cc995800b008a010c726834f095e18ac72740458016001c259932b00fa010c0a881bd02be379c724804f01ae041c0d28355063e011401f8e4e809f001c101404380160a8c2858043038a0a7c0ee815f1c9218bc3138e4d036a3942021c00b05fe09d4021804981c20262021c15f00160a8c13a81dd09be038415c82cb017608944aa830d052e43ac728401385da0cd2008c02d038e00448888013050e001c01b81b10d121a54021819d06220974183800900aa011c0ae817702e600e47398b4d1ad1011e7a8815f0962393c2658f3c8087001c0d886950d1e00b40e38013050e010c023815f02ea0c1c7278d4107b6020c14a816b21663822023c1c7007e3d42021c007005a071c009828702ee0c1c06b8fce807305dc1838268806f001c20b402d8026001c043808c8023004c16e8619002200b411285b90026175427d80070362037406d8695016a08fc488808d17d206ea008c02d0b72044404e801305ba001c04180310d121a3c34a80370616001c00983d5000203341128111050e03240088579033607f409181c701ee008470485ed0dc50046003801307aa000403e81c7044a0a1c0088b4d03ee035c17040378b7208b401c8579006e1852016c013000e077c021804707b600b424f40478026001c2dc8111013a010c02383e106e20a1c16e80310d1e1a54197808d0092042400383fd0c3101260e381df044a001c48b80d70225011e0ef801305ba001c2dc83cd226a127c1a684bd0c921a3c236821906360e2430c4043800e0c2a020c433087236f201dc273024500e611689ff226d00de10c83a88067226c0d54011851600448bc82530be900be070827480230a24145831522f1003e0b381731c05002e003800f00220a340ef81ab03ba002c40d803d06fa004c25140118066001c0d880110016000401183ad001203840174033801600448918013001e001c0199029006e013c7d040378026001c0058011224600cc0668413001e40a401b84351f9900de00380a50c563f3a019c013000e) (q (ReplayFast.packedGroup 5 0x94005807d073615cc2b4800705da014400a8652801f002c143800f000e002c12e83b10a0e141400082ff038e00940f18311071a01f437180d70ca6180c8c8801f116a089c13880d90646031423e82a9035a0402007c00100160bfc00381e30622097402780d70ca645dc015800f116900960058007004a0bfc10883df095e194a012c0250c5e000a012c003004a189c7dc402580160a1c0008003004600945a68433017e3faa012c0010006008c04c8025086639ea012c001025e008a010c00700d604aa00cc00705ed00562fe82bf0bfd003e01a8ec30f15001600380db012e0372001c00f002a009c00580070032000c1ef810d0056432c03e8005003e1c8c8c88575001a018200fc0071106001c10588d6800700641128015003e003c0138007000600842c681b902ee00a2010c005003e003c01380070092044c10790cb00de16fc8c840038032005400780070006008400388b28043089400f81fd0051006600a801f001e0064003802f0042009401981fd000500ce8bc8032804b00c40ed80071a7600940208029019a093a019cb3b0091008600a8021005f002c00383df167600aa010c00f002a00c400f80210d92183401282cb14820b1c51482c51466094400086890d1e256c1728281062e136403b806f119607940068a38804b002c0038d3b1e96020c81d903d03a60034008802a804300c40d98a42802b0084003830b019200940018033002a007c01e8619260a00d4170805d005e3f4201ec015000e008401280030616032400f8001260a00d4170821301310096010800b000e0054086883307be432c42c83450b4e0c2c0124033836600c2017c15f1cd900a600580830002001c7a290ed008a039485982112025009e0058007032606443a38b1e801f001c0078075002a0432012c32f026a00341c0400f8002008c0b98007004a392403a800701b60374476800e804b056c00fc0010045006600380191aaa000406d80dd0046056c0b38e5f11da385a00cc019000e007c7d1800b07be3e8403e8c6d000207d41008f03000600d42b288591cbe15d470b8159001a071a010c68b0061007e01886950033001c79b8c6d07f2112a009c26700ae00fa006c00b001a009c0e2804906de04343b686ad07de006400f80130d2a0d7200fc1c5032a078c18d8033101a19e4037899d0049004e00c800d004e002c0e28049021a16642e9801316760004011801f0042222c086802925f202e41d9868f0012048c74c92ed199e273a010c02f25f20082017c16f041207f434780f119d900860fe816080330034013800b038a012408685990ba6004c59d8356802702f402c400d8002) (ReplayFast.packedGroup 4 0x2008c002800d0006089400b400580160a1c0068005000e000c0ce825d00420024008810c80130014003800300160c440ee903b001e02cc006819d04ba0084004838100220f7a004c00b00fa001c0018311061606c400780a7001a067412e8009044a00143199255065e43e401f869100aa00e4023400f801a0014003800b0006067412e802101ba036410f8083062207740428011207604641c083de801b001400182250176496414b90eb0619000e00382a9009e000c002903d0019000e00780050002001c06b801300061c4409f400f800a40f430c800b0002001c01d80d70026000c1ea85c30e223f5c7e781f50416057c7888029204239aa002c00f0002001c00a802303621a5400284750032189c1f240198002008c0078005003500560278007001e03740058001004600540f182ff04ba084418881b706ce035c00987c910ed0056003800f01b604343ea85690ae6194c08e802d0031003e00582870002002c00783d50006001c17683db002a007406b800d057e00dc24b401d8016089400b80bb0209005e01b8602802b0004011800b001e0f54001800705da0f6c018833501ae0674188825d03ba1a543478689052a00743a3825b0eda1794174821d002e02c2007c037001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31985 : (runProg 6 (evenMask 217) (s31985,get4 s31985 0) p31985).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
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
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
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
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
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
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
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
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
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
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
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
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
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
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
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
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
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
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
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
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [60] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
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
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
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
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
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
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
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
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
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
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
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
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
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
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h15 h16 h20 h24 h39 h56 h64 h72 h79 h80 h84 h88 h103 h108 h120 h124
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u23 := (R u56 (R u24 (R u20 Z1208 20) 24) 56)
  have u22 := (R u56 (R u24 (R u20 Z1214 20) 24) 56)
  have u32 := (R u56 (R u24 (R u20 Z1219 20) 24) 56)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u45 (R u39 (R u15 Z2397 15) 39) 45)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have good : Claims4 f s31985 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4067 u23 23),(R Z7839 u64 64),(R u1 Z3 1)⟩,⟨(R u24 (R u20 Z1002 20) 24),Z5152,(R u24 (R u20 Z1002 20) 24),(R u24 (R u20 Z1002 20) 24)⟩,⟨Z1937,Z6408,Z1937,Z1937⟩,⟨(R Z2783 u120 120),Z7238,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u72 Z178 72),(R Z4352 u22 22),(R u72 Z178 72),(R u72 Z178 72)⟩,⟨Z1350,(R Z5542 u23 23),Z1350,Z1350⟩,⟨Z2144,Z6590,Z2144,Z2144⟩,⟨Z3051,(R Z7391 u64 64),Z3051,Z3051⟩⟩,⟨⟨Z488,Z4572,Z488,Z488⟩,⟨(R u93 Z1498 93),Z5954,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2314 109),Z6770,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3333,(R Z7596 u64 64),Z3333,Z3333⟩⟩,⟨⟨Z605,Z4984,Z605,Z605⟩,⟨Z1763,Z6154,Z1763,Z1763⟩,⟨(R u113 Z2519 113),(R Z6880 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3684,Z7744,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4100,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1091,(R (R Z5425 u22 22) u23 23),Z1091,Z1091⟩,⟨Z1966,(R Z6446 u64 64),Z1966,Z1966⟩,⟨(R u56 (R u24 Z2844 24) 56),Z7266,(R u56 (R u24 Z2844 24) 56),(R u56 (R u24 Z2844 24) 56)⟩⟩,⟨⟨(R Z269 u8 8),(R Z4427 u32 32),(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1388,(R Z5587 u32 32),Z1388,Z1388⟩,⟨(R Z2184 u108 108),(R Z6634 u108 108),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u124 (R Z3104 u108 108) 124),Z7517,(R u124 (R Z3104 u108 108) 124),(R u124 (R Z3104 u108 108) 124)⟩⟩,⟨⟨Z507,Z4671,Z507,Z507⟩,⟨Z1552,Z6000,Z1552,Z1552⟩,⟨(R u45 Z2331 45),Z6803,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3422,Z7625,Z3422,Z3422⟩⟩,⟨⟨(R Z719 u80 80),Z5016,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1820,Z6210,Z1820,Z1820⟩,⟨(R u113 Z2555 113),Z7054,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3733,(R Z7769 u108 108),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4147 u32 32),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1195 u88 88),(R (R Z5462 u22 22) u32 32),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R (R u39 Z2003 39) u47 47),Z6528,(R (R u39 Z2003 39) u47 47),(R (R u39 Z2003 39) u47 47)⟩,⟨Z2964,Z7318,Z2964,Z2964⟩⟩,⟨⟨Z293,Z4495,Z293,Z293⟩,⟨(R u20 Z1415 20),Z5667,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R Z2214 u47 47),Z6668,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨Z3206,(R Z7538 u64 64),Z3206,Z3206⟩⟩,⟨⟨Z554,(R Z4910 u32 32),Z554,Z554⟩,⟨(R (R Z1656 u80 80) u88 88),Z6034,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u109 Z2363 109),Z6834,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3498,Z7703,Z3498,Z3498⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5092 u22 22),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1836,Z6258,Z1836,Z1836⟩,⟨(R u113 Z2612 113),(R Z7127 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3826,Z7787,Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4187,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1311,(R Z5508 u22 22),Z1311,Z1311⟩,⟨(R (R Z2077 u103 103) u120 120),Z6558,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨Z2997,(R Z7363 u108 108),Z2997,Z2997⟩⟩,⟨⟨(R u1 Z408 1),(R Z4534 u32 32),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1469 29),(R Z5738 u32 32),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2247,(R Z6712 u64 64),Z2247,Z2247⟩,⟨Z3293,(R Z7560 u64 64),Z3293,Z3293⟩⟩,⟨⟨Z573,(R Z4961 u22 22),Z573,Z573⟩,⟨Z1733,Z6106,Z1733,Z1733⟩,⟨(R (R Z2486 u80 80) u108 108),(R Z6856 u108 108),(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,⟨Z3641,Z7723,Z3641,Z3641⟩⟩,⟨⟨(R Z984 u84 84),(R Z5114 u23 23),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R Z1866 u108 108),Z6360,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u113 Z2719 113),(R Z7162 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3875,Z7810,Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4075,(R Z7848 u64 64),(R u1 Z18 1)⟩,⟨(R u24 (R u20 Z1006 20) 24),Z5172,(R u24 (R u20 Z1006 20) 24),(R u24 (R u20 Z1006 20) 24)⟩,⟨Z1946,Z6416,Z1946,Z1946⟩,⟨Z2787,Z7243,Z2787,Z2787⟩⟩,⟨⟨(R Z191 u84 84),(R Z4368 u22 22),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1356,(R Z5552 u23 23),Z1356,Z1356⟩,⟨Z2152,(R Z6604 u108 108),Z2152,Z2152⟩,⟨(R u124 Z3083 124),Z7492,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z495,Z4599,Z495,Z495⟩,⟨(R u29 Z1507 29),Z5966,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2318 109),Z6774,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3351,Z7601,Z3351,Z3351⟩⟩,⟨⟨(R Z615 u108 108),Z4996,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1773,Z6170,Z1773,Z1773⟩,⟨(R u49 Z2525 49),(R Z6991 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3708,(R Z7749 u108 108),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4114,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1142 u88 88),(R (R Z5432 u22 22) u32 32),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1972,Z6498,Z1972,Z1972⟩,⟨(R u56 Z2852 56),(R (R Z7277 u64 64) u108 108),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R u72 Z276 72),Z4435,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1395,(R Z5603 u32 32),Z1395,Z1395⟩,⟨(R Z2188 u108 108),(R Z6642 u108 108),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7523,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z511,Z4687,Z511,Z511⟩,⟨(R u29 (R u15 Z1569 15) 29),Z6008,(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨(R u45 Z2335 45),Z6809,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3456,Z7688,Z3456,Z3456⟩⟩,⟨⟨(R u16 (R u15 Z729 15) 16),Z5024,(R u16 (R u15 Z729 15) 16),(R u16 (R u15 Z729 15) 16)⟩,⟨Z1824,Z6218,Z1824,Z1824⟩,⟨Z2574,Z7085,Z2574,Z2574⟩,⟨Z3739,Z7773,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4155,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1199 u88 88),(R Z5468 u22 22),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u56 (R u39 Z2033 39) 56),Z6535,(R u56 (R u39 Z2033 39) 56),(R u56 (R u39 Z2033 39) 56)⟩,⟨(R u124 Z2975 124),Z7345,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u72 Z332 72),(R Z4514 u32 32),(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R (R Z1436 u32 32) u60 60),(R Z5710 u32 32),(R (R Z1436 u32 32) u60 60),(R (R Z1436 u32 32) u60 60)⟩,⟨Z2232,Z6678,Z2232,Z2232⟩,⟨Z3211,Z7543,Z3211,Z3211⟩⟩,⟨⟨(R Z561 u79 79),Z4915,(R Z561 u79 79),(R Z561 u79 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6058,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u109 Z2411 109),Z6840,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3566,Z7707,Z3566,Z3566⟩⟩,⟨⟨(R Z908 u22 22),(R Z5097 u22 22),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1843,(R Z6268 u108 108),Z1843,Z1843⟩,⟨(R u113 Z2616 113),Z7132,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3848,(R Z7793 u64 64),Z3848,Z3848⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4323 u22 22),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1327,(R Z5516 u23 23),Z1327,Z1327⟩,⟨(R u45 Z2090 45),(R Z6566 u64 64),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R Z3020 u60 60),(R Z7370 u108 108),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4546 u32 32),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1486 93),(R Z5752 u32 32),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2255,Z6742,Z2255,Z2255⟩,⟨Z3300,Z7579,Z3300,Z3300⟩⟩,⟨⟨(R u16 Z577 16),(R Z4967 u23 23),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1737,Z6120,Z1737,Z1737⟩,⟨(R u113 Z2506 113),(R Z6864 u108 108),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3649,(R Z7729 u64 64),Z3649,Z3649⟩⟩,⟨⟨(R u24 (R u20 Z990 20) 24),Z5122,(R u24 (R u20 Z990 20) 24),(R u24 (R u20 Z990 20) 24)⟩,⟨(R u45 (R u39 Z1873 39) 45),Z6368,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u56 Z2737 56),Z7180,(R u56 Z2737 56),(R u56 Z2737 56)⟩,⟨Z3880,(R Z7818 u108 108),Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4082,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1042,Z5185,Z1042,Z1042⟩,⟨Z1950,(R Z6424 u108 108),Z1950,Z1950⟩,⟨Z2831,(R Z7250 u108 108),Z2831,Z2831⟩⟩,⟨⟨(R u65 Z226 65),(R Z4382 u23 23),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1360,(R Z5566 u23 23),Z1360,Z1360⟩,⟨Z2159,Z6612,Z2159,Z2159⟩,⟨(R u124 Z3091 124),Z7496,(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨Z499,Z4619,Z499,Z499⟩,⟨(R u93 Z1529 93),Z5980,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2322 109),Z6795,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3372,Z7607,Z3372,Z3372⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z5005 u32 32),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1811,Z6194,Z1811,Z1811⟩,⟨(R u49 Z2531 49),Z7003,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3718,Z7754,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4130 u22 22),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1146,(R Z5441 u22 22),Z1146,Z1146⟩,⟨Z1976,(R Z6506 u108 108),Z1976,Z1976⟩,⟨(R (R u56 Z2861 56) u64 64),Z7285,(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨Z283,Z4451,Z283,Z283⟩,⟨Z1406,Z5632,Z1406,Z1406⟩,⟨Z2197,(R (R Z6652 u64 64) u108 108),Z2197,Z2197⟩,⟨(R Z3179 u64 64),Z7527,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z522,Z4704,Z522,Z522⟩,⟨(R u93 Z1590 93),Z6016,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2339 45),Z6813,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3463,Z7692,Z3463,Z3463⟩⟩,⟨⟨(R u16 (R u15 Z784 15) 16),Z5042,(R u16 (R u15 Z784 15) 16),(R u16 (R u15 Z784 15) 16)⟩,⟨Z1828,(R Z6232 u64 64),Z1828,Z1828⟩,⟨(R u49 Z2588 49),Z7089,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3759,(R Z7778 u108 108),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4164,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u93 Z1281 93),(R Z5480 u22 22),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2041,(R Z6542 u108 108),Z2041,Z2041⟩,⟨(R u124 Z2984 124),Z7349,(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨(R u72 Z386 72),(R Z4519 u32 32),(R u72 Z386 72),(R u72 Z386 72)⟩,⟨Z1445,(R Z5716 u32 32),Z1445,Z1445⟩,⟨(R Z2237 u108 108),(R Z6686 u64 64),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R Z3237 u47 47),(R Z7547 u108 108),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨Z565,(R (R Z4952 u22 22) u23 23),Z565,Z565⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6070,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u16 Z2453 16),Z6844,(R u16 Z2453 16),(R u16 Z2453 16)⟩,⟨Z3591,(R Z7713 u108 108),Z3591,Z3591⟩⟩,⟨⟨(R Z931 u84 84),(R Z5103 u23 23),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1850,Z6278,Z1850,Z1850⟩,⟨(R u56 (R u20 Z2647 20) 56),Z7140,(R u56 (R u20 Z2647 20) 56),(R u56 (R u20 Z2647 20) 56)⟩,⟨Z3855,(R Z7799 u108 108),Z3855,Z3855⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4328 u22 22) u32 32),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1335,(R Z5527 u23 23),Z1335,Z1335⟩,⟨(R u109 Z2121 109),(R Z6574 u108 108),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u124 Z3029 124),(R Z7377 u108 108),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z459,(R Z4551 u32 32),Z459,Z459⟩,⟨(R u93 Z1490 93),Z5774,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R Z2266 u60 60),Z6753,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R u124 Z3309 124),Z7583,(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩,⟨⟨Z581,(R Z4972 u23 23),Z581,Z581⟩,⟨Z1753,Z6132,Z1753,Z1753⟩,⟨(R u113 Z2510 113),(R (R Z6868 u64 64) u108 108),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3672,Z7735,Z3672,Z3672⟩⟩,⟨⟨(R u24 (R u20 Z994 20) 24),(R Z5139 u32 32),(R u24 (R u20 Z994 20) 24),(R u24 (R u20 Z994 20) 24)⟩,⟨(R u109 Z1906 109),Z6380,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2769,Z7206,Z2769,Z2769⟩,⟨Z3884,(R (R Z7822 u64 64) u108 108),Z3884,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4094,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u93 Z1077 93),(R (R (R Z5420 u22 22) u23 23) u32 32),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1960,Z6434,Z1960,Z1960⟩,⟨(R (R Z2837 u103 103) u120 120),(R Z7258 u108 108),(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨Z244,(R Z4404 u23 23),Z244,Z244⟩,⟨Z1380,(R Z5576 u23 23),Z1380,Z1380⟩,⟨Z2171,Z6620,Z2171,Z2171⟩,⟨(R u124 Z3100 124),Z7513,(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨Z503,Z4655,Z503,Z503⟩,⟨(R u93 Z1533 93),Z5992,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2326 109),(R Z6799 u108 108),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3378,(R (R Z7617 u64 64) u108 108),Z3378,Z3378⟩⟩,⟨⟨(R Z696 u13 13),(R Z5011 u32 32),(R Z696 u13 13),(R Z696 u13 13)⟩,⟨Z1815,Z6202,Z1815,Z1815⟩,⟨(R u113 Z2551 113),(R Z7017 u108 108),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3725,Z7759,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4136 u23 23),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1191,(R (R Z5455 u22 22) u32 32),Z1191,Z1191⟩,⟨(R u39 Z1996 39),Z6514,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨Z2942,Z7311,Z2942,Z2942⟩⟩,⟨⟨(R u72 Z287 72),(R Z4470 u32 32),(R u72 Z287 72),(R u72 Z287 72)⟩,⟨Z1410,(R Z5656 u32 32),Z1410,Z1410⟩,⟨Z2209,Z6660,Z2209,Z2209⟩,⟨Z3183,Z7533,Z3183,Z3183⟩⟩,⟨⟨Z542,Z4732,Z542,Z542⟩,⟨Z1645,Z6024,Z1645,Z1645⟩,⟨(R u109 Z2359 109),Z6830,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3472,(R Z7698 u108 108),Z3472,Z3472⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5088 u22 22) u23 23),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1832,Z6250,Z1832,Z1832⟩,⟨(R u113 Z2602 113),Z7101,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3767,Z7783,Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4170,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u93 Z1293 93),(R Z5497 u22 22),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2067,Z6550,Z2067,Z2067⟩,⟨(R u124 Z2988 124),Z7354,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R (R (R u72 Z403 72) u80 80) u88 88),(R Z4528 u32 32),(R (R (R u72 Z403 72) u80 80) u88 88),(R (R (R u72 Z403 72) u80 80) u88 88)⟩,⟨(R u124 Z1452 124),(R Z5732 u32 32),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨Z2241,(R Z6700 u64 64),Z2241,Z2241⟩,⟨Z3260,Z7553,Z3260,Z3260⟩⟩,⟨⟨Z569,(R Z4956 u22 22),Z569,Z569⟩,⟨Z1712,Z6082,Z1712,Z1712⟩,⟨(R Z2482 u108 108),Z6850,(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3633,(R (R Z7717 u64 64) u108 108),Z3633,Z3633⟩⟩,⟨⟨(R Z962 u23 23),(R Z5108 u23 23),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z1857,(R Z6292 u64 64),Z1857,Z1857⟩,⟨(R u49 Z2688 49),(R Z7153 u108 108),(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3866,Z7804,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),(R Z4342 u22 22),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1345,(R (R Z5535 u23 23) u32 32),Z1345,Z1345⟩,⟨Z2136,Z6582,Z2136,Z2136⟩,⟨(R u124 Z3033 124),Z7383,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z475,Z4566,Z475,Z475⟩,⟨(R u93 Z1494 93),Z5797,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2299 45),Z6761,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3324,Z7589,Z3324,Z3324⟩⟩,⟨⟨Z585,(R Z4978 u23 23),Z585,Z585⟩,⟨Z1759,(R Z6142 u108 108),Z1759,Z1759⟩,⟨(R u113 Z2514 113),Z6874,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3679,(R Z7740 u64 64),Z3679,Z3679⟩⟩,⟨⟨(R u20 Z998 20),(R Z5146 u32 32),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1930,Z6394,Z1930,Z1930⟩,⟨Z2779,Z7212,Z2779,Z2779⟩,⟨Z4051,(R (R Z7829 u64 64) u108 108),Z4051,Z4051⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4068 u23 23),Z7844,(R u1 Z5 1)⟩,⟨(R u20 Z1003 20),Z5155,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1940,Z6410,Z1940,Z1940⟩,⟨(R Z2784 u120 120),Z7240,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R u72 Z180 72),(R Z4362 u22 22),(R u72 Z180 72),(R u72 Z180 72)⟩,⟨Z1353,(R Z5544 u23 23),Z1353,Z1353⟩,⟨Z2146,Z6594,Z2146,Z2146⟩,⟨(R u124 Z3079 124),(R Z7394 u64 64),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z489,Z4587,Z489,Z489⟩,⟨(R u93 Z1499 93),Z5958,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2315 109),Z6771,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3335,Z7597,Z3335,Z3335⟩⟩,⟨⟨(R Z612 u80 80),Z4986,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1765,Z6156,Z1765,Z1765⟩,⟨(R u113 Z2521 113),(R Z6882 u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3686,Z7745,Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4102,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1128,(R (R Z5426 u22 22) u23 23),Z1128,Z1128⟩,⟨Z1967,(R Z6448 u64 64),Z1967,Z1967⟩,⟨(R u56 Z2846 56),(R Z7272 u108 108),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R (R Z270 u8 8) u22 22),(R Z4428 u32 32),(R (R Z270 u8 8) u22 22),(R (R Z270 u8 8) u22 22)⟩,⟨Z1391,(R Z5598 u32 32),Z1391,Z1391⟩,⟨(R Z2185 u108 108),(R Z6636 u108 108),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7518,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z508,Z4672,Z508,Z508⟩,⟨Z1553,(R Z6002 u108 108),Z1553,Z1553⟩,⟨(R u45 Z2332 45),(R Z6805 u64 64),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3427,(R Z7626 u64 64),Z3427,Z3427⟩⟩,⟨⟨(R Z720 u80 80),Z5019,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1821,Z6212,Z1821,Z1821⟩,⟨(R u113 Z2556 113),Z7063,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3735,Z7770,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4148 u32 32),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1196 u88 88),(R (R Z5463 u22 22) u32 32),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2030,(R Z6530 u64 64),Z2030,Z2030⟩,⟨Z2965,(R Z7319 u64 64),Z2965,Z2965⟩⟩,⟨⟨Z298,Z4496,Z298,Z298⟩,⟨Z1416,Z5693,Z1416,Z1416⟩,⟨Z2229,(R Z6672 u64 64),Z2229,Z2229⟩,⟨Z3207,(R Z7539 u108 108),Z3207,Z3207⟩⟩,⟨⟨Z558,Z4911,Z558,Z558⟩,⟨(R (R Z1657 u80 80) u88 88),Z6046,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u109 Z2364 109),Z6835,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3521,(R Z7704 u64 64),Z3521,Z3521⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5093 u22 22),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1837,Z6260,Z1837,Z1837⟩,⟨(R u113 Z2613 113),Z7128,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3829,Z7789,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4188,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1321,(R (R Z5510 u23 23) u32 32),Z1321,Z1321⟩,⟨Z2083,Z6560,Z2083,Z2083⟩,⟨Z2999,Z7364,Z2999,Z2999⟩⟩,⟨⟨(R Z429 u13 13),(R Z4535 u32 32),(R Z429 u13 13),(R Z429 u13 13)⟩,⟨(R u29 (R Z1483 u13 13) 29),(R Z5741 u32 32),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨Z2249,(R Z6730 u64 64),Z2249,Z2249⟩,⟨Z3294,(R Z7563 u64 64),Z3294,Z3294⟩⟩,⟨⟨Z574,(R Z4964 u22 22),Z574,Z574⟩,⟨Z1734,Z6114,Z1734,Z1734⟩,⟨(R (R Z2487 u80 80) u108 108),Z6857,(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,⟨Z3642,Z7724,Z3642,Z3642⟩⟩,⟨⟨(R Z985 u84 84),(R Z5116 u32 32),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R Z1868 u108 108),Z6362,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u113 Z2726 113),Z7163,(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3876,(R Z7811 u64 64),Z3876,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4078 u32 32),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u24 (R u20 Z1007 20) 24),Z5173,(R u24 (R u20 Z1007 20) 24),(R u24 (R u20 Z1007 20) 24)⟩,⟨Z1947,Z6418,Z1947,Z1947⟩,⟨(R u56 (R u39 Z2790 39) 56),(R Z7247 u64 64),(R u56 (R u39 Z2790 39) 56),(R u56 (R u39 Z2790 39) 56)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4370 u23 23),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1357,(R Z5553 u23 23),Z1357,Z1357⟩,⟨Z2156,Z6606,Z2156,Z2156⟩,⟨(R u124 Z3085 124),Z7493,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨Z496,Z4603,Z496,Z496⟩,⟨(R u29 Z1510 29),Z5974,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2319 109),Z6775,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3352,(R Z7604 u64 64),Z3352,Z3352⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4997,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨Z1789,Z6180,Z1789,Z1789⟩,⟨(R u49 Z2528 49),Z6992,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3710,(R Z7750 u108 108),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4115,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1143 u88 88),(R Z5434 u22 22),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1973,Z6500,Z1973,Z1973⟩,⟨(R u56 (R u24 Z2853 24) 56),Z7278,(R u56 (R u24 Z2853 24) 56),(R u56 (R u24 Z2853 24) 56)⟩⟩,⟨⟨(R u72 Z277 72),Z4442,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1396,(R Z5606 u32 32),Z1396,Z1396⟩,⟨Z2189,(R Z6644 u108 108),Z2189,Z2189⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7524 u108 108),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z512,Z4691,Z512,Z512⟩,⟨(R u93 Z1580 93),Z6010,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2336 45),Z6810,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3458,Z7689,Z3458,Z3458⟩⟩,⟨⟨(R (R u15 (R Z750 u13 13) 15) u47 47),Z5027,(R (R u15 (R Z750 u13 13) 15) u47 47),(R (R u15 (R Z750 u13 13) 15) u47 47)⟩,⟨Z1825,Z6220,Z1825,Z1825⟩,⟨(R u49 Z2577 49),Z7086,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3741,Z7774,Z3741,Z3741⟩⟩⟩,⟨⟨⟨Z88,Z4156,Z88,Z88⟩,⟨Z1200,(R Z5474 u22 22),Z1200,Z1200⟩,⟨(R u39 Z2035 39),Z6536,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R u124 Z2976 124),(R Z7346 u108 108),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R Z4515 u32 32),(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨Z1440,(R Z5711 u32 32),Z1440,Z1440⟩,⟨Z2233,Z6680,Z2233,Z2233⟩,⟨(R (R Z3232 u47 47) u64 64),Z7544,(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨Z562,Z4916,Z562,Z562⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6062,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u109 Z2420 109),(R Z6841 u108 108),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3572,Z7708,Z3572,Z3572⟩⟩,⟨⟨Z926,(R Z5100 u22 22),Z926,Z926⟩,⟨Z1845,Z6270,Z1845,Z1845⟩,⟨(R u113 Z2617 113),Z7137,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3849,(R Z7795 u64 64),Z3849,Z3849⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4325 u22 22) u32 32),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1328,(R Z5520 u23 23),Z1328,Z1328⟩,⟨(R u109 Z2110 109),(R Z6568 u64 64),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R Z3023 u60 60),Z7372,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4547 u32 32),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1487 93),Z5756,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2257,Z6748,Z2257,Z2257⟩,⟨(R u124 Z3302 124),Z7580,(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩,⟨⟨(R u16 Z578 16),(R (R Z4968 u23 23) u32 32),(R u16 Z578 16),(R u16 Z578 16)⟩,⟨Z1749,Z6126,Z1749,Z1749⟩,⟨(R u113 Z2507 113),(R Z6865 u108 108),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3652,(R Z7731 u64 64),Z3652,Z3652⟩⟩,⟨⟨(R u20 Z991 20),(R Z5127 u32 32),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R u45 Z1879 45),(R Z6374 u108 108),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u56 Z2746 56),(R Z7181 u108 108),(R u56 Z2746 56),(R u56 Z2746 56)⟩,⟨Z3881,(R Z7819 u108 108),Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4086,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1065 u22 22) u23 23),Z5186,(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨Z1954,Z6426,Z1954,Z1954⟩,⟨(R (R Z2834 u103 103) u120 120),Z7251,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4396 u23 23),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1368,(R Z5567 u23 23),Z1368,Z1368⟩,⟨Z2160,Z6614,Z2160,Z2160⟩,⟨(R u124 Z3093 124),Z7497,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z500,Z4620,Z500,Z500⟩,⟨(R u93 Z1530 93),Z5986,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2323 109),Z6796,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3373,Z7608,Z3373,Z3373⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z5006 u32 32),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1812 u103 103),Z6196,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2532 49),(R Z7009 u108 108),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3719,Z7755,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4131 u22 22),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1147 u88 88),(R (R Z5443 u22 22) u32 32),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u39 Z1983 39),(R Z6508 u108 108),(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u49 Z2895 49),(R Z7289 u64 64),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u72 Z284 72),Z4452,(R u72 Z284 72),(R u72 Z284 72)⟩,⟨Z1407,Z5633,Z1407,Z1407⟩,⟨Z2198,Z6654,Z2198,Z2198⟩,⟨(R Z3180 u64 64),(R Z7530 u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u15 Z531 15),Z4707,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u93 Z1592 93),Z6018,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 Z2356 109),Z6815,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3464,Z7693,Z3464,Z3464⟩⟩,⟨⟨(R u16 Z790 16),Z5045,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨Z1829,Z6238,Z1829,Z1829⟩,⟨(R u49 Z2589 49),Z7091,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3760,(R Z7779 u108 108),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4166,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u93 Z1286 93),(R Z5489 u22 22),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u56 Z2042 56),(R Z6544 u108 108),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u124 Z2985 124),Z7351,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨(R u72 Z392 72),(R Z4520 u32 32),(R u72 Z392 72),(R u72 Z392 72)⟩,⟨(R u124 Z1446 124),(R Z5719 u32 32),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R Z2238 u108 108),Z6690,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3242,(R Z7550 u108 108),Z3242,Z3242⟩⟩,⟨⟨(R u16 Z566 16),(R Z4953 u22 22),(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6074 u108 108),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2456 u47 47) u64 64),(R Z6847 u64 64),(R (R Z2456 u47 47) u64 64),(R (R Z2456 u47 47) u64 64)⟩,⟨Z3613,(R Z7714 u108 108),Z3613,Z3613⟩⟩,⟨⟨(R Z932 u84 84),(R (R Z5104 u23 23) u32 32),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1851,Z6282,Z1851,Z1851⟩,⟨(R u124 Z2662 124),(R Z7145 u108 108),(R u124 Z2662 124),(R u124 Z2662 124)⟩,⟨Z3856,(R Z7800 u108 108),Z3856,Z3856⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4334 u22 22),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1336,(R Z5530 u23 23),Z1336,Z1336⟩,⟨(R u109 Z2122 109),(R Z6576 u108 108),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u124 Z3030 124),(R Z7378 u108 108),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z462,(R Z4552 u32 32),Z462,Z462⟩,⟨(R u93 Z1491 93),Z5778,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R Z2267 u60 60),(R Z6757 u108 108),(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R Z3314 u120 120),Z7584,(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩,⟨⟨(R u16 Z582 16),(R Z4973 u23 23),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1755,Z6134,Z1755,Z1755⟩,⟨(R u113 Z2511 113),Z6869,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3674,Z7736,Z3674,Z3674⟩⟩,⟨⟨(R u24 (R u20 Z995 20) 24),(R Z5141 u32 32),(R u24 (R u20 Z995 20) 24),(R u24 (R u20 Z995 20) 24)⟩,⟨(R u109 Z1917 109),Z6382,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2770,Z7207,Z2770,Z2770⟩,⟨Z3885,(R Z7823 u108 108),Z3885,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4095,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u93 Z1082 93),(R (R Z5421 u22 22) u23 23),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1962,Z6436,Z1962,Z1962⟩,⟨(R (R Z2838 u103 103) u120 120),Z7259,(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨Z247,(R Z4419 u23 23),Z247,Z247⟩,⟨Z1381,(R Z5579 u23 23),Z1381,Z1381⟩,⟨Z2180,Z6624,Z2180,Z2180⟩,⟨(R u124 (R Z3101 u108 108) 124),Z7514,(R u124 (R Z3101 u108 108) 124),(R u124 (R Z3101 u108 108) 124)⟩⟩,⟨⟨Z504,Z4656,Z504,Z504⟩,⟨(R u93 Z1534 93),Z5994,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2328 109),Z6800,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3403,Z7618,Z3403,Z3403⟩⟩,⟨⟨Z714,Z5012,Z714,Z714⟩,⟨(R Z1817 u103 103),Z6204,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2552 113),(R Z7026 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3726,Z7761,Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4138,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1192,(R (R Z5457 u22 22) u32 32),Z1192,Z1192⟩,⟨(R (R u39 Z1998 39) u47 47),Z6518,(R (R u39 Z1998 39) u47 47),(R (R u39 Z1998 39) u47 47)⟩,⟨Z2946,Z7312,Z2946,Z2946⟩⟩,⟨⟨(R u72 Z288 72),(R Z4471 u32 32),(R u72 Z288 72),(R u72 Z288 72)⟩,⟨Z1411,(R Z5657 u32 32),Z1411,Z1411⟩,⟨(R Z2210 u47 47),Z6662,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3195,Z7534,Z3195,Z3195⟩⟩,⟨⟨Z546,(R Z4906 u22 22),Z546,Z546⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z6026 u64 64),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u109 Z2360 109),Z6831,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3491,Z7699,Z3491,Z3491⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5089 u22 22),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1833,Z6252,Z1833,Z1833⟩,⟨(R u113 Z2603 113),Z7118,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3769,Z7784,Z3769,Z3769⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4171,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u93 Z1299 93),(R Z5498 u22 22),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u72 Z2069 72),Z6552,(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨Z2990,Z7356,Z2990,Z2990⟩⟩,⟨⟨(R (R (R u72 Z404 72) u80 80) u88 88),(R Z4530 u32 32),(R (R (R u72 Z404 72) u80 80) u88 88),(R (R (R u72 Z404 72) u80 80) u88 88)⟩,⟨(R u124 Z1455 124),(R Z5733 u32 32),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨Z2243,Z6702,Z2243,Z2243⟩,⟨Z3261,(R Z7556 u64 64),Z3261,Z3261⟩⟩,⟨⟨(R u16 Z570 16),(R Z4957 u22 22),(R u16 Z570 16),(R u16 Z570 16)⟩,⟨Z1723,Z6086,Z1723,Z1723⟩,⟨(R (R Z2483 u80 80) u108 108),Z6851,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,⟨Z3635,Z7718,Z3635,Z3635⟩⟩,⟨⟨Z979,(R Z5109 u23 23),Z979,Z979⟩,⟨Z1860,Z6350,Z1860,Z1860⟩,⟨(R u113 Z2708 113),(R Z7154 u108 108),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3868,(R Z7807 u64 64),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u72 Z172 72),(R Z4343 u22 22),(R u72 Z172 72),(R u72 Z172 72)⟩,⟨Z1347,(R (R Z5537 u23 23) u32 32),Z1347,Z1347⟩,⟨Z2138,Z6584,Z2138,Z2138⟩,⟨(R u124 Z3034 124),Z7384,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z478,Z4567,Z478,Z478⟩,⟨(R u93 Z1495 93),Z5800,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2306 45),(R Z6763 u64 64),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3325,(R Z7590 u108 108),Z3325,Z3325⟩⟩,⟨⟨Z593,Z4979,Z593,Z593⟩,⟨Z1760,Z6146,Z1760,Z1760⟩,⟨(R u113 Z2515 113),Z6875,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3680,(R Z7741 u108 108),Z3680,Z3680⟩⟩,⟨⟨(R u20 Z999 20),(R Z5147 u32 32),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1931,(R Z6398 u64 64),Z1931,Z1931⟩,⟨Z2780,(R Z7220 u108 108),Z2780,Z2780⟩,⟨Z4052,Z7833,Z4052,Z4052⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4070,(R Z7845 u64 64),(R u1 Z9 1)⟩,⟨(R u20 Z1004 20),Z5156,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1943,Z6412,Z1943,Z1943⟩,⟨Z2785,(R Z7241 u108 108),Z2785,Z2785⟩⟩,⟨⟨Z182,(R Z4364 u22 22),Z182,Z182⟩,⟨Z1354,(R Z5546 u23 23),Z1354,Z1354⟩,⟨Z2150,(R Z6600 u64 64),Z2150,Z2150⟩,⟨(R u124 Z3080 124),Z7490,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z491,Z4595,Z491,Z491⟩,⟨Z1500,Z5962,Z1500,Z1500⟩,⟨(R u109 Z2316 109),(R Z6772 u108 108),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3337,(R Z7598 u108 108),Z3337,Z3337⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z4990,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u39 Z1770 39),Z6162,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨Z2522,(R Z6958 u64 64),Z2522,Z2522⟩,⟨Z3688,(R Z7747 u64 64),Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4103,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1139,(R (R Z5429 u22 22) u23 23),Z1139,Z1139⟩,⟨Z1969,Z6494,Z1969,Z1969⟩,⟨(R u56 (R u24 Z2847 24) 56),(R Z7273 u108 108),(R u56 (R u24 Z2847 24) 56),(R u56 (R u24 Z2847 24) 56)⟩⟩,⟨⟨(R (R Z273 u8 8) u22 22),Z4430,(R (R Z273 u8 8) u22 22),(R (R Z273 u8 8) u22 22)⟩,⟨Z1392,(R Z5601 u32 32),Z1392,Z1392⟩,⟨(R Z2186 u108 108),(R Z6638 u108 108),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7521 u64 64),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z509,Z4675,Z509,Z509⟩,⟨(R u29 (R u15 Z1565 15) 29),(R Z6004 u108 108),(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨(R u45 Z2333 45),Z6807,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3430,(R Z7629 u64 64),Z3430,Z3430⟩⟩,⟨⟨(R Z721 u80 80),Z5020,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1822,Z6214,Z1822,Z1822⟩,⟨(R u113 Z2557 113),Z7082,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3737,Z7771,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4150,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1197 u88 88),(R Z5464 u22 22),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u39 Z2031 39),(R Z6532 u64 64),(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R Z2970 u60 60),Z7327,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z300,Z4507,Z300,Z300⟩,⟨(R u20 Z1421 20),Z5701,(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨Z2230,Z6674,Z2230,Z2230⟩,⟨Z3208,Z7540,Z3208,Z3208⟩⟩,⟨⟨(R Z559 u79 79),Z4912,(R Z559 u79 79),(R Z559 u79 79)⟩,⟨(R (R Z1658 u80 80) u88 88),Z6050,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u109 Z2365 109),(R Z6838 u64 64),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3563,(R Z7705 u108 108),Z3563,Z3563⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5095 u22 22),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1838,Z6262,Z1838,Z1838⟩,⟨(R u113 Z2614 113),(R Z7130 u108 108),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3830,(R Z7790 u64 64),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4314 u22 22) u23 23),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1322,(R Z5511 u23 23),Z1322,Z1322⟩,⟨(R u45 Z2084 45),Z6562,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z3018,Z7365,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z434 65),(R Z4536 u32 32),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1484 93),(R Z5745 u32 32),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2251,Z6735,Z2251,Z2251⟩,⟨(R u124 Z3296 124),(R Z7565 u64 64),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨Z575,(R Z4965 u22 22),Z575,Z575⟩,⟨Z1735,Z6116,Z1735,Z1735⟩,⟨(R u49 Z2492 49),Z6858,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3644,Z7725,Z3644,Z3644⟩⟩,⟨⟨(R Z986 u84 84),Z5117,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R Z1869 u108 108),Z6364,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2731,Z7165,Z2731,Z2731⟩,⟨Z3877,(R Z7814 u64 64),Z3877,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4079 u32 32),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u24 (R u20 Z1008 20) 24),Z5176,(R u24 (R u20 Z1008 20) 24),(R u24 (R u20 Z1008 20) 24)⟩,⟨Z1948,Z6420,Z1948,Z1948⟩,⟨(R u56 (R u39 Z2795 39) 56),Z7248,(R u56 (R u39 Z2795 39) 56),(R u56 (R u39 Z2795 39) 56)⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z4378 u23 23) u32 32),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1358,(R Z5554 u23 23),Z1358,Z1358⟩,⟨Z2157,Z6608,Z2157,Z2157⟩,⟨(R u124 Z3087 124),(R Z7494 u108 108),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z497,Z4604,Z497,Z497⟩,⟨(R u93 Z1527 93),Z5976,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2320 109),(R Z6778 u64 64),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3355,(R Z7605 u108 108),Z3355,Z3355⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),(R Z5002 u32 32),(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨Z1799,Z6182,Z1799,Z1799⟩,⟨(R u49 Z2529 49),(R Z6994 u108 108),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3712,(R Z7751 u108 108),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4118,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1144 u88 88),(R Z5436 u22 22),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1974,Z6502,Z1974,Z1974⟩,⟨(R u56 (R u24 Z2856 24) 56),Z7279,(R u56 (R u24 Z2856 24) 56),(R u56 (R u24 Z2856 24) 56)⟩⟩,⟨⟨Z281,Z4443,Z281,Z281⟩,⟨Z1400,(R Z5607 u32 32),Z1400,Z1400⟩,⟨Z2191,(R Z6648 u108 108),Z2191,Z2191⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7525,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u15 Z518 15),Z4692,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u93 Z1581 93),Z6012,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2337 45),(R Z6811 u108 108),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3460,(R Z7690 u108 108),Z3460,Z3460⟩⟩,⟨⟨(R u16 (R u15 Z778 15) 16),Z5036,(R u16 (R u15 Z778 15) 16),(R u16 (R u15 Z778 15) 16)⟩,⟨Z1826,Z6224,Z1826,Z1826⟩,⟨(R u49 Z2578 49),Z7087,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3756,(R Z7776 u108 108),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4162,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1254,(R Z5475 u22 22),Z1254,Z1254⟩,⟨(R u56 (R u39 Z2036 39) 56),Z6538,(R u56 (R u39 Z2036 39) 56),(R u56 (R u39 Z2036 39) 56)⟩,⟨Z2979,Z7347,Z2979,Z2979⟩⟩,⟨⟨(R u72 Z380 72),(R Z4516 u32 32),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1442,(R Z5712 u32 32),Z1442,Z1442⟩,⟨Z2235,Z6682,Z2235,Z2235⟩,⟨(R (R Z3234 u47 47) u64 64),(R Z7545 u64 64),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨(R Z563 u79 79),Z4919,(R Z563 u79 79),(R Z563 u79 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6066,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2435,Z6842,Z2435,Z2435⟩,⟨Z3575,(R Z7711 u64 64),Z3575,Z3575⟩⟩,⟨⟨Z927,(R Z5101 u22 22),Z927,Z927⟩,⟨Z1847,Z6272,Z1847,Z1847⟩,⟨Z2626,(R Z7138 u108 108),Z2626,Z2626⟩,⟨Z3852,(R Z7797 u108 108),Z3852,Z3852⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4326 u22 22) u32 32),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1330,(R Z5522 u23 23),Z1330,Z1330⟩,⟨(R u109 Z2115 109),Z6570,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u124 Z3026 124),Z7373,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4548 u32 32),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1488 93),Z5768,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2260,Z6750,Z2260,Z2260⟩,⟨(R u124 Z3303 124),(R Z7581 u108 108),(R u124 Z3303 124),(R u124 Z3303 124)⟩⟩,⟨⟨Z579,(R Z4969 u23 23),Z579,Z579⟩,⟨Z1750,Z6130,Z1750,Z1750⟩,⟨(R u113 Z2508 113),(R Z6866 u108 108),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3653,Z7733,Z3653,Z3653⟩⟩,⟨⟨(R u20 Z992 20),Z5133,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R u45 Z1880 45),(R Z6376 u108 108),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u56 Z2748 56),Z7183,(R u56 Z2748 56),(R u56 Z2748 56)⟩,⟨Z3882,(R Z7820 u108 108),Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4087,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u93 Z1070 93),(R (R Z5418 u22 22) u23 23),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1956,Z6428,Z1956,Z1956⟩,⟨(R Z2835 u120 120),Z7252,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4402 u23 23),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1369,(R Z5570 u23 23),Z1369,Z1369⟩,⟨Z2161,Z6616,Z2161,Z2161⟩,⟨(R u124 Z3096 124),Z7498,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨Z501,Z4651,Z501,Z501⟩,⟨(R u93 Z1531 93),Z5988,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2324 109),Z6797,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3375,(R Z7612 u108 108),Z3375,Z3375⟩⟩,⟨⟨Z671,(R Z5007 u32 32),Z671,Z671⟩,⟨(R Z1813 u103 103),Z6198,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2549 113),(R Z7015 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3721,Z7757,Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4134 u23 23),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1186,(R Z5449 u22 22),Z1186,Z1186⟩,⟨(R u39 Z1984 39),Z6510,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u113 Z2921 113),Z7307,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u72 Z285 72),Z4463,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1408,(R Z5653 u32 32),Z1408,Z1408⟩,⟨Z2199,Z6656,Z2199,Z2199⟩,⟨(R Z3181 u64 64),Z7531,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z536,Z4708,Z536,Z536⟩,⟨(R u93 Z1594 93),Z6020,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u109 Z2357 109),(R Z6817 u64 64),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3465,(R Z7696 u64 64),Z3465,Z3465⟩⟩,⟨⟨(R (R u16 (R Z803 u8 8) 16) u32 32),Z5049,(R (R u16 (R Z803 u8 8) 16) u32 32),(R (R u16 (R Z803 u8 8) 16) u32 32)⟩,⟨Z1830,Z6240,Z1830,Z1830⟩,⟨(R u49 Z2590 49),Z7093,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3762,(R (R Z7781 u64 64) u108 108),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4167,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u93 Z1287 93),(R Z5492 u22 22),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u56 Z2044 56),Z6546,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u124 Z2986 124),(R Z7352 u64 64),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R (R (R u72 Z400 72) u80 80) u88 88),(R Z4526 u32 32),(R (R (R u72 Z400 72) u80 80) u88 88),(R (R (R u72 Z400 72) u80 80) u88 88)⟩,⟨(R u124 Z1449 124),(R Z5720 u32 32),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R Z2239 u108 108),Z6692,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3258,(R (R Z7551 u64 64) u108 108),Z3258,Z3258⟩⟩,⟨⟨Z567,(R Z4954 u22 22),Z567,Z567⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6078,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2469,Z6848,Z2469,Z2469⟩,⟨Z3620,(R Z7715 u108 108),Z3620,Z3620⟩⟩,⟨⟨(R Z933 u84 84),(R Z5105 u23 23),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1854,Z6284,Z1854,Z1854⟩,⟨(R u124 Z2668 124),Z7146,(R u124 Z2668 124),(R u124 Z2668 124)⟩,⟨Z3857,(R Z7801 u108 108),Z3857,Z3857⟩⟩⟩,⟨⟨⟨Z141,(R Z4335 u22 22),Z141,Z141⟩,⟨Z1341,(R (R Z5532 u23 23) u32 32),Z1341,Z1341⟩,⟨(R u109 Z2128 109),Z6578,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u124 Z3031 124),(R Z7379 u108 108),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z471,Z4556,Z471,Z471⟩,⟨(R u93 Z1492 93),Z5781,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R Z2268 u60 60),Z6758,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨Z3317,(R Z7587 u64 64),Z3317,Z3317⟩⟩,⟨⟨(R u16 Z583 16),(R Z4974 u23 23),(R u16 Z583 16),(R u16 Z583 16)⟩,⟨Z1756,Z6136,Z1756,Z1756⟩,⟨(R u113 Z2512 113),Z6870,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3675,Z7737,Z3675,Z3675⟩⟩,⟨⟨(R u24 (R u20 Z996 20) 24),(R Z5142 u32 32),(R u24 (R u20 Z996 20) 24),(R u24 (R u20 Z996 20) 24)⟩,⟨(R Z1920 u103 103),Z6386,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2777,(R Z7208 u108 108),Z2777,Z2777⟩,⟨Z3970,(R Z7825 u108 108),Z3970,Z3970⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4098,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u93 Z1083 93),(R (R Z5422 u22 22) u23 23),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1963,Z6438,Z1963,Z1963⟩,⟨(R u56 Z2841 56),Z7260,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z265,Z4422,Z265,Z265⟩,⟨Z1383,(R Z5580 u23 23),Z1383,Z1383⟩,⟨Z2182,(R Z6630 u108 108),Z2182,Z2182⟩,⟨(R u124 (R Z3102 u108 108) 124),(R Z7515 u108 108),(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩,⟨⟨Z505,Z4667,Z505,Z505⟩,⟨(R u93 Z1535 93),Z5996,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨Z2329,Z6801,Z2329,Z2329⟩,⟨Z3413,(R Z7622 u64 64),Z3413,Z3413⟩⟩,⟨⟨Z715,Z5014,Z715,Z715⟩,⟨Z1818,(R Z6206 u108 108),Z1818,Z1818⟩,⟨(R u113 Z2553 113),Z7029,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3729,(R Z7762 u64 64),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4143,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1193,(R (R Z5458 u22 22) u32 32),Z1193,Z1193⟩,⟨(R (R u39 Z1999 39) u47 47),Z6520,(R (R u39 Z1999 39) u47 47),(R (R u39 Z1999 39) u47 47)⟩,⟨Z2952,(R Z7313 u108 108),Z2952,Z2952⟩⟩,⟨⟨(R u72 Z289 72),(R Z4472 u32 32),(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1412,(R Z5658 u32 32),Z1412,Z1412⟩,⟨(R Z2211 u47 47),Z6664,(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨Z3198,Z7535,Z3198,Z3198⟩⟩,⟨⟨Z547,(R Z4907 u23 23),Z547,Z547⟩,⟨(R Z1654 u88 88),(R Z6028 u64 64),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u109 Z2361 109),(R Z6832 u108 108),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3495,Z7700,Z3495,Z3495⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5090 u22 22),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1834,Z6254,Z1834,Z1834⟩,⟨(R u113 Z2604 113),Z7120,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3773,Z7785,Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4172,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1304,(R Z5501 u22 22),Z1304,Z1304⟩,⟨(R u72 Z2071 72),Z6554,(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨Z2991,Z7357,Z2991,Z2991⟩⟩,⟨⟨(R (R (R u72 Z405 72) u80 80) u88 88),(R Z4531 u32 32),(R (R (R u72 Z405 72) u80 80) u88 88),(R (R (R u72 Z405 72) u80 80) u88 88)⟩,⟨(R u124 Z1458 124),(R Z5736 u32 32),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨Z2244,Z6704,Z2244,Z2244⟩,⟨Z3263,Z7558,Z3263,Z3263⟩⟩,⟨⟨(R u16 Z571 16),(R Z4959 u22 22),(R u16 Z571 16),(R u16 Z571 16)⟩,⟨Z1729,Z6090,Z1729,Z1729⟩,⟨(R (R Z2484 u80 80) u108 108),Z6852,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,⟨Z3637,Z7719,Z3637,Z3637⟩⟩,⟨⟨Z980,(R Z5110 u23 23),Z980,Z980⟩,⟨Z1863,Z6352,Z1863,Z1863⟩,⟨(R u113 Z2713 113),Z7158,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3873,Z7808,Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u72 Z174 72),(R Z4350 u22 22),(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z1348,(R (R Z5540 u23 23) u32 32),Z1348,Z1348⟩,⟨Z2139,Z6586,Z2139,Z2139⟩,⟨(R u124 Z3035 124),Z7386,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z483,Z4568,Z483,Z483⟩,⟨(R u93 Z1496 93),Z5842,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u47 47),Z6765,(R (R u45 (R Z2312 u13 13) 45) u47 47),(R (R u45 (R Z2312 u13 13) 45) u47 47)⟩,⟨Z3326,Z7591,Z3326,Z3326⟩⟩,⟨⟨Z594,(R Z4980 u32 32),Z594,Z594⟩,⟨Z1761,Z6148,Z1761,Z1761⟩,⟨(R u113 Z2516 113),Z6876,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3682,Z7742,Z3682,Z3682⟩⟩,⟨⟨(R u24 (R u20 Z1000 20) 24),Z5148,(R u24 (R u20 Z1000 20) 24),(R u24 (R u20 Z1000 20) 24)⟩,⟨Z1934,(R Z6400 u64 64),Z1934,Z1934⟩,⟨(R Z2781 u120 120),Z7222,(R Z2781 u120 120),(R Z2781 u120 120)⟩,⟨(R Z4062 u22 22),Z7835,(R Z4062 u22 22),(R Z4062 u22 22)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4074,Z7846,(R u1 Z11 1)⟩,⟨(R u20 Z1005 20),Z5160,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1945,Z6414,Z1945,Z1945⟩,⟨(R Z2786 u120 120),Z7242,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R u72 Z185 72),(R Z4367 u22 22),(R u72 Z185 72),(R u72 Z185 72)⟩,⟨Z1355,(R Z5549 u23 23),Z1355,Z1355⟩,⟨Z2151,(R Z6602 u108 108),Z2151,Z2151⟩,⟨(R u124 Z3082 124),Z7491,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨Z492,Z4596,Z492,Z492⟩,⟨(R u29 Z1506 29),Z5964,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2317 109),Z6773,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3341,Z7599,Z3341,Z3341⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),(R Z4991 u32 32),(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u39 Z1771 39),Z6164,(R u39 Z1771 39),(R u39 Z1771 39)⟩,⟨(R u49 Z2524 49),Z6986,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3707,(R Z7748 u108 108),Z3707,Z3707⟩⟩⟩,⟨⟨⟨Z35,Z4104,Z35,Z35⟩,⟨Z1140,(R (R Z5430 u22 22) u23 23),Z1140,Z1140⟩,⟨Z1971,Z6496,Z1971,Z1971⟩,⟨(R u56 (R u24 Z2850 24) 56),(R Z7274 u108 108),(R u56 (R u24 Z2850 24) 56),(R u56 (R u24 Z2850 24) 56)⟩⟩,⟨⟨(R u72 Z275 72),Z4434,(R u72 Z275 72),(R u72 Z275 72)⟩,⟨Z1394,(R Z5602 u32 32),Z1394,Z1394⟩,⟨Z2187,(R Z6640 u108 108),Z2187,Z2187⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7522,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z510,Z4676,Z510,Z510⟩,⟨(R u29 Z1566 29),Z6006,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2334 45),Z6808,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3452,(R Z7631 u64 64),Z3452,Z3452⟩⟩,⟨⟨Z722,Z5022,Z722,Z722⟩,⟨Z1823,Z6216,Z1823,Z1823⟩,⟨(R u113 Z2558 113),Z7084,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3738,Z7772,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4151,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1198 u88 88),(R Z5467 u22 22),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u39 Z2032 39),Z6534,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u124 Z2973 124),Z7344,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R u72 Z329 72),Z4511,(R u72 Z329 72),(R u72 Z329 72)⟩,⟨(R u20 Z1427 20),(R Z5708 u32 32),(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨Z2231,Z6676,Z2231,Z2231⟩,⟨Z3209,Z7542,Z3209,Z3209⟩⟩,⟨⟨(R Z560 u79 79),Z4914,(R Z560 u79 79),(R Z560 u79 79)⟩,⟨Z1659,Z6052,Z1659,Z1659⟩,⟨(R u109 Z2409 109),Z6839,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3564,Z7706,Z3564,Z3564⟩⟩,⟨⟨Z883,(R Z5096 u22 22),Z883,Z883⟩,⟨Z1840,(R Z6266 u108 108),Z1840,Z1840⟩,⟨(R u113 Z2615 113),Z7131,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3843,Z7792,Z3843,Z3843⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4316 u22 22) u23 23),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1323,(R Z5512 u23 23),Z1323,Z1323⟩,⟨(R u45 Z2089 45),Z6564,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨Z3019,Z7368,Z3019,Z3019⟩⟩,⟨⟨(R u65 Z440 65),(R Z4545 u32 32),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1485 93),(R Z5746 u32 32),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2253,Z6738,Z2253,Z2253⟩,⟨(R u124 Z3297 124),Z7578,(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩,⟨⟨(R u16 Z576 16),(R Z4966 u23 23),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1736,Z6118,Z1736,Z1736⟩,⟨(R u49 Z2505 49),(R Z6863 u108 108),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3647,(R Z7726 u64 64),Z3647,Z3647⟩⟩,⟨⟨Z988,Z5121,Z988,Z988⟩,⟨(R Z1870 u108 108),Z6366,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2734,Z7177,Z2734,Z2734⟩,⟨Z3878,(R Z7816 u64 64),Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4080 u32 32),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u20 Z1009 20),Z5182,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1949,(R Z6422 u108 108),Z1949,Z1949⟩,⟨Z2828,Z7249,Z2828,Z2828⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4379 u23 23) u32 32),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1359,(R Z5557 u23 23),Z1359,Z1359⟩,⟨Z2158,Z6610,Z2158,Z2158⟩,⟨(R u124 Z3089 124),Z7495,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z498,Z4615,Z498,Z498⟩,⟨(R u93 Z1528 93),Z5978,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2321 109),Z6793,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3359,Z7606,Z3359,Z3359⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z5003 u32 32),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1800,Z6192,Z1800,Z1800⟩,⟨(R u49 Z2530 49),(R Z7002 u108 108),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3716,(R (R Z7753 u64 64) u108 108),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4119,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1145 u88 88),(R Z5438 u22 22),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1975,Z6504,Z1975,Z1975⟩,⟨(R u56 (R u24 Z2859 24) 56),Z7284,(R u56 (R u24 Z2859 24) 56),(R u56 (R u24 Z2859 24) 56)⟩⟩,⟨⟨Z282,Z4446,Z282,Z282⟩,⟨Z1403,Z5612,Z1403,Z1403⟩,⟨Z2192,(R (R Z6651 u64 64) u108 108),Z2192,Z2192⟩,⟨Z3158,Z7526,Z3158,Z3158⟩⟩,⟨⟨(R u15 Z519 15),Z4703,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u93 Z1583 93),Z6014,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u45 Z2338 45),Z6812,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3462,Z7691,Z3462,Z3462⟩⟩,⟨⟨(R u16 (R u15 Z781 15) 16),Z5037,(R u16 (R u15 Z781 15) 16),(R u16 (R u15 Z781 15) 16)⟩,⟨Z1827,(R Z6230 u64 64),Z1827,Z1827⟩,⟨(R u49 Z2587 49),(R Z7088 u108 108),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3758,(R Z7777 u108 108),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4163,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u29 Z1255 29),(R Z5476 u22 22),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u56 (R u39 Z2038 39) 56),Z6540,(R u56 (R u39 Z2038 39) 56),(R u56 (R u39 Z2038 39) 56)⟩,⟨(R u124 Z2983 124),Z7348,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R u72 Z383 72),(R Z4518 u32 32),(R u72 Z383 72),(R u72 Z383 72)⟩,⟨(R u124 Z1443 124),(R Z5715 u32 32),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R Z2236 u108 108),Z6684,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R (R Z3235 u47 47) u64 64),(R Z7546 u108 108),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨(R Z564 u79 79),Z4920,(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6068,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u16 Z2448 16),Z6843,(R u16 Z2448 16),(R u16 Z2448 16)⟩,⟨Z3585,(R Z7712 u108 108),Z3585,Z3585⟩⟩,⟨⟨(R Z930 u84 84),(R Z5102 u23 23),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1848,Z6274,Z1848,Z1848⟩,⟨Z2628,Z7139,Z2628,Z2628⟩,⟨Z3854,(R Z7798 u108 108),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4327 u22 22) u32 32),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1332,(R Z5526 u23 23),Z1332,Z1332⟩,⟨(R u109 Z2116 109),Z6572,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u124 Z3028 124),Z7375,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z455,(R Z4550 u32 32),Z455,Z455⟩,⟨(R u93 Z1489 93),Z5769,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R Z2263 u60 60),Z6751,(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨Z3306,Z7582,Z3306,Z3306⟩⟩,⟨⟨Z580,(R Z4970 u23 23),Z580,Z580⟩,⟨Z1751,Z6131,Z1751,Z1751⟩,⟨(R u113 Z2509 113),(R Z6867 u108 108),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3671,(R Z7734 u108 108),Z3671,Z3671⟩⟩,⟨⟨(R u20 Z993 20),(R Z5138 u32 32),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R u109 Z1905 109),Z6378,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2768,(R Z7187 u64 64),Z2768,Z2768⟩,⟨Z3883,(R Z7821 u108 108),Z3883,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4088,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u93 Z1076 93),(R (R Z5419 u22 22) u23 23),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1957,Z6430,Z1957,Z1957⟩,⟨(R (R Z2836 u103 103) u120 120),Z7257,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4403 u23 23),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1370,(R Z5575 u23 23),Z1370,Z1370⟩,⟨Z2162,Z6618,Z2162,Z2162⟩,⟨(R u124 (R Z3099 u108 108) 124),(R Z7500 u64 64),(R u124 (R Z3099 u108 108) 124),(R u124 (R Z3099 u108 108) 124)⟩⟩,⟨⟨Z502,Z4652,Z502,Z502⟩,⟨(R u93 Z1532 93),Z5990,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2325 109),Z6798,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3376,(R Z7613 u108 108),Z3376,Z3376⟩⟩,⟨⟨(R u16 Z682 16),(R Z5010 u32 32),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R Z1814 u103 103),Z6200,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2550 113),(R Z7016 u108 108),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3722,(R Z7758 u64 64),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4135 u23 23),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1187,(R (R Z5454 u22 22) u32 32),Z1187,Z1187⟩,⟨(R u39 Z1987 39),Z6512,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u113 Z2933 113),Z7309,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u72 Z286 72),Z4466,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1409,(R Z5654 u32 32),Z1409,Z1409⟩,⟨Z2203,Z6658,Z2203,Z2203⟩,⟨(R Z3182 u64 64),(R Z7532 u108 108),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z541,Z4731,Z541,Z541⟩,⟨(R Z1604 u79 79),Z6022,(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨(R u109 Z2358 109),Z6829,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3467,Z7697,Z3467,Z3467⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5050,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1831,Z6242,Z1831,Z1831⟩,⟨(R u49 Z2591 49),(R Z7094 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3763,Z7782,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4168,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u93 Z1292 93),(R Z5494 u22 22),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u56 Z2047 56),Z6548,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u124 Z2987 124),Z7353,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R (R u72 Z401 72) u80 80),(R Z4527 u32 32),(R (R u72 Z401 72) u80 80),(R (R u72 Z401 72) u80 80)⟩,⟨Z1451,(R Z5723 u32 32),Z1451,Z1451⟩,⟨(R Z2240 u108 108),Z6696,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3259,Z7552,Z3259,Z3259⟩⟩,⟨⟨Z568,(R (R Z4955 u22 22) u32 32),Z568,Z568⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6080,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2475,(R Z6849 u108 108),Z2475,Z2475⟩,⟨Z3632,(R Z7716 u108 108),Z3632,Z3632⟩⟩,⟨⟨Z936,(R Z5106 u23 23),Z936,Z936⟩,⟨Z1856,Z6288,Z1856,Z1856⟩,⟨(R (R Z2677 u84 84) u120 120),(R Z7152 u108 108),(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩,⟨Z3861,Z7803,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),(R Z4336 u22 22),(R u20 Z161 20),(R u20 Z161 20)⟩,⟨Z1344,(R (R Z5533 u23 23) u32 32),Z1344,Z1344⟩,⟨Z2133,Z6580,Z2133,Z2133⟩,⟨(R u124 Z3032 124),(R (R Z7382 u64 64) u108 108),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z472,Z4564,Z472,Z472⟩,⟨(R u93 Z1493 93),Z5782,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2298 45),Z6759,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3323,Z7588,Z3323,Z3323⟩⟩,⟨⟨(R u16 Z584 16),(R Z4977 u23 23),(R u16 Z584 16),(R u16 Z584 16)⟩,⟨Z1758,Z6140,Z1758,Z1758⟩,⟨(R u113 Z2513 113),(R Z6873 u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3677,Z7738,Z3677,Z3677⟩⟩,⟨⟨(R u20 Z997 20),(R Z5143 u32 32),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1924,Z6392,Z1924,Z1924⟩,⟨Z2778,Z7210,Z2778,Z2778⟩,⟨Z4050,(R (R Z7826 u64 64) u108 108),Z4050,Z4050⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4099,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u93 Z1088 93),(R (R Z5424 u22 22) u23 23),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1964,Z6440,Z1964,Z1964⟩,⟨(R u56 Z2843 56),(R Z7265 u108 108),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R (R Z268 u8 8) u22 22),(R Z4426 u32 32),(R (R Z268 u8 8) u22 22),(R (R Z268 u8 8) u22 22)⟩,⟨Z1386,(R Z5586 u23 23),Z1386,Z1386⟩,⟨(R Z2183 u108 108),(R Z6632 u108 108),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u124 (R Z3103 u108 108) 124),Z7516,(R u124 (R Z3103 u108 108) 124),(R u124 (R Z3103 u108 108) 124)⟩⟩,⟨⟨Z506,Z4668,Z506,Z506⟩,⟨(R u93 Z1536 93),Z5998,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2330 45),Z6802,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3417,Z7624,Z3417,Z3417⟩⟩,⟨⟨(R Z718 u80 80),Z5015,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1819,(R Z6208 u108 108),Z1819,Z1819⟩,⟨(R u113 Z2554 113),Z7039,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3730,(R Z7765 u64 64),Z3730,Z3730⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4146 u32 32),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1194,(R (R Z5459 u22 22) u32 32),Z1194,Z1194⟩,⟨(R (R u39 Z2001 39) u47 47),Z6524,(R (R u39 Z2001 39) u47 47),(R (R u39 Z2001 39) u47 47)⟩,⟨Z2953,Z7314,Z2953,Z2953⟩⟩,⟨⟨Z291,Z4494,Z291,Z291⟩,⟨Z1413,(R Z5661 u32 32),Z1413,Z1413⟩,⟨(R Z2212 u47 47),Z6666,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3205,Z7537,Z3205,Z3205⟩⟩,⟨⟨Z548,Z4908,Z548,Z548⟩,⟨(R Z1655 u80 80),Z6030,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u109 Z2362 109),Z6833,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3496,Z7701,Z3496,Z3496⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5091 u22 22) u32 32),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1835,Z6256,Z1835,Z1835⟩,⟨(R u113 Z2605 113),Z7122,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3823,(R Z7786 u64 64),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4183,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1307,(R Z5502 u22 22),Z1307,Z1307⟩,⟨(R u72 Z2074 72),Z6556,(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨Z2992,Z7362,Z2992,Z2992⟩⟩,⟨⟨Z406,(R Z4532 u32 32),Z406,Z406⟩,⟨(R Z1460 u84 84),(R Z5737 u32 32),(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨Z2246,(R Z6708 u64 64),Z2246,Z2246⟩,⟨(R u124 Z3291 124),Z7559,(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨(R u16 Z572 16),(R Z4960 u22 22),(R u16 Z572 16),(R u16 Z572 16)⟩,⟨Z1730,(R Z6098 u64 64),Z1730,Z1730⟩,⟨(R Z2485 u80 80),(R Z6855 u64 64),(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3639,(R Z7722 u64 64),Z3639,Z3639⟩⟩,⟨⟨(R Z983 u84 84),(R Z5113 u23 23),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R Z1865 u108 108),Z6358,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u113 Z2714 113),Z7159,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3874,Z7809,Z3874,Z3874⟩⟩⟩,⟨⟨⟨Z176,(R Z4351 u22 22),Z176,Z176⟩,⟨Z1349,(R (R Z5541 u23 23) u32 32),Z1349,Z1349⟩,⟨Z2140,Z6588,Z2140,Z2140⟩,⟨Z3044,Z7390,Z3044,Z3044⟩⟩,⟨⟨Z486,Z4571,Z486,Z486⟩,⟨(R u93 Z1497 93),Z5868,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2313 109),Z6768,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3328,Z7593,Z3328,Z3328⟩⟩,⟨⟨Z599,Z4981,Z599,Z599⟩,⟨Z1762,Z6150,Z1762,Z1762⟩,⟨(R u113 Z2517 113),(R Z6877 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3683,Z7743,Z3683,Z3683⟩⟩,⟨⟨(R u24 (R u20 Z1001 20) 24),Z5151,(R u24 (R u20 Z1001 20) 24),(R u24 (R u20 Z1001 20) 24)⟩,⟨Z1936,Z6406,Z1936,Z1936⟩,⟨(R Z2782 u120 120),Z7224,(R Z2782 u120 120),(R Z2782 u120 120)⟩,⟨(R Z4064 u22 22),(R Z7836 u64 64),(R Z4064 u22 22),(R Z4064 u22 22)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31985 ok31985)
