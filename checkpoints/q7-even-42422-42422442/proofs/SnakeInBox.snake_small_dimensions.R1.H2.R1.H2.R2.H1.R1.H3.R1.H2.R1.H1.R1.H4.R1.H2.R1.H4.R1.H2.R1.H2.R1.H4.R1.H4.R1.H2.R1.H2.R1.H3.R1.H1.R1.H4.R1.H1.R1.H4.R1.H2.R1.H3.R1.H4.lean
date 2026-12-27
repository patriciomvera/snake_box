import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1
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
private def s31008 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 774711505823563816) (lf 57349) (lf 57349)) (node (lf 26941055131685) (lf 8264952085320225423400) (lf 26941055131685) (lf 26941055131685)) (node (lf 59928820162573) (lf 138001058463756) (lf 59928820162573) (lf 59928820162573)) (node (lf 69827109511271) (lf 78070694674446) (lf 69827109511271) (lf 69827109511271))) (node (node (lf 13355901063) (lf 900827139937992756) (lf 13355901063) (lf 13355901063)) (node (lf 101716973740181) (lf 1144008871808450604) (lf 101716973740181) (lf 101716973740181)) (node (lf 1108007568553853078) (lf 1071946881670430756) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 141304358969537) (lf 891795194960723990) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 3556941843) (lf 1117002671837872200) (lf 3556941843) (lf 3556941843)) (node (lf 1564861) (lf 8265060178308352278580) (lf 1564861) (lf 1564861)) (node (lf 1876163) (lf 108862053679174) (lf 1876163) (lf 1876163)) (node (lf 3309873) (lf 1153052357631524902) (lf 3309873) (lf 3309873))) (node (node (lf 88253503491431971867082756) (lf 7379481341585722294300) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 17248559289) (lf 9371864833728054919240) (lf 17248559289) (lf 17248559289)) (node (lf 16040943787) (lf 101164197216264) (lf 16040943787) (lf 16040943787)) (lf 3178861))) (node (node (node (lf 1204363) (lf 810742501865848876) (lf 1204363) (lf 1204363)) (node (lf 1062952877763625100) (lf 1008898681950814248) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 61028331806791) (lf 138001058480142) (lf 61028331806791) (lf 61028331806791)) (node (lf 136905775440087) (lf 828752501322055700) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 11476770955) (lf 864791188510081078) (lf 11476770955) (lf 11476770955)) (node (lf 9002857885867424645268) (lf 8264961095818015064110) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1810635) (lf 1062940781927301158) (lf 1810635) (lf 1810635)) (node (lf 3457285) (lf 101166076002340) (lf 3457285) (lf 3457285))) (node (node (lf 712727) (lf 1117004870861127756) (lf 712727) (lf 712727)) (node (lf 1548349) (lf 8265006136212335362102) (lf 1548349) (lf 1548349)) (node (lf 7852564549) (lf 1130534364192292972) (lf 7852564549) (lf 7852564549)) (node (lf 3408193) (lf 130849266335792) (lf 3408193) (lf 3408193))) (node (node (lf 1368103) (lf 7527091322972686172188) (lf 1368103) (lf 1368103)) (node (lf 11953940561512599404548) (lf 9150548943038434689100) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 130307497500845) (lf 6051171644292049518604) (lf 130307497500845) (lf 130307497500845)) (lf 3424633))) (node (node (node (lf 4630814725) (lf 1008900880973979692) (lf 4630814725) (lf 4630814725)) (node (lf 131404458746023) (lf 7379508371979579588652) (lf 131404458746023) (lf 131404458746023)) (node (lf 1513262256791060552) (lf 1130512368053829652) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 2039929) (lf 9076861015148939018260) (lf 2039929) (lf 2039929))) (node (node (lf 11610988677) (lf 900825483422752832) (lf 11610988677) (lf 11610988677)) (node (lf 101717107859607) (lf 918829986730311726) (lf 101717107859607) (lf 101717107859607)) (node (lf 1810637) (lf 16844980272) (lf 1810637) (lf 1810637)) (node (lf 3424537) (lf 8781532974780047196196) (lf 3424537) (lf 3424537))) (node (node (lf 172041) (lf 1117010363385823267) (lf 172041) (lf 172041)) (node (lf 12684992669) (lf 1116992771199713334) (lf 12684992669) (lf 12684992669)) (node (lf 7449927719) (lf 1152999579059339272) (lf 7449927719) (lf 7449927719)) (node (lf 3293511) (lf 1099008063799459948) (lf 3293511) (lf 3293511))) (node (node (lf 8486285992611741450374) (lf 8265042150715703230492) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 127007083520135) (lf 698136016694919176) (lf 127007083520135) (lf 127007083520135)) (node (lf 1144045712696983726) (lf 1062926485121531916) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 100066497421366))) (node (node (node (lf 2617319431) (lf 95668451000366) (lf 2617319431) (lf 2617319431)) (node (lf 92487031301390908245950482) (lf 9150449846254446313516) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 134155184259220) (lf 140747891458070) (lf 134155184259220) (lf 134155184259220)) (node (lf 25502318652) (lf 9076545764274534137878) (lf 25502318652) (lf 25502318652))) (node (node (lf 11745222791) (lf 1116998268757737507) (lf 11745222791) (lf 11745222791)) (node (lf 106115288719529) (lf 819754093462863924) (lf 106115288719529) (lf 106115288719529)) (node (lf 139653010940118) (lf 129754721378412) (lf 139653010940118) (lf 139653010940118)) (node (lf 3309861) (lf 1153055656032239652) (lf 3309861) (lf 3309861))) (node (node (lf 1288081174635397134) (lf 7527028272577902870556) (lf 1288081174635397134) (lf 1288081174635397134)) (node (lf 12819292335) (lf 8265060184905422045248) (lf 12819292335) (lf 12819292335)) (node (lf 1892521) (lf 738665111048454152) (lf 1892521) (lf 1892521)) (node (lf 3359067) (lf 1107994367903793222) (lf 3359067) (lf 3359067))) (node (node (lf 101716168319113) (lf 9372062967922403770396) (lf 101716168319113) (lf 101716168319113)) (node (lf 5436416009) (lf 1130533257969762312) (lf 5436416009) (lf 5436416009)) (node (lf 8121131123) (lf 675618012652552206) (lf 8121131123) (lf 8121131123)) (lf 918841536836894748)))) (node (node (node (node (lf 90119) (lf 819747502097350696) (lf 90119) (lf 90119)) (node (lf 59926672416781) (lf 8265006128515753967656) (lf 59926672416781) (lf 59926672416781)) (node (lf 130305886871749) (lf 1062934733606715404) (lf 130305886871749) (lf 130305886871749)) (node (lf 69826975260759) (lf 1071957875914293262) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 4899282953) (lf 107214463942708) (lf 4899282953) (lf 4899282953)) (node (lf 103916265447573) (lf 9150593961442522431532) (lf 103916265447573) (lf 103916265447573)) (node (lf 794711) (lf 1130538757407031332) (lf 794711) (lf 794711)) (node (lf 17249018049) (lf 140747555340310) (lf 17249018049) (lf 17249018049))) (node (node (lf 99516339626131) (lf 112161125417036) (lf 99516339626131) (lf 99516339626131)) (node (lf 2056381) (lf 1008905279020580916) (lf 2056381) (lf 2056381)) (node (lf 1892547) (lf 1071965573368102982) (lf 1892547) (lf 1892547)) (node (lf 3391797) (lf 108863999754288) (lf 3391797) (lf 3391797))) (node (node (lf 99517413531813) (lf 9150368772665060474908) (lf 99517413531813) (lf 99517413531813)) (node (lf 581699) (lf 1144024264971239496) (lf 581699) (lf 581699)) (node (lf 7315742797) (lf 882780299124572168) (lf 7315742797) (lf 7315742797)) (lf 3342701))) (node (node (node (lf 1597587) (lf 900814494413422636) (lf 1597587) (lf 1597587)) (node (lf 61026184060967) (lf 9150548923247225389096) (lf 61026184060967) (lf 61026184060967)) (node (lf 61028197523471) (lf 1062934733740933134) (lf 61028197523471) (lf 61028197523471)) (node (lf 140204310421687) (lf 101165002260500) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 7453250302387237781643) (lf 918834384642531382) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 65424633258007) (lf 7527136368864564609070) (lf 65424633258007) (lf 65424633258007)) (node (lf 1827019) (lf 1130537658029604902) (lf 1827019) (lf 1827019)) (node (lf 3178761) (lf 1071946878650023972) (lf 3178761) (lf 3178761))) (node (node (lf 5838921751) (lf 117658683621454) (lf 5838921751) (lf 5838921751)) (node (lf 532541) (lf 900819986267308086) (lf 532541) (lf 532541)) (node (lf 2007269) (lf 140754334613612) (lf 2007269) (lf 2007269)) (node (lf 3522881) (lf 1108019656671526960) (lf 3522881) (lf 3522881))) (node (node (lf 88858040197222780681601030) (lf 9150404801462079504412) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 13490495621) (lf 9372062994310682837068) (lf 13490495621) (lf 13490495621)) (node (lf 69826438324271) (lf 828744804203675660) (lf 69826438324271) (lf 69826438324271)) (lf 3375485))) (node (node (node (lf 11074084997) (lf 1144008874291871788) (lf 11074084997) (lf 11074084997)) (node (lf 1071952929991475342) (lf 8264952087519248678956) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1990867) (lf 140754333892628) (lf 1990867) (lf 1990867)) (node (lf 136905775554745) (lf 7231862349700968775702) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 13758734477) (lf 918841539252813888) (lf 13758734477) (lf 13758734477)) (node (lf 135802505322663) (lf 963865983540903982) (lf 135802505322663) (lf 135802505322663)) (node (lf 6510338135) (lf 138004682096688) (lf 6510338135) (lf 6510338135)) (node (lf 3473693) (lf 8781541981979301953572) (lf 3473693) (lf 3473693))) (node (node (lf 1269899) (lf 1144031961552699459) (lf 1269899) (lf 1269899)) (node (lf 4362592303) (lf 9371909859828724056118) (lf 4362592303) (lf 4362592303)) (node (lf 1958119) (lf 666607517010395144) (lf 1958119) (lf 1958119)) (node (lf 3457357) (lf 140753864425588) (lf 3457357) (lf 3457357))) (node (node (lf 26940786663461) (lf 8265060165114212745244) (lf 26940786663461) (lf 26940786663461)) (node (lf 8486466154191170060422) (lf 747682759421771784) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 2105581) (lf 1062950676525318156) (lf 2105581) (lf 2105581)) (lf 783715955829489692))) (node (node (node (lf 4764852231) (lf 963865983540813870) (lf 4764852231) (lf 4764852231)) (node (lf 12282388627) (lf 7896107278036934131756) (lf 12282388627) (lf 12282388627)) (node (lf 1761367) (lf 90170355744804) (lf 1761367) (lf 1761367)) (node (lf 1720444884563509310) (lf 82468741185558) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 1171593) (lf 1144019866924638272) (lf 1171593) (lf 1171593)) (node (lf 136902151184565) (lf 864790089736650804) (lf 136902151184565) (lf 136902151184565)) (node (lf 17248821471) (lf 138005085356148) (lf 17248821471) (lf 17248821471)) (node (lf 3227943) (lf 140748628820006) (lf 3227943) (lf 3227943))) (node (node (lf 15033958556) (lf 6715389547731715719196) (lf 15033958556) (lf 15033958556)) (node (lf 1441187619047702576) (lf 1008911876090347584) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1876137) (lf 828753600028393480) (lf 1876137) (lf 1876137)) (node (lf 3539291) (lf 1108015258624950352) (lf 3539291) (lf 3539291))) (node (node (lf 828755251310133384) (lf 774711500119310376) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 13490495625) (lf 140747891343368) (lf 13490495625) (lf 13490495625)) (node (lf 7852564533) (lf 738668407435853838) (lf 7852564533) (lf 7852564533)) (lf 963856087936163868)))) (node (node (node (node (lf 1138821) (lf 918841537642201128) (lf 1138821) (lf 1138821)) (node (lf 130303739125925) (lf 8265042157312772997160) (lf 130303739125925) (lf 130303739125925)) (node (lf 130305886822541) (lf 140754333827084) (lf 130305886822541) (lf 130305886822541)) (node (lf 69826975031351) (lf 1071934784022380558) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 11342520453) (lf 1008905283517022260) (lf 11342520453) (lf 11342520453)) (node (lf 103915996881045) (lf 7379508373079091216430) (lf 103915996881045) (lf 103915996881045)) (node (lf 794697) (lf 137999849750566) (lf 794697) (lf 794697)) (node (lf 3187075) (lf 747687701318516772) (lf 3187075) (lf 3187075))) (node (node (lf 10537312389) (lf 963882483530252364) (lf 10537312389) (lf 10537312389)) (node (lf 2056383) (lf 9150548929844295155764) (lf 2056383) (lf 2056383)) (node (lf 1925283) (lf 140754334302278) (lf 1925283) (lf 1925283)) (node (lf 3424567) (lf 134152767569968) (lf 3424567) (lf 3424567))) (node (node (lf 99517413499013) (lf 7379508363183486566428) (lf 99517413499013) (lf 99517413499013)) (node (lf 1630403) (lf 9150593976835685220424) (lf 1630403) (lf 1630403)) (node (lf 7315497005) (lf 8781541966586139164680) (lf 7315497005) (lf 7315497005)) (lf 3309935))) (node (node (node (lf 1409359877) (lf 918841537910636588) (lf 1409359877) (lf 1409359877)) (node (lf 61026049777679) (lf 7379481350381815316524) (lf 61026049777679) (lf 61026049777679)) (node (lf 100949364644899552838074382) (lf 747682760227078164) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 140204310192311) (lf 891813891221798932) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 42334217805837) (lf 963870381587324982) (lf 42334217805837) (lf 42334217805837)) (node (lf 11437512784544503578646) (lf 9150449847353957941294) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 2056403) (lf 140754334040102) (lf 2056403) (lf 2056403)) (node (lf 3326217) (lf 882806693040783396) (lf 3326217) (lf 3326217))) (node (node (lf 117657878806662) (lf 123158389325902) (lf 117657878806662) (lf 117657878806662)) (node (lf 4094009373) (lf 9371846809433940754486) (lf 4094009373) (lf 4094009373)) (node (lf 15906676933) (lf 140753864188020) (lf 15906676933) (lf 15906676933)) (node (lf 3227973) (lf 107764488208452) (lf 3227973) (lf 3227973))) (node (node (lf 100617059377319) (lf 864776895597117468) (lf 100617059377319) (lf 100617059377319)) (node (lf 1630279) (lf 1117015860944044110) (lf 1630279) (lf 1630279)) (node (lf 13503516619794991923246) (lf 828752500785184780) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3506557))) (node (node (node (lf 13221601413) (lf 819750800632234030) (lf 13221601413) (lf 13221601413)) (node (lf 35737416622125) (lf 7527091331768779194412) (lf 35737416622125) (lf 35737416622125)) (node (lf 16309182611) (lf 137998776008726) (lf 16309182611) (lf 16309182611)) (node (lf 17249018101) (lf 8781388851895389683734) (lf 17249018101) (lf 17249018101))) (node (node (lf 7527046286980775231620) (lf 107215269249088) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 9076653869361651925158) (lf 8265105211006091182126) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8523604055) (lf 17181138992) (lf 8523604055) (lf 8523604055)) (node (lf 3408159) (lf 1062939679261327396) (lf 3408159) (lf 3408159))) (node (node (lf 156134677913612) (lf 1144037461594194016) (lf 156134677913612) (lf 156134677913612)) (node (lf 516151) (lf 7527172407557188288576) (lf 516151) (lf 516151)) (node (lf 16577847527) (lf 828744803935240200) (lf 16577847527) (lf 16577847527)) (node (lf 3178833) (lf 1062957271447371844) (lf 3178833) (lf 3178833))) (node (node (lf 1333091880732508196) (lf 1008892084881047580) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 4899528773) (lf 101165472743432) (lf 4899528773) (lf 4899528773)) (node (lf 7852679251) (lf 891789697402585100) (lf 7852679251) (lf 7852679251)) (lf 819744752848519196))) (node (node (node (lf 9597689991) (lf 1008901980485607470) (lf 9597689991) (lf 9597689991)) (node (lf 1482805) (lf 918828887218683948) (lf 1482805) (lf 1482805)) (node (lf 65426781003799) (lf 882795697320525860) (lf 65426781003799) (lf 65426781003799)) (node (lf 141304358953151) (lf 140747555078166) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 1543675923) (lf 109964249645128) (lf 1543675923) (lf 1543675923)) (node (lf 1116998273120780468) (lf 9371810779537410097204) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 876645) (lf 891820488761327684) (lf 876645) (lf 876645)) (node (lf 3457321) (lf 1062950678270148646) (lf 3457321) (lf 3457321))) (node (node (lf 352291) (lf 774704903049543708) (lf 352291) (lf 352291)) (node (lf 175926223028272) (lf 9150548936441364922432) (lf 175926223028272) (lf 175926223028272)) (node (lf 1646761) (lf 1153012773199069192) (lf 1646761) (lf 1646761)) (node (lf 3490145) (lf 9076897092324469669996) (lf 3490145) (lf 3490145))) (node (node (lf 7181017131) (lf 7527055300772736909352) (lf 7181017131) (lf 7181017131)) (node (lf 15772262603) (lf 1130484879725854732) (lf 15772262603) (lf 15772262603)) (node (lf 16443662517) (lf 738668409583337486) (lf 16443662517) (lf 16443662517)) (lf 1008892084880957468)))) (node (node (node (node (lf 1138823) (lf 1116999921246863400) (lf 1138823) (lf 1138823)) (node (lf 1062952877763674276) (lf 8265060171711282511912) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1062970472097464460) (lf 747682759824424974) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 136905775538359) (lf 828744804740546580) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 1138699) (lf 1144013272338382900) (lf 1138699) (lf 1138699)) (node (lf 9002857885867424759972) (lf 7084369475098456277038) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 778315) (lf 891803996086911014) (lf 778315) (lf 778315)) (node (lf 3293443) (lf 747687703466000420) (lf 3293443) (lf 3293443))) (node (node (lf 1237015) (lf 1008918479804039244) (lf 1237015) (lf 1237015)) (node (lf 1400987) (lf 7379562420672666271798) (lf 1400987) (lf 1400987)) (node (lf 1876069) (lf 138004682096720) (lf 1876069) (lf 1876069)) (node (lf 3506491) (lf 107757508788272) (lf 3506491) (lf 3506491))) (node (node (lf 8412526040113757855906) (lf 9150395794262824747036) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 11953940561512800755778) (lf 1008918473160114252) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 130307900154029) (lf 1098953083654373384) (lf 130307900154029) (lf 130307900154029)) (lf 3252619))) (node (node (node (lf 2483134469) (lf 963864889196724268) (lf 2483134469) (lf 2483134469)) (node (lf 91277957943849737030778894) (lf 8264925065921484406828) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 53331750395977) (lf 101165472841748) (lf 53331750395977) (lf 53331750395977)) (node (lf 9372063017957968232630) (lf 882786896194338836) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 11610988683) (lf 1116992774085738550) (lf 11610988683) (lf 11610988683)) (node (lf 135802102669491) (lf 7896107279136445759534) (lf 135802102669491) (lf 135802102669491)) (node (lf 9224371956932425629850) (lf 138001863180336) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3162383) (lf 1098979475154960420) (lf 3162383) (lf 3162383))) (node (node (lf 963870385950048390) (lf 139646433083459) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12953559213) (lf 9150503894947532996662) (lf 12953559213) (lf 12953559213)) (node (lf 15369543845) (lf 7305541231908302716936) (lf 15369543845) (lf 15369543845)) (node (lf 3162439) (lf 140750777417798) (lf 3162439) (lf 3162439))) (node (node (lf 100617059360903) (lf 9371810766343270563868) (lf 100617059360903) (lf 100617059360903)) (node (lf 98531217785703672605851654) (lf 9371954913417183887446) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040911023) (lf 9002749775282748817420) (lf 16040911023) (lf 16040911023)) (lf 3408255))) (node (node (node (lf 7231862348606289805445) (lf 900815593925050414) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1369121227842879528) (lf 9371765739143089799212) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 14832672917) (lf 891797948437413910) (lf 14832672917) (lf 14832672917)) (node (lf 2089211) (lf 828753600967917590) (lf 2089211) (lf 2089211))) (node (node (lf 5301723143) (lf 1008911876090232867) (lf 5301723143) (lf 5301723143)) (node (lf 9076653868811560468630) (lf 9371954891426951331886) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1040479) (lf 108864000450630) (lf 1040479) (lf 1040479)) (node (lf 3522847) (lf 140748494864420) (lf 3522847) (lf 3522847))) (node (node (lf 157234323701774) (lf 1144050653250650179) (lf 157234323701774) (lf 157234323701774)) (node (lf 1040447) (lf 9150485886046581620800) (lf 1040447) (lf 1040447)) (node (lf 16577781927) (lf 1153003977105915912) (lf 16577781927) (lf 16577781927)) (node (lf 3293523) (lf 1153055658179723332) (lf 3293523) (lf 3293523))) (node (node (lf 11342766245) (lf 9150548916650155622428) (lf 11342766245) (lf 11342766245)) (node (lf 4899528713) (lf 1130512367248523272) (lf 4899528713) (lf 4899528713)) (node (lf 16577880243) (lf 6051198666989325418510) (lf 16577880243) (lf 16577880243)) (lf 900809546141335580))) (node (node (node (lf 10134610055) (lf 1144009971319988270) (lf 10134610055) (lf 10134610055)) (node (lf 11363716799950764785700) (lf 9371864818334892130348) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 1108007568553951430) (lf 90170356006948) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 9445881521099197104318) (lf 140749837615126) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 14161207443) (lf 963880284506996808) (lf 14161207443) (lf 14161207443)) (node (lf 516157) (lf 8265042163909842763828) (lf 516157) (lf 516157)) (node (lf 106994141370981130044981282) (lf 1062957274601717828) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3506479) (lf 1071947978161913894) (lf 3506479) (lf 3506479))) (node (node (lf 1400995) (lf 9371720694350722990108) (lf 1400995) (lf 1400995)) (node (lf 17248559295) (lf 9372062987713613070400) (lf 17248559295) (lf 17248559295)) (node (lf 7449960523) (lf 1098953083654111240) (lf 7449960523) (lf 7449960523)) (lf 3195235)) (node (node (lf 11745452171) (lf 7379508369780556333096) (lf 11745452171) (lf 11745452171)) (node (lf 1679437) (lf 747682759690207244) (lf 1679437) (lf 1679437)) (node (lf 16443547829) (lf 1153011674090078222) (lf 16443547829) (lf 16443547829)) (lf 1116999920441557020))))) (node (node (node (node (node (lf 90117) (lf 783718705078321192) (lf 90117) (lf 90117)) (node (lf 59926403964941) (lf 7896026211044618059816) (lf 59926403964941) (lf 59926403964941)) (node (lf 59928551661581) (lf 882790748511567884) (lf 59928551661581) (lf 59928551661581)) (node (lf 69827109511255) (lf 140747018207246) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 13356032135) (lf 918833290969448500) (lf 13356032135) (lf 13356032135)) (node (lf 99517816152213) (lf 8265105209906579554348) (lf 99517816152213) (lf 99517816152213)) (node (lf 9076798001593970114710) (lf 1130534359360454692) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17249067233) (lf 1153030366324899862) (lf 17249067233) (lf 17249067233))) (node (node (lf 1946329093) (lf 1144024267454660680) (lf 1946329093) (lf 1946329093)) (node (lf 1548467) (lf 9150503893848021368884) (lf 1548467) (lf 1548467)) (node (lf 1876131) (lf 138001997496390) (lf 1876131) (lf 1876131)) (node (lf 3277107) (lf 9076897053841562697766) (lf 3277107) (lf 3277107))) (node (node (lf 88255274378863047984037892) (lf 783712102304301084) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1153027620231151800) (lf 963880277192065096) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15772246187) (lf 1062950676256882696) (lf 15772246187) (lf 15772246187)) (lf 3195245))) (node (node (node (lf 1335435) (lf 878300894926897196) (lf 1335435) (lf 1335435)) (node (lf 1433647) (lf 1116985074618318888) (lf 1433647) (lf 1433647)) (node (lf 44535523106831) (lf 882790748645785614) (lf 44535523106831) (lf 44535523106831)) (node (lf 136905775440055) (lf 7305649324896429572116) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 13624254603) (lf 900819991971561526) (lf 13624254603) (lf 13624254603)) (node (lf 1499191) (lf 9150404811357684154414) (lf 1499191) (lf 1499191)) (node (lf 2056413) (lf 1130533259983028262) (lf 2056413) (lf 2056413)) (node (lf 3482023) (lf 882795691481890852) (lf 3482023) (lf 3482023))) (node (node (lf 5838921751) (lf 1144026466477916236) (lf 5838921751) (lf 5838921751)) (node (lf 4362575925) (lf 9150449851752004452406) (lf 4362575925) (lf 4362575925)) (node (lf 7852564517) (lf 1108015261108060268) (lf 7852564517) (lf 7852564517)) (node (lf 3440961) (lf 17180524592) (lf 3440961) (lf 3440961))) (node (node (lf 30239724216359) (lf 819740899323330588) (lf 30239724216359) (lf 30239724216359)) (node (lf 13758963909) (lf 9371909871923351961676) (lf 13758963909) (lf 13758963909)) (node (lf 1067481769849749676) (lf 6051198665889813790732) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 3449251))) (node (node (node (lf 78582687194285503361908741) (lf 1008913530458210348) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 131403384938639) (lf 7527082324569524437036) (lf 131403384938639) (lf 131403384938639)) (node (lf 1728595) (lf 85222083919892) (lf 1728595) (lf 1728595)) (node (lf 8121147509) (lf 6125057705276382412822) (lf 8121147509) (lf 8121147509))) (node (node (lf 13758472325) (lf 900827140743299136) (lf 13758472325) (lf 13758472325)) (node (lf 135802102669479) (lf 7896125293534955274286) (lf 135802102669479) (lf 135802102669479)) (node (lf 1810589) (lf 129752774836272) (lf 1810589) (lf 1810589)) (node (lf 3375389) (lf 9076680879959936892964) (lf 3375389) (lf 3375389))) (node (node (lf 153933104447496) (lf 1117010366271782998) (lf 153933104447496) (lf 153933104447496)) (node (lf 864795044384964764) (lf 1144014369366589494) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 7986798663) (lf 6124985639985762959368) (lf 7986798663) (lf 7986798663)) (node (lf 3342663) (lf 1108015263054217324) (lf 3342663) (lf 3342663))) (node (node (lf 8486322021408760414342) (lf 9150485866255372320796) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1035945575462789314) (lf 698140414741495816) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1958125) (lf 1098955282677366796) (lf 1958125) (lf 1958125)) (lf 136350381572163))) (node (node (node (lf 4764803079) (lf 107214061289518) (lf 4764803079) (lf 4764803079)) (node (lf 12282405043) (lf 9371810775139363586092) (lf 12282405043) (lf 12282405043)) (node (lf 134154513055892) (lf 140754333909014) (lf 134154513055892) (lf 134154513055892)) (node (lf 25502253116) (lf 1153012774138593302) (lf 25502253116) (lf 25502253116))) (node (node (lf 95667109314694) (lf 1116998271643877440) (lf 95667109314694) (lf 95667109314694)) (node (lf 136902151184567) (lf 8264961099116549947444) (lf 136902151184567) (lf 136902151184567)) (node (lf 1843297) (lf 138004548485228) (lf 1843297) (lf 1843297)) (node (lf 3326245) (lf 101166210220070) (lf 3326245) (lf 3326245))) (node (node (lf 1581213) (lf 7895963154052764991516) (lf 1581213) (lf 1581213)) (node (lf 17114325175) (lf 9150503900445091135552) (lf 17114325175) (lf 17114325175)) (node (lf 16711999657) (lf 8707601867903835865096) (lf 16711999657) (lf 16711999657)) (node (lf 3391835) (lf 140750776565830) (lf 3391835) (lf 3391835))) (node (node (lf 12416524453) (lf 6420241649148895789096) (lf 12416524453) (lf 12416524453)) (node (lf 13490512069) (lf 1071941932593037320) (lf 13490512069) (lf 13490512069)) (node (lf 7852679221) (lf 8781325797102559870990) (lf 7852679221) (lf 7852679221)) (lf 89620667285532)))) (node (node (node (node (lf 548871) (lf 864783498371137576) (lf 548871) (lf 548871)) (node (lf 59926403915789) (lf 9371810772940340330536) (lf 59926403915789) (lf 59926403915789)) (node (lf 112713566560397) (lf 1130533258238197772) (lf 112713566560397) (lf 112713566560397)) (node (lf 69826975260727) (lf 140749837549582) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 9740205152082650513412) (lf 963869282075574307) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 101716973625493) (lf 9371954890327439704108) (lf 101716973625493) (lf 101716973625493)) (node (lf 712777) (lf 140748495478820) (lf 712777) (lf 712777)) (node (lf 17248821441) (lf 9076861016248450646038) (lf 17248821441) (lf 17248821441))) (node (node (lf 10537312403) (lf 112163272900684) (lf 10537312403) (lf 10537312403)) (node (lf 1564851) (lf 1116991671688085556) (lf 1564851) (lf 1564851)) (node (lf 1892515) (lf 1130534361642156102) (lf 1892515) (lf 1892515)) (node (lf 3424565) (lf 12348686384) (lf 3424565) (lf 3424565))) (node (node (lf 95119098552453) (lf 9371729701549977747484) (lf 95119098552453) (lf 95119098552453)) (node (lf 614467) (lf 8265105225299742343240) (lf 614467) (lf 614467)) (node (lf 7315742765) (lf 1153029265873731592) (lf 7315742765) (lf 7315742765)) (lf 3162479))) (node (node (node (lf 7158066364012550996100) (lf 900827139401121836) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 61026184060943) (lf 9150593959243499175976) (lf 61026184060943) (lf 61026184060943)) (node (lf 100949364644900102929465414) (lf 1071941932995690510) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 135805995245751) (lf 1098959680723877908) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1155085) (lf 918841538581725238) (lf 1155085) (lf 1155085)) (node (lf 65424633159703) (lf 864786791201767470) (lf 65424633159703) (lf 65424633159703)) (node (lf 2056415) (lf 1107976778201088038) (lf 2056415) (lf 2056415)) (node (lf 3211529) (lf 1098968476816900132) (lf 3211529) (lf 3211529))) (node (node (lf 118209782145171) (lf 117653516173379) (lf 118209782145171) (lf 118209782145171)) (node (lf 4094074925) (lf 7896107283534492270646) (lf 4094074925) (lf 4094074925)) (node (lf 1876165) (lf 1099009161364930670) (lf 1876165) (lf 1876165)) (node (lf 3547567) (lf 140753863868464) (lf 3547567) (lf 3547567))) (node (node (lf 88859811084653856798556166) (lf 9371765730346996776988) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15369609413) (lf 1008923970718318670) (lf 15369609413) (lf 15369609413)) (node (lf 69826438291535) (lf 1153003977374351372) (lf 69826438291535) (lf 69826438291535)) (lf 3391869))) (node (node (node (lf 13221568645) (lf 1144008871808360492) (lf 13221568645) (lf 13221568645)) (node (lf 1071961176664260750) (lf 9150395803058917769260) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1728659) (lf 738675561106538518) (lf 1728659) (lf 1728659)) (node (lf 17249018103) (lf 7305649325995941199894) (lf 17249018103) (lf 17249018103))) (node (node (lf 95118293049477) (lf 105558351282211) (lf 95118293049477) (lf 95118293049477)) (node (lf 135802505322647) (lf 1008901980485697582) (lf 135802505322647) (lf 135802505322647)) (node (lf 6510338127) (lf 138005084799024) (lf 6510338127) (lf 6510338127)) (node (lf 3490077) (lf 9002902910864219226148) (lf 3490077) (lf 3490077))) (node (node (lf 1286173) (lf 1117015863829921888) (lf 1286173) (lf 1286173)) (node (lf 532543) (lf 9150593966940080570422) (lf 532543) (lf 532543)) (node (lf 2023655) (lf 8781316786604770230280) (lf 2023655) (lf 2023655)) (node (lf 3359055) (lf 891820483728162884) (lf 3359055) (lf 3359055))) (node (node (lf 22542605918217) (lf 9150503880653881835548) (lf 22542605918217) (lf 22542605918217)) (node (lf 1035945575395639430) (lf 1130494775062216712) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 17181819116) (lf 140749837533196) (lf 17181819116) (lf 17181819116)) (lf 878297595318222876))) (node (node (node (lf 2617434119) (lf 963877534318641198) (lf 2617434119) (lf 2617434119)) (node (lf 16308953267) (lf 8265042159511796252716) (lf 16308953267) (lf 16308953267)) (node (lf 7986667591) (lf 137999715532836) (lf 7986667591) (lf 7986667591)) (node (lf 1720444884026638398) (lf 1071939182068629526) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 1155209) (lf 1144021520621748288) (lf 1155209) (lf 1155209)) (node (lf 136901614280873) (lf 7896071253637961613364) (lf 136901614280873) (lf 136901614280873)) (node (lf 17248821469) (lf 138005219573878) (lf 17248821469) (lf 17248821469)) (node (lf 3260711) (lf 882806693175001126) (lf 3260711) (lf 3260711))) (node (node (lf 1335331) (lf 7084324429206577840156) (lf 1335331) (lf 1335331)) (node (lf 1441187619047702576) (lf 1116998268757852224) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 16711983273) (lf 7305658325498614562824) (lf 16711983273) (lf 16711983273)) (node (lf 3318163) (lf 140753326932048) (lf 3318163) (lf 3318163))) (node (node (lf 1400875) (lf 7895981175048344272936) (lf 1400875) (lf 1400875)) (node (lf 110514207752328) (lf 140754333794312) (lf 110514207752328) (lf 110514207752328)) (node (lf 13724918087124272316468) (lf 828752500919402510) (lf 13724918087124272316468) (lf 13724918087124272316468)) (lf 963877533110681628)))) (node (node (node (node (lf 1204357) (lf 107213658636328) (lf 1204357) (lf 1204357)) (node (lf 130304812884133) (lf 9150485872852442087464) (lf 130304812884133) (lf 130304812884133)) (node (lf 1062970472097464516) (lf 698140415144149006) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 113038991888536552793096246) (lf 140747018469390) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 13490004101) (lf 1008905279020490804) (lf 13490004101) (lf 13490004101)) (node (lf 134702859460757) (lf 7896017207143898185774) (lf 134702859460757) (lf 134702859460757)) (node (lf 991329) (lf 101166211096614) (lf 991329) (lf 991329)) (node (lf 3195139) (lf 828753601907441700) (lf 3195139) (lf 3195139))) (node (node (lf 12147990677) (lf 1008918473160097827) (lf 12147990677) (lf 12147990677)) (node (lf 1466539) (lf 9371909858729212428340) (lf 1466539) (lf 1466539)) (node (lf 1990851) (lf 129752774836304) (lf 1990851) (lf 1990851)) (node (lf 3359035) (lf 135252279214128) (lf 3359035) (lf 3359035))) (node (node (lf 125906229502117) (lf 810733700068573212) (lf 125906229502117) (lf 125906229502117)) (node (lf 1663171) (lf 9371954905720602493000) (lf 1663171) (lf 1663171)) (node (lf 13429720636300764741676) (lf 1153030365385375752) (lf 13429720636300764741676) (lf 13429720636300764741676)) (lf 3482023))) (node (node (node (lf 2483101701) (lf 94568939372588) (lf 2483101701) (lf 2483101701)) (node (lf 91276186993368266130636814) (lf 7527055302971760164908) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 44535523156041) (lf 1130494775867523092) (lf 44535523156041) (lf 44535523156041)) (node (lf 135805189939383) (lf 101165002522644) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 9887652997285959254020) (lf 1008906383028650038) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 11437512780695877238806) (lf 9371810776238875213870) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1728667) (lf 12349300784) (lf 1728667) (lf 1728667)) (node (lf 3195149) (lf 891813892295540772) (lf 3195149) (lf 3195149))) (node (node (lf 117659959222418) (lf 136347495546915) (lf 117659959222418) (lf 117659959222418)) (node (lf 499757) (lf 918834384776822838) (lf 499757) (lf 499757)) (node (lf 15906676901) (lf 140754334695542) (lf 15906676901) (lf 15906676901)) (node (lf 3260741) (lf 140750643200068) (lf 3260741) (lf 3260741))) (node (node (lf 96218610196615) (lf 7896071240443822080028) (lf 96218610196615) (lf 96218610196615)) (node (lf 47834058006599) (lf 1144037459110920270) (lf 47834058006599) (lf 47834058006599)) (node (lf 17114718443) (lf 7231862344203410636812) (lf 17114718443) (lf 17114718443)) (lf 3539325))) (node (node (node (lf 11074183301) (lf 864786790262095907) (lf 11074183301) (lf 11074183301)) (node (lf 35737416622121) (lf 7896026213243641315372) (lf 35737416622121) (lf 35737416622121)) (node (lf 16443400389) (lf 101165472858134) (lf 16443400389) (lf 16443400389)) (node (lf 16712114361) (lf 9076536757075279380502) (lf 16712114361) (lf 16712114361))) (node (node (lf 1171471) (lf 963875879145439267) (lf 1171471) (lf 1171471)) (node (lf 9076653869361651925142) (lf 9150548926545760272430) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 778327) (lf 17181925424) (lf 778327) (lf 778327)) (node (lf 3440927) (lf 1071946878650286116) (lf 3440927) (lf 3440927))) (node (node (lf 10537312397) (lf 1144037459110920259) (lf 10537312397) (lf 10537312397)) (node (lf 8523341879) (lf 900825483825446976) (lf 8523341879) (lf 8523341879)) (node (lf 16040911047) (lf 7305586267904576503816) (lf 16040911047) (lf 16040911047)) (node (lf 3211601) (lf 1071964470836330564) (lf 3211601) (lf 3211601))) (node (node (lf 1333091880732491784) (lf 1116978477548552220) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 40136939708425) (lf 138001058430984) (lf 40136939708425) (lf 40136939708425)) (node (lf 7986896979) (lf 1153030365653811212) (lf 7986896979) (lf 7986896979)) (lf 864780749122306076))) (node (node (node (lf 10134560903) (lf 1008913530592428078) (lf 10134560903) (lf 10134560903)) (node (lf 64324987412517) (lf 7896125292435443646508) (lf 64324987412517) (lf 64324987412517)) (node (lf 65426780905495) (lf 1130511269615927332) (lf 65426780905495) (lf 65426780905495)) (node (lf 9445881521099734106334) (lf 882806692101259286) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 5570207763) (lf 963880277192015907) (lf 5570207763) (lf 5570207763)) (node (lf 1116994424628740264) (lf 7527172400960118521908) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 827459) (lf 1130512371275055172) (lf 827459) (lf 827459)) (node (lf 3457325) (lf 140749837746214) (lf 3457325) (lf 3457325))) (node (node (lf 417827) (lf 7895981168451274506268) (lf 417827) (lf 417827)) (node (lf 175926223011888) (lf 9371909865326282195008) (lf 175926223011888) (lf 175926223011888)) (node (lf 16711753897) (lf 101164196954120) (lf 16711753897) (lf 16711753897)) (node (lf 3514795) (lf 1153056760375722092) (lf 3514795) (lf 3514795))) (node (node (lf 11745468587) (lf 783718699374067752) (lf 11745468587) (lf 11745468587)) (node (lf 13758980235) (lf 698140415009931276) (lf 13758980235) (lf 13758980235)) (node (lf 16712114405) (lf 8781388847497343172622) (lf 16712114405) (lf 16712114405)) (lf 1008913529384468508)))) (node (node (node (node (lf 1204359) (lf 1144006675268616232) (lf 1204359) (lf 1204359)) (node (lf 1062944631225090188) (lf 9150503887250951602216) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8707854107422429315212) (lf 85221681004558) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 140204444672231) (lf 675621313334919188) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 1006739467) (lf 1144013269854871604) (lf 1006739467) (lf 1006739467)) (node (lf 9002857885867424759956) (lf 7379517380278345973806) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 190221820510282) (lf 1130512369261789222) (lf 190221820510282) (lf 190221820510282)) (node (lf 3326211) (lf 8707610890496253411364) (lf 3326211) (lf 3326211))) (node (node (lf 188435) (lf 1117004865827602467) (lf 188435) (lf 188435)) (node (lf 2056363) (lf 7527136373262611120182) (lf 2056363) (lf 2056363)) (node (lf 7852630117) (lf 17181139024) (lf 7852630117) (lf 7852630117)) (node (lf 3522875) (lf 140750642249776) (lf 3522875) (lf 3522875))) (node (node (lf 8412490009117514285188) (lf 9371756723147742019612) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 11953832472922519257092) (lf 1117004865827618892) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 15906676941) (lf 140746615816200) (lf 15906676941) (lf 15906676941)) (lf 3277175))) (node (node (node (lf 4630618117) (lf 963864884029186092) (lf 4630618117) (lf 4630618117)) (node (lf 96218744414351) (lf 9371729710346070769708) (lf 96218744414351) (lf 96218744414351)) (node (lf 12396644407632502292552) (lf 138001058529300) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 9150697582724241866934) (lf 891794095449096212) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 13758472331) (lf 1144014371850010678) (lf 13758472331) (lf 13758472331)) (node (lf 105015777091751) (lf 8265042160611307880494) (lf 105015777091751) (lf 105015777091751)) (node (lf 1843421) (lf 108862053597232) (lf 1843421) (lf 1843421)) (node (lf 3211535) (lf 140749837729828) (lf 3211535) (lf 3211535))) (node (node (lf 1543675913) (lf 139651063988302) (lf 1543675913) (lf 1543675913)) (node (lf 12953559197) (lf 9371864823832450269238) (lf 12953559197) (lf 12953559197)) (node (lf 1892455) (lf 630578719991365640) (lf 1892455) (lf 1892455)) (node (lf 3211591) (lf 129754720993360) (lf 3211591) (lf 3211591))) (node (node (lf 127005875364007) (lf 7527172387765978988572) (lf 127005875364007) (lf 127005875364007)) (node (lf 98531217821732469624815622) (lf 9372062999808240975958) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 17114718383) (lf 1153011673955860492) (lf 17114718383) (lf 17114718383)) (lf 3441023))) (node (node (node (lf 1105927) (lf 900827139535339566) (lf 1105927) (lf 1105927)) (node (lf 1369129474381430824) (lf 864785691690139692) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 16443285653) (lf 85222218137622) (lf 16443285653) (lf 16443285653)) (node (lf 2056435) (lf 7305658333195195957270) (lf 2056435) (lf 2056435))) (node (node (lf 5301985295) (lf 1008911880586788928) (lf 5301985295) (lf 5301985295)) (node (lf 106115288719541) (lf 9372062977818008420398) (lf 106115288719541) (lf 106115288719541)) (node (lf 15101321431) (lf 138001998348358) (lf 15101321431) (lf 15101321431)) (node (lf 3178789) (lf 9076861023945032040484) (lf 3178789) (lf 3178789))) (node (node (lf 157236471185422) (lf 6641584557038233780252) (lf 157236471185422) (lf 157236471185422)) (node (lf 12953575607) (lf 9371846814931498893376) (lf 12953575607) (lf 12953575607)) (node (lf 15503777959) (lf 738665108900970504) (lf 15503777959) (lf 15503777959)) (node (lf 3342675) (lf 1062958370958999622) (lf 3342675) (lf 3342675))) (node (node (lf 101716168335497) (lf 9371909845535072895004) (lf 101716168335497) (lf 101716168335497)) (node (lf 5436416069) (lf 85221278613512) (lf 5436416069) (lf 5436416069)) (node (lf 16309182643) (lf 828743704826249230) (lf 16309182643) (lf 16309182643)) (lf 900805692213452828))) (node (node (node (lf 11208351879) (lf 819754099167117364) (lf 11208351879) (lf 11208351879)) (node (lf 11363716799950764785684) (lf 963864884029276204) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 999917328870719638) (lf 137999715794980) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 9408965512754617893054) (lf 7305793441184017317910) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 7748434236364146507923) (lf 1008916274136809539) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 516147) (lf 9150485879449511854132) (lf 516147) (lf 516147)) (node (lf 1892581) (lf 1071964473856475204) (lf 1892581) (lf 1892581)) (node (lf 3178801) (lf 1107976775717748774) (lf 3178801) (lf 3178801))) (node (node (lf 1466531) (lf 6641611578635998052380) (lf 1466531) (lf 1466531)) (node (lf 12953559225) (lf 918844280381472840) (lf 12953559225) (lf 12953559225)) (node (lf 16040960235) (lf 140746615554056) (lf 16040960235) (lf 16040960235)) (lf 3260771)) (node (node (lf 15772016811) (lf 7527082322370501181480) (lf 15772016811) (lf 15772016811)) (node (lf 59928551710733) (lf 85221546786828) (lf 59928551710733) (lf 59928551710733)) (node (lf 1117027414004498612) (lf 747675608838094862) (lf 1117027414004498612) (lf 1117027414004498612)) (lf 1144003926019784732))))) (node (node (node (node (node (lf 286725) (lf 878297596123529256) (lf 286725) (lf 286725)) (node (lf 26941055082509) (lf 8264961092519480180776) (lf 26941055082509) (lf 26941055082509)) (node (lf 12249124497688531386436) (lf 891797947766325260) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 69827109511223) (lf 891813890819145742) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 7305658333200028598407) (lf 918833285130903604) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 134702322573461) (lf 9150548925446248644652) (lf 134702322573461) (lf 134702322573461)) (node (lf 6510272585) (lf 1130537657895387172) (lf 6510272585) (lf 6510272585)) (node (lf 17249067201) (lf 1098960780235767830) (lf 17249067201) (lf 17249067201))) (node (node (lf 3557007381) (lf 1144024264971190339) (lf 3557007381) (lf 3557007381)) (node (lf 1548459) (lf 9371864822732938641460) (lf 1548459) (lf 1548459)) (node (lf 1925351) (lf 1062958374113345606) (lf 1925351) (lf 1925351)) (node (lf 3309875) (lf 1153055656166457382) (lf 3309875) (lf 3309875))) (node (node (lf 88255274414891845003001860) (lf 7895990175650529263644) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1597507) (lf 1008916274136858696) (lf 1597507) (lf 1597507)) (node (lf 9224444023324234301610) (lf 140749837500424) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3244397))) (node (node (node (lf 1597579) (lf 819749701120606252) (lf 1597579) (lf 1597579)) (node (lf 61026184060971) (lf 1144006672785195048) (lf 61026184060971) (lf 61026184060971)) (node (lf 61028331806735) (lf 891797947900542990) (lf 61028331806735) (lf 61028331806735)) (node (lf 136905775308983) (lf 738671708118220820) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 13624270987) (lf 900819985864613942) (lf 13624270987) (lf 13624270987)) (node (lf 30239992635415) (lf 9371765740242601426990) (lf 30239992635415) (lf 30239992635415)) (node (lf 1810587) (lf 1071947981182058534) (lf 1810587) (lf 1810587)) (node (lf 3514795) (lf 891802890870849572) (lf 3514795) (lf 3514795))) (node (node (lf 3691175955) (lf 1144026468625399884) (lf 3691175955) (lf 3691175955)) (node (lf 4362575917) (lf 9371810780636921724982) (lf 4362575917) (lf 4362575917)) (node (lf 6778560549) (lf 1130538762238869612) (lf 6778560549) (lf 6778560549)) (node (lf 3473729) (lf 1108015258624950320) (lf 3473729) (lf 3473729))) (node (node (lf 56628003282983) (lf 7896026204447548293148) (lf 56628003282983) (lf 56628003282983)) (node (lf 112713432342661) (lf 9150593979034708475980) (lf 112713432342661) (lf 112713432342661)) (node (lf 1957999) (lf 666609716033650700) (lf 1957999) (lf 1957999)) (lf 3187075))) (node (node (node (lf 9463472261) (lf 1116987276527599660) (lf 9463472261) (lf 9463472261)) (node (lf 855780147877691534) (lf 810742496161595436) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 12470512451469747699730) (lf 1062934734143586324) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 206716307161204) (lf 738672805482364950) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 11611119757) (lf 918839888039215168) (lf 11611119757) (lf 11611119757)) (node (lf 135802102669463) (lf 8265060175009817395246) (lf 135802102669463) (lf 135802102669463)) (node (lf 14832738461) (lf 138004547862576) (lf 14832738461) (lf 14832738461)) (node (lf 3391773) (lf 891802891542118436) (lf 3391773) (lf 3391773))) (node (node (lf 1286299) (lf 1117010368419266646) (lf 1286299) (lf 1286299)) (node (lf 1564735) (lf 8265105215404137693238) (lf 1564735) (lf 1564735)) (node (lf 7986798631) (lf 828743704423596040) (lf 7986798631) (lf 7986798631)) (node (lf 3293515) (lf 140753461772398) (lf 3293515) (lf 3293515))) (node (node (lf 8486322024707295297670) (lf 9371846795140289593372) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 963880284776317062) (lf 738675560167014408) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 17248936173) (lf 140746883989516) (lf 17248936173) (lf 17248936173)) (lf 756694358065217564))) (node (node (node (lf 1543626759) (lf 963865983540641827) (lf 1543626759) (lf 1543626759)) (node (lf 12148170899) (lf 7527172396562072010796) (lf 12148170899) (lf 12148170899)) (node (lf 1098999269451923604) (lf 747687708499165220) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 208914994790460) (lf 101165136478230) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 9597722761) (lf 1116998268757762112) (lf 9597722761) (lf 9597722761)) (node (lf 136901614297257) (lf 9150404814656219037748) (lf 136901614297257) (lf 136901614297257)) (node (lf 6510338129) (lf 130854233006190) (lf 6510338129) (lf 6510338129)) (node (lf 3162407) (lf 91264834207782) (lf 3162407) (lf 3162407))) (node (node (lf 1843357) (lf 8264898035527627112476) (lf 1843357) (lf 1843357)) (node (lf 17114325167) (lf 9371864829330008408128) (lf 17114325167) (lf 17114325167)) (node (lf 2040037) (lf 9002749773083725561864) (lf 2040037) (lf 2040037)) (node (lf 3473755) (lf 9076861042636729712710) (lf 3473755) (lf 3473755))) (node (node (lf 11342749833) (lf 7379472340983537303592) (lf 11342749833) (lf 11342749833)) (node (lf 110514274869385) (lf 1130534357481406472) (lf 110514274869385) (lf 110514274869385)) (node (lf 8121131109) (lf 1153003977508569102) (lf 8121131109) (lf 8121131109)) (lf 107212853329948)))) (node (node (node (node (lf 77978150488493595035746308) (lf 900812295390167080) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 90673421238059478307651596) (lf 900812289685913640) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 130306960629957) (lf 1071941932861472780) (lf 130306960629957) (lf 130306960629957)) (node (lf 69826975162455) (lf 882783597659455502) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 11342520455) (lf 963869287243235380) (lf 11342520455) (lf 11342520455)) (node (lf 134702591025317) (lf 9372062976718496792620) (lf 134702591025317) (lf 134702591025317)) (node (lf 991319) (lf 140754334023716) (lf 991319) (lf 991319)) (node (lf 1157564758855778496) (lf 1153052356557783062) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 12147925139) (lf 963882476215304227) (lf 12147925139) (lf 12147925139)) (node (lf 1564843) (lf 1144013269854961716) (lf 1564843) (lf 1564843)) (node (lf 1990891) (lf 1098987171132375110) (lf 1990891) (lf 1990891)) (node (lf 3359031) (lf 129754720993328) (lf 3359031) (lf 3359031))) (node (node (lf 125905692598437) (lf 6715425576528734748700) (lf 125905692598437) (lf 125905692598437)) (node (lf 680003) (lf 9150548940839411433544) (lf 680003) (lf 680003)) (node (lf 7315693645) (lf 891787498379329544) (lf 7315693645) (lf 7315693645)) (lf 3244399))) (node (node (node (lf 1089541) (lf 918828887084204067) (lf 1089541) (lf 1089541)) (node (lf 25841409253391) (lf 9371954888128416448552) (lf 25841409253391) (lf 25841409253391)) (node (lf 100948774286038799349235726) (lf 1130534357884059662) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 140204310323415) (lf 140747420860436) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 42333143932939) (lf 107214598160438) (lf 42333143932939) (lf 42333143932939)) (node (lf 11437260579116744491030) (lf 7896071250339426730030) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1826971) (lf 1130538757541249062) (lf 1826971) (lf 1826971)) (node (lf 3227913) (lf 1107975676205858852) (lf 3227913) (lf 3227913))) (node (node (lf 118209782145159) (lf 117660831105102) (lf 118209782145159) (lf 118209782145159)) (node (lf 4094074909) (lf 8265042165009354391606) (lf 4094074909) (lf 4094074909)) (node (lf 1876133) (lf 1130538762373087342) (lf 1876133) (lf 1876133)) (node (lf 3178821) (lf 140753998102576) (lf 3178821) (lf 3178821))) (node (node (lf 88859811120682653817520134) (lf 7379562406379015110684) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 13758931077) (lf 1117010363385823310) (lf 13758931077) (lf 13758931077)) (node (lf 69826438291503) (lf 6125057699778824273932) (lf 69826438291503) (lf 69826438291503)) (lf 3416479))) (node (node (node (lf 10000375941) (lf 1144021519279570988) (lf 10000375941) (lf 10000375941)) (node (lf 1071961176664227982) (lf 9371756731943835041836) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16309215443) (lf 747682760361295894) (lf 16309215443) (lf 16309215443)) (node (lf 141303956299961) (lf 738672807629848598) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 112710479093893) (lf 105564055650368) (lf 112710479093893) (lf 112710479093893)) (node (lf 135801968320663) (lf 1116988373153202222) (lf 135801968320663) (lf 135801968320663)) (node (lf 8523620447) (lf 135250333057072) (lf 8523620447) (lf 8523620447)) (node (lf 3522845) (lf 9076689887159191650340) (lf 3522845) (lf 3522845))) (node (node (lf 1279055281468375052) (lf 1117015860944044099) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 8523358271) (lf 9371954895824997842998) (lf 8523358271) (lf 8523358271)) (node (lf 1892551) (lf 1153002877594271752) (lf 1892551) (lf 1892551)) (node (lf 3408207) (lf 8707755023276515573828) (lf 3408207) (lf 3408207))) (node (node (lf 26940786663433) (lf 9371864809538799108124) (lf 26940786663433) (lf 26940786663433)) (node (lf 1646665) (lf 85221278351368) (lf 1646665) (lf 1646665)) (node (lf 1990771) (lf 882782498147827724) (lf 1990771) (lf 1990771)) (lf 810737553593761820))) (node (node (node (lf 4764917767) (lf 1008901980485435427) (lf 4764917767) (lf 4764917767)) (node (lf 16308920467) (lf 9150485875051465343020) (lf 16308920467) (lf 16308920467)) (node (lf 5839052823) (lf 101166076878884) (lf 5839052823) (lf 5839052823)) (node (lf 14093884494345342271550) (lf 1098960780235505686) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 9530605704) (lf 918844288233209928) (lf 9530605704) (lf 9530605704)) (node (lf 136902151184553) (lf 8265006135112823734324) (lf 136902151184553) (lf 136902151184553)) (node (lf 140752589668572) (lf 17181376667) (lf 140752589668572) (lf 140752589668572)) (node (lf 3309863) (lf 891813892429758502) (lf 3309863) (lf 3309863))) (node (node (lf 303139) (lf 7379472334386467536924) (lf 303139) (lf 303139)) (node (lf 175926223028284) (lf 1144019866924728384) (lf 175926223028284) (lf 175926223028284)) (node (lf 2040009) (lf 747672310303211528) (lf 2040009) (lf 2040009)) (node (lf 3375457) (lf 140753461166160) (lf 3375457) (lf 3375457))) (node (node (lf 3154485291) (lf 8264916056523206393896) (lf 3154485291) (lf 3154485291)) (node (lf 5302231115) (lf 698136016963354636) (lf 5302231115) (lf 5302231115)) (node (lf 16712114419) (lf 7231862345302922264590) (lf 16712114419) (lf 16712114419)) (lf 1008892084880695324)))) (node (node (node (node (lf 1335429) (lf 1008898686447255592) (lf 1335429) (lf 1335429)) (node (lf 130303739076749) (lf 9371846801737359360040) (lf 130303739076749) (lf 130303739076749)) (node (lf 990904631520952460) (lf 738675560569667598) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 140204444672243) (lf 9076861011850404134926) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 13490266249) (lf 1008913530995081268) (lf 13490266249) (lf 13490266249)) (node (lf 134702322458773) (lf 8264952088618760306734) (lf 134702322458773) (lf 134702322458773)) (node (lf 991305) (lf 138001058676774) (lf 991305) (lf 991305)) (node (lf 3219847) (lf 7231871364596804927524) (lf 3219847) (lf 3219847))) (node (node (lf 12147925125) (lf 1008918477656555596) (lf 12147925125) (lf 12147925125)) (node (lf 1466523) (lf 9150593965840568942644) (lf 1466523) (lf 1466523)) (node (lf 1990819) (lf 138004547862608) (lf 1990819) (lf 1990819)) (node (lf 3391803) (lf 17181376560) (lf 3391803) (lf 3391803))) (node (node (lf 125906229436549) (lf 7896017197248293535772) (lf 125906229436549) (lf 125906229436549)) (node (lf 1728707) (lf 9372062992111659581512) (lf 1728707) (lf 1728707)) (node (lf 15906726093) (lf 1062924286098538504) (lf 15906726093) (lf 15906726093)) (lf 3277173))) (node (node (node (lf 4630585349) (lf 107213927071788) (lf 4630585349) (lf 4630585349)) (node (lf 91277957943850287122169894) (lf 783720898397323308) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 53331750412365) (lf 85222083657748) (lf 53331750412365) (lf 53331750412365)) (node (lf 9372063017957968363734) (lf 140749837598740) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 9887797121270128132100) (lf 1008906378532118582) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 11437512784544503480342) (lf 7527172397661583638574) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 2056395) (lf 16845832240) (lf 2056395) (lf 2056395)) (node (lf 3244301) (lf 101166076264484) (lf 3244301) (lf 3244301))) (node (node (lf 963870385950048390) (lf 136350381572174) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 499741) (lf 7896125297933001785398) (lf 499741) (lf 499741)) (node (lf 16443547845) (lf 6051162634893771505672) (lf 16443547845) (lf 16443547845)) (node (lf 3293509) (lf 108863999836230) (lf 3293509) (lf 3293509))) (node (node (lf 127005338443943) (lf 8265006121918684200988) (lf 127005338443943) (lf 127005338443943)) (node (lf 47834057990151) (lf 1144050653250650190) (lf 47834057990151) (lf 47834057990151)) (node (lf 16040943791) (lf 7305649320498383061004) (lf 16040943791) (lf 16040943791)) (lf 3359103))) (node (node (node (lf 13221666949) (lf 864786796906020910) (lf 13221666949) (lf 13221666949)) (node (lf 35737416605737) (lf 8264961094718503436332) (lf 35737416605737) (lf 35737416605737)) (node (lf 14161584277) (lf 138001058545686) (lf 14161584277) (lf 14161584277)) (node (lf 17249018041) (lf 1153011674626949142) (lf 17249018041) (lf 17249018041))) (node (node (lf 3154239499) (lf 963875884313002048) (lf 3154239499) (lf 3154239499)) (node (lf 9076626847213796245654) (lf 9371909855430677545006) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8523604047) (lf 107764488822852) (lf 8523604047) (lf 8523604047)) (node (lf 3473695) (lf 1098968476817162276) (lf 3473695) (lf 3473695))) (node (node (lf 12684861589) (lf 1144037463741677664) (lf 12684861589) (lf 12684861589)) (node (lf 516143) (lf 7896107289032050409536) (lf 516143) (lf 516143)) (node (lf 16040911015) (lf 675614716265152520) (lf 16040911015) (lf 16040911015)) (node (lf 3244369) (lf 140750642348100) (lf 3244369) (lf 3244369))) (node (node (lf 101716168335525) (lf 1144000075715428380) (lf 101716168335525) (lf 101716168335525)) (node (lf 5436416071) (lf 882790748243132424) (lf 5436416071) (lf 5436416071)) (node (lf 16577896691) (lf 140746884251660) (lf 16577896691) (lf 16577896691)) (lf 864776894858919964))) (node (node (node (lf 11208302727) (lf 1116988376039227438) (lf 11208302727) (lf 11208302727)) (node (lf 64324987297813) (lf 8265060173910305767468) (lf 64324987297813) (lf 64324987297813)) (node (lf 122609976533143) (lf 891802896575283236) (lf 122609976533143) (lf 122609976533143)) (node (lf 9445881521099734106302) (lf 891813891356016662) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 10134659219) (lf 963880282359513160) (lf 10134659219) (lf 10134659219)) (node (lf 1116998273120780456) (lf 900818886755680308) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 843843) (lf 107762542051396) (lf 843843) (lf 843843)) (node (lf 3359023) (lf 882796791798988838) (lf 3359023) (lf 3359023))) (node (node (lf 1351843) (lf 8264916049926136627228) (lf 1351843) (lf 1351843)) (node (lf 12953575609) (lf 9150593972437638709312) (lf 12953575609) (lf 12953575609)) (node (lf 1117019166727536808) (lf 891787497708060680) (lf 1117019166727536808) (lf 1117019166727536808)) (node (lf 3539297) (lf 9076897093423981297774) (lf 3539297) (lf 3539297))) (node (node (lf 11611234443) (lf 7895990182247599030312) (lf 11611234443) (lf 11611234443)) (node (lf 15772246155) (lf 738675560435449868) (lf 15772246155) (lf 15772246155)) (node (lf 136905641205941) (lf 9002749776382260445198) (lf 136905641205941) (lf 136905641205941)) (lf 1116982328255512604)))) (node (node (node (node (lf 1335431) (lf 783720904101576748) (lf 1335431) (lf 1335431)) (node (lf 1062952877763674252) (lf 9371864816135868874792) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1062970472097415308) (lf 137998239137806) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 140204444672215) (lf 1153003977911222292) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 5033287691) (lf 1144021519816441908) (lf 5033287691) (lf 5033287691)) (node (lf 9002839869819446395028) (lf 819750794927980590) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1827037) (lf 91269867634726) (lf 1827037) (lf 1827037)) (node (lf 3350935) (lf 9002758795676143108132) (lf 3350935) (lf 3350935))) (node (node (lf 188423) (lf 1117004868713644108) (lf 188423) (lf 188423)) (node (lf 2056347) (lf 864791189248278582) (lf 2056347) (lf 2056347)) (node (lf 7315693637) (lf 17181925456) (lf 7315693637) (lf 7315693637)) (node (lf 3350935) (lf 108857020432432) (lf 3350935) (lf 3350935))) (node (node (lf 8412526037914533249156) (lf 7084369465202851627036) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 97926681079912863791333380) (lf 1144026463994495052) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15906676909) (lf 9076861008551869251592) (lf 15906676909) (lf 15906676909)) (lf 3309943))) (node (node (node (lf 2483200005) (lf 963877534184423468) (lf 2483200005) (lf 2483200005)) (node (lf 131403384971431) (lf 6715425585324827770924) (lf 131403384971431) (lf 131403384971431)) (node (lf 1513254010252525640) (lf 882790749048438804) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 9372063017957162926262) (lf 1153030366190682132) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 112710479093899) (lf 1144014369366499382) (lf 112710479093899) (lf 112710479093899)) (node (lf 105015777091735) (lf 9150485876150976970798) (lf 105015777091735) (lf 105015777091735)) (node (lf 15101305037) (lf 138001997414448) (lf 15101305037) (lf 15101305037)) (node (lf 3244303) (lf 7305793448880598712356) (lf 3244303) (lf 3244303))) (node (node (lf 188437) (lf 1008923970718318659) (lf 188437) (lf 188437)) (node (lf 12685058221) (lf 963870381587415094) (lf 12685058221) (lf 12685058221)) (node (lf 7986864231) (lf 6124958618387998687240) (lf 7986864231) (lf 7986864231)) (node (lf 3227975) (lf 130854232637520) (lf 3227975) (lf 3227975))) (node (node (lf 127005338427527) (lf 900805692616146972) (lf 127005338427527) (lf 127005338427527)) (node (lf 98531217821735768159698950) (lf 9372063005305799114848) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 140203773485231) (lf 747674507178983436) (lf 140203773485231) (lf 140203773485231)) (lf 3506559))) (node (node (node (lf 1006706695) (lf 918829992434565166) (lf 1006706695) (lf 1006706695)) (node (lf 1466419) (lf 7896071249239915102252) (lf 1466419) (lf 1466419)) (node (lf 134155184259268) (lf 1062934734277804054) (lf 134155184259268) (lf 134155184259268)) (node (lf 2056427) (lf 747680006884605974) (lf 2056427) (lf 2056427))) (node (node (lf 9961593105863866925062) (lf 1008911876090257472) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 101717107974313) (lf 7084369478396991160372) (lf 101717107974313) (lf 101717107974313)) (node (lf 17114603743) (lf 12349300816) (lf 17114603743) (lf 17114603743)) (node (lf 3195173) (lf 1153052357497307172) (lf 3195173) (lf 3195173))) (node (node (lf 157236471513110) (lf 6715371533333206204444) (lf 157236471513110) (lf 157236471513110)) (node (lf 12953575599) (lf 918839882334961728) (lf 12953575599) (lf 12953575599)) (node (lf 2040039) (lf 828752500516749320) (lf 2040039) (lf 2040039)) (node (lf 3211609) (lf 1071965570347958342) (lf 3211609) (lf 3211609))) (node (node (lf 12416524455) (lf 9150593952646429409308) (lf 12416524455) (lf 12416524455)) (node (lf 44535120437257) (lf 137997836746760) (lf 44535120437257) (lf 44535120437257)) (node (lf 9224480056519836713138) (lf 6051207674188580175886) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 900827138327379996))) (node (node (node (lf 13355835527) (lf 864790095440904244) (lf 13355835527) (lf 13355835527)) (node (lf 11363716799950764670996) (lf 1008900880974069804) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 1108007568553951382) (lf 1062939682415673380) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 17249067257) (lf 882787995705966614) (lf 17249067257) (lf 17249067257))) (node (node (lf 1220629) (lf 1008916280780783688) (lf 1220629) (lf 1220629)) (node (lf 417835) (lf 9371846808334429126708) (lf 417835) (lf 417835)) (node (lf 1925349) (lf 1107993270875504708) (lf 1925349) (lf 1925349)) (node (lf 3211569) (lf 140748629082150) (lf 3211569) (lf 3211569))) (node (node (lf 1351717) (lf 6715398554930970476572) (lf 1351717) (lf 1351717)) (node (lf 141300197728441) (lf 7896125307828606435400) (lf 141300197728441) (lf 141300197728441)) (node (lf 15906726059) (lf 882806691161735176) (lf 15906726059) (lf 15906726059)) (lf 3309923)) (node (node (lf 8633859947400709554314) (lf 810740297138339880) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 59928820162629) (lf 137998104920076) (lf 59928820162629) (lf 59928820162629)) (node (lf 2023543) (lf 1153012773601722382) (lf 2023543) (lf 2023543)) (lf 1144000075715338268))))) (node (node (node (node (node (lf 548869) (lf 810740302842593320) (lf 548869) (lf 548869)) (node (lf 59926672416805) (lf 7896071247040891846696) (lf 59926672416805) (lf 59926672416805)) (node (lf 12248998395249496195084) (lf 85221547048972) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 66528440148023) (lf 101164599869454) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 1122313) (lf 918841538447507508) (lf 1122313) (lf 1122313)) (node (lf 103916265447589) (lf 9371909854331165917228) (lf 103916265447589) (lf 103916265447589)) (node (lf 8120967255) (lf 1107975678689460260) (lf 8120967255) (lf 8120967255)) (node (lf 17249018081) (lf 1107967979624726550) (lf 17249018081) (lf 17249018081))) (node (node (lf 3556941829) (lf 1144024269602144328) (lf 3556941829) (lf 3556941829)) (node (lf 1548443) (lf 963869282075787316) (lf 1548443) (lf 1548443)) (node (lf 1990887) (lf 1130533262130511942) (lf 1990887) (lf 1990887)) (node (lf 3375413) (lf 107764488110128) (lf 3375413) (lf 3375413))) (node (node (lf 88255274414894044026257412) (lf 8264925057125391384604) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 565315) (lf 1117002666804363336) (lf 565315) (lf 565315)) (node (lf 1941613) (lf 7305793433487435923464) (lf 1941613) (lf 1941613)) (lf 3309933))) (node (node (node (lf 1335443) (lf 864785697394393132) (lf 1335443) (lf 1335443)) (node (lf 26941189316623) (lf 8265105207707556298792) (lf 26941189316623) (lf 26941189316623)) (node (lf 61028197556239) (lf 85221681266702) (lf 61028197556239) (lf 61028197556239)) (node (lf 140204310421719) (lf 828753600833699860) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 13624500363) (lf 900827140072210486) (lf 13624500363) (lf 13624500363)) (node (lf 65424633258023) (lf 7379562416274619760686) (lf 65424633258023) (lf 65424633258023)) (node (lf 1827027) (lf 1130534359494672422) (lf 1827027) (lf 1827027)) (node (lf 3547567) (lf 90165322580004) (lf 3547567) (lf 3547567))) (node (node (lf 5838659603) (lf 117653516173347) (lf 5838659603) (lf 5838659603)) (node (lf 4362575901) (lf 7527172402059630149686) (lf 4362575901) (lf 4362575901)) (node (lf 1941733) (lf 140753327317100) (lf 1941733) (lf 1941733)) (node (lf 3506497) (lf 140753461166128) (lf 3506497) (lf 3506497))) (node (node (lf 30239321546759) (lf 8264961085922410414108) (lf 30239321546759) (lf 30239321546759)) (node (lf 15369576645) (lf 9371954907919625748556) (lf 15369576645) (lf 15369576645)) (node (lf 69826438324303) (lf 6051207673089068548108) (lf 69826438324303) (lf 69826438324303)) (lf 3219847))) (node (node (node (lf 10000343173) (lf 1116999921515298860) (lf 10000343173) (lf 10000343173)) (node (lf 1071961176664260774) (lf 7896017206044386557996) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1761491) (lf 1071941933398343700) (lf 1761491) (lf 1761491)) (node (lf 16712130805) (lf 828752501456273430) (lf 16712130805) (lf 16712130805))) (node (node (lf 13758603405) (lf 918839882200670272) (lf 13758603405) (lf 13758603405)) (node (lf 135801968418983) (lf 9150503890549486485550) (lf 135801968418983) (lf 135801968418983)) (node (lf 1826911) (lf 130852286480432) (lf 1826911) (lf 1826911)) (node (lf 3440925) (lf 8707755005684329529380) (lf 3440925) (lf 3440925))) (node (node (lf 1269907) (lf 1144031964036055126) (lf 1269907) (lf 1269907)) (node (lf 4362592311) (lf 9150548930943806783542) (lf 4362592311) (lf 4362592311)) (node (lf 6912794663) (lf 7305577260705321746440) (lf 6912794663) (lf 6912794663)) (node (lf 3391821) (lf 1108019661100728436) (lf 3391821) (lf 3391821))) (node (node (lf 1384489) (lf 7896125283639350624284) (lf 1384489) (lf 1384489)) (node (lf 1035937878814244998) (lf 1130493675550572552) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 2105583) (lf 882806691430170636) (lf 2105583) (lf 2105583)) (lf 774708756574732316))) (node (node (node (lf 2617368583) (lf 963865988708352046) (lf 2617368583) (lf 2617368583)) (node (lf 16308936883) (lf 900814488709169196) (lf 16308936883) (lf 16308936883)) (node (lf 134155184144532) (lf 1130494776941264932) (lf 134155184144532) (lf 134155184144532)) (node (lf 2089087) (lf 891795194289455126) (lf 2089087) (lf 2089087))) (node (node (lf 1171597) (lf 1144019869408149568) (lf 1171597) (lf 1171597)) (node (lf 106115288703145) (lf 7379562419573154644020) (lf 106115288703145) (lf 106115288703145)) (node (lf 193520556818512) (lf 138004682702958) (lf 193520556818512) (lf 193520556818512)) (node (lf 3211559) (lf 1098969576328527910) (lf 3211559) (lf 3211559))) (node (node (lf 1843393) (lf 6641602571436743295004) (lf 1843393) (lf 1843393)) (node (lf 1581121) (lf 963875879145553984) (lf 1581121) (lf 1581121)) (node (lf 1876169) (lf 1153011673687425032) (lf 1876169) (lf 1876169)) (node (lf 3490139) (lf 1153055658313941062) (lf 3490139) (lf 3490139))) (node (node (lf 12416524425) (lf 7527046293573482151976) (lf 12416524425) (lf 12416524425)) (node (lf 13490512009) (lf 1107970729612066824) (lf 13490512009) (lf 13490512009)) (node (lf 8121131061) (lf 6125057700878335901710) (lf 8121131061) (lf 8121131061)) (lf 963859940924637212)))) (node (node (node (node (lf 1106053) (lf 918826693899681832) (lf 1106053) (lf 1106053)) (node (lf 95119232770189) (lf 7896107275837910876200) (lf 95119232770189) (lf 95119232770189)) (node (lf 121509793800333) (lf 1130534357749841932) (lf 121509793800333) (lf 121509793800333)) (node (lf 69826975162423) (lf 891790796914212878) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 13490004103) (lf 963869282075697204) (lf 13490004103) (lf 13490004103)) (node (lf 134702591025301) (lf 7084360467899201519662) (lf 134702591025301) (lf 134702591025301)) (node (lf 8120967241) (lf 91269867372582) (lf 8120967241) (lf 8120967241)) (node (lf 3162371) (lf 1153055655092715542) (lf 3162371) (lf 3162371))) (node (node (lf 99516339626117) (lf 963882476215304259) (lf 99516339626117) (lf 99516339626117)) (node (lf 1564827) (lf 8265105214304626065460) (lf 1564827) (lf 1564827)) (node (lf 1925315) (lf 140750777180230) (lf 1925315) (lf 1925315)) (node (lf 3408183) (lf 130854232637488) (lf 3408183) (lf 3408183))) (node (node (lf 99517145063557) (lf 7084360458003596869660) (lf 99517145063557) (lf 99517145063557)) (node (lf 1614019) (lf 9371909869724328706120) (lf 1614019) (lf 1614019)) (node (lf 7315693613) (lf 8707754990291166740488) (lf 7315693613) (lf 7315693613)) (lf 3285391))) (node (node (node (lf 872488965) (lf 918828892922937388) (lf 872488965) (lf 872488965)) (node (lf 61026049810447) (lf 7084333445201925619756) (lf 61026049810447) (lf 61026049810447)) (node (lf 100949364644900102929465358) (lf 738675560972320788) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 140204310323383) (lf 882806691967041556) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 42333143932933) (lf 963870386754863158) (lf 42333143932933) (lf 42333143932933)) (node (lf 11437512784544503578662) (lf 8265006131814288850990) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1728715) (lf 140748629696550) (lf 1728715) (lf 1728715)) (node (lf 3293449) (lf 140748494602276) (lf 3293449) (lf 3293449))) (node (node (lf 100065692762246) (lf 123151745400899) (lf 100065692762246) (lf 100065692762246)) (node (lf 499765) (lf 9150485880549023481910) (lf 499765) (lf 499765)) (node (lf 16443613413) (lf 140754334629998) (lf 16443613413) (lf 16443613413)) (node (lf 3195205) (lf 891820490707484740) (lf 3195205) (lf 3195205))) (node (node (lf 88859811120685952352403462) (lf 7527136358968959959068) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8412634141899923931268) (lf 1144031961552699470) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 69826438094895) (lf 738667307924226060) (lf 69826438094895) (lf 69826438094895)) (lf 3441021))) (node (node (node (lf 11074117765) (lf 810743601377476654) (lf 11074117765) (lf 11074117765)) (node (lf 26941189365801) (lf 7084369473998944649260) (lf 26941189365801) (lf 26941189365801)) (node (lf 14430134419) (lf 85222217875478) (lf 14430134419) (lf 14430134419)) (node (lf 16712130745) (lf 8707601875600417259542) (lf 16712130745) (lf 16712130745))) (node (node (lf 112711552966797) (lf 105558351306816) (lf 112711552966797) (lf 112711552966797)) (node (lf 7010591510958326464662) (lf 1144009971320078382) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 794719) (lf 138005219033136) (lf 794719) (lf 794719)) (node (lf 3359007) (lf 1153030367264423972) (lf 3359007) (lf 3359007))) (node (node (lf 156134677913620) (lf 1117015865977405536) (lf 156134677913620) (lf 156134677913620)) (node (lf 4228309039) (lf 9372062982216054931510) (lf 4228309039) (lf 4228309039)) (node (lf 1892519) (lf 6124994647185017716744) (lf 1892519) (lf 1892519)) (node (lf 3457359) (lf 1153030369411907652) (lf 3457359) (lf 3457359))) (node (node (lf 26940786647049) (lf 963856087936253980) (lf 26940786647049) (lf 26940786647049)) (node (lf 44535120453701) (lf 137997836484616) (lf 44535120453701) (lf 44535120453701)) (node (lf 7986913395) (lf 1153029266142167052) (lf 7986913395) (lf 7986913395)) (lf 878300893853155356))) (node (node (node (lf 4765048839) (lf 1008901984982138926) (lf 4765048839) (lf 4765048839)) (node (lf 8929043885775664726162) (lf 9371846803936382615596) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 7986667543) (lf 138001058660388) (lf 7986667543) (lf 7986667543)) (node (lf 141304358953199) (lf 1107967979624464406) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 1204243) (lf 109962102161480) (lf 1204243) (lf 1204243)) (node (lf 864792845495992488) (lf 9150449850652492824628) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 843877) (lf 17181925560) (lf 843877) (lf 843877)) (node (lf 3326247) (lf 101166210482214) (lf 3326247) (lf 3326247))) (node (node (lf 319523) (lf 7527046286976412385308) (lf 319523) (lf 319523)) (node (lf 1441187619047702576) (lf 8265105220901695832128) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 2039977) (lf 9002758780282980319240) (lf 2039977) (lf 2039977)) (node (lf 3408225) (lf 9076870070726705397868) (lf 3408225) (lf 3408225))) (node (node (lf 3020251147) (lf 7379481348182792060968) (lf 3020251147) (lf 3020251147)) (node (lf 99740291179273090748661770) (lf 698139315498287116) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 136905641320629) (lf 7305649321597894688782) (lf 136905641320629) (lf 136905641320629)) (lf 1008895937198424092)))) (node (node (node (node (lf 1597573) (lf 1116985077504344104) (lf 1597573) (lf 1597573)) (node (lf 846771849111306380) (lf 7896125290236420390952) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1062962225558880396) (lf 1130493675953225742) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 136905775538391) (lf 1153052356020912142) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 900812293645844612) (lf 1116991674574110772) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 6936804533563976614036) (lf 9150395804158429397038) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1549304248956272712) (lf 882796796832153638) (lf 1549304248956272712) (lf 1549304248956272712)) (node (lf 3227907) (lf 7305658340891777351716) (lf 3227907) (lf 3227907))) (node (node (lf 810733704834072708) (lf 1008918473160097859) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 2056371) (lf 9371954894725486215220) (lf 2056371) (lf 2056371)) (node (lf 8929278100447367282850) (lf 130852286480464) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3440955) (lf 891820483057057840) (lf 3440955) (lf 3440955))) (node (node (lf 6641602578041397330052) (lf 8264952078723155656732) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1613893) (lf 963882476215320652) (lf 1613893) (lf 1613893)) (node (lf 15906726061) (lf 1071931485487497224) (lf 15906726061) (lf 15906726061)) (lf 3309941))) (node (node (node (lf 1409392645) (lf 963864884028997667) (lf 1409392645) (lf 1409392645)) (node (lf 91277957943850287122169870) (lf 7895990184446622285868) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 53331750412361) (lf 137998641790996) (lf 53331750412361) (lf 53331750412361)) (node (lf 9372063017957968363702) (lf 7305793440084505690132) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 10537246859) (lf 1008913531129298998) (lf 10537246859) (lf 10537246859)) (node (lf 101717107957927) (lf 900815588220796974) (lf 101717107957927) (lf 101717107957927)) (node (lf 1663131) (lf 107762541953072) (lf 1663131) (lf 1663131)) (node (lf 3293453) (lf 1062950678135930916) (lf 3293453) (lf 3293453))) (node (node (lf 117659959222406) (lf 136352529055822) (lf 117659959222406) (lf 117659959222406)) (node (lf 12953559221) (lf 8265060179407863906358) (lf 12953559221) (lf 12953559221)) (node (lf 16443547813) (lf 630578717843881992) (lf 16443547813) (lf 16443547813)) (node (lf 3342661) (lf 1071965575314260038) (lf 3342661) (lf 3342661))) (node (node (lf 100616656707719) (lf 9150449837458353291292) (lf 100616656707719) (lf 100616656707719)) (node (lf 98530627489893313900199942) (lf 9150593984532266614870) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 17114718439) (lf 738667310071709708) (lf 17114718439) (lf 17114718439)) (lf 3383707))) (node (node (node (lf 13221798021) (lf 878307492130979886) (lf 13221798021) (lf 13221798021)) (node (lf 11215908654132681343016) (lf 9150404810258172526636) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 16443482309) (lf 882790749182656534) (lf 16443482309) (lf 16443482309)) (node (lf 1153058410315284664) (lf 747680004737122326) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 5301723147) (lf 963875879145463872) (lf 5301723147) (lf 5301723147)) (node (lf 9076653869361651826838) (lf 9150593962542034059310) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 778319) (lf 138001864130628) (lf 778319) (lf 778319)) (node (lf 3490079) (lf 1107975676206120996) (lf 3490079) (lf 3490079))) (node (node (lf 8117414155484147122316) (lf 1144050655733727352) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 8523341871) (lf 8265042170506912530496) (lf 8523341871) (lf 8523341871)) (node (lf 16577781959) (lf 8781325793804024987656) (lf 16577781959) (lf 16577781959)) (node (lf 3162451) (lf 9076861041537218084932) (lf 3162451) (lf 3162451))) (node (node (lf 92919941079177) (lf 8265105201110486532124) (lf 92919941079177) (lf 92919941079177)) (node (lf 44535120453641) (lf 891797947497889800) (lf 44535120453641) (lf 44535120453641)) (node (lf 16443662515) (lf 9076861010750892507148) (lf 16443662515) (lf 16443662515)) (lf 878307490923020316))) (node (node (node (lf 13355786375) (lf 1144009973803499566) (lf 13355786375) (lf 13355786375)) (node (lf 11363464594523139899412) (lf 9150503889449974857772) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 135804116066455) (lf 1130512369127571492) (lf 135804116066455) (lf 135804116066455)) (node (lf 9445881521099733975230) (lf 101165136740374) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 12013707411) (lf 963880277192015939) (lf 12013707411) (lf 12013707411)) (node (lf 1116998273120764072) (lf 7896107282434980642868) (lf 1116998273120764072) (lf 1116998273120764072)) (node (lf 843811) (lf 138001863278660) (lf 843811) (lf 843811)) (node (lf 3457327) (lf 891803991053746214) (lf 3457327) (lf 3457327))) (node (node (lf 1368227) (lf 9150359765465805717532) (lf 1368227) (lf 1368227)) (node (lf 141300197744825) (lf 9371954901322555981888) (lf 141300197744825) (lf 141300197744825)) (node (lf 7449976939) (lf 74772159791112) (lf 7449976939) (lf 7449976939)) (node (lf 3162467) (lf 1153056760912593012) (lf 3162467) (lf 3162467))) (node (node (lf 15772000427) (lf 8264925063722461151272) (lf 15772000427) (lf 15772000427)) (node (lf 1053954476615417994) (lf 1130493675819008012) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16712114357) (lf 9076536752677232869390) (lf 16712114357) (lf 16712114357)) (lf 1116978477548462108)))) (node (node (node (node (lf 1597575) (lf 878297596391964716) (lf 1597575) (lf 1597575)) (node (lf 8707709974640019669132) (lf 963862685006020648) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 52232238784583) (lf 101165472792590) (lf 52232238784583) (lf 52232238784583)) (node (lf 140204444672183) (lf 738671705970737172) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 9597722763) (lf 864791194952532022) (lf 9597722763) (lf 9597722763)) (node (lf 9002857884217955877012) (lf 7896026214343152943150) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1810643) (lf 137999850012710) (lf 1810643) (lf 1810643)) (node (lf 3449251) (lf 1153012775078117412) (lf 3449251) (lf 3449251))) (node (node (lf 450583) (lf 1117004865827602499) (lf 450583) (lf 450583)) (node (lf 9224227824150015983770) (lf 7896071254737473241142) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 7315693605) (lf 1071986464089030764) (lf 7315693605) (lf 7315693605)) (node (lf 3375425) (lf 140750776483888) (lf 3375425) (lf 3375425))) (node (node (lf 8412526040113556504708) (lf 7379517370382741323804) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 11953940559313576148996) (lf 8265105227498765598796) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15906480301) (lf 1153052355618258952) (lf 15906480301) (lf 15906480301)) (lf 3408249))) (node (node (node (lf 4630683653) (lf 1008900885470511148) (lf 4630683653) (lf 4630683653)) (node (lf 105015105872015) (lf 7084360466799689891884) (lf 105015105872015) (lf 105015105872015)) (node (lf 1513262256791076936) (lf 891797948303196180) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 9372058511608756486326) (lf 140747421122580) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 10537246853) (lf 900825489529700416) (lf 10537246853) (lf 10537246853)) (node (lf 135802505339063) (lf 9371846805035894243374) (lf 135802505339063) (lf 135802505339063)) (node (lf 15101304989) (lf 10402529328) (lf 15101304989) (lf 15101304989)) (node (lf 3408153) (lf 882795692287361060) (lf 3408153) (lf 3408153))) (node (node (lf 188425) (lf 1008923977362178134) (lf 188425) (lf 188425)) (node (lf 12685058205) (lf 1008906378532208694) (lf 12685058205) (lf 12685058205)) (node (lf 7449927751) (lf 639585919246123016) (lf 7449927751) (lf 7449927751)) (node (lf 3260743) (lf 17181376592) (lf 3260743) (lf 3260743))) (node (node (lf 8486322024707362447522) (lf 7896107269240841109532) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 118210990497927) (lf 698134917183275016) (lf 118210990497927) (lf 118210990497927)) (node (lf 140203773452463) (lf 101164465389580) (lf 140203773452463) (lf 140203773452463)) (lf 3539327))) (node (node (node (lf 1543577607) (lf 918841538044854318) (lf 1543577607) (lf 1543577607)) (node (lf 3691421747) (lf 8265006130714777223212) (lf 3691421747) (lf 3691421747)) (node (lf 120960373522580) (lf 1071941933532561430) (lf 120960373522580) (lf 120960373522580)) (node (lf 208914994790460) (lf 8781397859094644441110) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 11745222795) (lf 1008913531800387648) (lf 11745222795) (lf 11745222795)) (node (lf 136901614297269) (lf 7527091336166825705524) (lf 136901614297269) (lf 136901614297269)) (node (lf 17114587351) (lf 16845832272) (lf 17114587351) (lf 17114587351)) (node (lf 3227941) (lf 9076897052742051069988) (lf 3227941) (lf 3227941))) (node (node (lf 157236471513102) (lf 7379454319987958022172) (lf 157236471513102) (lf 157236471513102)) (node (lf 17114341567) (lf 7896125303430559924288) (lf 17114341567) (lf 17114341567)) (node (lf 1892553) (lf 7305649318299359805448) (lf 1892553) (lf 1892553)) (node (lf 3277145) (lf 1098987168514834502) (lf 3277145) (lf 3277145))) (node (node (lf 11342766217) (lf 9371954881531346681884) (lf 11342766217) (lf 11342766217)) (node (lf 4899512329) (lf 1062934733338279944) (lf 4899512329) (lf 4899512329)) (node (lf 2007157) (lf 6124994650483552600078) (lf 2007157) (lf 2007157)) (lf 918823944650850332))) (node (node (node (lf 11208417415) (lf 900818892459933748) (lf 11208417415) (lf 11208417415)) (node (lf 101716973740197) (lf 1116987273641574444) (lf 101716973740197) (lf 101716973740197)) (node (lf 1108003719927611542) (lf 1130533259848810532) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 141304358969569) (lf 1153029266813255702) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 1946329107) (lf 1117002669690388552) (lf 1946329107) (lf 1946329107)) (node (lf 1414164371881738282) (lf 7896125296833490157620) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 1990885) (lf 140754334285892) (lf 1990885) (lf 1990885)) (node (lf 3244337) (lf 9076861025044543668262) (lf 3244337) (lf 3244337))) (node (node (lf 29140078370853) (lf 7084333436405832597532) (lf 29140078370853) (lf 29140078370853)) (node (lf 17248559293) (lf 9150503904843137646664) (lf 17248559293) (lf 17248559293)) (node (lf 16040943819) (lf 891813890416492552) (lf 16040943819) (lf 16040943819)) (lf 3342691)) (node (node (lf 1417261) (lf 7896017203845363302440) (lf 1417261) (lf 1417261)) (node (lf 44535388872717) (lf 101165472776204) (lf 44535388872717) (lf 44535388872717)) (node (lf 69827109511283) (lf 101164599607310) (lf 69827109511283) (lf 69827109511283)) (lf 1144021518205829148))))))
set_option maxRecDepth 524288 in
private def p31008 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x426e284850b0055421e8438740a12f0e44293805107c6425620883aea0fb103c20584b889e70e2437387a70e5e0e7a23ac475212a42bc2794ed98c2a145a164c06321210b1e16382c9063d13ce76c8ed10a3a3afc1c784f30a9a42a2279cec509e6153c2a5909d1d3113ce0318ed10a363b5483e86b10e3a1d0c8488ed70baa13ca83ec08b027e0504016907d1d6a39347128153051e418a279c4f309de1ac4357871d0ed61d0c37683bb213611a423690971d3111d684a84748ef31e9c3bc84f88f3b1dac3ce50b582ee070a859c54d07c642c62958574a12b3ad484a8e99039a3a9a84ac54f212942be8578eb4a1330b0c0e14ed98b923b6284bc63b059a393223ad099212e3a6403084750d561e9c3978fcd07c63afc1c390b088eb15341c88c7b18f2022c09f8141005a00d483e8e4d1c4a3afc1f1852b075e0f242238459081611d425c50b1806a0e7a84bc54d212d42be32a8ed8a15b1b1436850ab83f60c7a854c3e3078d40f681e872ea14f00d484150a582de151c0d650098a9e4022851ced30b8e3b62850c2270355426e1c4816f0a8e06b41dd82a308d218ea84cceb52126426474c909b2139427e11180e2a1370b140a0909aa13b3b142a3816f00c63b5c84887410ed61bb40d682a305560504726909b9fca389284cc54f212f3ad484ad009212704fc72650918712150c23583baa11f173c309508d873e422e7e9873aa1131c743a150878ed61bb2002c4291da5000603f8e9901023b142a380791be200040028007044e06ac377871d0e860eec234846b02660b1476b5085845206aa841c3870a420e7a240c15520c511fe23f84a709013fae0418feaa103111c23e507f8baa14d428b507d806600bc6db507b8a8611cc1dd50798ed61aba16bc073012d0b5616a830b05ad41de29486530ae941d6032809b001941ce37490718f321af2837c013001e04ba836c00f026119262ea86490c750f0e1c883c2854301f41e3429d85420c0c14e506b899a0d64834c6691fa33e1c0ae4a3f81063f4209bc329066628fa099c137003604ca833c61f08ad41960ba804f032d418e07a81168de71e4c37950618a72067a22ac4550971417e2ea85fa857f0afc82ec2b9063d416e1b082ce972f03d4098463d82422e5a142c285022d060e0b680390416060a31cc6390a0e18f282cc35d1fbd415e3df871b85fe1cac38d50558562414e3dd87118f461c42828c4490bb9413e0bc81f5005540e60319038a09b007428b504b8a8e0ee61c483b8a0930e2403783ba8f2b1e3c3ca504784c60c7a822c1770aaa145a821c7290d5140ce1eb9032a083076c2aa8075038140fe04586dd8dba40f63d386aa8dff1e6437f50378f4a1bea819d033206e022a81dd02d0ea140e61c483b90e73022c39c90378f4a1aa281ac1f3048940ce1c4816f0dca1ce40d68607077540c61a4836a8f430c9c1b6469f8d3e1e82817c3290cbd0e761c3839ca05b1e9439c502b894a12dc20a502982da060a813c32f0cbd40961f68406a04713041d18414a043196426f86310ced407e33a82c3049940761a8811f02b9406e1aa80db02bd40061a49000a0330ccc2c88662a02f139c1b790158ee21dcc393469586be19e20f0c175009214dc14681e103391a4e00686950d25404e2bf83f6a023196430a8677094e1772807c4e70cd640363da876c8d831e8c360500b86ca19ea804c177058207740e1445786c619d2229c45308ae12e2803c26b063d40162608418a007098c168500186520dba7ffc021026119ee32c867a9ffb0e3c0ba805700553fee22384b89ff30f8c7e6478b8f4a1e2a616cc2d185612e27fbc53900ae0eba39ac76b0e693fd63d386dc9fe709c41784fcd8a9a3fc2371c0f7063d1a7634e86e281530524054475f8f1e1d7a367cfcd0d9d0f161c883c49fe30e441e34feb87223faa7f7c4cf09ae29f27f1cfe30d9d3fb62d2824a885b10b4351c6a30da9071632c81c50aaa156433d4feb8ab60f1a7f4c55903853f9e0bb81c49fcb03d40974fe38f6e1db27f0c111021600aa7efc1f304953f76260845e87970e441e54fdb8722156c1e54fd982ee156c0e24fd7897a10527eac7310d6b1e6435a474b8f6e1d2a3c2c7990f093f4e3d3872e9fa3156c0e1400b8016000428e8593073a1e143cc87308e9f1b143b746a38d461d3a7e7c7ab0edd3f363db87a89f971cd43b586e09f930ce47da475d8e5e1e9c3ae4fc78e161e8c36346758cb219d27e2c5e7065e19827e1c70b0f461eba7e0c1f3048d3efe1b887b09f7b02ac2c38fb49f77154431b4fb98f6a1ea27d7c32d1f5d3ede0bc817b063d3ed60f9821c9f670fcc25c4fb1860a091a7d7c5e70cc13eb61a38f909f573e4c1b64fa98e421b163d686c49f4f3e4c1b54fa583123e8e19e82168e131eb43844fa187260e5425c4f9f81fa177c2304f9d8722154c7cdc081078d3e661318f9783e60cf418f4f958bce0dac32f8f938f561c827c8c25f05611dde36d87298f4a1b92353c6a70e511a46348877709f11bde3c986f68deb1edc37a4f8f81ea00aa7c6c44708c11eae3d687aa9f171c7c7c4c7b70d9d3e1e3de86d78ee61b5a3dac7b70f693e16055821c9f070c0c1684f81867a0862352c36f06e71ed43db871e86e31a9436542f986e60be41b84f7f864e053a7bec4cf069605727bdc3f108253de62c283190971) (ReplayFast.packedGroup 6 0x1d0c37781aa8eff15540e0477d87b60f5475e477b854604ca1e4c55b07911dce2a290328ee301c47f8476b86c6407a0e2c17703891da632e8f788ecf01848504765871e41fa3b1c38920f50a1607b82848e5710d4812418782da061a0c0c16d030106160b6818487330e1c1cc439b870e0e6a1d0c387074106be0b781ae835305bc0d443bb87120eea0d5c16f03550ede1c483b68db31cac36c46cd8e561b3238cc7730e311c763b987708d371c7434d46b18e3a1ac2382c76b0e090fbe3b583ee8d331dac34c46b78ed61ada021c79300851d263c987488de31e4c378470b8f461c2a38bc7ad0e2d1a863d686a08e8f1eb43a347458f6e1d12386c7b70e191a5e3c786968ec31e3c3cd47558f321d52359c7a70d651c563d287148d1f1e9434744f98efe13e23adc77d09f11d663bd84f889371da424d47578eca126a3a2c76109351c663b3849a8e2f1d8c24d44458eb6111238ac75708891c163ac844487df1d141f742ff8e320bfa381c71705fd1a8638a82fe84c31c1413046978e060982021c6a10085003634b800c8d1f1a3c00646998d32003234dc69b001942962a3806f08460ee263dc06918f5428e03790a485930f6416442a187220a82830c17520c141060bb9040a0a3196c82841838a3e060a825c06f2095404e1c99012a037135c80d46958cb21a5207dc14701f5177632d85dc83fb05e40fe46738cb219ca33bc6590ced19e632c8678838305dc0e041bf82ee06fa1fbc39307ed055e0a28156833f05d40cf419d82ea06720ccc1750331066e0ba819a8b0b19742c243c987220f22137c17b04dd065e0ba8196a13b0cd433043af871e0eba762c07f1d893a662ab8e98a01301fc804502186c640827ecc0831fb13fde1c78ff6a13301a40378de6a12b0c4c18682d0a127111c23c448185261202843c6b90e59088627885b08437086c1828220a10b0f947f8500f80ee3fc27f4c09b01b93e6e2a98ff09f33422c1dc42cb859604ba76bc53121291b2e1b08f9884831b2c17f87730e31070e0ed807502ee41042aa823d0482070a1bec37d21713b5603a81db078d1bbe38e86ee8cdf19bc31c4ed387e610620e1c1c3056f0adc18f4ed189be402a762c177059a3fa26b0c177058615640df43c782ee0f1a22cc3891ac1115622c8454873f0e1c1cf41ad82de06b275ac153022d1abe0bb86ae9c9b12ec2764d6188da0eea51fc16f21091abe1608a3e878f156484c43bd8ed61abc0454001877a15341c88001079a39341e38d609d4f1abc12c876b0e0139361de854d072200041e6813f1f36393274cc391010211dc1e44e25898211821e3c077078d37c61e68fcc8f1b133480743bd9d8a389402d83bd0c82424c6b0807300ea01c47268e991be205bc2a38eb50c9e194c76b8ed508da0aac2e786130f361e3c37581af044e3a9a1dece2500b63b141c490931ac201cc03a80711c9a3a646f8816f0a8e0ef42a4854b1da63b5c118842908e60aac84343bd9d4e424c6b08eb500023b140f383cd0aea149c7688e2500e237c403a8e9900e6393402d90a3044e151c0b78389085242743c687990e7a1ba486483bca13b10a42bb85b0a1273b141ec80008f071e9c3c15087835e421c1de508d83be025a75fc5210bd538967628001079a3ad41ec83d11ac23afc0f38db78096025a35cc7a50d711e763cc878c8e83082428e840321391cbe81b82588e27011c04b40058f6e1c4c17f4001800a000403b8d610102424a2b5c56b0a2d0006002805b1d8a3ad4000807300ea393474c872f0a8e190432786531dae3b5423690910b9e0aac3ce472f80ea3a640388df11d4e089c02d80731c9a151c0b781e7071211b41dd873b0e821e9c3b5872f0dda06bc15182ab05e63b5c2a590b11d7e04f4712828f1daa420c01d80eb1b6d00060028ec5211a3a642a38d611d6a42bc0008ea68dcb173c3218612800301e46f8805b039a428437287a50d52000404550a182de073485050afa1263582846cd6100fe424a844c429218a31ee29f8429077111d61c88c7a800b11d46b0800520eb0e442a68c7b87ce0f1a63cc177147d119e31282d4800b42bc002446388c6127c23346bd8672085a279c62508fd001676284751ac23ad435e8e4d20123a6400283e91d7e03ac6db803b2111001635e8e4d20123a640f3809700963afc01681e70a8e01bc0b7906f01d20a8c7538df1044e06bc37784f30e3a14643a185752096152400246bd83ce42341f48ebf027a38940758db7007603a47538df101361af474c811b20e91af6036838918f631e40bb854f0386070416182bb056e088c76b907b0e761cf43d387990e5e1af484180dd1daa10a41478ed305ee08f41bd831ea11b01b40f38389012e0054016804b008e011475f8e251b6e03c40748ea71be241d474c854f038615d416185191dae423483d50898a8e01bc0b7838901d23a9c6f8809b044e432c097813301de11a400683bb21121a6a865c54702de0a8c16281af1dae1bbc8449090a0eb151c037816f0712089c83a869b0d321c743b587430dda0eec864c129035d431e1dc90c581ba430e838873ca18312bc2548478a17f0c4c12250bd8a2e07ec2da824aa06f40dc37250b187d242c285dc2c5026942561c7805121291e763a0879d0c2542e614482f6a16f0a3c17b50a9858a0bd2140c28905020c7a84ec5770b25)) (q (ReplayFast.packedGroup 6 0x1e640758da11fd20fa46f64c17982e30540e1813d1bb20a241bd815505ee190484784969b4713c46f547a589e241fc07746bb8b9e420c30987610e6513c6077812707d20f9c1e6800109e236cc3d2807503be153c0e0822301d6108c6da80690d76435c6d38bf517ee0edc39d873d1fa641c406e813d0006368c8418db91b62194c14781c306f60bda35dc0690846026c01d80dd0d7641c4236873d076d36d60348e491ca2430c1db47a59b6613c400080ef03be01d4075854f0382088c09383e9079a108c6da80690f4a1cec39e8fd320e21d5406e80030136420c86b8db91b62194c5d68493087d36ce278800101de077c03a80eb0a9e0704111812707d20f348048ec5084636cc6d88069084643626d9c0691b663b0c04d90c5212136d60348ec11b6631ec04d90c489e303bc03a80eb024e0fa41f383cd00023af46da83ff09e2392c6f344f187d20f9c75e80eb1b6a00041ff83cd09e2392e75290f51d8d13c60ef807501d636d400083ff0136153c0e082231d9213c4725806521e513c60ef80eb1b6a00ec1ff8ec51d9a14f4752843d0ea61d447e9878b09e20e72724c46d1c911e6e04d879aa03f0d6c1c14fe980760ffc6fa4f998e2e1dba6fac43d0ea61d447e9902d20e51e6e1ff8df489e313c43cd4ecb80d231ec11590c49d2f098c14b4e9584d64142728ce491b6601947f44e4383f6145a6f3cfdb21a936b623786128f4b01a463d83b708da39423cdc22b0b611a4e07780751fb506be2c080a103f903be0778de70002049c1f38def079a0fa46f681af0f32171c6fc41afa0961cf43aa843d07fe03ac6d040ef800203bc74b80690846049c1e681af1c8611b41db873d0eaa0fa407586928ef717dc22e4693a03e10f20d7c3cd00e603ac1f481ae89ef0e0485441af9b5a01a42118e95203e00ec3cd839b09ee3e62077ce9700d2049c1e68001214a1d0c377854701de089c0d7811f1d2e01a409383cd000242943a186ef0a8e03bc11384230e7a41c406e809b0ef63b2a077ce970002049c1e680ef1c8a0fa475180eb214a1cec0b78069071236bc04d803b02361a4a077d0a50e7605bc034838900e603ac6d7809b172e04c470f80ef0f493a5e09390ef07ce3a5a87ac51d013600ec1048fd5816a3f541ce50ef8002049c87783e721aa171c76750ef8002049c1f383e91d7a3a941e690e501d636d2872c22700ce436604d83ff21e5423e27181688ef71dec0d7508786c60c7a7bcc073172d37ce147845c8f370e1c04d83ff0f3637ca711c7450d8537ce396839a8f371a3c07781308efb12ec22f466f80ce1e6a0edc64d0cdd049e7bc812700ea1df46ee81db012e012c6f941db83b637aa3bec0011ef21df409380750792077c04b802d009601142a781c104461aec6f9c0471be537d606e9087073537ce2a781df1be641dc2314df3827a388235dce4b1c92369c211806901360ffc35d80dc8883043407d41278efa3de400090d1024e37746f38def1c461e642a490e501d636846f98deb20ee37d42a3806b08da0eec39e873f0eaa1d848478b8d09261102847c6410c9e37dc155908ea04b0e0c18182ce9c47049c8688def0efa00040758da1204a37ce1fc83ff219e37b2093c77d1ef2000471181271c8603ac6d6809b00d2108c1c4811b024223cc1db873b0e7a1a4c3aa803b1d2a37cc86741279c4600042118f790efa43bc852873b0e861bbc86c80eb21ea2e0c2a3816f00d20e242398127025206bc11380d51b5e3ab434990e9007614ac75150f580023de43be8e2321b242943a186ef0a8e01a408f81af044e3a8286cd0a50e7a41c403484231c8a089c06e809b1d9703ac6d34e2380023de43be90ef21a2392c74b8ea500ca05bc86c90d50a9203ac6da809b1d6641dc7658e231d7a0e1c01d90830e5a046c34750d9a1a23a5c75282271ef2392c03280010efa03ac6da809b21b243ce06e86b921e31d4421e50ef838e079c87784231d2601a43d68ea0a1df079c8688eb2a1db048c1dd50eb8242283a873c227035543960f38dea801b003406e50d987f20ffc75e90cf8096433629583aea197089c3c9477d80021df486590d107aa37ba3bec77d0096423603a908ca19700043be8f79219a434486581e701d64394867809b07aa388e29590e900ca3a5c11390e71d9a436415581af0dd21bac838876101ba04f486a8e230a92116c2ba8ecb0c82423a874c54b0c9e15d2873c53b0a8a15d43278ecca19b000486890cca1cb0f547524a9d959204a454e50e38bce3ae2870c26901f5437e277839c801b41c400650dd88be436e2578414a1b311b42378ecc8efb43443be50d788da369a86ac42508463b22869c6111ca5434603b83c4a19f0f546da50cd87aa3aca865c3d51c9543261f980a8a17331d463b84b8a15f1a643764f7980e63de40098130a1433f4c1cd507fa01237aa812cde72096409439e507b87fe0e7235dc6bb20e23f4c39e9073873a13bc1dc4ec78b863b1a819c731204b1d5421e501f9b5a0ffc74a4f7980e600041e28097038e077c0f38ea11d2637ac759854700ce089c2118f789f071c7c1b64f7983561ba483880dd013603ac6d84df387f210f23dbcf8307051eb62a382270f1f1e3c82547a78a620eba3d2c0370d251e8e1b082d0816f02dc015479ba14a151c113878e8f33108c2108df28f27037483981aa8f1f) (ReplayFast.packedGroup 6 0x1c8a8ccc17902ee09128cbc4cd0e2d4656223845ea32707e41255191899213345b9518f87d615341e5474f8e9e139a066c0cd02ad463625784a908f9462e0d88248a3131874126c4df0ced0926126830d0491461e0d882d4a30b1a0c8bec5bb22f9460e0d89181a12a091a8bfc52d033d45f61b28678a2f7036c2d78236a2f315640df5177889e03ea8bac35909b219aa8b9c4df0d2945c6195817f04f9448e07e9122a0af181412f90570cd145be1008276a2db0b0403f8fe4a2d719b48b4cf8702c13fb60698feca2cf1be411b51658a6606628b1c61f0ced1be636b86f88467068c1194fc39f8609e28b0c1b1048d457e12f8278a2bb1644332515b85fa080413c51598cfa455e2dd9066a2ab137433d51538372416a8a8c6990eb5453e2ce914d8b2e145a896c4d12259452e1a68668a273179c89c51478182451a8a4c1f306ca092a8a3c0b9005545160c481e8a28712a420c4fa79f4e19828a0c5fd02320b5289fc4d9220944f61b58f930cc544ee2578418a273097c88942af83420aba889c32f2226198289bc7110da544d62aa81bea26716ec1b28247226301ec125512f83720384122512d8c0619a2895c4d701b60582894c2170a660672893c3350b0e198a892c44708f5448e2ef829a885f0fb4217512180f600aa88fc59f01920872351c6a3085d44761ac866922373e1c0af51198b0e087288bc5af0cd54456082814ea2273f0c13d5111853e0c4c10c510f861a0862886c0ab0299442e26a9104a2133fdc22e51078c2219a2882c3530c0a19a2881c25f000943fe2a781bea0ff41fc0a150ef8a6e0662868c3f7097141fe36286bea0e3014c0cb5013823217f41694ff38362091272dc52d033101ae72d806b00de01b46a7406b9cb635ac0358d529cb7017c03080631cb53f562928ec89f1f14b4024819a9ee70f9c8684f7180f23e3a7b7c54703553da681f8ec89ecb03dc1374f5780f204c220ec32b04be10727a1c07d1f350ef61de86ec88b301ec22c4f2580620f7c1cf4eff809e066a76dcff303093a2e845904a9c831bb41e683bc9c2b014c8814ded8a4a1e3a6f3c07f058242d26ebc0530a6e0a540ce40a38146404a04cc0990b8e3dca6cec64105ed349637f8258982f017404540dd83aa1aba04ccc171b3a03747b290711ede03747b28f251faa026477f86931ed102666f38f571ede03747b2853f182e367404c8fd51a4a348c03d8ded1db600cc6eb4ded80ae37626f3cf6f01ba3d9429f8c171b3a3f5401a8dd7a07210847b440dd982e367406e805f00c237b474540dda0fe02647b4807d182e367487780dd006a3fe47ab40dd9e4a3dbc04c8f6900fa3f5460b8d9d01161aac3548fd30e521ae477f8de701ba375a6f3cde700a6015476d907b1ead379e6928d231f9a0f8c7ab907b1db637660ec8dd8947f14ac83a46b98a8228fa06ec0e701333c947ea8f6f182e367470a805d04563d0c72091050e5240b435c90ff1dfe153c0ee910701ba026404d8dd71bce3d940418c7903820aec12581f31ee2054c02680d107f23da4877808b087a1d543564f719c2a3d0c60b8d9d1ede3c94882872921fe3bfc8048f70a20f10947b451059e86390460b8d9d00ba3f54354808b182e36741f08f689c83305c6ce802d006600c476d8e412207078c2969101851606726f3cde718f543fe2a08766a1fb02047e650fb87f243e6292839ca0f7149483d50c38a7e00bc86150f784c60b4a87ac39f21e71cdc358808a9bbb0f346ee50ef982e0f846ce50e58a9a0f8c83b507fa0fe390286cc54100c208c486bc08b21ab410c0d550c58a7e430e21090389fab3f5460b8d9d1e4a07340e78eff1e863b6c80480531ee33dc4745507f982e05046ce507587c60eba839c55b03813f5660b8d9d1faa3b6c0e78f24a0e30f5c7b44fd5982e36747a18fd51dfe07347924fd5838e305c6ce852d20120674745828b1ee304ec7204ecd88464392764c039040a40a2763c53703393b0e131836105a53b0624e847c9ca30cf47da4c179b42305a725c0c9082d37be03a8096982f3d9460b8de787aa3da260bcde71ed2305c76d81e5009214b40ce8e4b1bde3d940ba80eb1ca13af60f2804900ea3762728c42300d20cf47928dd7043a026c18981f71d963dbc2a485751fd23d5c1c785170bee4142725cc171db6392602481e51bef14b40cd4def9ed23d9404a808f182e3b6c0248d251a4637642968eff033a3d0c1f48f57079a305c76d81e105163dc47208521007e0e7c396902d214a379e0748e14982f03a47b48f251bee3a2c6f78e151c9201cc1f48de70846109460b8f649bcf0fa40398f251f9a3d941ea866f1bce28326fbc0eb1c9205f47928dd7043608147258f691ca201dc0258df71e85394608c8f6508fe11b41ea8a689c970fa4724cf570082149479280e901d638547b48dd707b608141ff809b1fa937de0f380969bdf07246f6ceff20123d0a6f3c1df1dfd377629290291f960e7a6ecc54f0a5a36d685a81c1033a1b2c0cd4db38a7206726d3c30d0439368e29c819a9b4301dc83a4c179f363dba3d2c0771f991e3e020839e883b07b41a786a10e1e0ac220bc41709421072349c54700de08a4210878e89e300fc1cd445984861dfa093c06d08b103be27880ef024e0f3400086931bde1e946ee806d012a11b46d18ed51bee1d8c39f875f182e))) (q (q (ReplayFast.packedGroup 6 0x2c0e38319061e1e24123824b094a12b425b84b30ed246a400a8017060e087418a878323762efc10491bd17a2153c2959009078e145c5e18be70bba43945eb847b17b611cc2108a7aa37b46ec5df831923520c3c3c4824b0f0600b48e08bd4a3770c64187878917e703a4125478381d22f8a005c3190f12088c8d48307043a002c01691bb0f062efc02580491806469c5fa851d17e51e0e10482590dfa1e0c7fa8741030646f402b804b178946f65ea804918e146ee25b84a5181a2f8c104804b0836472467d400b86320c3c3c48247044646a4016800b234e46ec28f8bf3a052075669286de80170c641878789048e092c8d48307043a12dc0a384a502923ff420d80530292051c7fe8223005a002c0ea8bf3237a082412c86fd0f061d0461e813b18ae3354160906ea37b300c1e991c497e705240a38ffd01161aac3568fd30dfe096410482a1980614748d7839c83ab303467d82090806279c0ea8ce4801705240a38ffd0542017c0318149028e3ff48de800b025e2fcc1608cd897e7017c00580dd2399002e2bb8bf30016315a8e6c57717fe3354005c2090806002a8dec05f00c6342462f80dd19c90a8603183cd238a46f41508d08a38b0f341508c04a37b082412c86fd0f061d0467882a18ab60a828ddd1a717ea320412c86fd0f061d046388c2f80aa30bc3cec147027631b462582c1025d1e268d48307063208743ce91a7237a1e248dd8bc5239a47448e28c64a3a31e743c491bb239a0c1c18c821d235246f48d391d123af077463651d580aa30ba8e8c14913c608ac0718c14a3771e243ce91bb239b071c8e391b2a37746ec1838319043a46a43ce91bd0aee469c28f81830dbe1e142c984010dfe473c0a480e3184d46ee3c48307063208748d4879d237a469c0168bf5177e147c0e790290db61ca48dd91cd17f2018435c51cd83ba2ffa8e5cbef02762fca8ddc307063208740a491bb13c51e261838319043a46a43ce91bd234e1e245fa91cb038e07248e651cb8a3e012c2bb802d23a240a23c4c4a5096e46a4025841b060e0c6410e879d237a15dc8d387892396147c0c191d18dbe1e148d78592a39f08ac12c51cb809631c48e4c4030122279a3c4c04b038e1e246388403146608a48e58c648f13071c02581c90f12100c8e447898392147c0e380470aee00b40a2896f0b261e2434e91cb030e041461851bda34e12dc2528c0d190247448e78be30096106c67d840313ce07248de51cf981a00b40e781830dbe1ad48e751d38806279a8e7cc0d096e12948e751d1981a00b425b84a5038e060c36f86b5239f106468b8401096e12b425284b3029228cc05a80d52387038c616479da3520c1c18c821d096e051c0a284a502923ff4024805308361e7467d8c0d17c6311c201820912de470c0c781051485470e4f381cd237b471c652479d894a12dc0a481471ffa106c8d48049060e0c6410e8577237a470c5df879d239b471c5fc479d839a1e728e1c1490412470c2018a332396038c8d651cb946612b418781c10ab219ec53c85af14e1470e1048bd52386472664b91c78a9e07028e1c229039a278a8dec0490292051c7fe802d038e46f410491c117aa470c64b91c5845215040308259206e06aa8e1c149028e3ff40ea8cd4a383100c3c3c51d0e821e1c8dfc735074146f60e3857700922efc3ce81d917f11e760a482290a8201840d586e90f3a16c40718bed084a301a8ddc22b01c62fb28d3d1bb234e30228ddc205041231f28d6d1ad0456089c65251ad896e12b425284b3183208a461651ab8292038a8d4c3070632087425b84a52352330c5fd91ab083231a410591b7080232fa8d5cbfb19860c1c18c821d096e051c252814902ea3ff48d6802b083632dc0e383910806147401d8cbb237623b41ce80950e6e2f3435891aaa3770f4c0f28bcca35b051c0a491baa35346b41838319043a12dc0a384a5029246a4103820917ea05d47fe802b0836300c1c88501180a066c8d78c07079e15c447650d78292038c11190d6a377066c0ba8501005546a61838319043a46b48d484a5096e106c8d791b6a3730d2c1b651b7828e05244178831005546be8d7840107fa300a8d7cc07080633d28d4c307063208748d4814702920e3c7fe802b235e46d42b88800a36b0fa48d9d1b30392073c5e451b398ca07345e251af8292051c1c7802b0a0612dc25291b2a35b0c1c18c821d235212dc0a384a50292302465091af005605d42818c7d040a072440091ad19f215c48d9c419075d46c61f18ff0a35b0c1c18c821d02ea31f46048205096e12941cb841b235a20ba8d7c307063208748d48ca1181205241c7839119f2341401d854700de46c463e82050a4a072481491af0db546c665083911a0a01bc2a3838f19f200ec28081490336071c0f28bdf07a6022c35491af8e52439c0d5909f185146a625b8147094a05240bb802b071e140420d91a9181246bc63e819b03aa33828d7c38f19f2081441891ad87fe344a8d5c063011546a625284b7071e106c8d484a5096e0e3c20d8207106246ac60183fd180d46ae1c791aaa35314041c791a9041220c48d5c403080233d28d4cbf5033607545ff481f828e052440f881d0055469e1038bf482b704840ad51a5851a06628d1c0b102a146862dc8ff0a33f16542cd8516a33b0e541c8847aa3373eac33147238e22) (ReplayFast.packedGroup 6 0xc3c25284b30292091c8e14ced9c2a018c0a481471ffa40242e18c571fd210846764c57a13630f23b1ce1518da018c0a481471ffa1cdc358808b039a46fc80483c71a1a315c3b18cfc9a1b018c8048df50842170c676d1bd19d91ad60318149028e3ff40178cd51a1a07346498d2b0ea63fe439886b50f0e307c22c8ce52143108421e4ff98292051c7fe839b19a934ae7e986b3073a1e1c2778c1f077211642108ce49a1b05240a38ffd0ee23352636c063038e07640f18c93214a151c86b8c1e98b300bc28e800b09e2149c0ff820518b21aac35486ad1fa640b43aa8c6d0b8634340e381e31ff23362686c149028e3ff4695843d0842336467891a521063432695ccfb19ca420c8d28d2a98db12dc25684a5096642e463680632142077480483c718961d8c64350a180c646cc63290a50a8e435c60a4ff9a18600bc0a381491ffa170c8508cfa98b313c47fc806300c2017c64c8c59201233627fcc51d040a00bc278808b039a3fe464c8c7520f733648048e1518b204ec61f4ff9a0f610f43a8902d077214fc7fc50bd8b86320283dc4211ff31474102800b0b860504676cc8119ca385462346af87ba41ec85e44f189e212b42598ff919da077435783c708fa463c1e24f4387be0f8467a4ced801617246764df1828a05a25f4c5c917d113c66f8800b0b863d0c2788bc9177e147418c8147060e0c3c0a4824717c608a48e08ffd07c6085c5e28205146147065ed8bbf096e129420a8bd507fe27c42b88ab49e8713c428e8147094a12cc0a491b317a23ff470a845e89e3147427881cd2366324c70a91be89e3147400584f117f201848e08f432352022c35487290d72410e2e18c0c9e8747042788bf900c214740a381491ffa0f8c7a190e5181a022c82186b8a38313c41f08c0689e337c427851bd8276317a278c51d00163fe42e1802f0722051c0a491bd02ea00ac02991c100c2022c35586a91fa61ca435c8d1719f6311c1ff84f0a38346f40a48147072205d40158053237f050461851bd805e46f464e8c9718ca3f5483dcfcb20f546f6017806101161aac3548ff50e521ae46408fd519f546ee64e8c9718ca0ffc1028a64a35f2fe46528c99208a30628d5c247235546a601780351805469e0e78c6ca32b07745e8516d85be0a6a872c033005e2fd285ec1cf1fa91ce6031873905913d0e7a180eca13704ec62b5045813610a47654fdb80aa418a2bdc57b20893e6e0a38145094a12cc6f981169ed3064410b4cb7828e052484d4c35848e038a3b8c08b21421aaa28ec00b00b31724668400ba352002c02c8cb700962f3402a851c80b3002c5fd8cc3235201641058c690092014c5e6851d828230d202cc4a5096e0e5c20d800b17f6330c20191a9060e0c6410e805900a632cc28e8c35051a3f6c521451d872e1e2202cc4a5096e0e5c20d800b17f6330c201851d235200b41838319043a31a43b88bcd00b232cc201851d07421cdc34e81830396323c8b6813f189d1dc6634814512de00b40238c35020a061c8df86e0801746a41838319043a12dc252800b181242f420d8cf91ed22f7c02491a70ee2024c6828d1307fe0f3c5324771801646a47b48bdf0ee2024c7cd4771801646a47b48bdf009231f485e8cf918121dc401690e48ee30c6418781c7039232842a781c107ce1dc41254f69801646a485e8cf9181200b48ca8c7d00a63da28cac1cf1faa1b8483c91951a0a018c1e9808aa32b073c872cfd50dc21cd46f8907b1a2542f6025805517be3da60a08c44801746a40058d0f896612940c7c04b008e117a005c00b031e1e023c3c09b01691e062e38be885431294259845e831f002c0c782a1180a154c8d48147094a05243c08ffd00a646541e54781831e021c8d4802d234e2fd428f81cf0f0e343a150c18f001646a47b485490f020a841eb8c06854300b4031808b0d563f4c7fa82a117ea147c68742a1805a051c0a48ffd05411e068d48015002e0c1c18c821d061e071c0e681cf17f22fd43c081c10a5a143485e4f69805a301c1eb8c2e9a1f469c8148bf4985f018c0a480e304862fe40e6854721ad1e1e36f86ff04b2088c8d580ec8b9b0ea4532418f801646a40c781cf0a3e3b2436f86b5041200b42e680b500123da41e6808701da3d0c2e38d1b07ae343a3c1c3d907c234022e6d1af00aa10040a08c42831f002c10491a9060e0c6410e84b7028e12940a485cd0f0e3ff4029818f03c6106c3c18c2e9fb70514082896e985f05144b78a43105b041461c4789894a12cc2324783880633522e6c5cd00161e0c3c3c5c719151e0e8d483070632087425b8147094a12cc0a48ffd00a614b420d8783234a11923c1c209192633540e691d28b9b17340ec91d68b9b002c22c80dd810e03b2005d1a9002a005c1838319043a12dc256830f094a0c5425987690f12091c00581c70f06073c3c080dd190217346724781862a12cc5fa8bff0b9b14b42a783c72375037625284b7235212b4259876906320c3c3c482470016071c3c181cf185e106c0168015002e0c1c10e85cd235e12b4259878718e2335467880dd078e1d0623e8fda8b9b14fc1c482090aee153c8728c6d19aa14b428e87410806145c3c0882d0b9a1a42872c54f062a12cc80483c721ca14b48ddc517234a1772872c4ad076212cc2418c711896321c201847314e530be02b8c2e8f07)) (q (ReplayFast.packedGroup 6 0x5bc39481ab035213d4092868e97c713640af4bc580e2002a5dfc07b01c5299665f8d170d7232724fdc3350cc527c62e48cd1039a32ba4f3ccc7039a32924b0d01b12133e2c1b648618f32217621284231a1120ce04190728f3b1c841b44799896e12b425284b3184e30b42108c248f1712b42528df10b9213b23c0d0210b811c0626c913f1f0e40722e6c009001e2f342e68bc100f60c1c18c8be9043a016c5ef8bbf04121e045e48bcd06320c3c5f1824704521c040e3872e8ea7170c5f1472f84521cbc35c475185562a7a380cdf72366278a2e6c0d301d91476146846089e3187423c439d827a30c2004c96100110246280850f0b450026004809106320c3c0ef854f17e60702048c5cd0a3a002c3a9851d0f320c3c18c82450e020c1c3a8821700120514048850b103a1f2410280b118ea2174842902a81230e7428e830f063209143808751001212dc0a384a50292207c20a809109e20f3401584b7095a1294259878b1f9a1e7240fc14702920e3c025802a81230e7428e8799061e0c641228701060e1d4410b8009096e051c25684a50966052420a84f10056024440f83e70f3b1e7464c481f896e12b425284b31f9a46ec3cec1c921710246049809113dd1e661878319048a1c043a8839d001214746028bf917da2fd40e482270722051c0a4878b196e00ac7f8809510051e2e25b84a500961054049809113e627bc21989f08e031d441ce80090a3a0c640a3830f02921c042e682450f162fe45f68bf50392108c11389f310c20244015478b861e0c642e68245096e1c041838751042e0e74004851d001612943cc879d082a1e2c1ff881f106608140498a649067319484c8c150a8e108c04d8227218d207e0a38149005646dc40f89088f3b0c3c18c82450f32051c0a4804b00561d4c3ce481f840a108c60a479d90b202548da88028f33051c0a483cf0f16012c01585c3235a207443082050f311e2e6388c23192e0814211822714691d8e18c830f23551c062e68319001612dc252838f082a0e7428e830f0e011d461ce80090a3a002c25b8319028e0c3c252814902ea3ff40248415005613c42e68701848a1c043a887538b8646b23a8c85f10c60ffc2118c228e032fe45f686b58846089c43145cd81d20022278c391001214746028cf107fe03a41c88c9906320c3c1228c25044e217a1cec009028e05241ce8d01072213c40ba8049005513c664e8c070012147418c8307061e085c0008205039203a41228c27044e278c048881e873b3274004851d028e12942598149073a13c40e4800119ba3ff470a81e108c913c6603851d0016151c037814901c6309c04d90cb0852345c2e28d1a873b0c6418780e904890026004800b0b92346a110c1cd0a8e40e2004c39d0ea2088428e84f10016173421980090d6a0ffc60287630ea51ad667884210b8633ea004c221073a1d442e684330a3a13c400584b70632051c256830f094a12cc0a4838f1ffa170c3a9878b217234240e782050d6a109437e8701184a1acc7fa907901c606040458247001205dc059802b020a015461f478b896e12b425284b30292018c2108423190230b40e7820501c6022c1118ea68ea71e746024751828e05248728ffd235117361ce84f10b9a30141eb851d0ea214fc6068c2f01d91d4681c81cd039e2fe45fa8bff1c2a40248e545cd873a088428e84f100160ffc2e68cf107ae170c67d90c3039a073c64b8c7119aa38548048c568b9b0e7428e84f100160c640a3830702923ff410b8149028e3ff425b84ad094a12cc3a890b9040a1e0c2e647518b9205240a38ffd07ae17341028c8a8b9b05240a3838f1066299c1d4802a873b2fa40054221801614742788147029217345df89e7178a3ff45ea85c317ae0f3c01d814917c6108429f904521422f043a9875101c63f4c3c5822304420e724f3c51d0b9a2efc2788bd700160c6418384ad096605f4102821713ce071c8d98bd120120f1c5e1848317ce11cc2e18a7b08422f8a4f3c5cd060e0c640be8217177e147410284f117ae0c3c0a4896117c610844f49195186a03b24b0c5c30015173627887830b9920f62e18d088d6b05248e78259213e30922e6c51d001613c40a381490b9a301403186b5039e2fd47fe91a91806170c6fa879d8842303235ac0630a3a051c0a486b517ea3ff48d48c0301161aac3568fd30eaa0e7485084ef181a40e43b1c423185e2fb235ac063001600cc04586ad0eaa428482145cd8a3a13c4005802f0d6a073c35785cd19e2170c8618cfa8b9b316435a8307063205f410b87630b9a46da3b1c38f060e0c640be8217096e051c0a483ad0056408c41446b598b21474278800b096e0c640a38307095a129425981490d6a085c85c8763038e46cc8d3817720120f1c6258483190e11cc41e8a730f3a00ac8ea902a8ec7430c85e46b598b2147427884b7028e12940a48ffd082a1ad43b1878783c633623b1c149028e05d40a2876313ce2584408802b00a6064461f810513f51d8e0e6907b19311ad625b84a50292051c7fe841518b200bc28e84f100c61ad439d87431fa61acc35887870116071c0e68c6d08420e6c67d8763184531b60a481471ffa0fac5bd46b598b2147435a800a8ec7116464b46b580c605240a38ffd005e31b435a876319da33f482583b921be325a67ec4210846170c25b8319095a) (ReplayFast.packedGroup 6 0x18c1d88059005a0214005876313e2039c04586a9205a1e24560879910c231ec68b4ac180c6021404586ab1fa6002c0a2814920722fb429f81ff01a20fe420890f919f527c60ec813a8ec7039c3b183b120721e644308ac119391eb600f904c8ec714fc2a38ca48e83018c042808b0d521ca400480870016170c076807b00f22994862902d0e52018c6528bf318bd14c61fc87ac805b00b402cc059001500b6007802d010a0c6418787410ec6153c5ef89f117d2092c0e081dd19b2339460f853f0a612fb635586a91fea40b41dc84ef0a7e40a46404be9801e2f9e073800897bf170c005476397be1d0400580850b86003c0048051192e32641e9802d194a1d8c29f853118312f7e3a0800b010a27c42e181a1005a003c3b18ac1184a309c3498c2a958301840d0808b0d521ca481686b914ca429468449f1801e002402889f107a60f7468049f199e20f5c67a4741801e00243a08061009a0144016800b010a3d0c4f88ac101161aa439486b90b86311a560c0511e860184016808501161aac3548fd30e521ae4792804f0016149485e49f1828230f23a0c1410e810e76259800f001612b41ce4741801e00244f8800b009a12b42598c39073b077480485c3073a1d024f8c00f001201348df49e782ea013c015485d80ba039c61247ad83fe03423d3c41119e91e2e0a2814918463054208821501a11e2660a8c7b190114c62149038878f01f4076439f993a089c61340858016071c1cf813b001202142e683c70a6201ec07643c7878e1e240e38527073e04ec004800f033a12b418784b30b86193c87485c90f1619e416d8639077e11ea1e3c3c70f1302140e3839f02761734004807f010201e42e1808913ce002402d8789039a2fec60d82310136422465d4789a35e323a1e3c3c70a9e0e7c0e3852702760024007819d010a1734298828d1c2a12cc25284608a63324c0e68cb2878f0e7c0e3813b0012003c6fb8527033a007c04285cd061e0c541e382d313e20c64187807b037e170c12543c782ea149c18a84b3051a17748a6413b809e04ea1cfc08517d20e7c2e48c8a873f073c02c439d86320c3c6b09131078d08868d98c8f18d2072c5e641e18822034209dc533042a066a042c08500e6096a042c22103c2011c09d81c7073a025c038807719ba32cc60f8c9319b20f54042439d811e096a110c13b18a604f461c41e180ea096a0d4c0e5001104ee0e384a5096604ec12d807500e6313462781c918963e3c70a81e1035211920edc3e708f104ee687813b038e076c12d807100ea01dc1108119095a12cc23d8f9b073a072407742218b86149c03b807500e2088404790e884b703ac00441db8276071c0ed83e9012d076e2988119038e0c64256830f096601c403a8077048a0fa42e190e9090603bc11081c9235a327460c8c99195621740ed4221895a04642598483061e0c641228cbf183632ec6478cc7199a217411881db88e62b2209dc1c70a6606740cd821502760024047859f0f4d06a61f4859f219d04ee14581e10f11002e0058d1281bb0f341cf400b81ba002c0758c0881bb2f7c1f08ce1001630241108051028a0c6409d8c7d1986073c06e8c2900ba00cc1c7830f01161aac35486ad1fea1ca437f81db1a0a150c650824521ce089c27781a904b609641f1818504be0c941a382011302001436181508a87051c0a48177010600aa0edc13b18fa00cc66181cf01ba30a402e808b0d5240b421187ad207231ec1db8ca10a86347c2348d231a4e0b0c0ed422181ba30a409d8c7d0016302425b8319060e0514252814919f2104c0208ac11a0a108c1e78219198603445f3800f17be073c1108ce1207232842a18d2303ba0f1a560c13b18fa33e42928041094a12dc20980dd1852002c6048be717be0f7402e8ac121e92f9e18c8307028a0524022821901a12b060e3813b18fa072c6508be719c11e4e29280410d6b40fc814413b801630240a3814902ea013c09d8ca10f262b047fe802b19f20e44682806f0a8e330c35a80e517be00d40e690d68d6b002c6048149009e051c5608cc302ea00ac1c88d050276328418c830f1852091435a4ac1958231745f68cc295832b0468287930276328408c80dd185202146614bed958234143c9813b194201e40398c2917be0734337408586320c3c0698423044e0214122808f156d2b060408c5d00ee04fc5ef47938f260f845ef47938f260f340058c09009e01dc68283cf19f207946fb80c9219d1e4e0058c09009e05d40a381491ffa00ac1c88cf9079e341209dc79300ea01fc62e8bdf19c2385409d8c448f2703740ec8149028e05d40058c09009e00ac1c88d051852108c67083c7013240241c88d05095a12cc2418c5d08e624b206ec00b01ce3022005c0ab01ba30a43c98bed15822f7c00581cd1985002e5608bdf01ba30a4055800b005e018404586a9205a1ca403e80791a0a31745f9c54721da428a5f6cca100f600223c9cac117be02ac3c94bc58396022a560c0dd185202ac5e240dd815603745ef8ac10846341403b800a95832fb465080d3096e1294055841906320c1c0a2830f043a330c122822713062b040588a3497db03745ef80ab00ea002a06ec0d3015603725f3d0090a9e12b42598083078e11f41e54793896e129420c83d707ba341467c852b20ea003c00541ab846215042128792824b)))) (q (q (q (ReplayFast.packedGroup 6 0x48c30882b299f303f48864ced86521982672c6310cf5338613186cb06c219745f64cd98312086a2dfc5bf201533562cf821a999b135488b4cc797fe1efa661cc7908fd32fe3c9901302b932ee0bd8c38996f07cc1b285bb078e30b42ac8fc0996745d47f68be2995f198c7df8ac09957161c7284ca5893a450a650c65d03ee0c7a64ec33d032617d414c4c998cfa419a64bc6cf0cc9324e0f58218991f09740024c878f56198a640c14704ca3e5a63ec33518fa053a066c10f019931f67df909c8de71bcc3644c7b8bbe198263ac78b0da131c603f81c098db0424087802a98cb135c80e4c5f8982306a62ec34b12121ab262dc3a3082d31667c5815e98af0cf41898283042d313e1898305063230c2626c1211689312e13385dc988f0a6414d80530335311641f88430a2d30fe26b8930987b18747684c3984ca00aa5f7c4c107462fbc22e4c35a0360d548b34c058c5e3012616c247185a092a0fec3f107e607f2618cfb71c860c7a617c04f1bed30b603d90b49857099c18f4c2989fe13ec31d47858f0a1b7a613c31f1f6e07dc28b4c258326086a611c9092039307e7c5836898370e8c2094c198322086a60ac27f063d304e2f587950eb130360898156981316fc28b4c0784fe087a602c6290a2d300e1a38faa97ff1a9c1b64bfba13a03f42ef846297f30d2c0af4bf58682033c10e4bf38252134c0ae4411867a0624208829e97df12bc2094bed8a2e2fa40dd82d097d31864311851697bf16d42dc851697af0f3c7f44805898620122e6c35d0b9906ae03381aa97ab0ca48cd473987b21ce25e8c32b22b51e962fb87a4810b148c04246af80661aba0adc4d302b52f3626c911c97930cb488a4bc380ce439a382c38d0e091c561c68714888b0e34222426182e6098234bc1730d2d0fbe1c583ee97830cc48d1479389b21e4a3c3c3530f0d2b0619a8150953b010487c4a6580de3dba50fc3df214d2836199915c93e30ca47ca49e780ae368a1e4c3e9219d020e04183c890c3015c830485d86b23e243da84d90f2605742fe811908f920f67fb8ed7042d201609d8533033a1e9e08881568f4b098c089916c8f3313643d487b31f121ed4353815f22ea08ac800479386b219a23c5c3350d8a1eac0a7912321391e260d8905a8f0f134488347838826105c3b8c4af0156119407e814c8ec713741b186768ea712f427647418bee118234ac6850d291bb619e8145018a1b2c25181568dd3047c7be46ad89a604840ae45cd9f620e0a2a1d00d0cd114c61b08ff288230c4c18181890431027e123824b013e4482206c30d0602167c10e44098b0e172a1e3c3650b7619d21cfc61b1db10ad6204840d09710ace15a82fb05650e761f487a485431254249848d171506a60a3814913cd021613a8184801701e4071400380160c641878003035217345e6839f17822f6c1e38bd7212e2f541ed839d1792091411382a1010a2ada150c4250ea5021600181a9179a0e7c5e0839d1792089c1878319048a0f1c5eb83910b9a002c0a383150292104404281750276078c0158081077e2f0c1678a9c810b000c0d483c717ae17340059097061e0e7c18c839d048a2f345e08bc9044e104415080850a6202041df8bc302422b22298c30f063209140168f9b03d110462e69097094a12cc026845e873b000c0d483c717ae0e442a1839d17a10f1e0d4800317b60e7c5e08bcd0b9a02140058147095a12cc0a483b108460f543378bc902ee0f1c5ea838f00a23b5c015807f178611ec2368571143d0f1e5ed83d507620e5c1f5919514190e7e00183c703530e7c03881a8873f104412d8075011a01cc03b84ad096611ec1878319048a0f34042800b0a623b5c3568d01073e316c23689f48d5b016c042800b07aa30946028c990136170c0d58d088a6314c468083db19e114c61e883d519e91046042825b063212b418784b300ee023c03a8073011a091423d89ef21d6313c626822718250e7e1cf8cbe878f039c2e643bd81d607a202cc0410a4a40a2016c1470292200c402802a8007000c3c18087005a0f1c004402d80060f340058ed71e85000e0018059005a02140058763077a1ba44f88c7500662f7c68484110a6233c2208c177010a002c0a3814502920e3c208802b01a2016c03d81ff01163094356822b1a4914c642e85308dd3000c1de876300161ba43c3813a8dd30ef40018c9900c20164005808518ea00cc04586a90e521d02298c03301161aac7e9814502921e4c29890f8877b1d8c0738391005a150c1de806100ba30621dec391005a150c02c8149028e1ba401581750ec6002c84b80850b860ef2374c7630016425c1c8802d0a86016404281450292016c03e85c3077a04ec10a81e301a20fe466a80350ee10ef637686e919ea299401a83bc8ddb05140a48c8119f600cc3c9808b03fe1aac0688fd321f51ba60a281490f1207fc06883f90f161ae437486ed0eaa41e421e808b084a00d4611478b98ca325c01990f321f11e263978c650f26325a3b1c08700120f1c04280590006002402d800b010e3014017808b0d521ca4076807b19321d0635c883c80071d040178031000643945f78e1517fd000e005802d0e8200cc01a800300b21d8c00080e70f16108c76590bc8ec7002c0168741006a01640428145029208544f880d108221e9c64b866f01ce308a3a0cbdf0e82) (ReplayFast.packedGroup 6 0xaa132c265088148762fc8298a43717c48285219892612242488b8c984f0cf46135217900609444005215860219ea530cb6314c22f044db521382ee07a2888c33d22213f8e194836c98b33f8c0ae4c1586963162143c2871829421e32c8263210d484624984911425483e1898305053d483629690e8a41701e403d8ecaa4130a342314c399f6e30e418f52078e3a139a902c4cf09cd3e9e1948fa6a4071eac80c5201899e0d2c8ffc4e71fc6057a8fec90902bd47ee6b981411c5147e62c88bd4a3ef12242498b70a3eb144c284863a99671ed47c481f306c232ca864c5ed219147ce1aa86ac846b093c0f68234a3e301fc23d51ef84be041487391ed0396476a873c25f065a041468290e704ed47b61ac811f23d946fe19a86c50f562b0433180ab237d47b68348d04a3d7111c42e51e99f72198a626c11f1899479e1a88d08a3cb0b940d890950a61478e299819ea3c3130c22f4da59a7605046d24723868e1c8a8efc17b004e007409882d8a1d70d4487551dd82fe28223d3cf932061056608f81588197130c1a080cb0f4d414e1a99052a2370d8488d50efa1de4594832886120e2106a8edc35309b2047c360c6c102b947663128130a34f0d6c8d351d784623ba28eac2f11e29474e1948662a3a3185c310914e9a131b4c3888d08a39f0d441ac8b4ca39b07b419586a097eb167c5fa4d0984be34228e5c3591ff33fe48964f8f86c206c41ac84d90f123e3c16851c9833a086a0c6c18d043537c62b48df0a38b02941fb51c38c3a42028e0c17d237f161c10d5103869e440a2ebc5d70bf5090612f8240a37b0cb408290eda1da2f228ddc18d0b42086a8b1c35f0d02458a2edcfbd0e41113e2ed844f04dd445e1ae8339222d42ae1ac90aaa36f09ac16851b583620d8468651b3836246be1b08fc0a1130d34844445188a217728d6cf890f6a32ca8d5c3232345414e2689052a2a7053c84e80fd22a546a67cd8bc8a34f0b8c1c1514385fa09748a151a58d12458a8d1c34d06d9466e38f87b522590abe30282aea15f0e24857519589a62ee2157c35304be13643c98bcd20ae1eec06981eb0e220abc122516d8baa18da8b3c35d22c70bb41c14ce586c633928aec54d0a2d456e18182d2a15f01bc8578a64a29b0d840d882e1229a1b5c3de879322ea17f42d29180a29b0b841ac84d917c605740698119229a14c28a9c5df1f191ede1ad86810c3e1eda0acc3510e1a3e2415681590342034c122514d86261e228a1c2d1034208d27d6cfad179144fe0dc8244a263086402791238a5a0672890c26b223b17b4828511b9f121ed465f83131965445e0f98fbd0f721b446594d27820a349a88ac52d0435443e2c384169f5b1b343d98fae8e471c8c7d645bd8be617b42de47238e460da2886c72119f53ef619a86c50f563ef2659c3591965441e023811697e70d445f950fb89f617ea87cc7a91f893ef65608fbd0cc543d62f38f48a1e71ed42fe914a9b67015c6d950ed8d8e1c2c13b50eb8252134c158913702b9439e38586d2a1cb05fc75d50df8a5217ea86bc35d0705433e7e3827aa1971ec41b88bc8a19317cc28b4e43866a390c56050c7872a0e3c22e4ed1809e013414b4c0998123b445a64c0998122ef43038bb8981318143088bb68de71bcc38f45bd8b7a3022862c29b00a60a62861cf871a0942f626c835902b92f8e1ac8be28837130420d84af08c942e60258416a0b7416c0248296a1570db47c58d04817b07e405e90c8a14f108c78f509f8b4a034c124450d8a1a141431d509b888e42661d18fdc832b0aa43d4410f821e065414e50978ab218ea844ccc70cd541fe0bc8177048d41ee0dc915300f2092283cc4df0cf541d67868ea1041636fa839c33f181a3bfe0898efea0d344dc1565061a2ea0d6426c911aa0b70a5c29b819aa0a7184433645f584c617d42f78beca09b19748554f6f888e13041d1845c85531ed47b783511f121ed45f182a901a600140f5824a85530d4c26c879305520572615c65b1855412e12582450aaa42d27fdc4c11ff50336262833f0199411622784b8a087082c750503f864a0dba48cc915123200aa81cc5f72017130c8054eff8a6e3bfc14b502b8f52198a65fc4d906b23e243da8cbea0270d8c8b14537852e14dc14d500d810204d2805c1131f19321e64386d085ff1b5c17f46c18da61b040a150018b4a3ff63de866c9ff31ef436b86ac8de71ed43c9420d8de608327f9c61f05a53fb67c9909c953b0ff454e4fe98982104a7e8c35f0d0a0e0a721c6cd1c853ec625884a308bd3e6e7d4836c9f2b443c1c14df59af63ba40e58eae84ff0cf413f8df49a2f0cf40c88d169f1f17f408c90689edf16948ba4f43866a053a792c7bb0d3e1912625c44d0c2e17bc6254ed986b213647e891749da32d2c3018b449a1b0d646864ecb84c60b3a126c5fd049934960558d249d4f3e246824caf866a32ba6a6c13d1a99390e3d986649beb084418f4df18ac2145a6d1c313042d048e82981229ac3152c31b4d2b89a60d643c381291fa1349e19a907f029d0a0e141831e9a4b0dc45604d2384c6187c1684d1f80e604d268bc045042d34360f982451f82034c2d28d0d17c5344e89a91790ce9343e03a90b49a1b3e1c8ba4d09823e0ac2606c4c31819341626c901c99fb10043314ce184c63274365865b19c133ee1a3836c8247)) (q (ReplayFast.packedGroup 6 0x1d438946b580c600cc35a4819a426202a3cdc1770a2e1eb400b8db48ee70824397453b8a4608140ea8ec88a730f3c7458a9c83b314ec66f81d91f6236cc29c84a309621dca3bbc3351f5627ea349cd0b08d634b22adccbd08d6333a29dc53b1f620fa468f8fb08a773ec429c81d90d26156c7fe88190f363ec43bb853b1b6e31042a4854f006232f4685901719352066349879b17b1156e5e986931f621ddc40c855b19b5206634990af03b2338c09d8cdb1f621ddc29d8db70aa6287c65a8ce7202e3252349cfb10eee153c3494773851a40da349cfb10eee36dc6078693196a38540a08c368d2736dc7d88777181e15243498c951c2a05046194693a15e3ec43bb853903b2279c6db865d0cb605d40e686931a4204ec2a58c011a5a00bc3b988190b3e3fda607c31b06222f3c5e58549048e2f9421082290abe2ada600cbfd0d26303a50fcfb10a7207640178c01143d429685289e6a15f161c0ec8fb113ce0c6c184821d0eee157c852c0c91fed428603081cd0e5d40de7fe8460a02f08a4398c1cd00c243543984bd780d2108c5eb4c019ffa300240cc56d0abe206428b4fb183b23ec46eb8f448ab3196c32c8559058618da7fec05322013d1625884a308b93b1611489ee9c170f641ea8bdc9b6f1e6c42d83cd1a3f07644f38ff706360c2488f4cd782de42ba42dc85b07b60f44681485b99e60f5467b41d983b2216a5f8c65b0cb2156431a46b18e861ac4398485b83c6216a5e2c6031a65229e4808605114d2f0e32e865b0722457250fc02f00622fc242dc85b19ae15843bb485b83ca2f4c3cd8cdb07a605d42968561196a325432e831b0cb60c4428b8a1f048e339c114857110b5287e2e38cee8f37197432d8175072214b48ae47778cba196c0ba838f0a72145a3b3c54703922f0c3bb80588eab081c814473d8a6a49c239bc68905d2435a323c64720bd164e2bb820b0b251a7626090db08c919be26c8357203616bc36b8ffc88eb167c2e5443d8696133c80b439985ee0b4a0c3c03d0a46061a09ac1351ec60f6c7a7425780de08a435c903704ad04d61d883d5250d03960638416810b193c3258399010a03946c2839d1e720f5479f40e5879a0f6479c8e990d3902161cc864f0c8e192c7a484751b0a0f241ce8f39087a39e40398737038e07940ef8ebb1e2a3bcc291808501ea03946e58ec90db61ca481690a320920a8c2348d1e81cb0e7479c80e51e7e19bc705408589823d2471a8e251f1a021422581350db60a8c39490a28e6f01cc1f48db6887b192c327839908ea36141ce8f390c8e3d241f483c907f2012c2368737012e01c403a8e0b1de6412439e87551e7e108c21e473788da071c0f281df1d763c5477985230a8e412439d87431fea1bbc7648bc31b96039470544758c96193c34e83990c9e192c23a8f3907c63a6223ac64b0c9e1cdc23a8ef28e6f15bc76244758c9e192c23a87431e7e412423490a51c1601e40a08b971c6911d62a386ef08ea382c3b38f148ae700cc5e2447580f21bbc23a81cd1e2911d60a090a31c6a0a8c7f243998c96193c78a8f330c8e3d241cc8d85143e1cdc358803524fe1cc4779847500c6017c79c8e791d3215cc76244758116071c23a473180c20734045469d827e39e223ac13f1d8a39e21ccc64b0c9e3c5493f864f0c8e192c7a48f330a42152c79f80eb1b960ffc1cc872d0e621cdc81687550d3a4a2c946879b1e7201dc23a479b80760ffc8508f4520923bcc76280750382116473c82231c1601b4211879aa093151c824528d88d23dcc79c846d1cf23b1477990a501d2382a945c1c703ca3b2475d527f8c9e192c799854b079a49fa944cf3507a23cc2943cf5507a23d8a942c2071e294a0e0208186a5034a04312861f171d4a06595861d1661331e663914aa477133491d914aa4ff0f441ef8d85201e3ce293ec4bb08b9128625784a108b949ee26d9124a4f312ec22e8ef1894e13b26c1cd831d6e072c778527781d6105a2a1c4cd0a8549d6260845ca4e701d40e04f9586723e5291bc337246e0e0a938c4bb1f19301e19e8313180d443e3b786c50f562b044fd80ab221d49be7a190ad02b949b65e490ad0d5949ae2668329069a139c934cbff0ee9499e1b28674a4cb15341e1526386460db2930c0db0d45348e03d91c6999b0b7c69147a586ae3332228c33f0f49021601e808484db09b4228525f8632000c2c38307043949760198000813f41fc04f412580ca049282bc35320ad1aee32186ba8ee701bc3b9525b86a62a62927c327249d1e661a48798a4b30d341a483471549495e2498489150949561998660a4a70cc40a8525186020b4a927cf9b02a13bae6bb81cb1dc935f677581cd1af949367df9018a4970d2c35652498d8a2b04055833d043a0c4c3c54f858f162b041898f848f430d2c3d05247a42615d2922c76f09cd316662c84e6a48701441d7524186b21e3291fc49309222e5291ec4af0942118291dd2070f79150e2a184e6a47313348a5523786160c0414c52358392073c6b6522d82ea48b2919c34d0f1948c618982631859303619f8c0c84cb112c1324139889604e290dc267243548be1938150a45b05e410c522b8ec2184a914c11908fd489e2c38002a44b124c5bf52238a5214b414c4f8b9f1640fa910c33f19760a6c14c817518d9484e0ba9212a43f2fcc46a44418186) (ReplayFast.packedGroup 6 0x1fe241ac2e9070520c64688811886e03ca3f0c89506be1a1441a890b086e23b42b8816310221f8442f883111f222ac47e8887066e222247ec17f04be46f247cc68502c61f848108911115a221c46fcbc902fe1b0c8de8f8905f61ab2456c2db0e6d217e1af86851216058c3f084cb0cb20ce41c188ad110e2f243618f89203a406c455885f22fa07cc1e384ad20b922b6342835f0672222646f8382906b2254342835f086a058c3f2883506720e0c4568bc91112237e17488fc915b133c3618f89203a22b481091a7128920d626787e5106a2f043618f89203a22b481088c9891224b244ac8f91191210e0628fb48fe7045c232479f82fe095475044118f3e005c0148025003e405c48c84c31a3e237c208834b065214041c7839506da1c843d58ced0cc6177c2c3884308ca031408991c88823253c44a84c90fe6044c68f88df129e132400b8029004a007c3f990171232225419491b90e421eac67686630bbe161c20888429f530e44014801f072a19f481084df0c3a04bc241494f9f5215bc4a74fa99a3e237c7d485e706523f145ffd1130f660bec5ff503584a2407e0f68c3581b630d280bc393071e130c06384149a3f132468f4ffd818e30327dccfb922e93fce2dd824a9f7f3e4c8dc4fb181d630327d4cfa90f3d3eae26280c702ad3ea607e8e9c9d930c8c62e4e9d871e0e548f04e8b86ca3f026dbc2db203d35961948c5c9a5b03146064d1f82c61fca620c337188133de13183631fe533d68cd91a299c7097c30390ea999b3aac74e81cd1ac931667d4814e988b3d542018dd49883098c16d829a987f0ca467d4c3384c60b6c5fdc35b059d210e2c8884297a704642fe847e92ab0cec19b87ce927f0d8c666493182323df2490c0eb07d5061e0c384c30fad23e621a88d0830f1fac46f8135030d1fae0b287eb02ce1c523f5c7eb10c71a0c423c4dd1c991fae45b834d09921f9426a87eb0f7e1a9c7f147eb90c615b43fc834d07220e548a5912d0bfa211c3f548b789921ffa439c1e5033912fe0a284bf1881213649290191099218e09a81651045211e26d8478904713243ee481389b611ea38ac4c90fad12961ae9034826b12941e68391071e04d438a83d510264a2238ac715026a12941e68391071e3cbc409c5090a02204a38ac4a5079a007c00b83d107b61c5404b481383ce19542ba479f89921fca3aac51f0ea904d61c8838f02691e6e26d84ec8e8f137c25c4737866e3f4235fc4cf06a23162264c0f307220e3c26484a50d7e1c541ed81e71e5d1c56252839103ce3cd235fc0f3094a0e3c1ea83d103ce3cc2347c2070e5d12962528391071e1a3a264c0f3079a007c00b809701e60e441c784c90d1f1a3c6c383d51b111a3e1ed83d11b19132607984a587be2f4a24ccd2d1e850ed69268bc0870b0ce48b14143866e1cda079cce3030e050c4aa83b511f200a400f8017004a0e1425184a509822464079856d129d03ce07984990f72061c88288b709921e9449844c9899221ca287c393071e130420a44f18d0a3a22264c50f0a12140428984f10f620dc45e08bc9099113c628785090a02144c80c8fc509933114365889482870ed40c38391071e0e545fd86d1070a12740a1893f08f246743188119116e0d440ae4385871e0e5468f414388d2061c1c2894f071e2fec3cf86bf030e23e400f918f010e050a203c5df18f90ed60c38ce3187d061e6198187080e0ed41c7910e880f03cc203876f09331b143d58ac1080627ea203cc33030f139c2658187092624da0c3c4c7030d0ed66198e8b1242139c2638391072a139c26484cd122213c449240f381e60e162b688f8830f0e441ca84c90996133449684f1127503ce6198ec907260e3c7d580f315821b2436286cd0e921dbc3d984e713f612642c384071fd22482079c0ab11f20e4c07981872046242a0c3cc331d923eac1c784cb1b6e139a079c0ab18663b247d588f90a02005c05780b1015a061c49b88470ae2132c1f684e70eda1dbc3a287470f5646fc202909d033a16242e8827101e5061e6198ec909263eaa079c7ab13f6161c84e851b0d8a3d0c619838f1eaa3b247d588f90ae2208c0798813106a3c649248e510702218c12988d081e70e441c78f4b19ea33dc28785090a020e1428984cb0e8a03cc0c380010f363bd40b7806f0a8e45420c3c0f302da061c36d868f076a1c52411c501002e06748df88229243124c4904ec9871e3d5467b8cf51d913eae47c8391071e3eaa619c8f919c60e3c1c8856d18663eae7d5879f0d7e0fac043894f02873ec407e8f4302861b3408c848d0f6624fc84e919d0bbe12748634fb187220e3c1ca846308be177c24e86450bfa123423c893e9f570e3c5fd4ec989d213ac7d04945892612244a24db5866a1b143d58cfd158130ce61989018ada23f62498921086a24da47ccce311fa0e441ca8db51d16139c26384c9099a23e448384790c3a124c4804e8b871e36de3b78bfb8d8a1eac5fd8f429b6b338c47e88f1086a30cc4764d1f9a3e11726bec3ff07fa32ba696cfbf13f5338e1c783950976338c68fc45f19cf177c07e8c7c99c70e3c1ca927c9883196426e8fa0986f02ac6574c3387260e3c1ca84c108ba3fa420a85df0b0e02ac7214c0f891223e2600cd7d1e0d2f4e1c8838f07c20f647a54539884214e215dc6530bf50ade15d82b6943f))) (q (q (ReplayFast.packedGroup 6 0x11a439d8519196207745f88a15178a284a28cc01719de020c688853f0e76197432d86590ab234bc2a485190ad2145c35889028e77193c2358d328d6311a432d86590c6a2f1447f4519802e156469785490a7e11a40418d1103b2323432e865b0cb2203450a85170a3214ac67f878f0dce428c15186110c7e34ca2acc5590b4a068418d831119a6091c7624559802e16940d0865d0636196c1888cd3048e08a442c8df08a7f020c6888cef109a1564697853f0d621d0c377873b196201bc35c8cd28e7712ac258900908f51ac682483bb196201b48048c628ab3005c42680831a2233bc0ec8c8d0cba196c25584b10a921ac440685170a3214ac67f878f0e7641246589009090615942ac46b183b21ac4646484d8106344467781d9191a283c358c1dd03ce32c45f58cd3209200cc358478f9fa61e3a041c84d1a6612ac18883170962215c67f90fd18c611f4237808319620b641558b2b07be3dcc5f548578a9a197432d852b0f5a3fc2426c557109a403c5f5484d9d3204fc631482b8cb619646b0482387aa34723ffccd3038e076464681cf03922fac50f8cb08fd7111c22e4513802e0d840f982630d9632040a4925f1da200ac905913e8a1f0d7c83c450186260c1414b4441802e02ec22040b7802e02fc05b44bf802e14cc2bd41a9802e06a40044411802641b21cac7a51f0e406a014c32719f5009638f91b8802f00a400b84bf0049005e00b87eb02d10e463ba86a7026b0ca48dc4029802e04d43f5841102d2133c74e8113005223ac44e89070646405c8dc90150a1d00a600b87eb02d23a740898411099e04d42808395072223444619017112a490428785af0eda15c42b6885710ba0bdc88d802887230d6474e81130fd6104409a83910a261c7c3b687ff24c622023ffd0170a1d144e7c487b51efa2f4c8a54501802e140428987eb02d23a7443581130bf615b43f58411026a303a3ebc34d1fc5143e48084e68a130c9c8d14025804a10421c9c35b07250f4e16d900284af380c8eb8f26830f0d747e040919eea3c0c1148f28803f031410b40178122061c344816708221ffc00f801708ea143c2b6809711e2007c284809106721a248d383d31fce07fc1b387ff0722366c7b18f231eda3bf40e682568a1f15bc0c343d381220ce48d387ff0a120d740f991671859061e0b18167030e10421c9c2db21ed0e3e1ac86ac805314242898637072200a400f812f08fe1382079c35f0ce9024607980910726408c0798391071e2482079c09107260e3c7f4882307a6059c20880f307a61f5c075850f0121208e80b80908faf0e441c785c910990f4e0b188228123059c20888ed11e223b43ff85090a0202441e985750d12172a1e9c38f105602447a883911eb623b43ff85090a2624940f382ed05c236543eb863707a6241c4538098924b20ac0488f3a905723b409a882a91db059c20881630ada061e2498186856f08ec15b482b91da1644415488986362222488c001246a3baa3ffc7ff0fd61042485ce931d4207346ae47ff92161ffc2d292409217244449288f1926e242c21c88f0926f10d421b88ec924b244448048b7983e492a3ffc0250ffe23ac0b188b6909b3d547b183d31b351ffe2e38025122224943ff843512751ffe0128911124a24dc273876f0f561b141c78f550b863dac4268c450806031491787fe926f0094265893a925b0cdc6db4919840e36ea488c393071e170c7f448f981a64182464d1e922e903ce21b80f2915703140ab488983b20862443c33104120542435c4c3218d210e17291868e9f1d3c5e44835866e20d2418c35f0c3e0b8c16983030fcb1a048d346e98682210a243c36702d100962438025026a15b44114025890e3ea40a28659004a130c7d040259192131c80b87e5086a0094243867d0912480427380d301b61db43b7886b1f121eac2dd91490dd240648338a528fcb122448847cb8f5633b2243c7cb202e1f2c243802509860ca40a286591f42137c62e8910890f1f2c0a2865909863e8426f84870fca0092243c937090e24b2408c3651fe51fe612a903e8fcb10d419484cb09ce0d2c93447e1886a139a3e5c02509930d9c847418789921fe2079c4c90fc900960c3802501e61c5619b82e91fa103ce0c3868500520d7c0b18017022e0e3c2318501071e0e5422f849d0c8e19da012c18702c6140401480170a260e3c1ca8715004a045c2fd8464804b061c00f8025115a1f5c2dd80e3030e1a140b180f309921f943e580db1c251c560c3835f0d0a058c1c88029003e127433b8715115a04bc89291f48e2b140401480170a260e3c08b85fb08c5061e1c783950fc2061c22f81130e291f863f080f30a020e44289838f250e061c46190c70ada17ea3f0c5010a260e3c1ca867d0bf6061c22e47dd860a3f423ebc68506be1a5433a84df23e91f3e7708f2b03923c12079c7cf04e21f842808029003e005c289901701e61f5c3429021022e04c43ee836305c6187c8ad91a68fbb17ec1c78395098211923ebc7e1202e1f5a1e7c35524d903ce3f090170f9e1f5c80b868501e61f9421b87dd0ae215b413885010a261fe42fd82f321e903ce34282710a020e44289838f102220c42fd80f3126e179c7b383cf1eb120c61af918911911f5e41887d68f9f13243e7485f8b3e392a3e7c7e1202e1f5c3e7835f0d0a25541c182e90926) (ReplayFast.packedGroup 6 0x45c3e8882d10f527ce1878177003a009c0bd89f2979705ec0ba85f705312f1e28581770a2a05ec16782d506c618d25e2c8ff0bce21fa5e1c8450bce208250fc821020a1f1a509c4cf09b2135c5d94a0f982a0be24f9c2cf0af74764168445790b6115a297c5bb0cf50c560a3814900562f9c8cc4215809a0344209845b13ce0a620c3c9f306ba0cdc1c181f31902061c18a925f1da2171c04f418793e60d7419b8fb703e608547c081931856061c640804f1056027a10ac18706ba07cc19b8c2b141e085414e852f01ce12fe125857b0489061e4f986cb06ba3e5c0f983371f4a085c0c881871186037c8254187866e07cc1ae8c2b030e038425f4187a0b201ec0c34a0f83e627cc19b835d141e315c92f831e941f0d740f989f3009a320404f835d066e171c1c149f3866e0d741c180830cba196c4f985c720fe157c28b49f583b20c6c44482170b8a027a4f9c31703b248724f7c62523c9181e094860706a23e424f5c90902b927a625d83a31fae12bc22f49e58b4a1e324f1c62d0c4e145a1b9c34d225a0dcc2844955865244f24a7c5a501e512fe0f982451f6a12fc10b4945a1e61c7a49dc32718b2142249bc6c50f56454a492c4611fb61172339c4df0ce524861a68907864646a2480c6c50f563d0c7cf86608427498480d42118422084c18f48f58a96176428b46b9839a1ae2426c50505be098c28384fb10991d8e30f876291e301f41e248ef882e218400048ed89b6424a31dc63b210e18d200bc0171ee123ae00b922091a3005c61348c3802e32ea453c0171871229600b8c6c913b005c8644895802e47422fac0170be916f600b85bc9103005c6184873802e313a435c01719c1216e00b8c04813f005c04f439f802e0e7a2bdc0170af5215e00b914e909b005c5f6482b802e2f7a411c01717d1206600b919e901b005c7f047ff802e451a3c7c017209d145e00b85168057005c015477983c648323a8cff10a0a0fda375c4df0c3a19ca373c07721091aee16f90028ad70124439456381ce14622adc0f51d6911ee1948c0319d9020e23d808282df005c9098df08107196c041816f0d7615ac2ad86e70cb619742b181d906360c2418885c70ea205dc83f85c90d12086465a87790db61bac5e34779a42e20623a8c0170cb619742ae85168dd707640e78c6e8ac7005c90985628ab7020c0b7865b0d7615ac2ad86e78a563d122adc0170cba196c2ad46bb802e076432e865b06120c5c14c92230ca2156e35d8bc30a2e153c2a585610ab6336a35dc50b248d15ae32890de8a7f07646378ce904ea30ea28cc1d90a3231ac5fe820b198911ee041831b062211ec29f854f03be31c407485c7049514fe04185c7010611ec0b7856b062e0c44168864b0a7e04ac74c854b00e60c6c07584b50946196412380e90d76172420c83c910b6240c42c839511dd1aee00b831b096a02a432e865b0056145c02585291e8914e629c8cbc8ad712ac25886bb21fa11e4099447b82de020c2558311062e12c42b5864b0d7614fc1678feb08f515ae0b78311062e0b4c2b586e58a9e077c687456b81d215aa36dc1c9192915ae25584b108fa05bc36d45638ac615aa36dc311062e0b3c62a831b062209146758c21196a325423782270ea11aee325882a8ae701842b946b183b231aa2a0d2030e4114660ec85410a3231fa2a0c207040a302a28cc20917ed05be00b816f0a9e077432d865d02ee145c29590771e8906b602086ba82df020c28c85c70a9a195425184b102de42cc83b845c82df19540ec831b06120c440f385c9048e08640b781ad17ca34643c783e110521ac20d6c1ad03b2000464f85411a2906b60ec81ad17962f1c5f085418452081c40e86b0835b071c0ec83e1035a328c63f82290a82018486a8572835b1ac40ec882910b2081c1148c6682df079c0e381d90cb232446608c6b19922f3c662854100c20f8401985770a3e436460e807d078a11a436d8e99199e1b940b781ad0c86181466589030a522f0a0d6c8ff0d6105be0b781ad114a2cc459786e70bfe1de2372c1e7179e01840e3865b05460b740d690df0dd6332c3b086e48db704fc62846b18ad22f0a349c207214114e66488cc1198a332429c8cb88ab307646488c6b03962f3a28cc0830b8e020c28c85590ab6079c18d8311048e005c25884ab08f2197432d86590ac215a4705851711ea240c47788590b5e1a4a2adc4b1095611e40ec831b06120c442e385c9048e08642ad86b1193e32b465383d5084211ac5c1455b896212ac23c855b198233241ea842117051ac635886db0f1e08a44f789f3076627d23c7c1d91906081c69046db83b207241278001191211ac1ea8ab88d63076435881c9190632242358229146d1ac64f489e5076627aa2acc1d906360c241888c77193615642e385c9048e342c10c8d07197a08a410381c913c515660ec8c77038e079c5ec8cbd006601842e48d070a3e081c81486db0e521ae42e38d0a8a33195425584b10d61020e67780830a321ffc0e381d9191a128c2588cd3039232c42a7907708c9020e00b80831a2214640e38cef0a5643a469987ff18920764646865d0cb612ac258847908d6156447a85170a9e32c40e58beb00960b5c09e8c628e77072466946b1905614fc162847a8a3314642acc0831046344229fc65b0cb2152c31a45198106344467786590a7e)) (q (ReplayFast.packedGroup 6 0x1ee4362802d06b6430c0b18bc90fa10dfe1bc802c86770264203802d06ba0d6c1af8345107e2544459886f11220aee12f91cd042b1b4468242019d4e1b0a04cc02d178602642c3835f06b60d74199837f0402179c44c84d923d24412100c37f0666225c100895681330d7c1ad835d01320d1415d8bc50676300c1bf82151132179c4ab437f9172179c43d433b8a22142c34585c10b950856199835d042a179c100c87503da080210ac48f112d08061a285e704be1c6c3df87a51269026626084c30a2a142c31b82010b22406404c87b1042a0dc45e087f48577177c15d83a31836105c257846502a61fca15dc5150a1618dc19982010b22026410a8897117221d412f81ed057508562f388990c0a21ea100c57b110507860f6905683b716942e5402d805a076c100816702c6009c00a8117042a0cec28185150bf6128c258801502ea008c6468cd3040a081c6088d2903c2119219dc027002a058c08b85030a2a17ec1c0853f04b7225c2498890842b05d40ed85030a2a00b410085fb17863214665817719520724400857101050806016821505da096c100833b10010806016825b03b6085417682e304020cee0bb817519621cec64642018cb205d4403881b10120cbc12f8353191a334c100820705770014815425b8702085601683090d120e0a0edc02d061205ec0ba81db05d20e0c328829883b700b4184817b02ea076c173921307060a6414b85c90bbe03f408980eb0a3231f43e341db805a12d418484a302ee05ec0ba802303b60e0c14c82970b92116c08982bb0676085420986db0a322fdc4178c7f080631ca0edc50b0a0615d401684ab0cb212c40bb851505b618dc12d853906fe21144ab88b90c22250c2b181db0ab1158e0bb8179049e21d412282470b86158a29cc17702ea333c64481c919590dfe016837f0cb222ec424817702f20074013833b049e21dc12385c7025e047c631437f8a2a1964285863702ee05d419d837f19620724646437f82ee05e40ba85c70b92091c1bf8c8318ce3224114860510a10dfe0bb81c9195a328c302820710490cee28585030aea05dc0ba8c6b0ab2334c85883e70b8e172429c425b85b6096c40b42bb82f605d414c82970bbe03f40898c7d0f89096e40485150cb2142c31b881b0c0a0e04699402d857600b40bc801d02f60dec12d431582ee05d43e742bb805a0c5415d83370a06145419d85fb17860dfa19dc56f0ada0cea1bfc37f1e910aee01682bb062915ee2f3891c8677005400e8096862b05e400e817b04b7096c18f42bb86fe00b419d80eb02ea0aec48c8dc5057705d410582091d5d0906120820b04123aaa120cdb9040e370a016c33b105a00b41bd9213181e0cdc1bd9213062a15ec0bb8179057609040738c27048a213c1278f148af7140c28a85fb02ee05d44008bc3143d0c561bd9213066e0c544008c2710410c5619b921302ee05e400e8027181e0aec12080e7184e09142bd887b109e04bc08f81a31cb10aee0bb81750416242a120c17702ea0904103890a848305dc0ba8dbd1a6e072c6d742219e56081c770402d905a0cec2818177002a05e400e851502f605d418f83830012088418a8167015600b45fe82e7057605d46688c8b1a62081c5e1402d828a005400e82ed05c60ba43e28801005a20244038331158207b41aa8240905b05e40bd837f063e0e040ba81770442484c0b3882d17fb205424988168fe7005401384c10746104c25787f28677000c19d8fb6943f33345fe8ee7039635e23b3ceb71e1a08146e4433b86760cdc00a801d1816071c1bd837f183a30ec07480eb012e0f341f483e7004e005408b8177188a05fc50f8e2f1bb638a471387671c6131160bb8175000237ac7508eb31d2636c47668eb098770cdc605837b06fe3074613c37b06760cdc0bb8175184e30e64858c319ae6072c7714c2782ee05d44858027002a045c0bb817f0392073c50f8d42983b05d40bb882102ce224460e8df5038e005400e80970ada124c44b4c1d82ea05dc0bc824f109e091412380e90b86360a605cc0b181e0cec19b85030a2a0dec1bf8c1d183f15bc2fd4c1d983a307c610d0cb13f5307e04a816710fe12444484c1d8f9a43d42b787f4981705dc0ba8c0b181f0cec3e28337100e0dec0b388151792133c36186cd1f121ecc80e8faf101215ec40b4c0b86f607a2602c17902f60ce49169227063d300e4a585e711212ff60e781c91add2f9600e802702611e8e0bb817b0f4515ee0bb801d004e05ec1ad857b17c92fee8df910c97cb05dc0bd8bfa97c30d4c6848d048ec731f43e84407880e05940b3868717c2041443e8bed064e22349258f890e3e2f9443e876319f621ea5f0c7cd0fa62fb41918bea880f05940b384070f9a1f4c1918be117da2fae62e87e697c30c8c33f84e9237231743fd871f23d61f9a203c16502ce009c00a8117080e2fac7a184bb0d863e245f0867f18fa239c2ef83591f1a49b446a4be197da2f8446a87630d5a2fc61ac88e697db12ec3cd4beb8696241a203c87d09763d0c3618f89249622342038f8c97d31c848dc4be58a1222625f0d21f113d2f7e013882d02f200740bd8bdf063e04bc08f83791cf12f7e00e8027025e047c62a4bd99d4e2f4e3618bc8979f1ecc353926293e7137c8e1482d803a009c4f9812f105a047c629482d804e27cc00a81451796) (q (ReplayFast.packedGroup 6 0x12d611085df06520d2c1b687cb0e410dfe267901c85d7088404c82eb0a06145416e82e50bf50bae01680990442177c25a8519065214e417587f506fe22e229fcfed06d914e611085030a2a307a28cc8e3104e1f4c17582e5066221f444f8bc9020a097c86744b58442177c04c802d0a06145432085fb05ba12d43e9909d113e1ea47c4901d09ae233225ac5df06520d2c1b687210f5612c492a87c68963177c84e437f9fda33ea1bcd01b12510aee5f1909f22e90aae412870110910a963e887010ff509063618bc084430aec2b78099005a0884422824102ca1fd4192834b02ee00740138175235246e43bb924f112e1c7c104820b04060b747488005025e22e41528e4484830d2c4a5816917aa161c2c8891d018e105c24883a311fd08861bc82ab02ca0aec110856f23721c843d581750926224441f8c03204e406412080c712290aae1bc833f05550de604c802d003a009c0b4837905ba04bc15d832918ba46e438f87211f121b141bf87d1115e123e7a1841381fa49c21bfd01d098e135c49484bb24e21fac07e91251e860f8c24a87d886f30aec1108027002a045c016816924e22fac938837f020a0de21bfcc5d11190de67a186c517d10aee2b78099005a005401388e30576236c0b2837905ba045c938837686f30074013812f11c6142c00e84bb06ee1fac26d91b122490dde24688d48577124c47142ab82f605d4089829e84f708c41158ee4844b05dc0bc83650b76091a110c323064a20820f0cbc90f9106ae3ef8bc911050266909802d013206ac04a88be835708842b7809903c2484c0e38177012a03ac07488ff0356094442c82490f4616ec4518701120506ae0bb81751dc63c2c6df90751bfe026c2e181ab1e1d08862b7809903c2484c0bb8175012a03ac074822110b2094477190751bfe08c42e18f0e844305dc0bc8515049214c42dd8fba83c3484c04a8828813315bc0168099092a211204cc1e104420c9408c9213003a03a40bb8179004e05ec098812f0a62026416885fd0c620d2c13d8495044a255a04cc363068a0c9404c825104f721dc26c89ea8133026424a895681330d1404c4221892a238a0f0d21301d6088424a817705aa05d40f04221a42603a407581790bfa08842988bc70c6212544ab8875044b19bc49a422182ea12540f0c8b9023e399472382051b51058635391b881333e2c85e40918de61422016c02d06b602440b0830105d22f7c04c416181320244016835d06b60d7c285801d004e145431b8161109221dc4ab8221025e05dc0f082e704f6206a110c24f10360b9c9098095092a240a0b0c515005a0d7c1ad850b0c6e0264048835d068a05dc00e802702c20b9c097822109b2089440188170c0a047c7308227045245aa112c17702ea0894302811f1ca607247304225908a093c43a422182ee0894110860510ea09ee0d1811f1cad089640b86050443047c73741e19e2639941558ee282c305d40168301012205ec14b80fd0532177c04c8345022613640b08c7d0fe905863028f250cd10266048802d06b60c040bd8175104a026440482e705320a5c07e85df02261d8a04cc35b06ba2144180817b02ea093c04c82e90532194478a4099860205ec0ba809906ea0a6204cc35b117214541af850b0c6e0d74428824f038e22ec0bb801d004e05d41bc8df51e2a3cb43019077025e22bc1f3847e812300b41ae835b0a0614540ba8099012205842fd81e1104a21ec4288809049e05fc75541e1812200b41ae835f03c2226415d884883c3140c28a81610bf600b41af835b0a1618dc048809906ba05d40f0881d109e21d4401817f0c0a3b7a0f0c5030a2a17ec1108801102e201c26c833303c108860bb81a31dce3c0c1278605108905860488099005a0d741af834502c208844248821103a2004197825f09b2068c330827b0f521ed400282250cd508860b08091005a0d741af822111320aee43b837f10350886199816101220264016835d0442213c401825f02fe3f0c92a422182c208840d1824f04f705dc3448ee88443058404882bb100d05860488099005a0d741ad8175104a21ec4288809049e05fc75786511d5502462b7802d06b60d74048885106be22ec41280990a0614542fd816106ee05840ba85c91d723c441038f4082c30ccc0bb81751e563c1411082291f72197a048c099005a0d741ad835f0a16140c28a856f0c6e17ec13d809110ea18147a383771eed024613d84d90a0614542b785fb0826026401683450122225c422825f239a1b44387811f055a089c0b040918a2a0d7c1ad850b0ade18dc0bb86051eee171c048427b813200b41ae835f068a22644248877065e097c0f687030e1609ec08281630ff5104e04c802d06b60d7c2b7850b0a06145431b85fb1e5205dc773801d004e0aac0978e6c857700b41a282ba86ff05dc0ba824f034605fc748433b82fe093c7574099867600b41ae835b06be0d1426780991132212445d8877065e07b412f86a10da2407204cc37f005a02641ad835d10a20074013812f023e0dd473c40998676133c1bf80990c8200b41ad834502d6007401384130cd245d42e7853d0b52123c2f4812f09621f043ac8489245512c60bb84b11dd20aac73844b182ee08a408f8e628947169412b822b045237f2247c33b013215b4248887e882700b41ad87bd0dae104c682887a8827) (ReplayFast.packedGroup 6 0x203c1288803044a206c12290ab0fa5203e3e2880b108e20541a58845100221242c8880f0b0e133c194836f0e3e3e240af80d3002a007406380ed109f316c04b484986962114400817723a625543d482511f121ed440182bb044a206a423c7c5101600a40b447c582f205d401686bd067202ac10c858702c632bc3e24845865205d40ff816112aa0dbc2c38721245a46fc1a087c48d7b05e40ba86bd005920fe2c888c4901305940144679861e12b433c47d386c2202229cc5390fa520e641387d301622312417c3490bce3e9a412c7b51f121364412815c905b097c350441386ca104a414cf890f6a42f4412d1410f2515660bb8175121615646184821913a201a40ec6890b99205e19490aa8ccb1eac3324807898620347c6479b8d0e1e6a032c19111850036032809b00191fee13491768feb0ff48198a9c83ab1d5410381d48fe717dc32b47ef8952129c8118cf921311e161f6849a8b270a34763451f809237ba0c1c4010a3e060c3c285928fd7051c3ff925e8fcf086c3f1cdb3082d1f7e8dc83270e3e1c847c486c51efa1f6609e814e8beb0b7c2fa421183b208423e8c1d91bb11ae603086b88f9f05ec47a47cd8672435a297c3650a5d0f4e1ad83d28f9712ec3f5455b809a156a3e4c2df19ed1f1e29292828c8f14a4323472b861a1caa3e1c1d91d7915ae296856a8f830c24444478389821e0a3dfc2fb22851ede19f8efe8beb0d842fa47a3861648c2391c3230e4509fe0ec827e8f0f0b7c435428783b20a1a3b1c2e30f6d1cae18d88728e07137c4f186768cbf09ac2ee457ba2361c7a1cbc35f0d024622155c44b08bd0a960f98bf48357032466a4161855606ac0b041e18946385c1138f0083570ce40bc8175042e03140d58339245a161c001839702f205d410b80ab195e078415285c912590a9615287f4872f05e40bd865906be0c7a0f0c33905d22f2a0d5c17902ea0ce410b80ab245a161c65787cd065e198c3d48f8903561fd40b3857a83570ce43448407234e1fbc1bf87d082c30aac0f0922d068206ac0ba821b015648b41a087d315821b343d981791f0203240b08fc511c642742ef86c90e92231420388db002a009c08b8463072e1cac46641e18cbe0aac381858702f205d400f85390ec632bc4fd80ab0f62085c1b8833d03c205823b1c17502f2007c1a485390b0e1dda381c58705561c0c0558caf018a1f4a381c587055605e40ba821706820cf43e98c2110f9197e38182ab02ee05e40ba87630672197c252476382ea05e400f87d302ee05d48df87b90da20aec11288e68e7705e40ba8ac1179202ac7d1887c8e070aac0bc8175003e1c0c29c471ba37e1c82381c32702ea46fc5f446f386ca0c7a32fc0e7042d007e1a0801e855700b441380991002094c155881c8ac7158c8dc424582ee05e412242ab805a209c112834b109205dc0bc865f108a0aac1b08245848e09142d288f88cbf359441c84d902ee05ec19490ab13d6209408c862506f118265f1822b22e915660bb817509f3242c0e481cf1ad1123e602802c890b05dc0ba80eb1be9106e14782f08827137433c437986c20b620b0c16110f9096e2f485e309f106ae014848682c300a429c889104b6104c0b0876d0ede3e2436287ab1efe33b407e85df06f1058620d81ab0bbe0584676441b802a009c08b41ab88260c9c0d5841b02a106ae20981ab08371b0c7c4837986f212244464379888e3e34312849d126211f20d5c32702c206ac4fd416182c21eca0d5c489111a454c26083790355104e43d8347064e14fc67d8777249e177c390858701561b147bf80fd0826220c260841b074624dc43f84851119104e1938175076a2fec41043798802481212dc25b005314e401482cf864e0a761a5836d0a7e1c842ef86c5091d087e2ef8412805314e401486db064e31748dc88670e3e3e241bc4161864e05820e9c67f108d05ae14c8ce7052d00a601484070a1605dc00e80270a2a05ec0b5863f05be2f2c1808131059d05ae29c832718ba00a4203816b0a720c9c45790ab128d05ae0bb82df053900a629c832702d600a40e9834d043e1f0c4a184d1124214243bb853f0e3e146c3da866b229615dc306860918250a765f282d4843f074c1a685150a1618d4193817702f605d41b9853f1276177c2f380fd111a0a7c18091de83a7255c0bc817503a6212414e86c50f562b044fd8fc50156161c10f8898853b0c9c5f441d3864e2fa40ba86c50f563d0c5608bc113f642747e280fd0156082410589230bbe226414e82f913d20b74392890310361bc404481d2805314e42ac8947117600a438f8f8917e515661a685090e3e1ed42ac912d115e442c494455992861e1c45c4539865215643fa85390ff60d3432f8cf50fcd197e29c87fb069a197c19484db088e0db442e871e85d7137417545399aca1f9c32f84dd0652111c29c91b90e3e3e241a589eb203a04643e8863108f91b6e26e91848cbf15643fa857b89261fba2acc4870d0e156425e857b0ff61374276457b8af61f241ca87e28ab3101c194817902ea1f7c2ac87fb0af61f243cc901923a61f1c2c38f808af705dc09a85638e3e3e243da82ba8ab30d2c0bb893f0fa2047c4f5853989ae1f8a10fc33d043d14663438752896b0ca47df8fc485d71a0c3a942218d8a2f2204cc0990442194c1758165005a12d4471849311b5)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x130c7c647978b0e1ba23a6c16311c91bae46e834b06520e341c5836d0e3e1d1426b892e8863137c1e28389071619f48be86eb125e21c42d284d701b6147c3a684308f0f406412887a68eaf068c15944ab82c623721e2c787078a059c46b84ab091623023a4d1750c7f10945f1463b87e200a231bce231e850f161e284ab0c6e05943ed834b091a0c9c1b688f70e42087e3d586c51e86087c84e4637892a0f12202c4db21010f1620283c5123e1e5c1758958878b12ec31b863f0d790f0e1e183c509f6003c1d744ad875e1f2a202c863080910b626984ac880b12ac1c3838d07161e5c4828939069618fc0b28433085a1e143ab87fd10f21b343a48bc117922b04202863b10951e5e26c86bc8e070e341c584d90e8910b606d842c8c7702ac655889a8a2b1c8428444a1874614542ef8bef094217ee2c38c372045145e2ef86630b0e2fba216c3890716135c216815e895b048439644ab8f0e12ac38184bb09da13744a48121098e1cb41a5863a89571e1c3cb811f024222c426c8703097613b4495851710d217ec25684ab071a0e2c19a87450d862f243f7888f121e1b2c5e0883a8f2f13641ac872c8f0f1c0c5f6472d871a0e2c24d86d902b91c0e341863f02ce1a0c381872d02ca1ff419484e918ba1fa43b2c44710ba1cee38f81348e5b1c0c0b287d48e070e341c583350e8a1c5c361871f0f521b447a18bc90cc2407407e85df0e061cb409091b924e2235a396d0bd02ba0d2c474470381fa04f485e889b188222f2373c38d07161d1438b87a90f7233b432187928d7b0ca41c6838b004b1d14012463f89ae136449c463b82ce23a231bc4dd0cfe13b22fdc1650fd1145e1c585fb09ae145a2fdc6d1203517d619b90468aaf155c373420f841e0a1a2dec49316d5013e0f9830304d208647da804f004d164e7c487b50c1115660f988110cfa0f1c073861b0c2a05e410e45398672469228fc38b0a2f0e3438b414d9f36053228ac4c118fa427407e87b11a4a4372289c36105c2460a288c59f1f91142e3bc86768a0707e4054448f8d0203ca242c5cf0c8636b20ebc1d70a3d005600a882088e700544034457802a1faa220c0150e05101e00a8456877b00544f1439f802a21321bbc0150a2502de00a80b686eb00542204017802a005a18ac01511490afe00a889c853f005444a4275802a17d2122c0150b79089600a8786835b005442d419b802a0e7a0bcc01510ad05de00a882a82eb00544114161802a207a093c0151031026600a880c805b00543ff402b802a1d92014c0150a2d009e00a802a804708440cd401d80ae164a00ac275004605a400a8099038e09d4013865505ee0cfc01380150caa02640e3817904ea0bdc00e8023028a049a011c02704ea1a0c3e98165002a009c04c81c70d06142c2e4817502f209d432a82f71f02140c2ba802d0052200c0118f6f051e05ea093d0870d1900b600e8275035a049c1b08225048a239a00ec01504ea02640e382f50caa009a00ac0270b8e0a7c0168177013205d40b081c7002a00742ac8ea11dc63c4c04b83e907ce0f347838f091bda01bc8459090853f05dc04c824901d215620b0c0270a16145432585c702c2089483f83610c6d058614f802d82c2049c0ff802c853f02640e3855902ea142c281857507ce0fa41e680270b8e17247508f0d1e163c3c7838f0908421fd2093c1ad024d09d6013802d06721724916417b98be12bc84c40d1839e35c201ec1cd1acd009e013802d03fe1af404c81610909009e01e8027013205dc0ba8ebb03923bca013c0d104ea009c46d856d092222fa013c17b044a00f413a80d1080e0b7c0b28539113e239c1a984070a160074013851502ea04bc08f84d91a0a49bc36880fd0d8a1cec56085f724e2209c10288d50c7e434a13ac03d035b06b404c417b807a02640bd81ad84aa05820bdc03d024f026442a824f02c1034601e80d10132058412a824f044a2152068c03d0132058412a824f11ce215404c81c705ea0d84122403d8132071c285850302ee05e40ba803d024e3c5406882f705ea0a246688cd31bea0afc140857507ce0af423f4127807a02640e3850b0a0605dc0bc801d004e14540ba83cb1e2a034417b82f502620a3c14482a319a23abc7748df51e3e0c54738863b0a8e15d48588f2d079a3c6c23981ac81a300f404c81c702ee00740ba856d0e2637d2011c5110a06005401185a301a220e4413883f1b8100f604c81c702ee005400e81751c5a3abc78a8df5007a049c32086530c9e0c5479682750a46173c2f587970e6a025c1e683e921063c6a093c09902ee05d46fa8f151dd23abc0e3850b0a060074013857521620f341f38f1b1e3e37b403785470e5a40b409383bb212239c423490bb1e5902663e2809902f60ce491685c902f61f1435e880b02ee05d4669848f06ea0ef20bdc17b02d21f1404c817902ea007a0bdc1670a0614540bd84070bf6202c404887d1002059400a80270a72045c0828e2a82f705ec3e28099067a05d41bb829f0bbe05e47c0880f05ce3e940558587003e390c29c43778f8a02640ba81791f02167c40782dd05ce15bc2818015083620242b888e3075e1f2c1bb480f8f8a05e404c8fa502ee05d41de480b8f8a02640ff81609007239c4718ff911a9200647185e710f91f4e1a58bf08f8b211c0b287c510160ca41a588451002) (ReplayFast.packedGroup 6 0x2ba487b85a1208222f607680c502d122e626784e70eda3e2480e88ba90070cf48df88b9100522ee80d8b1c9173062417a48b593c22a341da8ba89167298c4dc83b516c922c67098efd044e3c8a457c56d171122ae19e880291530ed44c1485194fe0ed44e941918f5627ec2c391bf005a0cf40c88850914b1c143ad48a3936e3f144c7478786521e1a027c1f3009d12de25b8fe890071eac40148a18092011c2808d16913f3c5477981cd1b09200e8938802913b18ac8db483d9fee20f410c489b8b66225212bc4c10756117a0f0c1e104ad226624884931579225e24989e0885f132c217489586be1102449d01d1545013e0dc804f03520c7a137d01d166109ae5948b870e022e220c5c013031609ba027c26b0376013a448c287042d1d1e32c8746911f149c88a488d89be3392444c07300ee449232fc44d0cbd1fee09587fa8cbf18ac32f4885909611820e2c4df038a3f648f84883a2620872227c4b3089d21fe87e84788dc7051c37144a389461e3243ec21d0a66085a43dc1b9025a119a227c44d089e3284014487989262de243bc4df22f921d62e588738aba05e22c2c5c90aba161241fc5f9107d21c6223847901024202437c493175121ae2b6867290d33dbc673909a8713137c1c44673888e137c30e89f30cfa19cc7ce847890cf3e2439d485b828e4112379c65903e61bca42ccd811dde07347854857899e47fa2bfc57f23892156096812b004d21463c7821c909b094c17c426f84de141c85a484b893e3b022c2c5850051168613182d88b3316842cc80288f5b18cc31587ac850707641414849869a0d5c92d48479cf204fc6c248459b663b1c22e48419d1204fc6cd483f875649d241dc44d0bb920e60d182ac8a1f44d48bc850e905716ec61e4827877e0faa068c0d11d3d208e5e48b10835b06b41e34821833616dc247481f82ee172a1bcc1bb06f1206e16e86389033066c9334815823e2cd2407c32706462652134c269004d10b6225842c856717f415945d986c24582006c00d13090b1e16385d9212d20367c4880ba0362d9a404c68522f91a6634c875a900f139c7e7901890071b147c24801930a26940d189628fff135484447fd869a0d1c5a447f78a3617ae2f587950eb11fd632d90068fe3173c309c6130ec31d843ac400d93b61e944e74007800e003212dc00704b51a6e003869a8eb7001c3ad4759800e1d62348c0070d211a6600386988fdf3e2424d47eb95a6406c5d647e98aba30b229cc339070d14460a1835d0672167c0f985110a7244c23edc59f019e32923eac59f18b51e9e0678cd48e632a141da8ba08e5b124c5d647238d1220d228bc5170cc11c667e289948e07098c3c5463785b618da375c4d717551b9e2b68b7c809f05e402746a3899a10d41f6901b01b616bc35146d9a3ce40720b5c33d0312098c0b546cb8b5e4222352c34d064a1e9412886a48d7b40647e787e08c7f0d2c1288f8b203518de19b82630c431e2c1c5451f84c60b747c744b183e60d843658d0d18561f040dd817889371b0c3d4888713f510b60859098871b0c0465f438b8da21ee43c990bd0bfa04641c943878d12469a012c6c30eda1ea45608cfd09cd001e003838b071a0e1c26787190f6210b42588024885b0e1c26780fd085900960038335000e0e2c1c68387099e1c643d89127000e0e1c267838b071a126c3668151015648f438c87b1200a27ec0038387099e0e2c1c6849b0d9a054428f876f09ce100401288c70c420d444548c4117922212310c007070e133c1c5838d09361b340a7813d0e5900961c5838d070e133c01244f58bee3dba1fac565224200a21e2c6210c2e00a21c3c3c50dd60f141c38953000e0e341c5892f09aa13d448b83f509361b0c36c901b1a0a2f245e08871116a224c42082db030d13d61e2838712a624bc26a8007071a0e2c27a80fd020a224c19b83f509361b0c36c8ac117c6406c68280ab01a621c445a8511229a0b6c131905b01d913d61e2838712a624bc26a842d800e0e341c5863687eb0f141c3870312a50e26318852e870f0f1449783c5070e23740038335071a0e2c26b8024870f0f141c6838b070e25341cb8681127a134c38b86d1125e2fcc80d88b522ae21c21c3c3c50faa0f1426f892f07121b641c3438987160e3426b849a870f0f14342917d125e406c43840078c7e0f14216894d0faa18fc1e286e712a6137c3f881450986196422384b9000e18c48c6892f0232135c35e88dd06960ca44f540078d7a18fc1e288b50fe2237400387a70bbe11ea003c3c50c7e2374216894d116a047c24a88fb0dce254c26f87f1028a130c32c844709720e1c00384f507120444089889305e20fd404c83bf08f244942fe807300fe005c3918d7f1dda3814113873087eb137c00c83f51fca420473983a707791f56246893c8dcf18fc1e2842d129a1af446e84d90dcd1af61e2863f02c61fc2255c341115510b61e2863f0fe212ac1a583c50c7e10b435e84d912a510c60fb81f521a110b61e28431085a24f23a6cbcf23a518fe31f84930fee12442b687da8c7f18fc3a647d386522ffc676474d871a0e2c26787450e3e04d4267851f0da2133c0b188e90926122480e874d11ae22843e2c67d204118fe266838d071618fc7cc84e68c7f058c3e284cd071a0e2c1ac8717119e1ee4368863f0cd51f1626686bc8f4f)) (q (ReplayFast.packedGroup 6 0x14e426788b50eda1f84412c491104922d67c491ad203a26aa419c39711520ed43448143072e133c45a87e1092220ca45ac76d0ede3e24362901d179229344588a3c91530ce429c8fbd0da21dbc2679117203a1f845a14841815e2104404c4df10112106249884090a3047408d853d0f4921060578841116a22a442848afa35a43e2454c4cd086a1f84403876d0ede25dc7c486c50fb30cd43ec90bc9083133c19c835d10821f844e99117176921060f9876d0ede3ef48d689e0846b0d3c0d18234841b2f04058820c890b0d6c312848489cb279c838845e890b0b8c8ad838688570b8c169426b979215b457941c585c6469c3128657064231ea057c1c5015e139445d40af815e07141358841072e2e7421584370909210613580af038a085443784df0d2a2104217426b838a09ac1ca8893892215b45bd4841885610dc2b3922489cb12442b68ab4890b15b45c0442b899e0d5442b84e701b61db45ce8f890d0a4074215426b872a08562498b9a838b08540e28435015e09ac0b188a884d712140578215038a10d421c889303fe058c1354485815e08540e28435087212141da856d02c626f210ac4e5038a02bc10a8435159e0e5c4204215815e13940e28435087228d44578163042922be21a884189262b32272c1c5015e139442084350872224e1cb88ae908302bc0e284e502c602bc0e2843508720854419c56d14cd085629c856d137a2ca46da8214904b15b44de47618d0a4082272c48502c6124c272843513a636d43688bb50d0a40748108b40890b058c249843513a60d5c26684351b6a1ee436886690cd642f480e8b41126617f429e85a9023204f41c98c7d161617a42e787610909128e249897684d7124c42841c584d602bc2b681c5099e139c3b68f89094620cc3429021104920ce2498ada8947071426784e70eda1ed47c490bd0f2604642fe847f0946209626784931125128e3b68f89217a046425183e71081128e1ac8381104a15c441941c5899e139c3b68f8906aa406c42b80d3094615b4223884b0d0a40840e2484b89262ed2251c4cf09ce1db42c988c107023c2a135c0af04d6128c42548cb89222afa425c397099e139c3b6876f1f121eac4259019203a28ec29c8aa49097133c273876f0eda3e2434483590a8642f42fe81191162212c29f81631a0a25f2458c35b05c6469c1818cbe894702bc251826a84df133c248826e89470e5c344835510ae036c2518491171109ae05788cb11322354223835510ae034c06d826b038b0d7c0e288b091ab408491f84a3899a0d5c2a184e710ae17f43b680d31f12128c85e88cf9fd648a2466c59d1849232e05786851196226491f83570f1a16bc135c49104d5232e0578685113248fc26683570a86139c2fe876d1f120d5c85e811908fe3fac1c088248a672ed47e28b0c84f714cc13d8e01045237ea2c1c58307ed231e2aa8c70918b045401348c3a0362752460c35713ca3db4791822904563bf470985711a45160e2c1831e9137132c3f045339e423be41138e108317003c0c540238a66008a217c68511350a4621a842e85070a4414148218a0a20822fac35b0be919ce0f98530873f0d841cf453f866a24da188c31113e90e9e193853e86ef0d2c4f542f9867a0dda057c2f9074e02bc2488b7a815f0be405783a7086e2ad446083950ce62e02460c2f9074e02bc21b922485f30be40578439074e10d455b88c10f0e299c3398b890f32474c67687df0b0e177c4de8447018a130c884821a918302bc21c83a7086a124c5c343a7874e2304249856d173523061d382f90ada1d1c45dc493158d1d1e433901a874f15b405782f9086a138c45d87470d1a0ca445d843509262b345da87870f3229fc8e98cfd018a161c1fe80cb181a373c10d83a70ae206723a3c1450696124c566878714fe03141a08447098630343a38b0b076244643a648bb886a124c4e987df86521f7a45cc3272111214e1b68db50e410be605782f90fe31fc45ae843716a11fc621c843516a50be6057856d05f1184e082926e85f30be41c8c49316c50be621a85bc832316242c687f0815f0e4417c819108d22acc2678aa910a60d643c6854309ce14f43b6876f1f121b143d5901d02ba047408d8807145e02bc32087a512fe40e4547832f0cc619842c486128f4b42742e780ac815f214c5598ab10bfe3f1454780ad1a5a25fa056cac113f602bc05685890b1a1a6217cc7a511721334273876d0eea1a9c17c48b98f4a23040c884cf2402139c06d87750d4e21342b78a248f4b133c460864108d2139c3b6876f1f121ed43d588b906ae1e342a187a50b5216b480e88bb11962d74574832f0cc61984309c58d0bc6184a45dc8c11172133c273876d1f1242f408c901d06ae150c2fe87b50f4a1dbc45d82df04c643dc180878b207226c217cc59305f123061c88191099e139c3b688b90b26138c3468f229173064426784e70eda3e2480d8b6c8ff71fec05b442ba0422cca0c8c1910723133c1c884e6876307d40fb83f68323137c45c8aa9099e139c403876d0ede28bc7c4874b0f56407454c902119ca18c42d2867d15562ac41f68fc50e8a10ac54784430762120c096812b032200b4606897e917f406452748b989be138c26784e70eda1dbc7c487ab11724084672863106c60d5480d885702ba2d7406981192032296c33e8b6b1f8a) (ReplayFast.packedGroup 6 0x40747c48024808702bc021822501a909161da8a86844b124c2448730808702bc02180d5891202b624989d8808702bc2678043092612245dd4043892602b41ac848915a62dc44a082251afa009419a87b90da20e2c3c99175217a057c58888230a7a16a408d811d01aa08bc09f813d0d921b340028c7d0f6609cc12d8cfd00861a6a056c3590912139c2a1878d0eda1dbc2fe853d1f121b143d590bd1792046408d811d044a17fc056839311a61e92112c6c510462dc410ac2db115502b644580ac838b1c7c24d903e816f089418e82f8815f0aa410a80af016e187461e84df088e130c122846108f211740888a3e816f09d405b81c506960ca4141834b16760f962678c228507071405782a906520db438f87b5247217f42b7853284eb02bc10a82a907ca043e3128361028a0cfc16f839f04c6312c3a5887b209a00a409582750a6e043c013829903f20a0a1f2c2a90c4a02dc2c581c5065202bc10a862114f22c14267844709860ddc248813f027a04645c087d3108611fc2ef84e5143a117412a817f07ca356a310c7fb0e75183e0fc83050986055c46080e10131162e0578215038a07cc0628341043a147e2c381b2855302dc0e282a90652124c59c84cf07230d2c61142a9842a02dc05780cb071221bc3d18493038a0d3410a80b7015e1fec38f91ab207e2c0c12a851f1435071605780b7038a0e4410a858b1636047c15486be8b1720ac5b284cf0ff61db42c54391838a02dc1c8458f8eb61c148cb458b89ce0aa62b687f084d70c94193896e837b06f45ea4215a11e07160b180af101202dc0e282150b1e15b45c084371739071605782150b1e07140a1835d016e224c21b826b0ada26ea135c3350b160aa4361826a8b1715b459341c5842a1a2445887a90389085605b8215015e202443742158b1e02bc05b862106ba1d3c10a871704e21e5c24983331236272c59c82a9023e1ea483589fb24aa183c305851b0b1617aa3cbca770e0229423a7c493222e272a310c74f066e098c16d84930c42272a3a7c717042b1b0c7c487b517c645d421282148e2f124c38b458f82c6163c05780b70d12050c4048797139a2c14267874e8f2f1334273876d0ede3e2436288b1203a2b7c5e489a08b1f02dc05788090b1e21ba38bc9cb17922c0a2c7c4cd09ce1db47c4858f203a124c59c458f899a139c3b787ab0eda1ed47c4835d0ff211a43cb821506b246b485e8be322ea1e4c0f5811b0b56169c21387170ba60ccc33180050b1e05cc45247f9899a0d740f984e7235a1db23d1c49314ed1e5e3b787ab0eda29dc7e2911b05b6290a221c4430e8909a62bf826907ed042e088810b118116f62b2872a8a671ed47c490bd0576046466142918b96149c2d14211868207cc062887c803f07cc00f40cb86c205141a081f3018a007c7da84bf01960842134c1fb048d076e088810b8216065606f80e1004d032e06580df01c209a205bc8bb032a02bc05b81db0522133c29984910fc20d2c2678329184615b459445339056133c3b6876f1f121eac80e85332032474c3cb8a588a671db47c4834b0eea1a9c93184cf203a40e4570843524d50a461a584cf0c4a0a443f08533105640e4586874d0b0e16443748a80809f07640274533869640e43fd85bd0e3e1ea4931901914890a461a584cf0eda1dd47c486a71efa057c931811901a61d2c25f81372371076e26781db0fc214cc14887a30b0e16443748a5a8f4740e458e8ae9203a0cbc643453390562db2148c5bd0ff6296c3d4901883b7133c3b6876f1f121eac80e81db117e1ba42c38663065e40e456e41db8ede1eac3b6882b028a076c11282df2236406453141db8ede1eac41581db15e240641978a630f2e198a0edc7fb0ed902de148834b099e22ec0ca80af03b60e2405b87e1092614cc5a040b78b760d2c267876d0eea3e24353901d1efa057c931811901a6452405b824883b70a4426788bb015e1fe40ed88410eda3e2480e8493169d076e0ca829109c61a342678329036606f6844858703b506ce1a58bd4816f20146068265016e06cc0de82f50f4641ca402c49315c91fe61a584cf0ff221043b6876f1f121eac0af80d3097e124c80c8a8c897f0d840a2834103e6031437487f510fa12fa3fcc34b099e1fec38f876d0f52498c3f084930b7a0d2c402851f14461fe453f4805a032292a2dec145068207cc37491b50962201400f4291899e22ec0ca80af0522137c29783890c4e18b42de876d0ede3e243d5901d117e21e60bc86e885230654148887891830d84124919303720262376c6ed0506007a148c0af099e22ec0ca85bd0eda1dbc7c487ab203a1fec14888be8b7b133c2de47fb86c2130c7c487b5235a0aec18281f9037202643fd8156852302bc0f9801f0dd203141a084cf181a201414888c10b7b1f842de48c18eda1dbc7c487ab203a2c8c7e28adc91770654847474b85be3b0a17cc2df05f114ce1948c228523133c1c491b5236619cc42085a501a61db43b7874b0f560a44299419582c60652425c76d0ede3e24362901d17922f0451e48418fc2212a012c335004920ce08f83510c25065642080af072e20cc45a8689072e133c45d87e1092227541ae88c112e2268c80c833303292306344839705c60e1c0e2856d06061ea465f89c491771db43b78f890f56407480c8969116225e245ac35d03e6))) (q (q (ReplayFast.packedGroup 6 0x218420b469186ae45ea310ca0104be2812308c3590252184482a90528c372b2c0d18a208bff3f1c8b845e39cb63a822edc1211db1175e26b83908b27122c2468b908b1f105c20c83ad07e6009a2c6c4d92329162e26986ea8b13036c507457ba17e0b620b9c57b06d905c60b88173000915662dd83c70c3630b22aac1331ce10bfe17f901a88871364221885c8a8712ec23045418bb604d2258c33d096114ce19a890083eb20240fa45018b261c7a272c00f01c513267998dcb07fe3cfa21cc32f10590e9e2f383a6886b046420242fd85fa17f44a78238880f13ec203440985820992203c5b7080d0fee057802509120fea021c6850b76010a1fdc49307f62e821fec56b04350aa601280af08120ff41548025015e10d421c8025015e12241a684cd0652308c2288b34887302bc0128489069a13344868aff065246ac3a6908906ee1c7c3938577092204f47c487b50e3a1f4c0af923909ce17a42f1853d084a1a4487844358912124c5d0440989122e8a1fec2a9004a02bc244816316bd0aa61548025015e1f7c24489c687f7124437342c785be1c0a154c489015e133c0128ba3138e2d7c057802509262e8434482a915fe24b419b82e9106a2cd41858c7506fd0aa61ac8bc9020a1b0c93788b1102909d6833893f118e1f22106c3350b2207b410641b786723f420dac25f0489010e408876b0fb900960128043015e04d4393871d113612240c5c4910ada2e0a012c0af004a122426784930d7a2eb2012c025015e495a012c48904ea010c01280af03161c9c38e81b683170d040a2865905520fec0f98365003e084406582730de616ec89982471022062c0ce85d7058e06d406f802704da21e21fdc49315a50aa61a4884d24c6124c1548a29011a2c421fac5b7005109d62648042844b19f42dd856f193232da0c8ce89070239da021c043032202bc2448224808712240218191004a02bc0b188ad099e09d43f0876d0ede3e243d5901d2032294a1f2c3cd182d010e24481910086058c057822594ba133c112404389c605a40c88025015e122402142838ec6187c64c85550b660fd2021c4cf00860a0c44d827485071db44258f8906fe269213aca7b076a273a021c68506be010c17187e50c3e0c0c1e38282808706dc3b787ab008506de44d872c832306dc6968190848b0d3c41c4191832206dc122908e84e719641b28c8103e60cf4408913301be115c0168f69114d09160b18489004a02bc1af8723099e124c13989d8836f064405781b7091209120dbc1b7004a02bc0fac1f306720d7c32c85bb0d0a3a2c33c86750ab20b1c37941b7832202bc2448163099e06dc3f08b3d160e273c564834f023e184a0dbc76d0ede3e2436281f504e906460c88d2d211e06444568024832306dc0658190836f0094057819102c6122455684cf036e20343b64191804a02bc0c842f98cfa404a0c8c4890322133c0dbc7e10e5a2d9c19c87e483231dbc36281b706721f94249819083eb406c4e78bc9160d06de4d98bc915d5064641189d881ab0d2c93140258322035401280af03ea06dc2448a87064a1ff41f28b4883eb064406a80af03ea12242498451177507d6057802501aa064424481b7150e2c4c1a5854124c506de24480c5099e0d2c17c8c0d1625023606282dd03123e9428081f5062a02340db914485f3498c393871d0fc22eba0c8c0d5004a02bc24487df13b5035624480d482a30c4c182829a81ab054401280af099a1f5c39087270f561c743f080d482a3054401280af091213343eb87210e4e1c742738d2d092606442488db505f10aa661f8b470ade280a0c8cdb513b1054601280af0912064421a82a9160e064421c8151099a0c8c8d590890e4216943d583fb203215b453443fb869a0314191874d19fa161c1fe85cb043619542b78db31b8d0aa61b384e30d1a0aa418ec49316210aa61a684cd064642242d284090e990646266923b09ce48cc29e876f0eea1eac35391ab11160ca42498c3f0cc60644330415189260aa40a88439063a203c0a8834d10a6265218ec34d120e0be62b689be85532c4449089d882a3203c266923b09ce48cc3b787750a7a1b143d586a7235626544458f7f02a227ec84e80ff07f616242c685cf0b1d09d680e8a9e81ab406453d4025815e009406a848902c646440b1827514ba058c112c225100d09d60658245963e047c35f8225886a2d9a06ac0af01aa0aa42448aad0d462d9a06ac1630049010e80c8a851f8a291a012c0af0086035401282f9015e122445a84e4804b08940128489076a2972012c48923222dcc0128f891966341458f42259152122412284cf0286089442584e708720c72112c4cf04ea1f841da8a7a81ab02bc06a804309c605a424480af044a124c39842258672133c11287e10e5908967de876e808702bc021822489cb276c4e78973099a1af217cc4891365089624489db130a1a8c4e74043815e089402142a989122dca112c4cf05520be424484cf044a2d2217cc48916e614e412242a989120aa424882f909ce0c766da86d1203a15b459542f98ede1b143b68f890fb10aa6271827509ce05a41ad838705c60c0c6da87b9050617f43c9428385a60b442b7855d18e109d63b6876f0d8a2f245e0827514ba2bac16f88aa84eb1a24458400d8f6a0032021c0af01aa02bc02184cf09261224139cb47044b) (ReplayFast.packedGroup 6 0x2b60b180ad072e20840c3868506be133c1fd84890506214c40685f30ade43bc30a8d13091e169405784f5148e2c1c41689fe815f02bc4c289730676258a057c2f9015e28dc47e8a9e815b061c34280ad10ee0364244831c81b31a142dd917d098e0f1c2fe887707f612242e5859b0b2a06b436c8493168d02b605683fb09121a1418e902122e611d4217850f05e6159c2cd85b1113e14ac93b40ad8d0a0fec06c848906be133c3ba80ad2042137c23a86770c1217f436c84068eeb0fec24486850eea40848b98475085e143c17985670b3614ac20b80eb113e48423bac4930eea1faa403c56f04e91c5638a85ed1edd142e039813088eb45cc2b4842e881b220429385ca81df03a4077425784ae38942f68806815f0be4057883314a50be64198a02815f07b40bf824f1d22068c61a8b3c804b00940578b5f101a297417c89b317921b0c7c4880a85f32ab4063835510161b448e6825f05f22c7a0d5c30324a1036619c80d9223e03242cf81ab081a07dc65283830a1611d22f9c1270be51db61aa876c8be717cc2e5487d824e172a424c1271949101e4be89690676257217cc67d19320be430f84070b66329415f8e95024d1fbe8da886e8ba72124559834f164911163f78b6a81b315c43ec4007800e109c06c80d70e8a1a6c23885d3088911d62a4847490f7498c7c98fc490df167c0d58609019239422c7c4c10b1d216e1b091808427135c10945858aca1612022c045217108ce1a782328c131f64877458d818218222c5c4cf0b191416267858a880f1414203482189f6208242bc4f5152912de13884b6815f09c405745858b8e1612188c30906211e4618291ac8b6327e427a883913f901ee03d84a286570cac0bf915e8af3406488d87a887df15e42d883ef0f2110f61a58325207e10f43a4871e90a719f42dd83c70c2a208a426c6c30d8a1d249224805900a2a9a425cab316b620e45b647499f121ed43a4443796b610dc5b6484382320dda420c98b13aa271441cc35501b610dc42b480b90162ab240cc5bb0cfa1bb429388188fe30d8c16c478d82fe1e321c6ce8708da3d82163c38d058d1bb62dd867d0b95138e3c990bd057617f446744a38a9e42d224ec49d08c10fe61b081f3028a1bb20c3c4e304e212dc25183fb07f20cf40f9835d030e032492f889089470fec7fe908f02c609c425b8143092612443f888ad1072128c4e189e10666145c3d5838a90730b6c13183370f1612841c5923e8fe312442498271096e050c3f884a31352270c199837f0d9f1b3c28b47f18982124424987f1088e21a42998b2f0da20dfa40fc0fd241d07e60708be6817707e406f83f3017602a2403c1771045200686288ea8ff33a242368f628fbb127c89d47d5a446311a3bdcf23214e380a38ac55f024e159c40f460983e60cf47b444b7891202ba220c45102d10fe6696816883fb0cfc7d540af815e13d440381fd07f2110434488350fba0fea220c3fb02c61fc44ed8395139d0fe638a921907f603243ea41fd89ea201c05781fd066e0fe422083fb0fe20ba4344883506161e2c368901b175e182478a4441900e02bc0fe8337092627641748689070e04cc4d2811f1cf10fe61af8685102222b441a8d1307f21fc41fd43f992e6258c400824f1dd107f60b18806804b0fe401240af89ea201c057816303fa1104249849110720e545ca886913c11106260844705d21a242fb877b0ff248dc2b789e683fb02bc19b865906be1a1426f86951fa21104217859b0a5612dc0fe483993a621a45c3482d849e407a411c5cb102b15740934811866e2052153c2a70471110619e911f01922334220423383da093c11942358df208d2402c39516a51fbe1ca8b788fbb0c34180911e8be716cc2b280288b83406c36886c5110e407a27ac4f50b82122454945c189ea17041fd816312f621a42488a908b8313d454783fb0fbe25ec2e084891526031c2488a911ede316c2f9855f0bda165401445c189ea124c54b44f59022201c1fd882309ea058c244880489eb0fec34482e902c6124427a892d0b8215b478a87dd14621fbc1bf482b8f160c2c41a482390221c544034805900a261227ac4f513012046403849307f6058c4088988902b0b9c7e8481189422262403c3fb1ffa423a283c50721f5119626086c50f563d0c560909d100e27ea0fec4c11ff6111c2fc83ab03fa0a0423247718982317c1d1877118b520362b787d8900f02ac07e85df0b0e48f420c4805891212442508ab88ffb2ebc21b8b8e8ff30cf423a911f03ee15223f8c4a124311f9e2488b868b830cf488f847503ee15742e045498a9217023f2c7ab0a2d1f8630c91208fbb13d454d47d98192167c3f347d7869622da2e6c6850b7617323e9cc8f197d1f2631786290f4b049c31d47a386aa44aa3cbc72b048d1bae12f8d050dd61b423c6c00122ca23ba3c1d01b0eeb0884368476d84be068c5f9812920d107462c38ca4834b06940e8463b882e40141d5863a8ed701e47ff800a8e9f01541d744e5802213922c9c093011e009a150c59305422eda3a5c0c11831110618681f708811cc600781168a030d2c28092628e5b284c80e46bf8d7e2dda304c7b90da2182238bc0df23251c0e42d83748de742b485e46eb86561c248b786a08dcf04cc73c46c984aa09444fb458f86ea163a35fc39516d11af636287828d47)) (q (ReplayFast.packedGroup 6 0x1fb2287c015139113d600a899689cf00544ee44cf802a28b2266c01512c9132e00a8a18898b005450844c1802a28aa25bc01513a1124e00a8b3e892300545b4448f802a2882244c015158911f600a898688eb00545684473802a2b2a238c015155d117600a8ad6887b00545844437802a2ec221ac01516ed10b600a8ba6885700545de4427802a2b6220cc0151515101e00a8b9287f700545c243ef802a2e421d2c01515f10e5e00a8aba86ff0054535433b86b2136410f87b90da21e4c0ae85fd086906362ce818c809f161c2ce8003009d0be631882f8855318b42df40a98152164a141c65b0cba00a2094c1a30252395a137c3011b4d095e3b38207041236c20e2cee318f23c2204ec4d1069a07141da8f890f6a42f45f1879322ea18342388745013a109c1f7422f94262fe20d6c01514be477457641878b86220a0a7c4d50d9502f600a86bf155d02be00a8c08815b2ecc00ac187015e02f41fd8869098202b400a853f0f721b4427140bd815e00542668335015a0fec24480bd04462c1c426814f1582040c07f80070f52145c2488af6802b02bc1fd8489017a0054589886909222bf2057c0bd015e02b41fd8489132a06b44c7849313321a242488715132106b605e80af015a0fec4c980151336124c19490ab133226343f78967087a09542b7895a81b31fdc84e40bd815a0fec05e84a101b213342488bc90d861b147c487b50ede139c27184890e922e0a06cc3fb017a12842608489015e02b400a923f09222f240828b8f0d861b1463e84471f121dbc2ef8b891f1a117449284cb00aa139c08b80f70fbe0dfc137843725020d8421540bd87f602bc0568015017a122424880d9138a26fc2668447035a26b4288868912da095c2b780fd0c12257c1ac817f1d5e3aec37582e3133d06b6197834d0e9a42242b785870b4a21bc304895f0b9625b432a879e81b315b405ec32f07f602bc05e84cd0926124406c89c30a2e1ea40d687b0831716547bd40bd802a225a003c7b51f120d645f190bd22ea1e4c0b88006815f02b400a82a9030e02bc05e8489092612440c582a5045e0a0c09b8afb15ea15bc21e825513f10a0e57b856d162108be52381371481062e589813715f902f60b180af030e0054154848909222bac09b8ae6815f02bc1918015055202b4267834b237247f438f80d3017a031c076818b0ac601d404c8fab06021e420c5c0150552031c0578323099e0e4476484c5031604dc248923f25020cea0c5c015015e0c8c8dc87270e3a0d2c76484cf10f6139c5dd856d0ff902be0b1832f0316005415480ad0912124405d822f0ada2d5405785870cc61ea47c487fb06fe2c62057c447018e13140728419194a0eac1f8885d078a1ea443880af0cc108be00a82a9092612448fb813716b1062e0b18187015a005415482a514c6031c2448b73026e124c21b8b7901aa15bc505404f83e60d843fa817703e60d843fa8fc10376013c0bc821881ab071c3c640af8bbe11ca056c3fb099e02b427a80af091203545e4884d159212444348ab681ab02b424980d5031626220d6c749240d062e2b68491130103561fd80ad015e130427a84cf02c6031c0c58137035a03544a2833a835b1244553418b815a12242498ad30ada124455c40af815a0fec00a80af1316122456a8869119502be00a80ad07f6122456a8491026e2afa056c4b707f606b41ca818b091202b45838869050502b60d6818b099e12243ef8335072a0d541fd8bc9020a124c361926f1f121ed408f849117c645d405784a1165208bc0568804831706b41ca818b01b20e54412418b896e06b4244839507f6062c58381370507124457a418b87f6031c0b181ad06aa124c0c58137088e0a0c06a874d0e3e161c652885c85071244402418b89120e540c58bac835b12dc1fd8015091206b41418b13161a21a41cb4283866a00545e486c30d9a3e243d984912036145c5c441ad87f612dc00a81ad13362104461832f0d9d06b624484b707f6005406381ad05062c4c5868137072f20e457e428386aa133c00a832f0e9a12448fe858701b6316c5c441ad82c60fec00a8b73109604de0638282815b0b8c1ad87d2802b061c00a40258cfa201a00ac489004a0fec42980ad002a133c194849307222c441c48ae4815b0054056849315dd009600a84f5035a12241fd8015015a133c012880d026e0e441cb87c5147a18fc5704397948e18fc5834025899e06b424483fb002a0ca43ef8493072226645888ae5018e131426f888d204218c401285c51072039420c8afb074a12bc1f982f990aa11f20d6c489002a02b4575849310d62bba012c493161500560d683fb004a0be4138848910a6203400a856d09222ae4534863f17050cee19184cf06960ddc3a681190b0e463420c402585f20fec01280158c3a137c0a28659088e3fec23c83f107e621c400a80990aa648547d5402587f60be4056848910a6009218ed07d1fb90a0e81183f305050be6249832f035a0be418e834b07f6031c19784c50e9a161c2678419095e137c1bb811908fa18b4313863a863b137c0a283fb015a19647fd83f3063a2ac41c48b2306fe1b4424887ab0a2e2d6218ecb6b10720a0c5ac42f989260cbc17c83fb243246e43f2872085f302b42448b708507426c1d1842d0b26209c04c41ad815a423a06cc49313a502be5d688690fcd) (q (ReplayFast.packedGroup 6 0x52e17185390c4a17f429f8317099a1f7c26c835902fe04841c786d70f7a19b42d2881d1cb60b3472340b182c6010c05d85fd022a052c27a871d0e2a1e4c3dc87ab02be445c058415f82c6045427a80bb0bfa010c38a87930f721eac4fd8587213a177c36283350ee212541d2414b82c6010c05d85fd02be14fc215814b1f5d057e0b180bb0bfa1e4c3dd869f02be139c2f3864482bf02ec2fe879304421ee20a5c7a90f621ed41b88793179214fa058c76720321d32021c68502960d741c183210f9a058c05d86310c5e18a430f804f022a17342dd869500860b34323887d1cb6131c06980e701621304246863e816305bc05887eb091a1972058c15f0e8a1d3409080b11b51057e0828bc902fe43b436182fb1f12057a0b7c31709ea139c0bf90e282970d7434280bb0c5e18a432c82b90b760dec33c840c809f013c17081b1022a0d741c187cd06060c143c4853122c203a40f4852d033e104444e8176809f0b841ae80bb02960c4c3c481fb0362013c08a85c7231603a40f4816f0ad218ac208819e8297171c8b0404f8672129407380df009e3f22068c1c703fe396a05dc167048607e419a814b01760b84171811504460e04068858704da1c7438a9117239606a43a288690b9616942dc907722ea15d43dc852b0d7909b605d82e303f2090c1c081051f5a2f2463e842b0d86177c88b8f890f6a3a5432e917505760ed42d281bb10fa209a022c0eb008a213a068c3350cc632bc24c87a9020a040c07f80070e2900f60688df5039200f2121c0bb07020f1a0fcc167017607e40b183c70a7e04540b184f505c213341b082e309ce090c18b817f0bce0cbc8e587df096e09b4183850f0b22199446487b90da2169415d823b0f010c1e0bf860900023b843a485070e0e45c407e909b20ed09b645784f4848707cc45741f9870202ee0b380bb0a26058c0fc86890d0a090c136853f09ce0cbc88d85e70f521982136c0bb0a2607e434486850486059c13682d39f5a10aa136c1f90176144c342824322362f4a121c16702c6045427a8715222e446c3b381a90d861ea424d860924a6410c4fd41f982ce02ec42d81bb0372144c1b08163022a1f3433a83831cb60c0c19082d30232172c2c3824310fa09b42ef81f90e2a325c85e41f9860e07e487284cc83f304140fc84cf0bfe2f22121c3070186439426684cf03f30414509835924dd030e27a874d0e2a1bcc5e040bb822a0d840b185c70f9a059c1c1830305a6046416881b10486030c05d85bb060e07e487281a8860f0c5c3b384191fde0d64309425784ae41d20fcc393032d030e08c84cd0c3a2f243618f89217a010c26740bb81760d842e3838306060b4412182d306120c1c0b381f907a604542dd831d018603b218ec1b103f20f4c075831d0b86316a18ec0970b860112061c55b01860dd442a80f909c20c72136c83b04da04c21e9c361225d0e4e832804901d908f62f984cd076a132a0fcc23d212907662e2858e83531d9c27a83b50e99045649685c703520f4c0dd8115072506a60d482cd114e171c49641a9925a0b6c1b08ecb0b8e098c16d81a9022a1544319907b172d06a60d4854b066e098c0d482db0536175429b81d906c2220439588a503f244fa0d4c33705b63a5c0ec83d3072606e40dd81a90bea08f408ac26305b641ec19b83611136098c16d907b06c21c5c5cb811510a9229e13182db20f60cdc1b08717186606ec45282651189229613183611137076474b829b0a6e06a42f888808f03396c76e8df9084a00022bdc3610af512b62cb85c50f01015625687cb00aa49c244cce75027e35fa1abc89908e20d5c21a4899869a0d242134353880e0dfc1a980050672324a068c0d11dd1001e26c8006888b1114558489796aa26b4269812124dd0a6673b813f1b01099e19e82670bde0a62449cd9b084635022ebc47108e6203419485d69123132c24481a31009222e20882d690f704844d94431863210c243bc32718b9180e301859b869a331a163c2df04c61c7c1638720862f0c5c4b5834b0b360ca462e836d12e61c7c26d844710ba218c4bc431782ce166a14bcd51028238620ecc31703b20a5a437c25f020a09da436c0db101903061da865c80cb0cf418f88a700ca030435a472988e2068c3fb46b58606368a2c2c34b12a915ce26b815c8a470e5425b441d8e561612150c0ad2036109a0e5c471203612420c2c3d90066072c2b985230e721ad435586a91fea1ca40c28a65083a428a00ac0150541188600a86208c37005430d46c9802a1b22429c0151899213600a91ce909700545a24841802a28e241cc01510d910ee00a843a905b00545cc4827802a2e92412c015122510fe00a843e892f005424b480d802a2a82405c015134d201e00a8ae2900b005459b47fd802a2cb23fbc01516411fd600a8b4a8fdb00545a647eb802a2a0a3f3c01517551f9600a8b8a8fbf00544eb47d3802a2e7a3e2c01516dd1e7e00a8bb88f23005446c478d802a2d823bac01516ad1dbe00a8b748ecf0054524474d802a2c023a2c015161d1c9e00a8aec8e3b005458a4715802a2c5a375c01514a91b3e00a8a7c8d97005453a46bf802a297a32ec015151118fe00a8a268c3b0054500460d802a27da2f9c01513d916fe00a8a048b630054504459b802a25d22a9c015136914fe00a89de8a2f00544e04511802a) (ReplayFast.packedGroup 6 0x65428142b9861a0c0415c408b879a022a21dc3cd087510fe1e6843e87370f341cd43df879a125a1ddc3cd07750ee61e683b8876f0f341db409d87be0272219c4330139125624a809c87bb0f7404e43e187c20272245c48b01390f661ec809c87af0f5c04e43d587aa02721e8c3d1013910c633e84e084331a0410c431b863610c217cc4df05f113ce92c85d28553137c154417386b205ca271c1c70bc513861b2855884d3029413444c5850623420fcc4d903f224ea252c52b0e9d006e00d8730893f0cb4883443d8822418a1edc3db0139101e09680e1037215ea06ac0d510ad0fee632847287df1b2442082530be50f2e840844710fd0ece84a86bb05a20c0c441414b83fe1a8c12b40d1829603441d8c42b1f5a1c52068c4d901a21fd47d6880681a320cc068414b901613d40a58be10a7d0e962c184b8872f04ac1324393832a09221bfc0790f1d0cb6009801b012d0a5e14b813d027e3512071c32d027a05046aa40218042006c07143779a9604f46ab435387621152196ce1b027e3522163c8531cd109b61368316853b0ecc04e421980860862136c3550c2508668338763118e20c20e9cd5f040a34e20c9cfad0879062637583b510090226044809d83120b1c1c981930eea074c5ad809d16aa0864810829d16a6087c13642198312064c3ba81d30d062d6a04ec18903261dd40e98b5b09ba123404e867f1c99074e0c481930eea0b1c1c981d306762d520e9c1d3239602720e9c19303120d643ba868703a62fb45aa41d388d20b1c1c9818903261dd4343889724da03f424f8ae68327059c0e981930da208644968377053908660e982c707260e940828bc91f5a126436186c7013a161c3858219065a0a7417182c707260e94082928503fe38d475d856f20e10cb61d281d3058e0e4c5e486c31f5a027408284990b0e1b1c3858219065a21bc47e8207098a0bb478a4219858e0e4c196837f0a720ce414e825f10de05f41a98219044a07ac881839683270b1c1c986c503262f241d241938f561b140e982c707260cdc7a189fb01fa064c04e82e91055064e16381d3125a0a741c986410e020054203880922e60e5c2d2842f07f617040c9837e83a70b1c1c986890d0a02742038fad074a074c36287ab1e86427407e85df18821c0414e41d3858e0e4c344809d1f5a0e9434284070e02074a1bbc4a520390b1e0b2818902c61dd20e9c38b053906260c483cb07de05941948393058e0f2c1bb834b043e1e720c4c1d303120fbe43183ca859f165c2d985ca8313027416782c707962afc1a4825104a60ca45378a1502ca0e4c1d3818915f9074e16383cb0d0e0fbc0e983ca831305ac0c48bfb05390b3e1e586db059d0fbe5f68376859f0b1c1bb83cb07de0b3c1c9416b85ba05aa163c2c706520d341b687210796059410f839287df05941e542c7879605941c983ef06520e4c1a6890721560a7409a8c5d058d0fbe04e91cb11e604721e5c32907de0d2c27083cb080e0ca41c4839712c20fea270c29d06520e44252c4d707f50f2e19483cb07df31743f243cb87f60e541cb8329069a0db438f8f890f6a138a04ec3ef079613845c3809d172a0e5455e809d172a12945ac83ef02ca0e4c28a81f31f7a0c048d6873a894b059c1f7409d894a0e4c04e84e194da13841da8b7e813b0fbc0b38b5906960cd434184f30a0e22ac8df828d013a0fbc7fb92788a0f2fa45ac44f396b2241c57d44e187de02740b38b58813b0fbc2528393013a218c5ca44a582ca0fba04ec3ef06762e345c38d2b072a0a7455e809d0fde29b2163c2c715ed0e6618183010731127e25d849b0e810dde5c783770726127c43b8b5a893f059c203437782ca101a08ec329069a0db438f87b522ea13647c48bf906ee1c843d586c51e8627ec84e8ac10a36178401b8091023a046c04d86010aee1a6224dc49f1de10f2e0b283938a2e0e4c0b389ac87270e4c1e5440d89a2180a1c9c51709b60e4c3b289c4879735944df43938a2e1a0c6b28bed137d0a761c98b1906521ff40b2899f07960a7459543cb8726359458c439382ce1ff2109c3ed04250dee1a691f886eb1cf41d7437186ca4552172c5350056114c1f883ae85c3039c60640d586960c8422e832f1072241c764847d08ea46e4312871f0e421a9c7c487b50f5611cc26b815d0232046c4f9908109e6109c33585ab0b4e0b8424480c701a90b863c28ced0ba20b8206ac4730e9209c42b68feb0fb620a442080d505ca1832190c31d096a11c218ec1631f5a11f2184c4f51016338c2734307a036124a170c7050bd21d6a15cd12904dd09b63688c64832716740c985f92221090e247843d02fe1b3a032c45700c9088626c837683f304f41bb419f866a1c6c1b5416f9016068c23e415f86520ccc35f415982b21c9c19384f482b30c8c19685528297202c27386050a7d045622386170bda2212053c0a7063d034638a87010e39030e1a8800503d6056205dcd6b11e234f2058c11f02422cd2021c1670085013e1418880808702ec2fe81150086058c05886190c4618943448539009e1c543a287670b160d64090838f01861b5c800887c809f02c405d86250c460e1c18283d307960b8c29c81630086013c08a814b0c4a162c06884cf0832237c3cf40d18c4a17f41ac8bc924da1b0c31f87eb0fce3e243da80d102fe2f8c33684291d65))))) (q (q (q (ReplayFast.packedGroup 6 0xbf620c84cf02fe1c52176c4bd1da50b266d0851507b60f547a642af881e1c0a030c1cd00c2390435c42ad8066073c045409d813a36241ec8f4a813b02741e88d8c854f047c58f427d8e9e115427d827d00323fc2053c0a709710a6e1a186e284fb13f41d583f684ef0c9c192831684b7096c7aa83e11b15096e1ed809d1b3507e619381f8849b010c0b44245891e133c1ca860c844b3e2411741f5905a1b2c81a848883e30fbc23886bf049e16c20f7c3b5108102362448251011907ae3d087210d8a31745e48744834f30543d0416f9aca1faa083c4710e4e0f3c3e2410182d2030e122880b02de11f406184e70e0214fc404829a818705bc23e80c3028613d2061c101018612da080c245101609c40b7847d06ba07d419984e706121f7c15788090a7d030e26b82451016097c0b7847d06a20d740fa8333062e144408f86d9203a030c36886d30dae1c1c35087110f7a07ac0f881ef055a06842a2824702021694266917505da14fc340886b0dcd040612f817f0656069c13b825b020e040434d416f848a202c0b784f504be07d418b834f239a1b44126416f82de139c39181f5062e07b4122880b069e0ccc1af853f1a0a1b4436a86a10dee12dc06d85af054e19ba0b7c64102dd07d6122880b044a139c380853f04fa07d423e427d844a05be122816e844b04ec12284f5044a11f4164853f04fa15bc266427d901609f4682913703690b26112847d09ea0914405838510d613343b687de844b0b24112853e85930914405835104fa0d7427a825f1a0a1b4c38882ad03423432126d01b096d091612282c909cd09161ad8689106a13d429c831705c6010c23e856f099a05fc12784e282df0d54273880b04fa1c0429f835f0d0a12dc06d84d720361b5436986f70e2205bc266881109ea0c2436c824d0fbd05be405822302de1d5c17e82448593010c23e85230a7e1a14810829b891a1f7a140c307101909f608f880a832710dc0c984b684d7093c13542738842108c704408d8f1a0234413426b82fe0132133c65d0ece20bc42042378d1a47520cfc68d1e2903ce34280f282fb0e34237846b1d0104e61378fc08207054c14b40ff8a56490a05ad2710272150a050c32108b9020622e831d10ad01a60348d7707b23c72034c3d507c235d2026c0691ab601341f08000809b028432080691ab6050409f8e1f1c8a3a840268ea501023ab432182c91d5e3aac3a1900907020a3c3778e9108360bdc15181c72145020605080691ab604fc7228ea1058a1904757838100bf15c417a404d80d2356c09f8e450282387c07a8ea1009a3ab423b82c5201901360348d5b18d21ac402f81411c3e04fc7228ea1010201346d7802f014219043218eaf1d560f8c1c0828f1d46000417b83ff038e0e6c81e808a80bf01a46ad805f00c2391474890091d4102860348d5b014204fc72240a19d4202d40508ea508d205f409940b581423a948048e910a8e01a46ad806301fe3a8c081809c814301a46ad80ff1d461ac463480810002050470f8ea1009a36bc1ff819e809b03d4026855b004e028405a812e833f01a46ad80ff1d460274040918f00d2356c07f8ea3013a00d4234826681ff08dc1f18ea51d424024748854700d2356c0318001033e108407f8ea8833f067c1dc423780d2356c1ec90fd1d4901a611b83e900d1040e1dd81030e7d01a60348ea284cf099c1ef406984d6000411b80e901d637a46d783ff00d2368475241038ebe0f7a034c0690846040c1db426b88d203ba133c75d073505f6235846d02fa3ab211bc2371d4a0f54000426189b63fea11bc00107b60e7475141a58936204a0cfd03b087d05f61628e44820740ec21d40ff8b8e3aba05ac2bd05010236133808d100a02d41a383290c820d9c1b687211a5a200c28740b58e9a179c23d408d84ce0d2c046850f016a0e9c3a640b584ce0234287826b04ce02342878273091209f419e827106960a8c194882520623e9c4aa871f0e421c942f285e10b0e1bd436286f1033e493c7a1817d0156040c07f821d03d600140d282610d2e1adc3ac80b50aee026c11b4273811a143c4128273023a10b213ec25304d705ac265408d869609ac13e83f9011a122412984ca84fb12d43a6426b818a0ca41b787210e12130c60684ab0e9a03f44f885e7238209f2133c6cb02ca0c5c13586cb053629e436d826714650a6e365850906e61c8410f8a7284cf0d244b08a708463068c0448d4e845708c4133822b044e397a133cddf0452378a118ce571cd608c46f0402384c60cf492f81f30b1a39441b08023042d0536193814c840307b43d186f90d2106de44f84c1099e1c042df413b8ada0ba40a18689106a058c19c830d0a7215bc1008167068a0c2c0db82670fda202c26c8517027603f410b926f1bae214c14f865684cf0ba40a18689106a058c19c830d0a7215bc100816706160d140db8267010e047c2ae81790bde284c14d80fd0d81099e88f811f107a15bc28b80fd0276085c6eb8657053e162c93790ff0a62133209dc13b04ce21ca100c167036e14e43448f9521fe09bc2b690a5015603ac29a8531099a133c1008ac08a6b16fc298c85907b63002296c86d0925145e14d85ef10e514567ad83d11ea1144e3b787c5225a10d2199c33506660c5a283c419076a10b2281c5b10fae18fa270c7d708e9125e19e821c879b) (ReplayFast.packedGroup 6 0x40410a86d1008618dc150405380a6058c08083b102c602660218081011b0e540c9405380321dbc3938fad0202032c05e401980320ca41b380d9015a02341b285bb00a6121c04c80a102de3efc80c40a198ba1f4a04cc4c31fbe076c25540538652014c080846517d1014e046801906520d9c06c80ad018e3ff415280a302121f248dc813305e20264614871f1b52417c7c480a10296081472391e310c2014c34e410986ce0364056808d018e0f1c29785c91949028e7fe80c70b76046442987c90216183c7d585d90731023600c808c8133214c09982f11cc90236194834b06da1c7c7c4850518ba2fe43f380db08e90066194836701b202b426f834b088e0db438f87211f121eac00c8487028a130c0518099011a40648e98ced0b0e177c06781f10142053c16e832b02260542067c0c506820c6c10e409986ce036405684df028a196422384c309720fcc0638ffd07e2053c25580cf237602641de88708147137c1c482a90a5e189c43c80a3018e1e92051c0a12032040c632882c81430424367401982220d9c06c80ad02e60ca41a5836d0e421eac38f86f5088e137c32c816906c622341c48631028a130c2d285b30b6e171425c80a3181a02840aa863b02a60fdc2bf82f7003237fc3df81c1000a08b47714155832e197a072c4c3088e039476983ad05f1054e31d8029031a07d480c826682230d9c06c80ad0222171c0b940a3818e028a088c32906960db439087ab0e3e3e242438111018e03140818c650862474a088c36701b202b41a5848702a641e418084df0a5e130c0b9832906da1c7c3868c0d02ae0bc405081110b9236fc7858f0f1e1a09bc8bf804d04ae060c3b386eb023e06d20a9c36701b202b40b986710c5a189c22384df0cb20514261819d02263d940a981550f4a0c1a0cec4c3088e0d2c23081978bbe3e9a0b9cf1520420e140b480eb02a635ec0a08e2c829f0ca4050825106921b3a06cc3670cce0ca41a680d900fd04de12985010c3902b60568747084e0ca41a5801f06da1c7c7c4822f01a604dc25f8168826f0d2c1948137099e0db439087ab083206dc12a81691ffa0bf42074137803e02b43a3842706c2284c19481b1026e0b744218eca826f0ca40a7834b0e2a0db462e89070e3e1c843cf81011f121eac11781b701a604dc4f784950855053e1a5867301b3034c484822e80ff284c194908901b201fc0b4801f029e15bc122845101aa18243ec839504a60c820a7c5a5028a053c0b984730f321e1c8e986cf0b0e0314137821b0b9603b43e1864b0d7615aa0b9c39508a203520a7c489072a20b206cca1306520d2c34681bc80ff05a4194834b003e0d8425f8a1302e60db484485630e3e16940d881b9235a1c5c0fd807f0d1a0bdc18a81fd052101fe1b0834b06520db438f91ad0652158c0dd838c80f717cc30684cf0d4a123a00fc07b0fee10d400f8d2b0f89007e03f807b086a135406687f70f22007c426814f032e10b404487011a0a3b648ed876f0da21b5c2d585a701fa1eac3de86690c160674080883301b227ea0cec7092072130c39384ab1f1a10e435f85df17a1065e2b7807b086a1fdc380876e829f01ec21a87f70e0215b43b7407b8a3e0ca400f807f00f613540b48197029e10b20cbc25504a6065c37485d6829f05a403f807b09aa147c194819d032e1ba40a785d6833b0ca40ce83ab035106760b4851f018e3ff40a5856f05e1065e1c886ea82133194375407f8212124203dc43500fe1fb200fc01f0ade01ea066c11f0fed01ee03d8236803f10b400f8c79109a065c3fb8491086a033408f82f509aa06740cf8421084645a48ba419fa01239a20cbc42d003e31e442683290212033417a836b0e3e1ed40ce81971e461934804847f058d067678f864d201211fc4298e66832f108420f866b07221fb2066c1a11e1603340e2410986520e72066c42108463c3c22c8dfe803f05a40668f0b033e3b8c08487f70e52047c732906f0466065c00f8211033908ce3fb811f1cca40e40994197832e06b40264109865221341b4871f06520e741d287490fd903360b482ef1a5a0bbc0b480cd1ffa08f2066c15f0fee10d405e86bf023e0eac76c82330b4a03340fe8109072510b62df85b1102e133a11ec23d0fda1bac1bd880484b7214c2aa423d82be42ac11e81b78832406421641038dd6406440240ff83e612c41e9845680f703fc17a868d02d23ec403d407f86520e9203dc1b700f6128c076807f020503fe34681691f6215c412d8c0d1ffa03fa219c49108661e32218c6cf0b2220b2042c0850fe50bce2b882f2819f167c3d380cf0fc5103e877804c87f3492c1c7843487eb0f841ea83db1b0d0fbe25e83e909da03ac2548fd68773093c30e420d849e08321a4c34912c10eae80c823d0fee0dec3f6423d8f661a9c3d48f8919f6341421a423382be1e340d4c3a51009030e41680c309120e5421686cb01b6135c419901b03521b5440886f7046608f21d3c16302010e965098390873b02b424890ab09250e6e12a85910f190e363f085bc870b05a460682f086e7203422e8701084d0dbe306880d10ae47bc213417583ee05d484a434f89260e543f64347886a12442d78470868b109c873880c8143028442b434380360a5a199c4310afa2062195d087067e05a2190c24300990c76167830987ea21d2183c0a70749)) (q (ReplayFast.packedGroup 6 0x1d9a046c101015e215c4038235011902be135817f0689013e3e2849108660a7479a4007800a013c3768007015e050c00f810f02d102be00285650ada001c02786ed015e007c31284071f9a02dc3f08176816f00142ae8565009e1bb400f86250b96030c32f90c1083902be02780050d1215b405086ed0086058c08080a30112001c2e5856502ee11342da83c5015e201c38a91db01fa0f2c2f6849c815f013c00286890ada0284376804302c6040405180890b9615940bb85b5000e0f146938119022a11fc00d91a0814716fc2678bd90c39001e002804f0dda0284003801f10a6050c0b180af0ada04046938089091618fa003c005009e028c3768043000e0b7c13180b70032037c070824d067e200205bc007000a02dc1cf804f0dda010c3e286bf07f21b4436280cb02022f04560878d01561f8431d40cb88a20012003c005009e1bb402180a1019a10d43e2872706b2162c09086130202032c72d8006819b001402786ed00860d2c056832906da0334659871e819b001402786ed018f0d2c0af836d0e3e3e2400c80d3045d001e02187c50242013c06580a1035a1afc2d880a3009a03bc003839b0412031c5f780891a69001e75b8e4f0582001a051c04f018616d405180048187001432885ca818315b400240af800a1d142b6848a814716e415f404f815e028c00280a10666007c1ae85870006170c3f48313060a15942ae864f223a013a057c00501460284199801f0d120d7486b83050b861fa2051c5870366010c0029159086a02bc05181bb0fc205e409386bf0af21e32057c5c3000a194c32a856d01460b040dd85870fc202bc7f5812708c60f2407183e107aa364a057c0fd0216126408040a38b86028c002864f017e0d841238313000a028c16c80c106c2194c32f80ae8183092407082470626001409880f90ca6177405740bf8aba0012051c0050146188c2dc885a814700141b080a3015f15942e18796814718648db40a18ade001204cc3290441023638a8d05100d02063f0800480ff02b447c8018804f10d42ed87c4803301fc0564015849e04a2003cd63039a3a6a002c027000e00643428099000a45cc00a40058032026400385bb010216dc2d280270d0a00140c9901b0da20234217801590a604cc00a82f31cf1023608087ab13f6161c3628ac1015613fc447863b01190266003802700321a14002810110221cdc04c86d10e1e028c05785bb0b660284223883f11290286140835f10a602841fd40af8d0a03cc34a91730b9630a487484a90bf5028e00380190d0a0d7c39b8337000a040432c8027014603cc8b985cb0cf2143461487cf0b0e152c2d1831f0932192413f881e814702643688007004e16ec14080070b76026436883fb0032001c40885bb01321c3c3688685023e0d7c050d01d0f46131c30d82b30ced026600380190d0a20440028101004e1b143d58ac113f602ac2c385cb0b4a16ec89a8465011a23342178853026613c47318db51121023608087ab13f6040c21880c31b6a084c0f7401982d20016013801902c61fdc0028d2d1ffa1afc3c690190f523e2480e84d7092100160b180190e4e0064013800702c61fdc12f832f019a0d443b784c31f8a44e43d480fd0e1a0014255860705621afc3e285fd03da137c2978470800f009c00f83a7004e001c3f6842b011a1b44396408d909a007c36287ab15823ebc4fd80ab0e2a161c19b8099043a3944046409988320304283408d83ee22ac1c08098800f009c00380d1004e058c00f4007804e007c1d38359004e007c19a808d014202fc06087b90da2028c8ba879317c642f411182bb06ba16942fe80af01a6092c18981fb019e161c24c8caf13f603c401b80070f51033e19a83370b961b942a780ed070202ac9118ac100521b3441d87b318f5030619a83370d8a1eac56089fb0156161c20b88870416080c02686a113ce0974173878a817f197438086ea81471b445f18d050a590286013808d003e0cdc88b911f0b3e032442f81f70fba329466c8099070222ac3dc86d10f2642f42fe80af023242cc24140998a92172a046c01f011a445c1b9834f072a1c0421b408d83121c04060882680a716b42d485ea804f014c046816302020b6c19b82630f160e2c029808d04c60cdc0b1810105b6009c3c586d100860a82046c0a10202023401382d301420264029408d8142014c0218081004e023438a40a182c6014e02980190ede1afc0b480a10f5240643c680c71ffa1c9c2f390270b0e316c24a40a182d20064013843506b21ed428987fb0179009e05180530032057c35f81690ede009c238835503da028439385e7017e169424881cb01b60bfc36886d504ba1eac37b8a0d04721e340d080c70f921fc424687c5204204b409581d8817f05a41b1888d0f8a47cc36887ab141a1e3406387c9019e19ea050c169028a303419581af111a12343e2402782d20d8c2dd871701421c9c13182e1181a462c12480bf0f6e06e4204802681430e243e285bb0d7e05a42f380a1141a1e3406387c90a5e033e0e89026814309c409084d302be1ea43d78f890e1605740ad82fb01a609e48c581ac80a7014c05080a38086058c45687610102040405183cf091a1c72051c7450f061f9a050c05300321dbc0b480cb018a130c24687c509be223422385b7095a0394067405380a634b40b480531a5a) (ReplayFast.packedGroup 6 0x88c02382590dfa1acc7fa80590302383471c809b020a02ca024c0e90077034404e403781da00ec77a8e0d009200dc01c8e39000238546d0807a8093089c04d80670092000410281d50e5e3d442e18f528093089c72481e5009207fc16b82591cfa049437d403b87a200ec08980011c9207940248da103fe0b5c77b8e0f1d02026c11381250df60962089c03b040a3f5429286df0dc21bfc39a8259074209ec20185c3059103462a680b7004a499405e80cb01a2031408980af0a5215d47f58da11f9a0f2c095801b22da0b740f4412b8226031414a801a81eb08a429d40a79eae038a044c3c9004a03ac0408089010604ac057812d0226031444480c70212111c023906301ea0a14149916d0596215400480a6825b152c063412b892a0094027812993b22dc405781f91775049e03f8417082a1724254808c8247032c044809d017a33c46798113018e031408484471112011c07a8481050a0b2c183409d87ea027208ac07f02923eca089c44702050446084855701b101ee08883d500f5044679883d11e69043e08783d507b63c5a087cf1d07a23c62002c3ef0009042e1768004821349ec0024107834a0012081c77d000904061308004816b02d400240f38a860012078c49b000903be1ba800480ab015400240e58676001206fc21f00090366202800481ab393400240d18f360012067c41300090336175800481972fb400240c791da0012062c7cb0009030e9388004818349e400240bf8ea6001205ec4db000902de25d8004815f1a0c00240ad89ba0012051c687000902863458004811b13b4002408989d60012040c4e9000901fe25e800480f70f6c797407786e20012038c00509b62fb432583ca809f059c002404d800a12ec4224027800a212428c402582ca001200fc01f1a9a356200fc141027e387200cc0411bb900567e580dc800f13e461c40058032039c00a8169009a001c050800509ca009401386151a5a17b400f9050804b00540038357004a0ca47c1801901a60892012c015000e02f200cc019009a005445e4019802a0014026804f003221d42d28027000e01fc05e401fa2461ad200cc015003201c400f810102b207ac00a8007020d007e038804d000a013c01380c500ee161c01280a1009a006400a8005009e009c00f8007015a035409b858480ef00641fe804c80e30284003807100ee01d48e34077803e0014312804f009a028416a812d025600b405f817904de0eca038c6550009013e040801f8032013400a80a1000a007c33e82cf0aca066c013911d06060c2c18981870ce9009e33e8565063900660268015000a006400f867d059e15940cd921b061100660608018804b00540038347004d006603d804d000a0b7c4508007004a098c64e833d009a00540508005012e01d4038807702ea447c00c804e80f7013400282df11420284060809705ae01d4233404d809a001400a807b0882007a03dc04d0142005400381f1000a19f4435827504b501360508015000e07c4002804d00f621ac044832909c2396c19487d7015d01ee03d8089809a005400380a108e21afc3938e5b04d501ee00a80c6809b028400a80070b6201ec00280a1002a057c00381f110d600540508502802b001c05080050d12013410c886b02c60d7c4298101106a023400a861d0a0a0222046c68906be20d441082cf0672159415f819b005240440798313030d00560508005009a08640b181010d120d7c41a8821000e06fc435813310a6141404488570e8a1d9c00a88068113184c4198355101901360028689014202dc0028689011a15b405185cb0186022406580070142013429c816310ea0a7c080836f000a349c38a8807034647b412e911c809b032c003804d084e215c1ac84d90c260e9a026c0050aca02840cc80a30196013406584190ece13640b1826c809b093c135804d0e2a080412140cb800a030c08c848501461a24046855d0b96001c08f880d0196312c0b1813b024e0404375820d1009032e00280c3090a201c1d3800717921b0c7c482808147030c00280a10146046408f84850b7d028e05080050d1202dc05084cf06b2136406580a3074d032e05080050d1224b40b1861d0c260402061c005011a15b424580050aca15b400380a10c7e11d40618853026643fc425823101d208aa061c00708ea028431f80050d1214e44968199015f1fac1358744811b001400380a10b4a030c0658853011a0ba4057816302020dbc1aa80cf019a1d148f7884a819b13440668613100d03360d180cc819f1c542c58612819b048c82940af8b7e133c31086110c7d023600286890142023409d80ae811b001434480a1011a0ce41c1830d030d023606581630b4a0232065c00501861a2400380a106b614e4171892d02c6040406590250232104421e9123019e15b444580cc819f001c42087670b1609b2066d1fb014203340828e2105fa0d642c5926e819b001c05083b910ad032e1ad838705c6032c31181630d1224b43bf9273059a0d0a065c3030356231c16840c3800e028400280c306b60e1c1718625060606ac168812d0efd030e2e185a5000a1a2405085650aba030c0b1808d0672220c189830d0b02113c1c183c50052194c2ee408d8142396c04640c3800a1a2405080b782760ba4057c337106a0c2c2fb87d4811b040400380a10146023420c86eb23de))) (q (q (ReplayFast.packedGroup 6 0xd40158e7f18c2318c1e4800f1ab20f5c7414035805639fc01a80731d060f5c02c8d5880e700d40659264806b00ac1d18e7e805700ac00183e7005603ac6d580e91bca2f5c741402b9ce2356401a83dd003e211c70a8e550d5e14940e78dab01ce37941f286ab1fa600aa02dc12100b501c605e80be80d7365c6cc8d6d01ea34ea034c7c124be0d4c24b406781be1c8202dca610de62de2014c55f005101661f48002805301fc02c818b00510166294852717dd01560f382f680a3012c012805100aa12345af405580660c8c02a840d1f5a271a02ac48d174501465b18ec9174101061f5809c8057037402080351acd008601080cb004a013c0198051009600ac0278b6a8057008402a802b176900860518021015e2ed40508b6b00ab0d3401289d310ce1ab40728bac804302bc0508021004a01460288927175e2d9c08e89ce80a335948e58b6c8043008405080af16da039401289b0804300cc02881350e421eac06f89d51f8a33b40108b0c80a30ca41a6836d0e3e02048f5404d816e0fa46f9845e809715b4001404981d603a4054403b884a381201bc4210852381a019c0af005702b406a402787be1d7406e40158a4a00543e340218bbe402a009c0b7021a0aaa008c0330eaa1b74156400f878602f413e80ef0022003c7f8875109f6114c02a400b823e2692004ca7b14ba1ffc543400785ee168417a40038006001c01b83c900fe170c2e380130119001e001803700964234074804f0012001c0128249005601240f04009806e000c1e480a310460024012856f093e486c3278084801300dc00183c90012129c71280210016028c2f688228017000c074804f001200840138007015a00ec012800a8077000c01b804b211a02040f0402b891612545694027806e000c025908d01d20922010c009006e000c1e485c3002703ac6524009806e000c1e480bf0012001e0018037017a0f24444844702c2020c0808013079648f41f88006802702f4444804b022a044442a8fe48007000c932807300060022005c00b09162b4a005c48b10ca2ab44c2811d15a90026012804f0091000e01b800301da02dc76b80510156009402780bd088e032c041852b219a0f2c03885c720fa102c064854b019a0c3c0a383190ed20abc015809f0f5a030c07e84f3092a111413b80091546295c5a086a5169d0026855814d13c1000e02c8002800f152c0154003806e0024005803b0b3e00ec2c38003000e0084027802501ce002401b800b00ce004c01383ad009a196c224921b056a045c040801e809b00dc004800b00d200ec0268007006e14ac014848b092a158440a8a29150a093c569404d8076002401b8595001500ee0038021009e00940738009006e002c0338013004e0eb4069810b0b1e2efc02d804d00d601a401d891107c20f5405d81c91abd01ae6fb81e300f5013600380370012002c07380210b1e1f74027802500ce004c01383ad0436013466c806b1c2a01ea035c0b708c2007414b404d803601340f18296800f013c01280e7001200dc00580670026009c1d6852b01a603840ca826500fa116c07b9051011201ac04d837900ea001c09c8860800f00ec0e382ef000d01d6009804f004a039c00480370016019c01383ad032a038403e80f70a56099422d9051011201dc03a804f004a039c01b852b0012002c1d6819500ce004c013826501c201f407b845b20a202240f98fc106020ae403d81e3042d01d601b800b004a013c40a80748137013c01280e7006e002400583ad032a019c009802701c201f407b845b20a21e9204bce551d06398c6ac81851d1d02262a7823b047e0a0c31d8599053501f622580fb21c20c2c18982470a9e42d40ee8296804f02dc01b852b00f204cc5cb81310ed6112c230807d0a9e06c42ba87e1004d01f603b885b235e194c03ac48b092a2eec54289d916e20cc42b14013816e039c01b80090016019c2a5801300f204cc5cb81310ed60d84166844b048e11840fd802a8027004c01085fd01ce00dc004800b00ce009402780d30916125402480cf00f6193c5e68bba8027004c01b800900160eb42958025009e045c02480bf015a01d403dc29907aa226203ad0e90c9e206a024c49509160122039c07307c20f647b140739b260f546cd401381ce00dc004800b00ce14ac03480d301c60a5c1f083d50ef243a40ee837703a6071c05d806b0e5d002e29583af094a004c20880a707c20f546a3813d1aa5002601b852b01ce02f405b80c70212111c2a580790506002425c80a5001601cc00983ad20de0b2c166826880e702f405b84470972029403c885505ca005c05a40678b8e170c65280be80b301f47e64047818e2e5a01dc0690076000402383d91b2e35b43478d94808f3d6c6c68f5d0d263bda01dc3e107aa02ec6c88d5f0d1e363a01bc0d1013a03ac093848b006e071c012804f0076011c0518088808f02f404e832d01e2041c23c8073025e0b1403d403b891612540e3809d009203c401d80b7031e03042fb81030036025a01dc0f1038e030408190b700f500de012804f006e0f6c1ea803b024e034424a848b0246011c0788049814604a2023c09d008e39ec09e807b1c6e079c389801b016e37ca023cf79020500de01b803b81d600ea01bc0d1021e00dc6e883d11b9900de02480ed006e01d40eb81df0002471c04b8039040a) (ReplayFast.packedGroup 6 0xc004856d00660094005800f13c227640908098801f0024193800b000615b401980070f42317438f872112822eec5d08f890d8a1eac26c88b90122214485e400b800600241a5856d0066009405e844706520db438f872110ba037c4f040098066013c005800f001212345b940098016013c003800f23962d7c3808b1f00120ed47d68a5d15d6004407f8aac80230e54010400f80160024001856d0066001c027802511c22de45b88359024249b41c7805b1db22bbc36886d7067a1eac3de8fbd213a27ec3c98ab10a36173c029400b8012000c2b68033009e002c0728b788017013c0048033001e037c368800b164a047c1a885730041002e02780090066001c00780df0da2111c06580b71f5a2bc401288b3017a05ac1cb8033000e013c010831b20362acc1b0858d00460c441e9800a801f0394004c0030ada00cc003804f004a26bc4dc89b70e02472c4ce89b3017a26c41ca83ed12fe110c1b087a92032228c18b84b11a1a06e422b4007800e12840014007804a013c003804b136e00cc4dc91cb001e26ca003c0090bbe0094003859f04ee161c8dc87210f5640ba004c00307460024060400f80e200262e48007804a000c62d802717de0e8c0bd80290be217542ad801b01b2463a002c04f00060b14327805e800300840078009000a01046cd8d810b92171c6ca8d97085234fc0738d97000615b42b8804f05ea005c5ee8d77002234ec00380e305160a3c14480010032244403540079aee402400e8d6d00de1dca002c00501d2001c2e3801e800f000c04a804f0ada001c85480c7000e142c00180950ada013c17b83e90025001e0848003012a15b402782f7006600ac1328449000e157c31a4007895e000c04a808f01d6024c027856d0b2601241e6830d238e001a015c0030ada013c04a804d05ed009e001808f012a011200bc2f71b0100460018149028e164c5ed400f801e005c09f80870012195400880e3006e38540c8800105ea106c0ee8e85030a3972008c00f002e021c32a80410012018c0019009004e0044000925d1222022c35586a91fea40b4001813308d20eec02784ef1db500460f18010804f402404382a3057a0b1400e802724ba00bc01881e31c2a3694621802b1b65007615e9009038e24446d980571c2a00744f380f3096603e4015828706fe03b2007c017027e021c00480f1006a0a8c01b9009058a003c92e8911004f009c39c8efa806f0a8c0438e6901c63854000925d039e1ce40138e870586397201ac087002e04fc00480351cd2041c0718e150002497405b81cf0e72023474380ad0c9e18e201ac0cb0265009e0318027000500ae1078c2e802f021c0208003027e39dc66f8cdd075205047198f3f0b8e020400f8455014a005a013ce412145006615b8d228023013c17a400980123634008813f1d0100460138e3b0012363400c80e71c1e017478e80030ab63cd4804828b1dee000492e891100c200447ae85c31eb5009e00481411b19006600480ed0012363409f81411e6a3a0471d80791fca0b1402340098006025400283e91e963cd432a80351c76002477b80190056009c00087330ad60a343ca82711ebe04f4740803709ee3d8201bc5cf0c863afa004c00307d23d2c01a8e3b007e3cd4049808f012a001478e8d011daa471c372854f0fa2379c02185c9000205f47ad8207001100d600180051e6a19541f48f4b011e02546818d0106fa3854000816d0a4a00ac0e18ed5238e1b947ae8f610086172429e8055216e3d6c1388f5f0aee173c32185ea80573cd400183e91e3a3bdc0e48019805600040018f4b1e3a006410280eb1ba100ae2b58e152411009e78e80030392000479a856b1c2a0a3471d8f5f007e148406e401f8042005479a80371e790056139803b1e6d002e05c80648013149400a802704e23672002c00307d203c400f8003000a03a41f383e901d60254004802b001600d2004c00307ce1fe40048020803f007c08140359ec6374c1ff8f4e803f032c7bc400f808202dc0f18e150a3a36ca005c003001e01b42368009087e40ec1db40098016003c09f8035007200246cd8f6301d2384c2148f6d01d2375400183e9000a3d5401584030b863daa004c003009e041c007813f0072281c15382a3004a21ec01a801f01d20fa4002802b099200cc2b68b7305ee1d241208008803f00d4076801f108e364c70a8421007a11646cf40398ae2000a005c00f027e00d426b813d0236047c08380250006002c04a8d9b01da364c0698421016e41840d3808d015a276a005c0350006013c0058d1b1b36347479f8f231baa38fc7b180e91c26035c06d84291eda014414582890002070c01c8efd0392335a028c56d05ed00d607580e71126364a005c34b09ae041c012804f00160024407836d0e3e3e245fc80d3084603b479c804b00a9002e1a584d7064a0db438f8f8917f2034c211877b1e72374c71e82051c2a3b3a004c00f006a002c0044035806a2ab41ca803316e500d626b8035130a258c1298588806b0d2c3d083270e3e25843a4803315a9002e19e8023163e1504005400989ae297418b8033034e09dc21280088057041c027800f016218f43bd802b142e2d7c028825304aa2bfc561802314e500ae090800f9d1200ac73f800f07c63a0c01a83c90ae200842108423003e211c7468de508b6385422c8096801f)) (q (ReplayFast.packedGroup 3 0x9419481350132166c38f8721023217f40b887ab01b2047438c4005802200240058033004a0ca48dc8721096a266c06f8b128007000c01283170012002c0198011106e04745434003804a0c5c004827700ce46e2000c009026a003406580bd0006002400387210f56474c2c38ced0bbe030c062810d00d2039c01683bf10e200048928021000a171c00a400d8012002c0198025001e00444ed8701026a269438f8cb3001900466b28008801f00241938c5d001e000c2b38009000e02dc1a58033174604d43bb924f0e42161c20080ab115614cc3a5826f092e000492f8c070896112426283c10f1d003e0fc80088017) (q (ReplayFast.packedGroup 1 0x2e8a002c009004a000413b8007001646e438f8f890022000c1a584d90b3642f40b885fd023203641bd811d138d00060008011000a1364004800b0696) (ReplayFast.packedGroup 0 0x40018009004a09dc00891b90e4200143d58033000e009480c89cd01be)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31008 : (runProg 6 (evenMask 217) (s31008,get4 s31008 0) p31008).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1.H4 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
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
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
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
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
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
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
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
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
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
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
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
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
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
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3927 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3963 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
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
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4609 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [38, 59] [16] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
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
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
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
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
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
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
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
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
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
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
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
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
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
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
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
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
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
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h12 h15 h28 h44 h46 h62 h64 h72 h76 h80 h88 h103 h104 h106 h116 h120
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u79 := (R u15 Z724 15)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u42 := (R u106 Z2136 106)
  have u108 := (R u44 Z2242 44)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u52 := (R u116 Z2628 116)
  have u56 := (R u120 Z2840 120)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u126 := (R u62 Z3158 62)
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have good : Claims4 f s31008 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4254,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1096,Z5347,Z1096,Z1096⟩,⟨Z1940,(R Z6060 u28 28),Z1940,Z1940⟩,⟨Z3004,(R (R Z7110 u88 88) u104 104),Z3004,Z3004⟩⟩,⟨⟨(R u65 Z129 65),Z4432,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1336,(R Z5487 u103 103),Z1336,Z1336⟩,⟨(R Z2240 u108 108),Z6386,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3297,(R Z7362 u104 104),Z3297,Z3297⟩⟩,⟨⟨(R u12 Z462 12),Z4580,(R u12 Z462 12),(R u12 Z462 12)⟩,⟨(R u93 Z1484 93),Z5620,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2509 113),(R Z6570 u104 104),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3550,(R Z7629 u64 64),Z3550,Z3550⟩⟩,⟨⟨Z904,Z5105,Z904,Z904⟩,⟨(R u80 Z1651 80),Z5760,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u113 Z2720 113),(R (R Z6831 u28 28) u104 104),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3810⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4318,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1147 u88 88),(R Z5392 u103 103),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1983,(R Z6128 u28 28),Z1983,Z1983⟩,⟨Z3033,(R Z7204 u28 28),Z3033,Z3033⟩⟩,⟨⟨(R u65 Z226 65),Z4471,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1359,Z5527,Z1359,Z1359⟩,⟨(R u109 Z2315 109),Z6430,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3334,(R (R Z7501 u28 28) u88 88),Z3334,Z3334⟩⟩,⟨⟨(R u15 (R u12 Z519 12) 15),Z4612,(R u15 (R u12 Z519 12) 15),(R u15 (R u12 Z519 12) 15)⟩,⟨Z1500,Z5658,Z1500,Z1500⟩,⟨(R u49 Z2530 49),Z6676,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3615,(R (R Z7663 u88 88) u104 104),Z3615,Z3615⟩⟩,⟨⟨Z936,Z5129,Z936,Z936⟩,⟨(R Z1737 u42 42),Z5804,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨Z2779,Z6887,Z2779,Z2779⟩,Z3860⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4351,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1192,Z5433,Z1192,Z1192⟩,⟨(R (R Z2056 u8 8) u56 56),Z6200,(R (R Z2056 u8 8) u56 56),(R (R Z2056 u8 8) u56 56)⟩,⟨Z3052,Z7285,Z3052,Z3052⟩⟩,⟨⟨(R u72 Z285 72),Z4515,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1394,(R Z5551 u103 103),Z1394,Z1394⟩,⟨(R u109 (R u106 Z2360 106) 109),(R (R Z6464 u88 88) u104 104),(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,⟨Z3434,Z7527,Z3434,Z3434⟩⟩,⟨⟨(R u44 (R u12 Z580 12) 44),Z4681,(R u44 (R u12 Z580 12) 44),(R u44 (R u12 Z580 12) 44)⟩,⟨(R u93 Z1534 93),(R Z5684 u103 103),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2588 49),(R Z6747 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3649,(R Z7724 u28 28),Z3649,Z3649⟩⟩,⟨⟨Z985,Z5152,Z985,Z985⟩,⟨Z1801,Z5958,Z1801,Z1801⟩,⟨(R Z2839 u103 103),(R Z6977 u88 88),(R Z2839 u103 103),(R Z2839 u103 103)⟩,Z3927⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4390 u103 103),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1278,Z5461,Z1278,Z1278⟩,⟨(R (R u106 Z2185 106) u108 108),(R Z6290 u64 64),(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,⟨(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64),Z7330,(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u72 Z332 72),Z4541,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1444,(R Z5590 u103 103),Z1444,Z1444⟩,⟨(R (R Z2433 u79 79) u103 103),(R Z6514 u28 28),(R (R Z2433 u79 79) u103 103),(R (R Z2433 u79 79) u103 103)⟩,⟨Z3495,(R Z7565 u64 64),Z3495,Z3495⟩⟩,⟨⟨(R u15 (R Z750 u13 13) 15),Z5079,(R u15 (R Z750 u13 13) 15),(R u15 (R Z750 u13 13) 15)⟩,⟨(R u93 Z1590 93),Z5720,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u120 (R u116 Z2661 116) 120),(R Z6798 u104 104),(R u120 (R u116 Z2661 116) 120),(R u120 (R u116 Z2661 116) 120)⟩,⟨Z3733,(R Z7774 u104 104),Z3733,Z3733⟩⟩,⟨⟨Z1029,Z5191,Z1029,Z1029⟩,⟨(R u44 Z1836 44),Z6012,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u62 Z2947 62),(R Z7056 u88 88),(R u62 Z2947 62),(R u62 Z2947 62)⟩,Z4156⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z4266,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1111,Z5368,Z1111,Z1111⟩,⟨Z1956,Z6082,Z1956,Z1956⟩,⟨Z3011,(R Z7124 u28 28),Z3011,Z3011⟩⟩,⟨⟨(R u12 Z161 12),(R Z4440 u103 103),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1345,Z5500,Z1345,Z1345⟩,⟨(R u44 (R u12 Z2249 12) 44),Z6396,(R u44 (R u12 Z2249 12) 44),(R u44 (R u12 Z2249 12) 44)⟩,⟨(R u120 Z3308 120),(R (R Z7376 u64 64) u104 104),(R u120 Z3308 120),(R u120 Z3308 120)⟩⟩,⟨⟨Z491,(R Z4590 u103 103),Z491,Z491⟩,⟨(R u93 Z1488 93),(R Z5627 u103 103),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2513 113),Z6586,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3564,(R (R Z7634 u28 28) u88 88),Z3564,Z3564⟩⟩,⟨⟨Z920,Z5112,Z920,Z920⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5767 u103 103),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u62 Z2742 62),(R Z6840 u104 104),(R u62 Z2742 62),(R u62 Z2742 62)⟩,Z3817⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4330,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1155,Z5405,Z1155,Z1155⟩,⟨Z1996,Z6150,Z1996,Z1996⟩,⟨Z3038,(R (R Z7227 u28 28) u88 88),Z3038,Z3038⟩⟩,⟨⟨Z244,Z4479,Z244,Z244⟩,⟨Z1376,Z5533,Z1376,Z1376⟩,⟨(R u109 Z2319 109),Z6440,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3351,(R Z7508 u88 88),Z3351,Z3351⟩⟩,⟨⟨(R u15 Z531 15),(R Z4626 u103 103),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u62 (R u29 Z1504 29) 62),(R Z5664 u103 103),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u116 (R u113 Z2550 113) 116),(R Z6688 u64 64),(R u116 (R u113 Z2550 113) 116),(R u116 (R u113 Z2550 113) 116)⟩,⟨Z3619,(R Z7685 u88 88),Z3619,Z3619⟩⟩,⟨⟨Z957,Z5135,Z957,Z957⟩,⟨(R u106 Z1753 106),Z5815,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨Z2802,(R Z6921 u28 28),Z2802,Z2802⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4366,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1197 u88 88),Z5438,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u109 (R u106 Z2115 106) 109),(R Z6232 u64 64),(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨Z3082,Z7310,Z3082,Z3082⟩⟩,⟨⟨(R u72 Z289 72),Z4520,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1404,(R Z5560 u103 103),Z1404,Z1404⟩,⟨(R u45 Z2383 45),(R Z6480 u88 88),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3455,Z7535,Z3455,Z3455⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4691,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1555 29),Z5697,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u116 (R u113 Z2602 113) 116),(R Z6756 u104 104),(R u116 (R u113 Z2602 113) 116),(R u116 (R u113 Z2602 113) 116)⟩,⟨Z3675,(R (R Z7731 u28 28) u64 64),Z3675,Z3675⟩⟩,⟨⟨Z990,Z5160,Z990,Z990⟩,⟨Z1815,Z5978,Z1815,Z1815⟩,⟨(R u120 (R u116 Z2877 116) 120),(R Z6987 u28 28),(R u120 (R u116 Z2877 116) 120),(R u120 (R u116 Z2877 116) 120)⟩,Z4134⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4399,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u93 Z1292 93),Z5467,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2189,(R Z6354 u88 88),Z2189,Z2189⟩,⟨(R (R Z3234 u61 61) u64 64),(R (R Z7335 u88 88) u104 104),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z4551,(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨Z1452,(R Z5600 u103 103),Z1452,Z1452⟩,⟨(R u80 Z2471 80),(R Z6524 u28 28),(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3501,(R (R Z7577 u64 64) u88 88),Z3501,Z3501⟩⟩,⟨⟨(R u80 (R (R Z826 u76 76) u79 79) 80),Z5090,(R u80 (R (R Z826 u76 76) u79 79) 80),(R u80 (R (R Z826 u76 76) u79 79) 80)⟩,⟨(R (R Z1627 u16 16) u28 28),(R Z5727 u103 103),(R (R Z1627 u16 16) u28 28),(R (R Z1627 u16 16) u28 28)⟩,⟨(R u120 (R u116 Z2667 116) 120),(R Z6807 u28 28),(R u120 (R u116 Z2667 116) 120),(R u120 (R u116 Z2667 116) 120)⟩,⟨Z3741,(R Z7810 u104 104),Z3741,Z3741⟩⟩,⟨⟨(R Z1036 u88 88),(R Z5319 u103 103),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u116 Z1860 116),(R Z6026 u64 64),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u62 Z2964 62),(R Z7083 u88 88),(R u62 Z2964 62),(R u62 Z2964 62)⟩,Z4167⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4280,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1128,Z5377,Z1128,Z1128⟩,⟨Z1969,(R Z6100 u64 64),Z1969,Z1969⟩,⟨Z3018,(R Z7148 u104 104),Z3018,Z3018⟩⟩,⟨⟨(R u72 Z179 72),Z4450,(R u72 Z179 72),(R u72 Z179 72)⟩,⟨Z1350,Z5511,Z1350,Z1350⟩,⟨(R u44 (R u12 Z2260 12) 44),(R Z6404 u88 88),(R u44 (R u12 Z2260 12) 44),(R u44 (R u12 Z2260 12) 44)⟩,⟨Z3318,(R Z7489 u88 88),Z3318,Z3318⟩⟩,⟨⟨(R u106 Z503 106),Z4600,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R u93 Z1492 93),Z5640,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2517 113),(R Z6600 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3575,(R (R Z7640 u28 28) u88 88),Z3575,Z3575⟩⟩,⟨⟨Z926,Z5117,Z926,Z926⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5780,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u62 Z2754 62),Z6852,(R u62 Z2754 62),(R u62 Z2754 62)⟩,Z3824⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4336,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1167,Z5421,Z1167,Z1167⟩,⟨Z2003,Z6182,Z2003,Z2003⟩,⟨Z3044,(R Z7239 u28 28),Z3044,Z3044⟩⟩,⟨⟨Z267,Z4491,Z267,Z267⟩,⟨(R Z1383 u28 28),Z5539,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u109 Z2323 109),(R Z6448 u64 64),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3359,(R Z7512 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R (R Z560 u76 76) u79 79),(R Z4632 u103 103),(R (R Z560 u76 76) u79 79),(R (R Z560 u76 76) u79 79)⟩,⟨(R u29 Z1508 29),Z5671,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2554 113),(R Z6706 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3635,(R (R Z7689 u28 28) u104 104),Z3635,Z3635⟩⟩,⟨⟨Z967,(R Z5140 u103 103),Z967,Z967⟩,⟨Z1765,(R Z5829 u103 103),Z1765,Z1765⟩,⟨(R Z2810 u56 56),(R Z6948 u28 28),(R Z2810 u56 56),(R Z2810 u56 56)⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4374,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1203,Z5445,Z1203,Z1203⟩,⟨(R u109 Z2128 109),(R Z6248 u88 88),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u116 Z3089 116),Z7316,(R u116 Z3089 116),(R u116 Z3089 116)⟩⟩,⟨⟨Z298,(R Z4524 u103 103),Z298,Z298⟩,⟨Z1408,Z5572,Z1408,Z1408⟩,⟨(R u45 Z2394 45),(R (R Z6490 u64 64) u88 88),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3462,(R Z7541 u104 104),Z3462,Z3462⟩⟩,⟨⟨(R (R (R Z695 u13 13) u16 16) u46 46),Z4706,(R (R (R Z695 u13 13) u16 16) u46 46),(R (R (R Z695 u13 13) u16 16) u46 46)⟩,⟨(R u29 (R u15 Z1565 15) 29),Z5708,(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨(R u113 Z2612 113),(R Z6768 u28 28),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3689,(R Z7743 u104 104),Z3689,Z3689⟩⟩,⟨⟨(R (R Z1011 u28 28) u52 52),(R Z5167 u103 103),(R (R Z1011 u28 28) u52 52),(R (R Z1011 u28 28) u52 52)⟩,⟨(R u44 Z1820 44),(R Z5986 u28 28),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u49 Z2901 49),(R Z7001 u104 104),(R u49 Z2901 49),(R u49 Z2901 49)⟩,Z4142⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4403,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1307,(R Z5473 u103 103),Z1307,Z1307⟩,⟨Z2205,Z6362,Z2205,Z2205⟩,⟨Z3244,(R (R Z7342 u64 64) u88 88),Z3244,Z3244⟩⟩,⟨⟨(R u1 Z408 1),(R Z4560 u103 103),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1462 u76 76),Z5607,(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R u49 Z2491 49),Z6534,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3512,(R Z7583 u28 28),Z3512,Z3512⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5094 u103 103),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),Z5740,(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R u120 (R u116 Z2673 116) 120),(R Z6817 u64 64),(R u120 (R u116 Z2673 116) 120),(R u120 (R u116 Z2673 116) 120)⟩,⟨Z3762,Z7846,Z3762,Z3762⟩⟩,⟨⟨(R u29 Z1051 29),Z5331,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R u109 Z1905 109),Z6036,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u106 Z2982 106),(R Z7087 u104 104),(R u106 Z2982 106),(R u106 Z2982 106)⟩,Z4171⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4304,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1143 u88 88),Z5385,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R Z1974 u104 104),Z6118,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z3029,(R Z7177 u28 28),Z3029,Z3029⟩⟩,⟨⟨Z194,Z4466,Z194,Z194⟩,⟨Z1355,Z5521,Z1355,Z1355⟩,⟨(R u45 Z2303 45),Z6414,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3325,(R Z7493 u104 104),Z3325,Z3325⟩⟩,⟨⟨Z512,Z4604,Z512,Z512⟩,⟨(R u93 Z1496 93),Z5653,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2522,(R Z6616 u104 104),Z2522,Z2522⟩,⟨Z3595,(R (R Z7644 u88 88) u104 104),Z3595,Z3595⟩⟩,⟨⟨Z931,Z5124,Z931,Z931⟩,⟨(R Z1733 u42 42),(R Z5791 u103 103),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨Z2770,(R Z6860 u104 104),Z2770,Z2770⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4346,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1174,Z5426,Z1174,Z1174⟩,⟨Z2041,(R Z6190 u28 28),Z2041,Z2041⟩,⟨Z3048,(R Z7249 u104 104),Z3048,Z3048⟩⟩,⟨⟨(R u72 Z276 72),Z4502,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1390,Z5545,Z1390,Z1390⟩,⟨(R u109 Z2328 109),(R Z6456 u88 88),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3382,(R Z7519 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R Z564 u79 79),(R Z4647 u103 103),(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u93 Z1528 93),Z5677,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2558 113),Z6722,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3642,(R (R Z7704 u28 28) u64 64),Z3642,Z3642⟩⟩,⟨⟨Z979,Z5147,Z979,Z979⟩,⟨Z1788,Z5856,Z1788,Z1788⟩,⟨(R u120 Z2820 120),Z6956,(R u120 Z2820 120),(R u120 Z2820 120)⟩,Z3882⟩⟩,⟨⟨⟨Z87,Z4382,Z87,Z87⟩,⟨(R (R Z1224 u8 8) u56 56),Z5453,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u106 Z2180 106),Z6258,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7321 u28 28),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u15 Z318 15),Z4533,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1412,Z5580,Z1412,Z1412⟩,⟨(R u45 (R u15 Z2398 15) 45),(R Z6498 u28 28),(R u45 (R u15 Z2398 15) 45),(R u45 (R u15 Z2398 15) 45)⟩,⟨Z3467,(R (R Z7545 u64 64) u104 104),Z3467,Z3467⟩⟩,⟨⟨(R (R u15 (R Z745 u13 13) 15) u16 16),Z4727,(R (R u15 (R Z745 u13 13) 15) u16 16),(R (R u15 (R Z745 u13 13) 15) u16 16)⟩,⟨(R u29 (R u15 Z1569 15) 29),Z5714,(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨(R u113 Z2616 113),(R Z6778 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3704,(R Z7767 u64 64),Z3704,Z3704⟩⟩,⟨⟨(R u116 Z1019 116),Z5180,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u44 Z1827 44),Z5996,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u113 Z2934 113),Z7039,(R u113 Z2934 113),(R u113 Z2934 113)⟩,Z4150⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4419,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1329 u28 28),Z5480,(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨(R Z2236 u108 108),(R Z6370 u104 104),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3261,(R (R Z7352 u28 28) u64 64),Z3261,Z3261⟩⟩,⟨⟨(R u65 Z447 65),Z4568,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1468 29),Z5612,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u49 Z2505 49),Z6550,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3542,(R Z7608 u104 104),Z3542,Z3542⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5101,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u80 Z1642 80),Z5751,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u49 Z2693 49),(R Z6826 u88 88),(R u49 Z2693 49),(R u49 Z2693 49)⟩,Z3767⟩,⟨⟨(R u93 Z1082 93),Z5342,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1924,Z6050,Z1924,Z1924⟩,⟨(R u106 Z2992 106),(R Z7094 u64 64),(R u106 Z2992 106),(R u106 Z2992 106)⟩,Z4180⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4258,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1105,Z5357,Z1105,Z1105⟩,⟨Z1943,Z6062,Z1943,Z1943⟩,⟨Z3005,(R (R Z7117 u64 64) u88 88),Z3005,Z3005⟩⟩,⟨⟨(R u65 Z130 65),Z4434,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1341,Z5494,Z1341,Z1341⟩,⟨Z2241,Z6388,Z2241,Z2241⟩,⟨(R u120 Z3298 120),(R Z7369 u64 64),(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩,⟨⟨(R u12 Z470 12),Z4586,(R u12 Z470 12),(R u12 Z470 12)⟩,⟨(R u93 Z1485 93),Z5622,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2510 113),(R Z6572 u104 104),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3559,Z7630,Z3559,Z3559⟩⟩,⟨⟨Z906,(R Z5107 u103 103),Z906,Z906⟩,⟨(R Z1654 u88 88),(R Z5762 u103 103),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2726 113),(R Z6834 u28 28),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3811⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4320,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1148,(R Z5394 u103 103),Z1148,Z1148⟩,⟨Z1984,Z6130,Z1984,Z1984⟩,⟨Z3034,Z7206,Z3034,Z3034⟩⟩,⟨⟨(R u65 Z227 65),Z4474,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1360,Z5529,Z1360,Z1360⟩,⟨(R u109 Z2316 109),Z6432,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3335,(R Z7502 u88 88),Z3335,Z3335⟩⟩,⟨⟨(R u12 Z522 12),Z4618,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u29 Z1501 29),Z5660,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2531 49),Z6682,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3616,(R (R (R Z7666 u64 64) u88 88) u104 104),Z3616,Z3616⟩⟩,⟨⟨Z941,(R Z5130 u103 103),Z941,Z941⟩,⟨(R u106 Z1749 106),Z5806,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R Z2785 u126 126),Z6903,(R Z2785 u126 126),(R Z2785 u126 126)⟩,Z3861⟩⟩,⟨⟨⟨Z61,Z4352,Z61,Z61⟩,⟨Z1193,Z5434,Z1193,Z1193⟩,⟨Z2083,(R Z6202 u104 104),Z2083,Z2083⟩,⟨(R u44 Z3055 44),Z7307,(R u44 Z3055 44),(R u44 Z3055 44)⟩⟩,⟨⟨(R u72 Z286 72),Z4516,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1395,Z5553,Z1395,Z1395⟩,⟨(R u109 (R u106 Z2362 106) 109),(R Z6474 u88 88),(R u109 (R u106 Z2362 106) 109),(R u109 (R u106 Z2362 106) 109)⟩,⟨Z3451,Z7529,Z3451,Z3451⟩⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),Z4682,(R (R (R u12 Z586 12) u16 16) u28 28),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨(R Z1552 u126 126),(R Z5686 u103 103),(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u49 Z2589 49),Z6751,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3651,(R Z7725 u28 28),Z3651,Z3651⟩⟩,⟨⟨Z986,Z5154,Z986,Z986⟩,⟨(R Z1812 u103 103),Z5966,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u120 (R u116 Z2867 116) 120),(R Z6979 u88 88),(R u120 (R u116 Z2867 116) 120),(R u120 (R u116 Z2867 116) 120)⟩,Z3963⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4392 u103 103),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u93 Z1281 93),Z5463,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R (R u106 Z2186 106) u108 108),(R Z6292 u64 64),(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,⟨(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),(R Z7331 u64 64),(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z4542,(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨Z1446,Z5593,Z1446,Z1446⟩,⟨Z2435,(R Z6516 u28 28),Z2435,Z2435⟩,⟨Z3496,(R (R Z7567 u28 28) u88 88),Z3496,Z3496⟩⟩,⟨⟨(R u80 (R u72 Z817 72) 80),Z5082,(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨(R u93 Z1592 93),Z5722,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u116 Z2663 116),Z6801,(R u116 Z2663 116),(R u116 Z2663 116)⟩,⟨Z3735,(R (R Z7775 u64 64) u104 104),Z3735,Z3735⟩⟩,⟨⟨(R u116 Z1030 116),Z5313,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R u116 Z1847 116),Z6014,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u62 Z2953 62),Z7064,(R u62 Z2953 62),(R u62 Z2953 62)⟩,(R Z4158 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4270,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1114,Z5372,Z1114,Z1114⟩,⟨Z1957,Z6084,Z1957,Z1957⟩,⟨Z3012,(R (R Z7127 u28 28) u64 64),Z3012,Z3012⟩⟩,⟨⟨(R Z164 u8 8),Z4445,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1347,Z5502,Z1347,Z1347⟩,⟨(R u44 (R u12 Z2251 12) 44),(R Z6398 u64 64),(R u44 (R u12 Z2251 12) 44),(R u44 (R u12 Z2251 12) 44)⟩,⟨(R u120 Z3310 120),Z7390,(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩,⟨⟨(R u106 Z492 106),(R Z4592 u103 103),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R u93 Z1489 93),(R Z5629 u103 103),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2514 113),Z6588,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3566,(R (R (R Z7635 u28 28) u88 88) u104 104),Z3566,Z3566⟩⟩,⟨⟨Z921,Z5114,Z921,Z921⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5774,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u62 Z2743 62),(R Z6847 u64 64),(R u62 Z2743 62),(R u62 Z2743 62)⟩,Z3818⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4332,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1158,Z5409,Z1158,Z1158⟩,⟨Z1998,Z6154,Z1998,Z1998⟩,⟨Z3041,(R Z7235 u88 88),Z3041,Z3041⟩⟩,⟨⟨Z247,Z4480,Z247,Z247⟩,⟨Z1380,(R Z5534 u103 103),Z1380,Z1380⟩,⟨(R u109 Z2320 109),Z6442,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3352,(R Z7509 u88 88),Z3352,Z3352⟩⟩,⟨⟨Z554,(R Z4627 u103 103),Z554,Z554⟩,⟨(R u29 Z1505 29),Z5666,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u116 (R u113 Z2551 113) 116),Z6690,(R u116 (R u113 Z2551 113) 116),(R u116 (R u113 Z2551 113) 116)⟩,⟨Z3620,(R (R Z7686 u64 64) u88 88),Z3620,Z3620⟩⟩,⟨⟨Z959,Z5137,Z959,Z959⟩,⟨(R u106 Z1755 106),(R Z5823 u103 103),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2804,(R Z6931 u64 64),Z2804,Z2804⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4367,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1198 u88 88),Z5440,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u109 (R u106 Z2116 106) 109),Z6238,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨(R u116 Z3083 116),Z7311,(R u116 Z3083 116),(R u116 Z3083 116)⟩⟩,⟨⟨Z290,(R Z4521 u103 103),Z290,Z290⟩,⟨Z1405,(R Z5561 u103 103),Z1405,Z1405⟩,⟨(R u45 Z2384 45),(R Z6484 u88 88),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3456,Z7536,Z3456,Z3456⟩⟩,⟨⟨Z671,Z4698,Z671,Z671⟩,⟨(R u29 (R u15 Z1556 15) 29),Z5699,(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,⟨(R u116 (R u113 Z2603 113) 116),Z6760,(R u116 (R u113 Z2603 113) 116),(R u116 (R u113 Z2603 113) 116)⟩,⟨Z3680,(R Z7733 u104 104),Z3680,Z3680⟩⟩,⟨⟨Z992,Z5162,Z992,Z992⟩,⟨(R Z1817 u103 103),Z5980,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u120 (R (R Z2890 u88 88) u104 104) 120),(R (R Z6991 u28 28) u64 64),(R u120 (R (R Z2890 u88 88) u104 104) 120),(R u120 (R (R Z2890 u88 88) u104 104) 120)⟩,Z4136⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4400,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u93 Z1293 93),Z5468,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u44 Z2197 44),(R Z6356 u88 88),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z7339 u88 88),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z4552,(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨Z1454,Z5602,Z1454,Z1454⟩,⟨(R u80 Z2477 80),(R Z6528 u28 28),(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3503,(R Z7578 u28 28),Z3503,Z3503⟩⟩,⟨⟨Z830,Z5091,Z830,Z830⟩,⟨(R (R Z1628 u28 28) u64 64),(R Z5729 u103 103),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u116 Z2669 116),Z6809,(R u116 Z2669 116),(R u116 Z2669 116)⟩,⟨Z3756,(R (R Z7811 u64 64) u104 104),Z3756,Z3756⟩⟩,⟨⟨Z1042,Z5321,Z1042,Z1042⟩,⟨(R (R Z1866 u104 104) u108 108),(R Z6028 u64 64),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨(R Z2970 u42 42),(R Z7084 u28 28),(R Z2970 u42 42),(R Z2970 u42 42)⟩,Z4168⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4284 u103 103),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1139,Z5379,Z1139,Z1139⟩,⟨(R Z1971 u104 104),Z6106,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z3023,(R (R Z7151 u64 64) u104 104),Z3023,Z3023⟩⟩,⟨⟨(R u72 Z180 72),Z4451,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨Z1352,Z5515,Z1352,Z1352⟩,⟨(R u44 (R u12 Z2261 12) 44),(R Z6406 u28 28),(R u44 (R u12 Z2261 12) 44),(R u44 (R u12 Z2261 12) 44)⟩,⟨Z3319,(R Z7490 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u106 Z504 106),Z4601,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R u93 Z1493 93),Z5642,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2518 113),(R Z6610 u104 104),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3589,(R (R Z7641 u28 28) u88 88),Z3589,Z3589⟩⟩,⟨⟨Z927,(R Z5119 u103 103),Z927,Z927⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5782,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2757 u56 56),(R Z6855 u64 64),(R Z2757 u56 56),(R Z2757 u56 56)⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4338 u103 103),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1169,Z5422,Z1169,Z1169⟩,⟨Z2031,Z6184,Z2031,Z2031⟩,⟨Z3045,(R (R Z7240 u28 28) u104 104),Z3045,Z3045⟩⟩,⟨⟨(R Z268 u8 8),Z4494,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R Z1384 u28 28),Z5541,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u109 Z2324 109),(R (R Z6450 u28 28) u88 88),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3373,(R Z7513 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R (R Z561 u76 76) u79 79),(R Z4637 u103 103),(R (R Z561 u76 76) u79 79),(R (R Z561 u76 76) u79 79)⟩,⟨(R u62 (R u29 Z1509 29) 62),(R Z5672 u103 103),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u113 Z2555 113),(R Z6712 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3637,(R (R Z7696 u28 28) u64 64),Z3637,Z3637⟩⟩,⟨⟨Z968,Z5142,Z968,Z968⟩,⟨Z1770,(R Z5831 u103 103),Z1770,Z1770⟩,⟨(R u120 Z2815 120),Z6949,(R u120 Z2815 120),(R u120 Z2815 120)⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4377,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1206,Z5448,Z1206,Z1206⟩,⟨(R u106 Z2170 106),(R Z6250 u28 28),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u116 Z3093 116),Z7318,(R u116 Z3093 116),(R u116 Z3093 116)⟩⟩,⟨⟨Z300,Z4529,Z300,Z300⟩,⟨Z1409,Z5574,Z1409,Z1409⟩,⟨(R u45 (R u15 Z2395 15) 45),(R (R Z6492 u64 64) u88 88),(R u45 (R u15 Z2395 15) 45),(R u45 (R u15 Z2395 15) 45)⟩,⟨Z3463,(R Z7542 u104 104),Z3463,Z3463⟩⟩,⟨⟨(R u80 Z708 80),Z4707,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u29 Z1566 29),(R Z5709 u103 103),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2613 113),Z6770,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3690,(R Z7744 u104 104),Z3690,Z3690⟩⟩,⟨⟨(R (R Z1015 u28 28) u52 52),(R Z5169 u103 103),(R (R Z1015 u28 28) u52 52),(R (R Z1015 u28 28) u52 52)⟩,⟨Z1822,(R Z5988 u28 28),Z1822,Z1822⟩,⟨(R u49 Z2907 49),(R Z7008 u64 64),(R u49 Z2907 49),(R u49 Z2907 49)⟩,Z4146⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4404,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1316,Z5475,Z1316,Z1316⟩,⟨Z2209,Z6364,Z2209,Z2209⟩,⟨Z3258,(R Z7343 u28 28),Z3258,Z3258⟩⟩,⟨⟨(R u1 Z415 1),Z4565,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1463 u76 76),Z5608,(R Z1463 u76 76),(R Z1463 u76 76)⟩,⟨(R u49 Z2493 49),Z6536,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3531,(R (R Z7587 u28 28) u64 64),Z3531,Z3531⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5096,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),Z5742,(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,⟨(R u116 Z2674 116),(R (R Z6818 u28 28) u88 88),(R u116 Z2674 116),(R u116 Z2674 116)⟩,⟨Z3763,(R Z7848 u64 64),Z3763,Z3763⟩⟩,⟨⟨(R u93 Z1070 93),(R Z5332 u103 103),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u109 Z1906 109),Z6038,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u106 Z2986 106),Z7091,(R u106 Z2986 106),(R u106 Z2986 106)⟩,Z4172⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4310,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1144 u88 88),Z5387,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1975,(R Z6122 u88 88),Z1975,Z1975⟩,⟨Z3030,(R Z7180 u104 104),Z3030,Z3030⟩⟩,⟨⟨(R u1 Z195 1),Z4467,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1356,Z5522,Z1356,Z1356⟩,⟨(R (R (R u45 (R Z2312 u13 13) 45) u46 46) u61 61),Z6416,(R (R (R u45 (R Z2312 u13 13) 45) u46 46) u61 61),(R (R (R u45 (R Z2312 u13 13) 45) u46 46) u61 61)⟩,⟨Z3327,Z7496,Z3327,Z3327⟩⟩,⟨⟨(R u15 (R u12 Z513 12) 15),Z4609,(R u15 (R u12 Z513 12) 15),(R u15 (R u12 Z513 12) 15)⟩,⟨(R u93 Z1497 93),Z5654,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2527 49),(R (R Z6626 u64 64) u104 104),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3596,(R (R Z7651 u64 64) u88 88),Z3596,Z3596⟩⟩,⟨⟨Z932,Z5126,Z932,Z932⟩,⟨(R Z1734 u42 42),(R Z5793 u103 103),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u120 Z2772 120),(R (R Z6862 u64 64) u104 104),(R u120 Z2772 120),(R u120 Z2772 120)⟩,Z3855⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4347,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1186,Z5430,Z1186,Z1186⟩,⟨(R Z2052 u8 8),(R Z6192 u28 28),(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨Z3049,(R Z7257 u104 104),Z3049,Z3049⟩⟩,⟨⟨(R u72 Z277 72),Z4510,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1391,Z5546,Z1391,Z1391⟩,⟨(R u109 (R u106 Z2356 106) 109),(R Z6458 u88 88),(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,⟨Z3384,(R (R Z7521 u28 28) u64 64),Z3384,Z3384⟩⟩,⟨⟨(R u12 Z567 12),(R Z4648 u103 103),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u93 Z1529 93),Z5679,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨Z2575,(R Z6723 u104 104),Z2575,Z2575⟩,⟨Z3644,(R (R Z7707 u28 28) u104 104),Z3644,Z3644⟩⟩,⟨⟨Z980,Z5148,Z980,Z980⟩,⟨Z1789,Z5861,Z1789,Z1789⟩,⟨(R u120 Z2822 120),(R Z6958 u64 64),(R u120 Z2822 120),(R u120 Z2822 120)⟩,Z3883⟩⟩,⟨⟨⟨Z88,Z4384,Z88,Z88⟩,⟨(R (R Z1226 u8 8) u56 56),(R Z5456 u103 103),(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R u106 Z2182 106),(R Z6262 u104 104),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7323,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u15 Z320 15),Z4534,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1440,Z5585,Z1440,Z1440⟩,⟨(R u109 Z2409 109),(R Z6500 u28 28),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3488,Z7559,Z3488,Z3488⟩⟩,⟨⟨(R (R u15 (R Z746 u13 13) 15) u16 16),Z5075,(R (R u15 (R Z746 u13 13) 15) u16 16),(R (R u15 (R Z746 u13 13) 15) u16 16)⟩,⟨(R u93 Z1580 93),Z5716,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2617 113),(R Z6794 u88 88),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3706,(R Z7771 u104 104),Z3706,Z3706⟩⟩,⟨⟨Z1023,Z5182,Z1023,Z1023⟩,⟨(R u44 Z1829 44),(R Z5998 u104 104),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u113 Z2939 113),(R Z7042 u28 28),(R u113 Z2939 113),(R u113 Z2939 113)⟩,Z4151⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4422,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1330 u28 28),(R Z5482 u103 103),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R Z2237 u108 108),(R Z6372 u104 104),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3263,Z7353,Z3263,Z3263⟩⟩,⟨⟨Z455,Z4571,Z455,Z455⟩,⟨(R u29 Z1473 29),Z5614,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u113 Z2506 113),Z6554,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3545,(R Z7610 u104 104),Z3545,Z3545⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5102,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u80 Z1644 80),(R Z5753 u103 103),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u113 Z2708 113),(R (R Z6828 u64 64) u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3771⟩,⟨⟨(R u93 Z1083 93),Z5343,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1934,(R Z6054 u88 88),Z1934,Z1934⟩,⟨(R Z2994 u126 126),(R Z7099 u104 104),(R Z2994 u126 126),(R Z2994 u126 126)⟩,Z4186⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4260,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1107,Z5358,Z1107,Z1107⟩,⟨(R Z1945 u46 46),Z6066,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z3006,(R Z7119 u28 28),Z3006,Z3006⟩⟩,⟨⟨Z139,Z4435,Z139,Z139⟩,⟨Z1343,Z5496,Z1343,Z1343⟩,⟨(R u44 Z2247 44),Z6392,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R u120 Z3299 120),(R Z7374 u104 104),(R u120 Z3299 120),(R u120 Z3299 120)⟩⟩,⟨⟨(R u12 Z471 12),Z4587,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R u93 Z1486 93),Z5624,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2511 113),Z6582,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3560,(R Z7631 u64 64),Z3560,Z3560⟩⟩,⟨⟨Z907,Z5109,Z907,Z907⟩,⟨Z1659,(R Z5763 u103 103),Z1659,Z1659⟩,⟨Z2731,(R (R Z6838 u28 28) u64 64),Z2731,Z2731⟩,Z3813⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4322,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1152,(R Z5396 u103 103),Z1152,Z1152⟩,⟨Z1987,Z6134,Z1987,Z1987⟩,⟨Z3035,(R Z7207 u104 104),Z3035,Z3035⟩⟩,⟨⟨(R u65 Z233 65),Z4475,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1374,Z5531,Z1374,Z1374⟩,⟨(R u109 Z2317 109),Z6434,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3337,(R Z7503 u88 88),Z3337,Z3337⟩⟩,⟨⟨(R u15 Z524 15),Z4620,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u29 Z1502 29),Z5662,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2532 49),Z6684,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3617,(R Z7680 u88 88),Z3617,Z3617⟩⟩,⟨⟨Z943,Z5132,Z943,Z943⟩,⟨Z1751,Z5808,Z1751,Z1751⟩,⟨Z2787,(R Z6909 u104 104),Z2787,Z2787⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4358,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1195 u88 88),(R Z5435 u103 103),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R Z2107 u42 42),Z6214,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R (R (R Z3074 u28 28) u52 52) u64 64),(R Z7308 u88 88),(R (R (R Z3074 u28 28) u52 52) u64 64),(R (R (R Z3074 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u72 Z287 72),Z4518,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨Z1396,Z5554,Z1396,Z1396⟩,⟨(R u109 Z2364 109),(R Z6476 u88 88),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3452,(R Z7531 u104 104),Z3452,Z3452⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4684,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1553,Z5693,Z1553,Z1553⟩,⟨(R u49 Z2590 49),(R Z6753 u28 28),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3668,(R (R Z7729 u28 28) u64 64),Z3668,Z3668⟩⟩,⟨⟨Z988,Z5156,Z988,Z988⟩,⟨(R Z1813 u103 103),Z5974,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u120 Z2868 120),(R (R Z6981 u64 64) u88 88),(R u120 Z2868 120),(R u120 Z2868 120)⟩,Z4126⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4397,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u93 Z1286 93),Z5464,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u106 Z2187 106),Z6350,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u62 (R (R Z3183 u46 46) u61 61) 62),(R (R Z7332 u28 28) u88 88),(R u62 (R (R Z3183 u46 46) u61 61) 62),(R u62 (R (R Z3183 u46 46) u61 61) 62)⟩⟩,⟨⟨(R u72 Z380 72),Z4543,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1448,Z5595,Z1448,Z1448⟩,⟨(R u44 Z2440 44),(R Z6518 u28 28),(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨Z3498,(R (R Z7570 u88 88) u104 104),Z3498,Z3498⟩⟩,⟨⟨(R u80 (R u72 Z818 72) 80),Z5083,(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,⟨(R u93 Z1594 93),Z5724,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u120 (R u116 Z2665 116) 120),Z6803,(R u120 (R u116 Z2665 116) 120),(R u120 (R u116 Z2665 116) 120)⟩,⟨Z3738,Z7789,Z3738,Z3738⟩⟩,⟨⟨(R u116 Z1031 116),Z5317,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z1848,Z6016,Z1848,Z1848⟩,⟨(R u62 Z2957 62),(R Z7067 u64 64),(R u62 Z2957 62),(R u62 Z2957 62)⟩,(R Z4160 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4274,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1119,(R Z5374 u103 103),Z1119,Z1119⟩,⟨Z1967,Z6086,Z1967,Z1967⟩,⟨Z3016,(R Z7129 u104 104),Z3016,Z3016⟩⟩,⟨⟨(R u72 Z173 72),Z4446,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨Z1348,Z5507,Z1348,Z1348⟩,⟨(R u44 (R u12 Z2252 12) 44),(R Z6400 u64 64),(R u44 (R u12 Z2252 12) 44),(R u44 (R u12 Z2252 12) 44)⟩,⟨(R Z3313 u126 126),(R Z7394 u64 64),(R Z3313 u126 126),(R Z3313 u126 126)⟩⟩,⟨⟨(R u106 Z495 106),Z4597,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R u93 Z1490 93),(R Z5631 u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2515 113),Z6590,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3572,(R (R Z7638 u28 28) u88 88),Z3572,Z3572⟩⟩,⟨⟨Z922,Z5115,Z922,Z922⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5776,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u62 Z2751 62),(R Z6848 u104 104),(R u62 Z2751 62),(R u62 Z2751 62)⟩,Z3821⟩⟩,⟨⟨⟨Z35,Z4333,Z35,Z35⟩,⟨Z1160,Z5411,Z1160,Z1160⟩,⟨Z1999,Z6156,Z1999,Z1999⟩,⟨Z3042,(R (R Z7237 u64 64) u88 88),Z3042,Z3042⟩⟩,⟨⟨Z256,(R Z4484 u103 103),Z256,Z256⟩,⟨(R Z1381 u28 28),Z5536,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u109 Z2321 109),Z6444,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3353,(R Z7510 u88 88),Z3353,Z3353⟩⟩,⟨⟨Z558,(R Z4628 u103 103),Z558,Z558⟩,⟨(R u29 Z1506 29),Z5667,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u116 (R u113 Z2552 113) 116),Z6696,(R u116 (R u113 Z2552 113) 116),(R u116 (R u113 Z2552 113) 116)⟩,⟨Z3632,(R (R Z7687 u64 64) u88 88),Z3632,Z3632⟩⟩,⟨⟨Z960,Z5138,Z960,Z960⟩,⟨(R u106 Z1756 106),(R Z5825 u103 103),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨Z2805,Z6946,Z2805,Z2805⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4368,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1199 u88 88),Z5442,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u109 Z2121 109),Z6242,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z3085,(R Z7312 u104 104),Z3085,Z3085⟩⟩,⟨⟨Z291,(R Z4522 u103 103),Z291,Z291⟩,⟨Z1406,(R Z5563 u103 103),Z1406,Z1406⟩,⟨(R u45 Z2385 45),(R Z6486 u88 88),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3458,Z7537,Z3458,Z3458⟩⟩,⟨⟨(R (R Z692 u13 13) u16 16),Z4699,(R (R Z692 u13 13) u16 16),(R (R Z692 u13 13) u16 16)⟩,⟨(R u29 Z1557 29),Z5701,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u116 (R u113 Z2604 113) 116),(R Z6763 u64 64),(R u116 (R u113 Z2604 113) 116),(R u116 (R u113 Z2604 113) 116)⟩,⟨Z3682,Z7736,Z3682,Z3682⟩⟩,⟨⟨Z995,Z5164,Z995,Z995⟩,⟨Z1818,(R Z5982 u88 88),Z1818,Z1818⟩,⟨Z2893,(R Z6993 u104 104),Z2893,Z2893⟩,Z4138⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4401,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u93 Z1299 93),Z5470,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u44 Z2198 44),(R Z6358 u28 28),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R Z3237 u61 61),(R Z7340 u88 88),(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨(R (R (R u72 Z402 72) u88 88) u104 104),Z4556,(R (R (R u72 Z402 72) u88 88) u104 104),(R (R (R u72 Z402 72) u88 88) u104 104)⟩,⟨Z1457,Z5603,Z1457,Z1457⟩,⟨(R (R Z2482 u104 104) u108 108),(R (R Z6530 u28 28) u64 64),(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,⟨Z3505,(R Z7579 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5092,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),(R Z5731 u103 103),(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u120 (R u116 Z2671 116) 120),(R Z6810 u104 104),(R u120 (R u116 Z2671 116) 120),(R u120 (R u116 Z2671 116) 120)⟩,⟨Z3758,(R (R Z7814 u64 64) u104 104),Z3758,Z3758⟩⟩,⟨⟨(R u29 Z1044 29),Z5322,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u45 Z1873 45),Z6030,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u106 Z2975 106),Z7085,(R u106 Z2975 106),(R u106 Z2975 106)⟩,Z4169⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4294,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1140,Z5381,Z1140,Z1140⟩,⟨(R Z1972 u104 104),Z6114,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z3026,Z7165,Z3026,Z3026⟩⟩,⟨⟨(R u72 Z186 72),Z4452,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨Z1353,Z5516,Z1353,Z1353⟩,⟨(R u44 (R u12 Z2262 12) 44),(R Z6408 u28 28),(R u44 (R u12 Z2262 12) 44),(R u44 (R u12 Z2262 12) 44)⟩,⟨Z3320,Z7491,Z3320,Z3320⟩⟩,⟨⟨(R u106 Z505 106),Z4602,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R u93 Z1494 93),Z5644,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2519 113),(R Z6612 u104 104),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3591,(R (R (R Z7642 u28 28) u64 64) u88 88),Z3591,Z3591⟩⟩,⟨⟨Z929,Z5121,Z929,Z929⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5787,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u120 Z2763 120),(R Z6858 u104 104),(R u120 Z2763 120),(R u120 Z2763 120)⟩,Z3847⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4340 u103 103),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1170,(R Z5423 u103 103),Z1170,Z1170⟩,⟨Z2032,(R Z6186 u88 88),Z2032,Z2032⟩,⟨Z3046,(R (R Z7247 u28 28) u64 64),Z3046,Z3046⟩⟩,⟨⟨(R Z270 u8 8),Z4495,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R Z1385 u28 28),Z5542,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u109 Z2325 109),(R (R Z6452 u28 28) u88 88),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3375,(R (R Z7514 u28 28) u104 104),Z3375,Z3375⟩⟩,⟨⟨(R Z562 u76 76),(R Z4638 u103 103),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u62 (R u29 Z1510 29) 62),Z5674,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u113 Z2556 113),Z6717,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3639,(R (R Z7697 u28 28) u104 104),Z3639,Z3639⟩⟩,⟨⟨Z969,Z5143,Z969,Z969⟩,⟨Z1783,(R Z5836 u103 103),Z1783,Z1783⟩,⟨(R u120 Z2817 120),Z6950,(R u120 Z2817 120),(R u120 Z2817 120)⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4378,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1212,Z5449,Z1212,Z1212⟩,⟨(R u106 Z2171 106),(R Z6252 u28 28),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u116 Z3096 116),(R Z7319 u64 64),(R u116 Z3096 116),(R u116 Z3096 116)⟩⟩,⟨⟨(R u15 Z314 15),Z4530,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1410,Z5576,Z1410,Z1410⟩,⟨(R u45 Z2396 45),(R Z6494 u28 28),(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3464,(R Z7543 u104 104),Z3464,Z3464⟩⟩,⟨⟨(R u80 Z709 80),Z4708,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u29 (R u15 Z1567 15) 29),Z5711,(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨(R u113 Z2614 113),(R Z6771 u104 104),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3691,(R (R Z7747 u64 64) u104 104),Z3691,Z3691⟩⟩,⟨⟨Z1017,(R Z5171 u103 103),Z1017,Z1017⟩,⟨(R u44 Z1823 44),Z5990,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u113 Z2921 113),(R (R Z7015 u64 64) u104 104),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z4147⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4410,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1327,Z5476,Z1327,Z1327⟩,⟨Z2233,Z6366,Z2233,Z2233⟩,⟨Z3259,(R Z7344 u28 28),Z3259,Z3259⟩⟩,⟨⟨(R u65 Z434 65),Z4566,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1464 u76 76),(R Z5609 u103 103),(R Z1464 u76 76),(R Z1464 u76 76)⟩,⟨(R u49 Z2497 49),(R Z6538 u104 104),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3536,(R Z7589 u104 104),Z3536,Z3536⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5097,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u80 Z1638 80),Z5744,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u116 Z2678 116),(R Z6820 u88 88),(R u116 Z2678 116),(R u116 Z2678 116)⟩,⟨Z3764,Z7849,Z3764,Z3764⟩⟩,⟨⟨(R u93 Z1076 93),Z5334,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u109 Z1917 109),Z6046,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2987,Z7092,Z2987,Z2987⟩,Z4178⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4314,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1145 u88 88),Z5389,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R Z1976 u104 104),(R Z6124 u88 88),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z3031,(R Z7187 u64 64),Z3031,Z3031⟩⟩,⟨⟨(R u1 Z207 1),Z4468,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1357,(R Z5524 u103 103),Z1357,Z1357⟩,⟨(R u109 Z2313 109),(R Z6418 u104 104),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3328,Z7498,Z3328,Z3328⟩⟩,⟨⟨(R u15 (R u12 Z517 12) 15),Z4610,(R u15 (R u12 Z517 12) 15),(R u15 (R u12 Z517 12) 15)⟩,⟨(R u93 Z1498 93),(R Z5655 u103 103),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2528 49),(R (R Z6628 u64 64) u104 104),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3613,(R (R Z7652 u88 88) u104 104),Z3613,Z3613⟩⟩,⟨⟨Z933,Z5127,Z933,Z933⟩,⟨Z1735,(R Z5795 u103 103),Z1735,Z1735⟩,⟨(R u120 Z2773 120),Z6876,(R u120 Z2773 120),(R u120 Z2773 120)⟩,Z3856⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4348,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1187,Z5431,Z1187,Z1187⟩,⟨(R (R Z2053 u8 8) u56 56),Z6194,(R (R Z2053 u8 8) u56 56),(R (R Z2053 u8 8) u56 56)⟩,⟨Z3050,(R Z7264 u64 64),Z3050,Z3050⟩⟩,⟨⟨Z282,Z4511,Z282,Z282⟩,⟨Z1392,Z5548,Z1392,Z1392⟩,⟨(R u109 Z2357 109),(R Z6460 u88 88),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3385,Z7522,Z3385,Z3385⟩⟩,⟨⟨(R u44 (R u12 Z569 12) 44),Z4675,(R u44 (R u12 Z569 12) 44),(R u44 (R u12 Z569 12) 44)⟩,⟨(R u93 Z1531 93),(R Z5681 u103 103),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2586 49),Z6735,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3645,(R (R Z7708 u28 28) u104 104),Z3645,Z3645⟩⟩,⟨⟨Z981,(R Z5149 u103 103),Z981,Z981⟩,⟨Z1791,Z5867,Z1791,Z1791⟩,⟨Z2828,(R Z6959 u88 88),Z2828,Z2828⟩,Z3885⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4386,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1254,Z5458,Z1254,Z1254⟩,⟨(R (R u106 Z2183 106) u108 108),Z6274,(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7324 u104 104),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z323 u8 8),Z4535,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1441,Z5587,Z1441,Z1441⟩,⟨(R u109 Z2411 109),(R (R Z6502 u28 28) u104 104),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3489,(R Z7563 u64 64),Z3489,Z3489⟩⟩,⟨⟨(R (R u15 (R Z747 u13 13) 15) u16 16),Z5076,(R (R u15 (R Z747 u13 13) 15) u16 16),(R (R u15 (R Z747 u13 13) 15) u16 16)⟩,⟨(R u93 Z1581 93),(R Z5717 u103 103),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u120 (R u116 Z2659 116) 120),(R Z6795 u28 28),(R u120 (R u116 Z2659 116) 120),(R u120 (R u116 Z2659 116) 120)⟩,⟨Z3726,(R Z7772 u104 104),Z3726,Z3726⟩⟩,⟨⟨(R u116 Z1024 116),Z5184,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨Z1831,(R Z6000 u104 104),Z1831,Z1831⟩,⟨Z2942,Z7054,Z2942,Z2942⟩,Z4152⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4426,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1333 u28 28),(R Z5483 u103 103),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨(R Z2238 u108 108),Z6382,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u120 Z3295 120),(R Z7354 u104 104),(R u120 Z3295 120),(R u120 Z3295 120)⟩⟩,⟨⟨Z459,Z4572,Z459,Z459⟩,⟨(R u29 Z1477 29),Z5616,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u113 Z2507 113),Z6562,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3546,(R (R Z7611 u64 64) u104 104),Z3546,Z3546⟩⟩,⟨⟨Z883,Z5103,Z883,Z883⟩,⟨Z1645,Z5755,Z1645,Z1645⟩,⟨(R u113 Z2714 113),(R Z6829 u28 28),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3773⟩,⟨⟨Z1091,(R Z5344 u103 103),Z1091,Z1091⟩,⟨Z1936,(R Z6056 u88 88),Z1936,Z1936⟩,⟨Z2999,(R Z7106 u64 64),Z2999,Z2999⟩,Z4187⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4262,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1108,Z5367,Z1108,Z1108⟩,⟨(R Z1946 u46 46),(R Z6070 u104 104),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z3009,(R (R Z7120 u28 28) u104 104),Z3009,Z3009⟩⟩,⟨⟨Z141,Z4436,Z141,Z141⟩,⟨Z1344,Z5498,Z1344,Z1344⟩,⟨(R u44 Z2248 44),Z6394,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u120 Z3307 120),(R Z7375 u104 104),(R u120 Z3307 120),(R u120 Z3307 120)⟩⟩,⟨⟨(R u12 Z473 12),Z4588,(R u12 Z473 12),(R u12 Z473 12)⟩,⟨(R u93 Z1487 93),(R Z5626 u103 103),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2512 113),Z6584,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3563,(R (R Z7633 u28 28) u88 88),Z3563,Z3563⟩⟩,⟨⟨Z908,Z5110,Z908,Z908⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5765 u103 103),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2734,Z6839,Z2734,Z2734⟩,Z3816⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4326,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1154,Z5403,Z1154,Z1154⟩,⟨Z1993,(R Z6138 u104 104),Z1993,Z1993⟩,⟨Z3037,(R Z7216 u28 28),Z3037,Z3037⟩⟩,⟨⟨(R u65 Z239 65),Z4476,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1375,Z5532,Z1375,Z1375⟩,⟨(R u109 Z2318 109),Z6436,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3339,(R (R Z7504 u88 88) u104 104),Z3339,Z3339⟩⟩,⟨⟨(R u15 Z525 15),(R Z4625 u103 103),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u29 Z1503 29),Z5663,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u116 (R u113 Z2549 113) 116),(R Z6686 u64 64),(R u116 (R u113 Z2549 113) 116),(R u116 (R u113 Z2549 113) 116)⟩,⟨Z3618,(R (R Z7684 u64 64) u88 88),Z3618,Z3618⟩⟩,⟨⟨Z944,Z5133,Z944,Z944⟩,⟨(R u106 Z1752 106),Z5810,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2801,Z6918,Z2801,Z2801⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4360,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1196 u88 88),Z5437,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u109 (R u106 Z2110 106) 109),Z6218,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨(R u116 Z3080 116),(R Z7309 u28 28),(R u116 Z3080 116),(R u116 Z3080 116)⟩⟩,⟨⟨(R u72 Z288 72),Z4519,(R u72 Z288 72),(R u72 Z288 72)⟩,⟨Z1401,Z5556,Z1401,Z1401⟩,⟨Z2382,(R Z6478 u88 88),Z2382,Z2382⟩,⟨Z3454,Z7534,Z3454,Z3454⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4690,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1554 29),Z5695,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2591 49),Z6755,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3672,(R Z7730 u28 28),Z3672,Z3672⟩⟩,⟨⟨Z989,Z5159,Z989,Z989⟩,⟨(R Z1814 u103 103),Z5976,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u120 (R u116 Z2871 116) 120),(R Z6982 u28 28),(R u120 (R u116 Z2871 116) 120),(R u120 (R u116 Z2871 116) 120)⟩,Z4130⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4398,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u93 Z1287 93),(R Z5465 u103 103),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R (R u106 Z2188 106) u108 108),Z6352,(R (R u106 Z2188 106) u108 108),(R (R u106 Z2188 106) u108 108)⟩,⟨Z3211,(R Z7334 u88 88),Z3211,Z3211⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z4550,(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨Z1450,Z5598,Z1450,Z1450⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),(R Z6520 u28 28),(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩,⟨Z3500,(R Z7575 u88 88),Z3500,Z3500⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z5089,(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨Z1606,(R Z5726 u103 103),Z1606,Z1606⟩,⟨(R u120 (R u116 Z2666 116) 120),(R Z6805 u64 64),(R u120 (R u116 Z2666 116) 120),(R u120 (R u116 Z2666 116) 120)⟩,⟨Z3739,(R Z7795 u64 64),Z3739,Z3739⟩⟩,⟨⟨(R u116 Z1035 116),Z5318,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R u116 Z1854 116),Z6022,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u62 Z2959 62),Z7082,(R u62 Z2959 62),(R u62 Z2959 62)⟩,Z4166⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4278,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1127,Z5376,Z1127,Z1127⟩,⟨Z1968,Z6088,Z1968,Z1968⟩,⟨Z3017,(R Z7137 u104 104),Z3017,Z3017⟩⟩,⟨⟨(R u72 Z174 72),Z4447,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z1349,Z5510,Z1349,Z1349⟩,⟨(R u44 Z2259 44),(R Z6402 u88 88),(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z3317,(R Z7396 u64 64),Z3317,Z3317⟩⟩,⟨⟨Z502,Z4599,Z502,Z502⟩,⟨(R u93 Z1491 93),Z5638,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2516 113),(R Z6598 u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3574,(R (R Z7639 u28 28) u88 88),Z3574,Z3574⟩⟩,⟨⟨Z923,Z5116,Z923,Z923⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5778,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u62 Z2752 62),Z6851,(R u62 Z2752 62),(R u62 Z2752 62)⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4334,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1164,Z5420,Z1164,Z1164⟩,⟨Z2001,Z6178,Z2001,Z2001⟩,⟨Z3043,(R Z7238 u28 28),Z3043,Z3043⟩⟩,⟨⟨Z265,Z4490,Z265,Z265⟩,⟨(R Z1382 u28 28),Z5537,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u109 Z2322 109),(R Z6446 u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3357,(R (R Z7511 u64 64) u88 88),Z3357,Z3357⟩⟩,⟨⟨(R (R Z559 u76 76) u79 79),(R Z4631 u103 103),(R (R Z559 u76 76) u79 79),(R (R Z559 u76 76) u79 79)⟩,⟨(R u62 (R u29 Z1507 29) 62),Z5669,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u113 Z2553 113),(R Z6700 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3633,(R Z7688 u28 28),Z3633,Z3633⟩⟩,⟨⟨Z962,Z5139,Z962,Z962⟩,⟨Z1761,(R Z5827 u103 103),Z1761,Z1761⟩,⟨Z2807,(R Z6947 u88 88),Z2807,Z2807⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4370,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1202,Z5443,Z1202,Z1202⟩,⟨(R u109 Z2122 109),(R Z6246 u88 88),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u116 Z3087 116),Z7315,(R u116 Z3087 116),(R u116 Z3087 116)⟩⟩,⟨⟨Z293,(R Z4523 u103 103),Z293,Z293⟩,⟨Z1407,(R Z5565 u103 103),Z1407,Z1407⟩,⟨(R u45 (R u15 Z2386 15) 45),(R Z6488 u88 88),(R u45 (R u15 Z2386 15) 45),(R u45 (R u15 Z2386 15) 45)⟩,⟨Z3460,(R Z7538 u64 64),Z3460,Z3460⟩⟩,⟨⟨(R (R (R Z694 u13 13) u16 16) u46 46),Z4700,(R (R (R Z694 u13 13) u16 16) u46 46),(R (R (R Z694 u13 13) u16 16) u46 46)⟩,⟨(R u29 Z1564 29),Z5706,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u116 (R u113 Z2605 113) 116),Z6766,(R u116 (R u113 Z2605 113) 116),(R u116 (R u113 Z2605 113) 116)⟩,⟨Z3684,(R Z7740 u64 64),Z3684,Z3684⟩⟩,⟨⟨Z1001,(R Z5166 u103 103),Z1001,Z1001⟩,⟨Z1819,(R Z5984 u88 88),Z1819,Z1819⟩,⟨(R u49 Z2895 49),(R Z7000 u64 64),(R u49 Z2895 49),(R u49 Z2895 49)⟩,Z4140⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4402,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1304,Z5472,Z1304,Z1304⟩,⟨(R u44 Z2199 44),(R Z6360 u28 28),(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨Z3242,(R Z7341 u88 88),Z3242,Z3242⟩⟩,⟨⟨Z406,(R Z4558 u103 103),Z406,Z406⟩,⟨(R Z1460 u76 76),Z5605,(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨(R u49 Z2490 49),(R (R Z6532 u28 28) u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3506,(R (R Z7580 u28 28) u104 104),Z3506,Z3506⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5093,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1630 u16 16) u64 64),Z5738,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u120 (R u116 Z2672 116) 120),Z6815,(R u120 (R u116 Z2672 116) 120),(R u120 (R u116 Z2672 116) 120)⟩,⟨Z3759,Z7844,Z3759,Z3759⟩⟩,⟨⟨(R u29 Z1050 29),Z5330,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1894,Z6034,Z1894,Z1894⟩,⟨Z2976,Z7086,Z2976,Z2976⟩,Z4170⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4302,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1142 u88 88),Z5384,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R Z1973 u104 104),Z6116,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z3028,(R Z7169 u64 64),Z3028,Z3028⟩⟩,⟨⟨(R Z191 u76 76),Z4458,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1354,Z5518,Z1354,Z1354⟩,⟨(R u44 (R Z2263 u42 42) 44),Z6410,(R u44 (R Z2263 u42 42) 44),(R u44 (R Z2263 u42 42) 44)⟩,⟨Z3321,Z7492,Z3321,Z3321⟩⟩,⟨⟨(R Z506 u76 76),Z4603,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u93 Z1495 93),Z5646,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2521 113),(R Z6614 u104 104),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3593,(R Z7643 u88 88),Z3593,Z3593⟩⟩,⟨⟨Z930,Z5122,Z930,Z930⟩,⟨Z1712,(R Z5790 u103 103),Z1712,Z1712⟩,⟨(R u120 Z2764 120),(R Z6859 u104 104),(R u120 Z2764 120),(R u120 Z2764 120)⟩,Z3848⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4345,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1172,Z5425,Z1172,Z1172⟩,⟨Z2035,(R Z6188 u88 88),Z2035,Z2035⟩,⟨Z3047,Z7248,Z3047,Z3047⟩⟩,⟨⟨(R u72 Z275 72),Z4496,(R u72 Z275 72),(R u72 Z275 72)⟩,⟨Z1388,(R Z5543 u103 103),Z1388,Z1388⟩,⟨(R u109 Z2326 109),(R Z6454 u88 88),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3378,(R Z7517 u28 28),Z3378,Z3378⟩⟩,⟨⟨(R (R Z563 u76 76) u79 79),(R Z4640 u103 103),(R (R Z563 u76 76) u79 79),(R (R Z563 u76 76) u79 79)⟩,⟨(R u93 Z1527 93),Z5675,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2557 113),(R Z6719 u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3641,(R Z7701 u28 28),Z3641,Z3641⟩⟩,⟨⟨Z970,Z5145,Z970,Z970⟩,⟨Z1787,Z5854,Z1787,Z1787⟩,⟨(R u120 Z2818 120),(R Z6951 u104 104),(R u120 Z2818 120),(R u120 Z2818 120)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4380,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1223 u56 56),Z5451,(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨(R u106 Z2179 106),Z6254,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R Z3101 u108 108),(R Z7320 u88 88),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R u15 Z315 15),Z4531,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1411,Z5578,Z1411,Z1411⟩,⟨(R u45 (R u15 Z2397 15) 45),(R Z6496 u28 28),(R u45 (R u15 Z2397 15) 45),(R u45 (R u15 Z2397 15) 45)⟩,⟨Z3465,(R Z7544 u104 104),Z3465,Z3465⟩⟩,⟨⟨Z722,Z4726,Z722,Z722⟩,⟨(R u29 Z1568 29),Z5712,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2615 113),Z6775,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3697,Z7761,Z3697,Z3697⟩⟩,⟨⟨Z1018,Z5178,Z1018,Z1018⟩,⟨Z1825,Z5994,Z1825,Z1825⟩,⟨(R u113 Z2928 113),Z7029,(R u113 Z2928 113),(R u113 Z2928 113)⟩,Z4148⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4418,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1328 u28 28),Z5478,(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨Z2235,Z6368,Z2235,Z2235⟩,⟨Z3260,(R (R Z7345 u28 28) u104 104),Z3260,Z3260⟩⟩,⟨⟨(R u65 Z440 65),Z4567,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1465 u76 76),Z5611,(R Z1465 u76 76),(R Z1465 u76 76)⟩,⟨(R u49 Z2498 49),(R Z6540 u104 104),(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3540,(R Z7597 u104 104),Z3540,Z3540⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5099,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1639,Z5746,Z1639,Z1639⟩,⟨(R u49 Z2682 49),(R (R Z6821 u88 88) u104 104),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3765,(R Z7852 u64 64),Z3765,Z3765⟩⟩,⟨⟨(R u93 Z1077 93),Z5335,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1920 u103 103),Z6048,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u106 Z2988 106),Z7093,(R u106 Z2988 106),(R u106 Z2988 106)⟩,Z4179⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4316,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1146,(R Z5391 u103 103),Z1146,Z1146⟩,⟨Z1982,(R Z6126 u28 28),Z1982,Z1982⟩,⟨Z3032,(R Z7203 u88 88),Z3032,Z3032⟩⟩,⟨⟨(R u65 Z221 65),Z4470,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1358,Z5526,Z1358,Z1358⟩,⟨(R u109 Z2314 109),(R Z6420 u104 104),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3333,(R Z7500 u64 64),Z3333,Z3333⟩⟩,⟨⟨(R u15 (R u12 Z518 12) 15),Z4611,(R u15 (R u12 Z518 12) 15),(R u15 (R u12 Z518 12) 15)⟩,⟨(R u93 Z1499 93),Z5657,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2529 49),Z6674,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3614,(R (R Z7659 u64 64) u88 88),Z3614,Z3614⟩⟩,⟨⟨Z934,Z5128,Z934,Z934⟩,⟨(R Z1736 u42 42),Z5802,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u120 Z2776 120),(R Z6880 u64 64),(R u120 Z2776 120),(R u120 Z2776 120)⟩,Z3859⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4350,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1191,Z5432,Z1191,Z1191⟩,⟨(R (R Z2055 u8 8) u56 56),Z6198,(R (R Z2055 u8 8) u56 56),(R (R Z2055 u8 8) u56 56)⟩,⟨Z3051,(R (R Z7271 u64 64) u104 104),Z3051,Z3051⟩⟩,⟨⟨(R u72 Z284 72),Z4514,(R u72 Z284 72),(R u72 Z284 72)⟩,⟨Z1393,Z5550,Z1393,Z1393⟩,⟨(R u109 Z2359 109),(R (R Z6462 u88 88) u104 104),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3433,(R Z7523 u104 104),Z3433,Z3433⟩⟩,⟨⟨(R u44 (R u12 Z574 12) 44),Z4676,(R u44 (R u12 Z574 12) 44),(R u44 (R u12 Z574 12) 44)⟩,⟨(R u93 Z1532 93),(R Z5682 u103 103),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2587 49),(R Z6740 u104 104),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3647,(R (R (R Z7711 u28 28) u64 64) u104 104),Z3647,Z3647⟩⟩,⟨⟨Z984,Z5151,Z984,Z984⟩,⟨Z1800,Z5954,Z1800,Z1800⟩,⟨Z2831,(R (R Z6971 u28 28) u88 88),Z2831,Z2831⟩,Z3886⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4388,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u29 Z1255 29),Z5459,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R (R u106 Z2184 106) u108 108),Z6278,(R (R u106 Z2184 106) u108 108),(R (R u106 Z2184 106) u108 108)⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),Z7328,(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u72 Z329 72),Z4536,(R u72 Z329 72),(R u72 Z329 72)⟩,⟨Z1443,Z5589,Z1443,Z1443⟩,⟨(R u109 Z2420 109),(R (R Z6504 u28 28) u104 104),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3491,Z7564,Z3491,Z3491⟩⟩,⟨⟨(R (R u15 (R Z748 u13 13) 15) u16 16),Z5078,(R (R u15 (R Z748 u13 13) 15) u16 16),(R (R u15 (R Z748 u13 13) 15) u16 16)⟩,⟨(R u93 Z1583 93),Z5719,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u120 (R u116 Z2660 116) 120),Z6797,(R u120 (R u116 Z2660 116) 120),(R u120 (R u116 Z2660 116) 120)⟩,⟨Z3729,(R Z7773 u104 104),Z3729,Z3729⟩⟩,⟨⟨(R u116 Z1025 116),Z5186,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u44 Z1833 44),Z6010,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨Z2946,Z7055,Z2946,Z2946⟩,Z4154⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4430,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1335,(R Z5485 u103 103),Z1335,Z1335⟩,⟨(R Z2239 u108 108),Z6384,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3296,(R Z7361 u64 64),Z3296,Z3296⟩⟩,⟨⟨(R u12 Z460 12),Z4578,(R u12 Z460 12),(R u12 Z460 12)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z5619,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R u113 Z2508 113),(R Z6568 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3547,Z7625,Z3547,Z3547⟩⟩,⟨⟨Z894,Z5104,Z894,Z894⟩,⟨(R u80 Z1648 80),Z5758,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u113 Z2719 113),(R Z6830 u28 28),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3774⟩,⟨⟨Z1095,Z5346,Z1095,Z1095⟩,⟨Z1937,(R Z6058 u28 28),Z1937,Z1937⟩,⟨Z3000,(R (R Z7107 u28 28) u88 88),Z3000,Z3000⟩,Z4188⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31008 ok31008)
