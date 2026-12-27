import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s28278 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 86871082516496) (lf 57349) (lf 57349)) (node (lf 131403384938639) (lf 9150485886046581620800) (lf 131403384938639) (lf 131403384938639)) (node (lf 7852433491) (lf 7674593213570546450452) (lf 7852433491) (lf 7852433491)) (lf 7986913395)) (node (node (lf 13490004103) (lf 1294366) (lf 13490004103) (lf 13490004103)) (node (lf 516157) (lf 1130494775464869902) (lf 516157) (lf 516157)) (node (lf 1728667) (lf 127554355527716) (lf 1728667) (lf 1728667)) (lf 66528440393833)) (node (node (lf 14161436819) (lf 117661435084876) (lf 14161436819) (lf 14161436819)) (node (lf 11953940561512800755716) (lf 1130538759688732742) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 15906676933) (lf 17181818990) (lf 15906676933) (lf 15906676933)) (lf 3514795)) (node (node (lf 12148121765) (lf 7527136367765052981292) (lf 12148121765) (lf 12148121765)) (node (lf 15772262603) (lf 78074720927756) (lf 15772262603) (lf 15772262603)) (node (lf 110016382146554406048989228) (lf 1153052360450097232) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3227975))) (node (node (node (lf 4630585349) (lf 6715389541134645952528) (lf 4630585349) (lf 4630585349)) (node (lf 16308953267) (lf 116561655005256) (lf 16308953267) (lf 16308953267)) (node (lf 1761367) (lf 8560181044298291658772) (lf 1761367) (lf 1761367)) (lf 68727329169461)) (node (node (lf 13624500363) (lf 138550008840236) (lf 13624500363) (lf 13624500363)) (node (lf 2056371) (lf 1130511268676403222) (lf 2056371) (lf 2056371)) (node (lf 1135030266232471756) (lf 135251071254566) (lf 1135030266232471756) (lf 1135030266232471756)) (lf 140754200477940)) (node (node (lf 10671546515) (lf 131956428636256) (lf 10671546515) (lf 10671546515)) (node (lf 1468220762355195910) (lf 8707502788712033533960) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 6912794663) (lf 140751447654456) (lf 6912794663) (lf 6912794663)) (lf 3277079)) (node (node (lf 15503646887) (lf 109962840309806) (lf 15503646887) (lf 15503646887)) (node (lf 130306155323589) (lf 8560181039900245147660) (lf 130306155323589) (lf 130306155323589)) (lf 139104127393965) (lf 3473761))) (node (node (node (lf 7231862348606289805445) (lf 7084369458605781860368) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1098981675319574692) (lf 131955623329876) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1108003719927611542) (lf 114359276273686) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 139104664461493)) (node (node (lf 918828891648401540) (lf 116560312827956) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 16980091053) (lf 1269816) (lf 16980091053) (lf 16980091053)) (node (lf 15101305041) (lf 15570108472) (lf 15101305041) (lf 15101305041)) (lf 139104664527037)) (node (node (lf 7896026205551422750854) (lf 9150395795362336374814) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 44535120453641) (lf 129751499767816) (lf 44535120453641) (lf 44535120453641)) (node (lf 13282196222757368004680) (lf 8707800059272789360708) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3309863)) (node (node (lf 3020251147) (lf 7896107282434980642868) (lf 3020251147) (lf 3020251147)) (node (lf 62127843418185) (lf 747675607227482126) (lf 62127843418185) (lf 62127843418185)) (lf 131957436268774) (lf 3162479))) (node (node (node (lf 10134610055) (lf 112159850332176) (lf 10134610055) (lf 10134610055)) (node (lf 135801968418983) (lf 137997836550152) (lf 135801968418983) (lf 135801968418983)) (node (lf 1549304248956272712) (lf 7674737329858134196246) (lf 1549304248956272712) (lf 1549304248956272712)) (lf 7986667575)) (node (node (lf 1187857) (lf 1572928) (lf 1187857) (lf 1187857)) (node (lf 864796144030826654) (lf 16510050422) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1876069) (lf 135253218738246) (lf 1876069) (lf 1876069)) (lf 141303956250817)) (node (node (lf 12819095695) (lf 138549069316126) (lf 12819095695) (lf 12819095695)) (node (lf 110514274869385) (lf 8707754990291166740488) (lf 110514274869385) (lf 110514274869385)) (node (lf 16175145161) (lf 9002947965552190685254) (lf 16175145161) (lf 16175145161)) (lf 3522875)) (node (node (lf 103915460010125) (lf 7379562420672666271798) (lf 103915460010125) (lf 103915460010125)) (node (lf 132506252353737) (lf 936826793187803150) (lf 132506252353737) (lf 132506252353737)) (lf 141303419363565) (lf 3342711)))) (node (node (node (node (lf 1161938600137375748) (lf 100065222246416) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 1071952929991475342) (lf 116561118134336) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 7852433429) (lf 127553281785876) (lf 7852433429) (lf 7852433429)) (lf 16577880275)) (node (node (lf 1187977) (lf 136350046027806) (lf 1187977) (lf 1187977)) (node (lf 11584834534455200006170) (lf 1130493676355878932) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1810525) (lf 17181212708) (lf 1810525) (lf 1810525)) (lf 66528440295481)) (node (node (lf 12147925139) (lf 1736788) (lf 12147925139) (lf 12147925139)) (node (lf 112713432342661) (lf 1130533264412213352) (lf 112713432342661) (lf 112713432342661)) (node (lf 15369543845) (lf 936856480001851448) (lf 15369543845) (lf 15369543845)) (lf 3211529)) (node (node (lf 15369412773) (lf 9150449846254446313516) (lf 15369412773) (lf 15369412773)) (node (lf 1679437) (lf 7305586270103599759372) (lf 1679437) (lf 1679437)) (node (lf 139104127639757) (lf 9003074085033454960744) (lf 139104127639757) (lf 139104127639757)) (lf 3539277))) (node (node (node (lf 4630683653) (lf 7084333429808762830864) (lf 4630683653) (lf 4630683653)) (node (lf 31339638464533) (lf 9298113886230101524552) (lf 31339638464533) (lf 31339638464533)) (node (lf 7986667543) (lf 1153035863748902932) (lf 7986667543) (lf 7986667543)) (lf 136905641320661)) (node (node (lf 95117487743115) (lf 112161863598126) (lf 95117487743115) (lf 95117487743115)) (node (lf 1548349) (lf 11007123492) (lf 1548349) (lf 1548349)) (node (lf 6510338079) (lf 8707745999584586399782) (lf 6510338079) (lf 6510338079)) (lf 2072827)) (node (node (lf 12282224791) (lf 7527046288075924013086) (lf 12282224791) (lf 12282224791)) (node (lf 118210990497927) (lf 1153002877594271752) (lf 118210990497927) (lf 118210990497927)) (node (lf 15638257831) (lf 1108013059601662008) (lf 15638257831) (lf 15638257831)) (lf 3440927)) (node (node (lf 11208532105) (lf 131953073193006) (lf 11208532105) (lf 11208532105)) (node (lf 130306155323533) (lf 1153035863212032012) (lf 130306155323533) (lf 130306155323533)) (lf 9298240007368015970476) (lf 3162467))) (node (node (node (lf 2617319431) (lf 9150404794865009737744) (lf 2617319431) (lf 2617319431)) (node (lf 1499191) (lf 136355548954736) (lf 1499191) (lf 1499191)) (node (lf 5839167561) (lf 134150485868566) (lf 5839167561) (lf 5839167561)) (lf 9298276040563618513076)) (node (node (lf 25840603750407) (lf 138550545711156) (lf 25840603750407) (lf 25840603750407)) (node (lf 4362592287) (lf 13288824902) (lf 4362592287) (lf 4362592287)) (node (lf 843877) (lf 108864805060676) (lf 843877) (lf 843877)) (lf 9445872513899808129212)) (node (node (lf 1220745) (lf 7896026205547059920926) (lf 1220745) (lf 1220745)) (node (lf 5436416069) (lf 882780298319167496) (lf 5436416069) (lf 5436416069)) (node (lf 132506789404873) (lf 1153035866970128452) (lf 132506789404873) (lf 132506789404873)) (lf 3457325)) (node (node (lf 15772000427) (lf 9298059832039456702516) (lf 15772000427) (lf 15772000427)) (node (lf 62127843418129) (lf 8560036925811680657422) (lf 62127843418129) (lf 62127843418129)) (lf 131957436235950) (lf 3375473))) (node (node (node (lf 13355901063) (lf 131951059927056) (lf 13355901063) (lf 13355901063)) (node (lf 855784546461073558) (lf 936833943771676680) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 12765570287955020955674) (lf 8560226081394077073430) (lf 12765570287955020955674) (lf 12765570287955020955674)) (lf 136905775440087)) (node (node (lf 44531361882121) (lf 136352327729216) (lf 44531361882121) (lf 44531361882121)) (node (lf 1441187619047702584) (lf 2097403) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7047258149) (lf 130855843250256) (lf 7047258149) (lf 7047258149)) (lf 1157563659344150720)) (node (node (lf 1581215) (lf 8855401012569777553438) (lf 1581215) (lf 1581215)) (node (lf 128107132035269) (lf 8781587002582412951560) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040960235) (lf 9003056051943247773766) (lf 16040960235) (lf 16040960235)) (lf 3440961)) (node (node (lf 1062952877763674276) (lf 9298023804341949300790) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1080978823225868432) (lf 8560172033800502018062) (lf 1080978823225868432) (lf 1080978823225868432)) (lf 141303419363537) (lf 3375485)))) (node (node (node (node (lf 1138823) (lf 1179664) (lf 1138823) (lf 1138823)) (node (lf 1466419) (lf 9298113881832055013440) (lf 1466419) (lf 1466419)) (node (lf 134705007206597) (lf 135249863294996) (lf 134705007206597) (lf 134705007206597)) (lf 2007157)) (node (node (lf 1138699) (lf 100067101294636) (lf 1138699) (lf 1138699)) (node (lf 1548443) (lf 1130511268542185492) (lf 1548443) (lf 1548443)) (node (lf 8389369941) (lf 1153030367264423972) (lf 8389369941) (lf 8389369941)) (lf 8121131065)) (node (node (lf 14295408773) (lf 2031736) (lf 14295408773) (lf 14295408773)) (node (lf 117111747289221) (lf 76974940848136) (lf 117111747289221) (lf 117111747289221)) (node (lf 7986815079) (lf 1044943972181000248) (lf 7986815079) (lf 7986815079)) (lf 3162383)) (node (node (lf 1026919682631049348) (lf 136350985551916) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 100344827939109294114947084) (lf 114358605185036) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 132507057823949) (lf 1153055660595642472) (lf 132507057823949) (lf 132507057823949)) (lf 3277145))) (node (node (node (lf 11074084997) (lf 9150368766067990708240) (lf 11074084997) (lf 11074084997)) (node (lf 93091568025198314593337380) (lf 136353133035596) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 135804116164759) (lf 90170020102166) (lf 135804116164759) (lf 135804116164759)) (lf 134706483601589)) (node (node (lf 112709673787525) (lf 123156980039726) (lf 112709673787525) (lf 112709673787525)) (node (lf 4094074925) (lf 1130512369127571492) (lf 4094074925) (lf 4094074925)) (node (lf 15101321431) (lf 9076734924254977064998) (lf 15101321431) (lf 15101321431)) (lf 1711436585663037532)) (node (node (lf 14429905047) (lf 7527055295275178770462) (lf 14429905047) (lf 14429905047)) (node (lf 1035945575462789254) (lf 1153011673687425032) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 16577781959) (lf 140753863868472) (lf 16577781959) (lf 16577781959)) (lf 3195173)) (node (node (lf 11141415048) (lf 7379517383576880857140) (lf 11141415048) (lf 11141415048)) (node (lf 8707854109071898132676) (lf 6124985643284297842702) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 7584211051) (lf 3342691))) (node (node (node (lf 4764852231) (lf 7822284257551779889168) (lf 4764852231) (lf 4764852231)) (node (lf 65424767508503) (lf 9298167936022699835476) (lf 65424767508503) (lf 65424767508503)) (node (lf 8120885321) (lf 936831191234314262) (lf 8120885321) (lf 8120885321)) (lf 9298276040562678857908)) (node (node (lf 96217938911371) (lf 1490998) (lf 96217938911371) (lf 96217938911371)) (node (lf 4228243487) (lf 15570526312) (lf 4228243487) (lf 4228243487)) (node (lf 1594336947366314084) (lf 130855037943876) (lf 1594336947366314084) (lf 1594336947366314084)) (lf 210014103650366)) (node (node (lf 1302683) (lf 109961766567966) (lf 1302683) (lf 1302683)) (node (lf 4899512329) (lf 7305793433487435923464) (lf 4899512329) (lf 4899512329)) (node (lf 15638257865) (lf 9003074065242245660740) (lf 15638257865) (lf 15638257865)) (lf 3391797)) (node (node (lf 1053937981860438154) (lf 116560312827956) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 62128917192721) (lf 107761669537806) (lf 62128917192721) (lf 62128917192721)) (lf 62129856946257) (lf 3539313))) (node (node (node (lf 40133315338247) (lf 9298113855443775946768) (lf 40133315338247) (lf 40133315338247)) (node (lf 1107989974220062870) (lf 1130538755527983112) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 2056413) (lf 9076843001849941131286) (lf 2056413) (lf 2056413)) (lf 135805189939383)) (node (node (lf 114908697059465) (lf 116561655005256) (lf 114908697059465) (lf 114908697059465)) (node (lf 17248559295) (lf 138005084799032) (lf 17248559295) (lf 17248559295)) (node (lf 7852564517) (lf 129757942218856) (lf 7852564517) (lf 7852564517)) (lf 3187075)) (node (node (lf 1843393) (lf 7379508371979579588652) (lf 1843393) (lf 1843393)) (node (lf 1044949476249747652) (lf 8707908112678497615880) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 16040943787) (lf 9076897071433748742214) (lf 16040943787) (lf 16040943787)) (lf 3547567)) (node (node (lf 1062952877763625100) (lf 7822338321638029361206) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 14430150867) (lf 8781541969884674048014) (lf 14430150867) (lf 14430150867)) (lf 141303419314385) (lf 3506557)))) (node (node (node (node (lf 1089541) (lf 136349106503696) (lf 1089541) (lf 1089541)) (node (lf 12282405043) (lf 9298276011418640646208) (lf 12282405043) (lf 12282405043)) (node (lf 990909030104334484) (lf 7674728321559367811092) (lf 990909030104334484) (lf 990909030104334484)) (lf 68727597867061)) (node (node (lf 11476770955) (lf 1409068) (lf 11476770955) (lf 11476770955)) (node (lf 1564827) (lf 1130493676490096662) (lf 1564827) (lf 1564827)) (node (lf 16980386013) (lf 108862791794726) (lf 16980386013) (lf 16980386013)) (lf 141303956300009)) (node (node (lf 1237015) (lf 138552693194836) (lf 1237015) (lf 1237015)) (node (lf 1026937276696404100) (lf 8707493781512778776584) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 7449927751) (lf 1062963868517138488) (lf 7449927751) (lf 7449927751)) (lf 3457297)) (node (node (lf 12282355879) (lf 7896026214343152943150) (lf 12282355879) (lf 12282355879)) (node (lf 130305886871749) (lf 7305793435686459179020) (lf 130305886871749) (lf 130305886871749)) (lf 132507057627309) (lf 3539291))) (node (node (node (lf 13221601413) (lf 98965710602256) (lf 13221601413) (lf 13221601413)) (node (lf 103915996881045) (lf 9298113888429124780108) (lf 103915996881045) (lf 103915996881045)) (node (lf 135804116066455) (lf 7674593214670058078230) (lf 135804116066455) (lf 135804116066455)) (lf 136905641205973)) (node (node (lf 918813498284261508) (lf 105565196386356) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12953559213) (lf 11141341222) (lf 12953559213) (lf 12953559213)) (node (lf 1843297) (lf 1153055656166457382) (lf 1843297) (lf 1843297)) (lf 141304224719085)) (node (node (lf 100615985488007) (lf 9297942726354516951070) (lf 100615985488007) (lf 100615985488007)) (node (lf 4899528773) (lf 107761266884616) (lf 4899528773) (lf 4899528773)) (node (lf 1908841) (lf 8707755023276515573828) (lf 1908841) (lf 1908841)) (lf 3162407)) (node (node (lf 15570616456) (lf 7822284277342989189172) (lf 15570616456) (lf 15570616456)) (node (lf 8707854107422429315212) (lf 9076464695083194810382) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 7449927727) (lf 3260777))) (node (node (node (lf 9597689991) (lf 109960827043856) (lf 9597689991) (lf 9597689991)) (node (lf 93696104730989123407855654) (lf 9298276037806919712880) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 8120967241) (lf 7674728322658879438870) (lf 8120967241) (lf 8120967241)) (lf 7986896983)) (node (node (lf 783705509597364358) (lf 136351656640566) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 12953575599) (lf 15973179502) (lf 12953575599) (lf 12953575599)) (node (lf 1925351) (lf 127556637229126) (lf 1925351) (lf 1925351)) (lf 141304224686305)) (node (node (lf 10551960982613777399830) (lf 7822338308443889827870) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 57729796874249) (lf 9002893888271801679880) (lf 57729796874249) (lf 57729796874249)) (node (lf 16712016101) (lf 1153056757691367492) (lf 16712016101) (lf 16712016101)) (lf 3277113)) (node (node (lf 11068532865973856059428) (lf 9150593965840568942644) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 132505178579145) (lf 129751902421006) (lf 132505178579145) (lf 132505178579145)) (lf 1657386792662171728) (lf 3309941))) (node (node (node (lf 1188989885118226438) (lf 100066161770526) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 66524816023607) (lf 891797947766325260) (lf 66524816023607) (lf 66524816023607)) (node (lf 2056415) (lf 11006312484) (lf 2056415) (lf 2056415)) (lf 9150697582724241866934)) (node (node (lf 1543675923) (lf 136352864600136) (lf 1543675923) (lf 1543675923)) (node (lf 46734412161093) (lf 1130533261996294212) (lf 46734412161093) (lf 46734412161093)) (node (lf 16443580645) (lf 130857722298476) (lf 16443580645) (lf 16443580645)) (lf 3293443)) (node (node (lf 55528894341157) (lf 100067101294636) (lf 55528894341157) (lf 55528894341157)) (node (lf 1044949476249747592) (lf 1153051256106614792) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 68727060930637) (lf 8781695128555888640080) (lf 68727060930637) (lf 68727060930637)) (lf 3293509)) (node (node (lf 96218744414351) (lf 9150666024534118629430) (lf 96218744414351) (lf 96218744414351)) (node (lf 14430134419) (lf 82473304375316) (lf 14430134419) (lf 14430134419)) (lf 1153054011731837136) (lf 3408255))))) (node (node (node (node (node (lf 155653) (lf 94567664025616) (lf 155653) (lf 155653)) (node (lf 131404458745999) (lf 112163071557696) (lf 131404458745999) (lf 131404458745999)) (node (lf 6241820741) (lf 9932570644) (lf 6241820741) (lf 6241820741)) (lf 16577896691)) (node (node (lf 9731907717) (lf 116558836432926) (lf 9731907717) (lf 9731907717)) (node (lf 499763) (lf 10403037198) (lf 499763) (lf 499763)) (node (lf 2056395) (lf 129753378816036) (lf 2056395) (lf 2056395)) (lf 8121147509)) (node (node (lf 7748434236364146507923) (lf 131955086458956) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11953940565910847266820) (lf 140750777180230) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 15906676901) (lf 17181868148) (lf 15906676901) (lf 15906676901)) (lf 3547567)) (node (node (lf 11611185285) (lf 7822284272944942678060) (lf 11611185285) (lf 11611185285)) (node (lf 13758980235) (lf 639588116658765836) (lf 13758980235) (lf 13758980235)) (node (lf 139104396091627) (lf 9076897076931306881104) (lf 139104396091627) (lf 139104396091627)) (lf 3260743))) (node (node (node (lf 2483134469) (lf 94567664025616) (lf 2483134469) (lf 2483134469)) (node (lf 16308920467) (lf 117661166649416) (lf 16308920467) (lf 16308920467)) (node (lf 7986667603) (lf 1153030366190682132) (lf 7986667603) (lf 7986667603)) (lf 112434676557187077582389300)) (node (node (lf 7453250302387237781643) (lf 98967723868206) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1400987) (lf 1130512368188047382) (lf 1400987) (lf 1400987)) (node (lf 1826911) (lf 17181229094) (lf 1826911) (lf 1826911)) (lf 136905708437736)) (node (node (lf 12282159251) (lf 136355548954736) (lf 12282159251) (lf 12282159251)) (node (lf 1468229558448218118) (lf 9076437670186895654920) (lf 1468229558448218118) (lf 1468229558448218118)) (node (lf 16040927463) (lf 1062977062656868408) (lf 16040927463) (lf 16040927463)) (lf 3326231)) (node (node (lf 100617059360903) (lf 112161863598126) (lf 100617059360903) (lf 100617059360903)) (node (lf 114912724033677) (lf 9076689873965052117004) (lf 114912724033677) (lf 114912724033677)) (lf 9298240007368016167116) (lf 3490145))) (node (node (node (lf 1105927) (lf 100065222246416) (lf 1105927) (lf 1105927)) (node (lf 1098981675319574676) (lf 136353669906516) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1108007568553853078) (lf 127553416003606) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 139104664330421)) (node (node (lf 1171471) (lf 117659824472116) (lf 1171471) (lf 1171471)) (node (lf 1564735) (lf 2056248) (lf 1564735) (lf 1564735)) (node (lf 17248821469) (lf 15972810808) (lf 17248821469) (lf 17248821469)) (lf 9445872513900345131228)) (node (node (lf 1237141) (lf 9297969747952281223198) (lf 1237141) (lf 1237141)) (node (lf 7047028807) (lf 130851011411976) (lf 7047028807) (lf 7047028807)) (node (lf 13282196226605860044872) (lf 8781587035567761784900) (lf 13282196226605860044872) (lf 13282196226605860044872)) (lf 3326247)) (node (node (lf 7181017131) (lf 8265042163909842763828) (lf 7181017131) (lf 7181017131)) (node (lf 44535388905489) (lf 7231871352502177021966) (lf 44535388905489) (lf 44535388905489)) (lf 1080995317913796782) (lf 3211631))) (node (node (node (lf 11208351879) (lf 8855355968876922372112) (lf 11208351879) (lf 11208351879)) (node (lf 105015642742935) (lf 882790748243132424) (lf 105015642742935) (lf 105015642742935)) (node (lf 1549304248956256328) (lf 8560181045397803286550) (lf 1549304248956256328) (lf 1549304248956256328)) (lf 113038991888536552793096246)) (node (node (lf 9346855575561) (lf 116561118134336) (lf 9346855575561) (lf 9346855575561)) (node (lf 1581121) (lf 16846340214) (lf 1581121) (lf 1581121)) (node (lf 7315726437) (lf 17181491270) (lf 7315726437) (lf 7315726437)) (lf 141303419248833)) (node (node (lf 14966579343) (lf 8855392005370522796062) (lf 14966579343) (lf 14966579343)) (node (lf 128107132035271) (lf 1153030365385375752) (lf 128107132035271) (lf 128107132035271)) (node (lf 16712016073) (lf 9076734941847163109446) (lf 16712016073) (lf 16712016073)) (lf 3350935)) (node (node (lf 130304812884133) (lf 7896071254737473241142) (lf 130304812884133) (lf 130304812884133)) (node (lf 132505178546321) (lf 140747018272782) (lf 132505178546321) (lf 132505178546321)) (lf 132507192107217) (lf 3449251)))) (node (node (node (node (lf 1106053) (lf 105562780467216) (lf 1106053) (lf 1106053)) (node (lf 1071961176664260750) (lf 131954281152576) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 64327135043605) (lf 129752305074196) (lf 64327135043605) (lf 64327135043605)) (lf 16577880243)) (node (node (lf 13490069641) (lf 138549069316126) (lf 13490069641) (lf 13490069641)) (node (lf 1564861) (lf 10403086356) (lf 1564861) (lf 1564861)) (node (lf 6510321749) (lf 1153029267752779812) (lf 6510321749) (lf 6510321749)) (lf 8121147449)) (node (node (lf 14295408787) (lf 1753174) (lf 14295408787) (lf 14295408787)) (node (lf 125908377215173) (lf 140753058881640) (lf 125908377215173) (lf 125908377215173)) (node (lf 9003074085041038983332) (lf 1098986069003108408) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3260681)) (node (node (lf 99517413499013) (lf 7822320301741961707564) (lf 99517413499013) (lf 99517413499013)) (node (lf 44535388872717) (lf 7674521151578461880332) (lf 44535388872717) (lf 44535388872717)) (node (lf 139104127639725) (lf 1153051262549065832) (lf 139104127639725) (lf 139104127639725)) (lf 3178833))) (node (node (node (lf 4630814725) (lf 95667175669776) (lf 4630814725) (lf 4630814725)) (node (lf 64325255864357) (lf 9150548940839411433544) (lf 64325255864357) (lf 64325255864357)) (node (lf 65426780905495) (lf 8707908119275567382548) (lf 65426780905495) (lf 65426780905495)) (lf 136905641320629)) (node (node (lf 112709673787531) (lf 1425454) (lf 112709673787531) (lf 112709673787531)) (node (lf 4362575925) (lf 16845668388) (lf 4362575925) (lf 4362575925)) (node (lf 778327) (lf 1153029267886997542) (lf 778327) (lf 778327)) (lf 2056435)) (node (node (lf 14429708439) (lf 94568603549726) (lf 14429708439) (lf 14429708439)) (node (lf 126458200129735) (lf 8707538817509052563464) (lf 126458200129735) (lf 126458200129735)) (node (lf 16577847527) (lf 140753058463800) (lf 16577847527) (lf 16577847527)) (lf 3473695)) (node (node (lf 15637733541) (lf 136351119769646) (lf 15637733541) (lf 15637733541)) (node (lf 130306960629957) (lf 9003056020057410568204) (lf 130306960629957) (lf 130306960629957)) (lf 9298226494919463764140) (lf 3195235))) (node (node (node (lf 4764803079) (lf 7379562399781945344016) (lf 4764803079) (lf 4764803079)) (node (lf 65424767508531) (lf 138555109113976) (lf 65424767508531) (lf 65424767508531)) (node (lf 8120885333) (lf 135249997512726) (lf 8120885333) (lf 8120885333)) (lf 9298276040563618382004)) (node (node (lf 9961448974183116652550) (lf 105565330604086) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 532543) (lf 16845946950) (lf 532543) (lf 532543)) (node (lf 942181) (lf 114362363281476) (lf 942181) (lf 942181)) (lf 9335178535360133824700)) (node (node (lf 10067542152) (lf 7379562407478526738462) (lf 10067542152) (lf 10067542152)) (node (lf 57729796874309) (lf 936823494652919816) (lf 57729796874309) (lf 57729796874309)) (node (lf 16175145191) (lf 8707908145663846449220) (lf 16175145191) (lf 16175145191)) (lf 3522861)) (node (node (lf 11745452171) (lf 112162266251316) (lf 11745452171) (lf 11745452171)) (node (lf 62128917192777) (lf 8781397854696597929998) (lf 62128917192777) (lf 62128917192777)) (lf 131407344877742) (lf 3408241))) (node (node (node (lf 13356032135) (lf 136349106503696) (lf 13356032135) (lf 13356032135)) (node (lf 1107989974220161190) (lf 1044920334828765192) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1827037) (lf 9076734915458884042774) (lf 1827037) (lf 1827037)) (lf 136905775440055)) (node (node (lf 1225023080250834952) (lf 138551351017536) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 175926223028284) (lf 138001863180344) (lf 175926223028284) (lf 175926223028284)) (node (lf 7852630117) (lf 134154378182736) (lf 7852630117) (lf 7852630117)) (lf 1157563658807279808)) (node (node (lf 1843359) (lf 9298239963929923944478) (lf 1843359) (lf 1843359)) (node (lf 114912455598217) (lf 9002947931467330224136) (lf 114912455598217) (lf 114912455598217)) (node (lf 15906726091) (lf 9076843028238220197958) (lf 15906726091) (lf 15906726091)) (lf 3473729)) (node (node (lf 1062944631225090188) (lf 7896107283534492270646) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1080987069898653840) (lf 1153029266276384782) (lf 1080987069898653840) (lf 1080987069898653840)) (lf 141303419347177) (lf 3391869)))) (node (node (node (node (lf 1204359) (lf 116557896908816) (lf 1204359) (lf 1204359)) (node (lf 3691421747) (lf 8855401031261475225664) (lf 3691421747) (lf 3691421747)) (node (lf 121510330671253) (lf 17181081620) (lf 121510330671253) (lf 121510330671253)) (lf 66528306159669)) (node (node (lf 1006739467) (lf 105564659515436) (lf 1006739467) (lf 1006739467)) (node (lf 2056381) (lf 1130512368053829652) (lf 2056381) (lf 2056381)) (node (lf 8389369933) (lf 1153049058962374692) (lf 8389369933) (lf 8389369933)) (lf 8121032761)) (node (node (lf 14295670933) (lf 2064508) (lf 14295670933) (lf 14295670933)) (node (lf 1026937276964864197) (lf 630578718380752904) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 7047274567) (lf 1107994367903711288) (lf 7047274567) (lf 7047274567)) (lf 3211535)) (node (node (lf 1368103) (lf 8855392013067104190508) (lf 1368103) (lf 1368103)) (node (lf 114912724082885) (lf 17181016076) (lf 114912724082885) (lf 114912724082885)) (node (lf 132507057823917) (lf 1153056760107286632) (lf 132507057823917) (lf 132507057823917)) (lf 3293529))) (node (node (node (lf 13221568645) (lf 6715425569931664982032) (lf 13221568645) (lf 13221568645)) (node (lf 99517816152213) (lf 138552156323916) (lf 99517816152213) (lf 99517816152213)) (node (lf 135804653068487) (lf 7305649325995941199894) (lf 135804653068487) (lf 135804653068487)) (lf 139104933028069)) (node (node (lf 112711552868493) (lf 131953073193006) (lf 112711552868493) (lf 112711552868493)) (node (lf 8389107765) (lf 1130537657895387172) (lf 8389107765) (lf 8389107765)) (node (lf 15101321375) (lf 1153035864956862502) (lf 15101321375) (lf 15101321375)) (lf 1711436585663037500)) (node (node (lf 100615985488019) (lf 95668115193886) (lf 100615985488019) (lf 100615985488019)) (node (lf 126458200121478) (lf 8707610875103090622472) (lf 126458200121478) (lf 126458200121478)) (node (lf 16577781927) (lf 140753998102584) (lf 16577781927) (lf 16577781927)) (lf 3260709)) (node (node (lf 15570616484) (lf 7896026217641687826484) (lf 15570616484) (lf 15570616484)) (node (lf 8117504253868195217548) (lf 81373390077966) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 7584211047) (lf 3539301))) (node (node (node (lf 2617434119) (lf 9150449830861283524624) (lf 2617434119) (lf 2617434119)) (node (lf 65424633258007) (lf 9150666041026793046100) (lf 65424633258007) (lf 65424633258007)) (node (lf 6510256201) (lf 1107967979624529942) (lf 6510256201) (lf 6510256201)) (lf 2023543)) (node (node (lf 96217938911367) (lf 116560447045686) (lf 96217938911367) (lf 96217938911367)) (node (lf 516143) (lf 16846225512) (lf 516143) (lf 516143)) (node (lf 1892581) (lf 135253084520516) (lf 1892581) (lf 1892581)) (lf 141304224751857)) (node (node (lf 1269907) (lf 7822320294045380313118) (lf 1269907) (lf 1269907)) (node (lf 57729259970569) (lf 7674728314962298044424) (lf 57729259970569) (lf 57729259970569)) (node (lf 136905372803301) (lf 1153051260133146692) (lf 136905372803301) (lf 136905372803301)) (lf 3424567)) (node (node (lf 1417261) (lf 136351522422836) (lf 1417261) (lf 1417261)) (node (lf 12396644407632368042000) (lf 108861181181966) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 62129856913489) (lf 3195253))) (node (node (node (lf 40133315338245) (lf 9298275985030361579536) (lf 40133315338245) (lf 40133315338245)) (node (lf 9076653868811560468630) (lf 140747891343368) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1810587) (lf 9076897045045469675542) (lf 1810587) (lf 1810587)) (lf 1117028513516142806)) (node (node (lf 14026940557) (lf 117661166649416) (lf 14026940557) (lf 14026940557)) (node (lf 17248559293) (lf 138005219033144) (lf 17248559293) (lf 17248559293)) (node (lf 6778560549) (lf 130857453863016) (lf 6778560549) (lf 6778560549)) (lf 3195139)) (node (node (lf 123158188507280) (lf 98967589650476) (lf 123158188507280) (lf 123158188507280)) (node (lf 936859236700815496) (lf 1153049057083326472) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 9224444023324234301610) (lf 1153055658313941062) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3178821)) (node (node (lf 1433647) (lf 8855355989767643299894) (lf 1433647) (lf 1433647)) (node (lf 16309199059) (lf 9076689875064563744782) (lf 16309199059) (lf 16309199059)) (lf 9445818464107210014928) (lf 3539325)))) (node (node (node (node (lf 872488965) (lf 138548129792016) (lf 872488965) (lf 872488965)) (node (lf 12148170899) (lf 7822338331533634011208) (lf 12148170899) (lf 12148170899)) (node (lf 1098999269653364884) (lf 8560172037099036901396) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 66528306044981)) (node (node (lf 13624254603) (lf 116559775957036) (lf 13624254603) (lf 13624254603)) (node (lf 2056383) (lf 10403102742) (lf 2056383) (lf 2056383)) (node (lf 14832804045) (lf 114360350015526) (lf 14832804045) (lf 14832804045)) (lf 141303956283625)) (node (node (lf 30238650327059) (lf 131955757547606) (lf 30238650327059) (lf 30238650327059)) (node (lf 1026937276964839556) (lf 78074452492296) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 7449927719) (lf 1071971067906097208) (lf 7449927719) (lf 7449927719)) (lf 3195157)) (node (node (lf 11745419399) (lf 7379562416274619760686) (lf 11745419399) (lf 11745419399)) (node (lf 112713566560397) (lf 7674728317161321299980) (lf 112713566560397) (lf 112713566560397)) (lf 139104127590605) (lf 3318163))) (node (node (node (lf 11074183301) (lf 7822230214356251344912) (lf 11074183301) (lf 11074183301)) (node (lf 134702859460773) (lf 8855401037858544992332) (lf 134702859460773) (lf 134702859460773)) (node (lf 1108007568553951430) (lf 10066788374) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 136905641205941)) (node (node (lf 7527046280383705464964) (lf 109963242962996) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 16980123837) (lf 16845684774) (lf 16980123837) (lf 16980123837)) (node (lf 1585320401457348688) (lf 13153894456) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 141304224719069)) (node (node (lf 118208171532423) (lf 7527082316872943042590) (lf 118208171532423) (lf 118208171532423)) (node (lf 57729259987013) (lf 108860778528776) (lf 57729259987013) (lf 57729259987013)) (node (lf 66528037642313) (lf 9002902928456405270596) (lf 66528037642313) (lf 66528037642313)) (lf 3211559)) (node (node (lf 15570600072) (lf 9150449850652492824628) (lf 15570600072) (lf 15570600072)) (node (lf 8707854109071898083468) (lf 82472901722126) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 13503521126143666995246) (lf 3309929))) (node (node (node (lf 10134560903) (lf 7822320286348798918672) (lf 10134560903) (lf 10134560903)) (node (lf 93696104730989123407855638) (lf 1130493675550572552) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1549291054145634376) (lf 8560172038198548529174) (lf 1549291054145634376) (lf 1549291054145634376)) (lf 7986896951)) (node (node (lf 783713206245908618) (lf 138550679928886) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 12819292335) (lf 16846274670) (lf 12819292335) (lf 12819292335)) (node (lf 1990887) (lf 129755660517446) (lf 1990887) (lf 1990887)) (lf 141304224686273)) (node (node (lf 10551960982613777399822) (lf 116558836432926) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 7047028745) (lf 1153029265873731592) (lf 7047028745) (lf 7047028745)) (node (lf 15638241481) (lf 8560226107782356140102) (lf 15638241481) (lf 15638241481)) (lf 3309881)) (node (node (lf 11068532865973856059404) (lf 9298167918430513791028) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 114912724066449) (lf 135249460641806) (lf 114912724066449) (lf 114912724066449)) (lf 1657386792662138960) (lf 3162487))) (node (node (node (lf 1188989885118226436) (lf 105563719991326) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 66524816023605) (lf 1044920335097200652) (lf 66524816023605) (lf 66524816023605)) (node (lf 1826971) (lf 107763145932836) (lf 1826971) (lf 1826971)) (lf 1117028512710705334)) (node (node (lf 12013707411) (lf 138551887888456) (lf 12013707411) (lf 12013707411)) (node (lf 42336097181701) (lf 140750642962500) (lf 42336097181701) (lf 42336097181701)) (node (lf 15638241477) (lf 135255768875116) (lf 15638241477) (lf 15638241477)) (lf 3318163)) (node (node (lf 55528357404677) (lf 7822239236948668891180) (lf 55528357404677) (lf 55528357404677)) (node (lf 1044949476249731208) (lf 1153052355618258952) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 68727060930605) (lf 9003056057440805912656) (lf 68727060930605) (lf 68727060930605)) (lf 3342661)) (node (node (lf 131403384971431) (lf 109964048269376) (lf 131403384971431) (lf 131403384971431)) (node (lf 16309182611) (lf 7674521155976508391444) (lf 16309182611) (lf 16309182611)) (lf 1153054011731804368) (lf 3441023))))) (node (node (node (node (node (lf 155655) (lf 95667175669776) (lf 155655) (lf 155655)) (node (lf 855780147877691534) (lf 7822338327135587500096) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 7852433477) (lf 108861583835156) (lf 7852433477) (lf 7852433477)) (lf 16443662547)) (node (node (lf 1122437) (lf 117658348077086) (lf 1122437) (lf 1122437)) (node (lf 516139) (lf 16845488142) (lf 516139) (lf 516139)) (node (lf 1663131) (lf 130852890460196) (lf 1663131) (lf 1663131)) (lf 66528440393785)) (node (node (lf 1243039678052057092) (lf 136353133035596) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 11953940565911115702276) (lf 1044949473161969744) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 16443547845) (lf 17181884534) (lf 16443547845) (lf 16443547845)) (lf 3383707)) (node (node (lf 15369347237) (lf 7896071249239915102252) (lf 15369347237) (lf 15369347237)) (node (lf 15772246155) (lf 7231763265011608305676) (lf 15772246155) (lf 15772246155)) (node (lf 132507057873101) (lf 1153055658985029712) (lf 132507057873101) (lf 132507057873101)) (lf 3293511))) (node (node (node (lf 4630618117) (lf 9150359758868735950864) (lf 4630618117) (lf 4630618117)) (node (lf 1089971177462849682) (lf 131954818023496) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 7986667591) (lf 8560226080294565445652) (lf 7986667591) (lf 7986667591)) (lf 112434528969722038816768052)) (node (node (lf 1155085) (lf 100067235512366) (lf 1155085) (lf 1155085)) (node (lf 2056363) (lf 1130533258909286422) (lf 2056363) (lf 2056363)) (node (lf 6510338135) (lf 936839987327336486) (lf 6510338135) (lf 6510338135)) (lf 140754200477928)) (node (node (lf 14429642899) (lf 138554572243056) (lf 14429642899) (lf 14429642899)) (node (lf 12027736550504451858438) (lf 1152999579059339272) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 16577798375) (lf 1071984262045827128) (lf 16577798375) (lf 16577798375)) (lf 3359007)) (node (node (lf 127005875364007) (lf 8855355985369596788782) (lf 127005875364007) (lf 127005875364007)) (node (lf 130306960662733) (lf 8560226075896518934540) (lf 130306960662733) (lf 130306960662733)) (lf 9298240007368016167084) (lf 3514795))) (node (node (node (lf 1006706695) (lf 7822239221555506102288) (lf 1006706695) (lf 1006706695)) (node (lf 1098977826827436180) (lf 138552693194836) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 9076798001593970114710) (lf 129752439291926) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 134705544077493)) (node (node (lf 25840603766799) (lf 131953475846196) (lf 25840603766799) (lf 25840603766799)) (node (lf 4362592311) (lf 13154607172) (lf 4362592311) (lf 4362592311)) (node (lf 17248821457) (lf 16509747256) (lf 17248821457) (lf 17248821457)) (lf 9445872513900345131196)) (node (node (lf 10134659209) (lf 100066161770526) (lf 10134659209) (lf 10134659209)) (node (lf 4899528713) (lf 135249057988616) (lf 4899528713) (lf 4899528713)) (node (lf 13282196226605860028488) (lf 9002947964452679057476) (lf 13282196226605860028488) (lf 13282196226605860028488)) (lf 3375405)) (node (node (lf 11745468587) (lf 8855337974269622157364) (lf 11745468587) (lf 11745468587)) (node (lf 62128917192781) (lf 7305658328797149446158) (lf 62128917192781) (lf 62128917192781)) (lf 1080995317913796782) (lf 3285391))) (node (node (node (lf 13355835527) (lf 9150503874056812068880) (lf 13355835527) (lf 13355835527)) (node (lf 135802505322663) (lf 1130511267736879112) (lf 135802505322663) (lf 135802505322663)) (node (lf 778333) (lf 9002902903167637831702) (lf 778333) (lf 778333)) (lf 136905775538391)) (node (node (lf 44531361898509) (lf 117660629778496) (lf 44531361898509) (lf 44531361898509)) (node (lf 1441187619047702584) (lf 2097179) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7852597349) (lf 127557308317776) (lf 7852597349) (lf 7852597349)) (lf 1157563659344281824)) (node (node (lf 8191210140077751713934) (lf 9150539910550412492830) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 114912455614601) (lf 8560226073697495678984) (lf 114912455614601) (lf 114912455614601)) (node (lf 9150666052579048063176) (lf 1153035867104346182) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3375425)) (node (node (lf 130303739076749) (lf 8855301946572114755638) (lf 130303739076749) (lf 130303739076749)) (node (lf 132506252353681) (lf 7305793436785970806798) (lf 132506252353681) (lf 132506252353681)) (lf 141303419363561) (lf 3187075)))) (node (node (node (node (lf 1138821) (lf 109960827043856) (lf 1138821) (lf 1138821)) (node (lf 1071961176664227982) (lf 136352327729216) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 134704470319301) (lf 130851816718356) (lf 134704470319301) (lf 134704470319301)) (lf 16309182643)) (node (node (lf 13490069641) (lf 95669054717996) (lf 13490069641) (lf 13490069641)) (node (lf 1548467) (lf 16845537300) (lf 1548467) (lf 1548467)) (node (lf 6510321741) (lf 8560181053094384680996) (lf 6510321741) (lf 6510321741)) (lf 8121131113)) (node (node (lf 117110136283283) (lf 1835104) (lf 117110136283283) (lf 117110136283283)) (node (lf 117111478853765) (lf 1130537662727225452) (lf 117111478853765) (lf 117111478853765)) (node (lf 1892455) (lf 140750642249784) (lf 1892455) (lf 1892455)) (lf 3293449)) (node (node (lf 125906229502117) (lf 8855337969871575646252) (lf 125906229502117) (lf 125906229502117)) (node (lf 59928820162573) (lf 107761535320076) (lf 59928820162573) (lf 59928820162573)) (node (lf 130307900154029) (lf 1153052362060709992) (lf 130307900154029) (lf 130307900154029)) (lf 3178841))) (node (node (node (lf 9463472261) (lf 7822203192758487072784) (lf 9463472261) (lf 9463472261)) (node (lf 64325255864341) (lf 9298122893429356281928) (lf 64325255864341) (lf 64325255864341)) (node (lf 135804116164807) (lf 1153049057888632852) (lf 135804116164807) (lf 135804116164807)) (lf 139104664576213)) (node (node (lf 112711552835723) (lf 116559910174766) (lf 112711552835723) (lf 112711552835723)) (node (lf 4362575917) (lf 137999715598372) (lf 4362575917) (lf 4362575917)) (node (lf 6376054815) (lf 1153030367398641702) (lf 6376054815) (lf 6376054815)) (lf 2056427)) (node (node (lf 12282159239) (lf 7822194193255813709854) (lf 12282159239) (lf 12282159239)) (node (lf 117661167575174) (lf 1153003977105915912) (lf 117661167575174) (lf 117661167575174)) (node (lf 16040911047) (lf 1071986461069115448) (lf 16040911047) (lf 16040911047)) (lf 3490079)) (node (node (lf 15637733513) (lf 138550143057966) (lf 15637733513) (lf 15637733513)) (node (lf 121509793800333) (lf 1153049057351761932) (lf 121509793800333) (lf 121509793800333)) (lf 9298240007367613317292) (lf 3228003))) (node (node (node (lf 1543626759) (lf 7527136352371890192400) (lf 1543626759) (lf 1543626759)) (node (lf 31339772698647) (lf 9298122900026426048596) (lf 31339772698647) (lf 31339772698647)) (node (lf 6510272585) (lf 17181098006) (lf 6510272585) (lf 6510272585)) (lf 9150688575524852891828)) (node (node (lf 96216999387275) (lf 109963377180726) (lf 96216999387275) (lf 96216999387275)) (node (lf 4228309023) (lf 13959913552) (lf 4228309023) (lf 4228309023)) (node (lf 942183) (lf 127556503011396) (lf 942183) (lf 942183)) (lf 210014640652382)) (node (node (lf 253979) (lf 105563719991326) (lf 253979) (lf 253979)) (node (lf 44535120437257) (lf 1107960283043135496) (lf 44535120437257) (lf 44535120437257)) (node (lf 136904835915977) (lf 9003056050843736145988) (lf 136904835915977) (lf 136904835915977)) (lf 3359023)) (node (node (lf 15772016811) (lf 8855355988668131672116) (lf 15772016811) (lf 15772016811)) (node (lf 53331750363153) (lf 9076545759876487626766) (lf 53331750363153) (lf 53331750363153)) (lf 1974385) (lf 3457393))) (node (node (node (lf 7305658333200028598407) (lf 138548129792016) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1107989974220161174) (lf 1130533257969762312) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1810643) (lf 1153035863883120662) (lf 1810643) (lf 1810643)) (lf 136905775308983)) (node (node (lf 79724190736521) (lf 112163608428616) (lf 79724190736521) (lf 79724190736521)) (node (lf 175926223028280) (lf 138001997414456) (lf 175926223028280) (lf 175926223028280)) (node (lf 7315693605) (lf 135253889826896) (lf 7315693605) (lf 7315693605)) (lf 1157561459784024256)) (node (node (lf 1581201) (lf 9298275992726942973982) (lf 1581201) (lf 1581201)) (node (lf 128106595131529) (lf 9076734907762302648328) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906726059) (lf 1153049061244076102) (lf 15906726059) (lf 15906726059)) (lf 3506497)) (node (node (lf 1062952877763674252) (lf 8855337975369133785142) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1080987069898621072) (lf 7674737325460087685134) (lf 1080987069898621072) (lf 1080987069898621072)) (lf 132507057856721) (lf 3416479)))) (node (node (node (node (lf 1204363) (lf 123154966773776) (lf 1204363) (lf 1204363)) (node (lf 3557187603) (lf 9150548936441364922432) (lf 3557187603) (lf 3557187603)) (node (lf 134704470204565) (lf 936830091722686484) (lf 134704470204565) (lf 134704470204565)) (lf 68727329415221)) (node (node (lf 2885804043) (lf 109962706092076) (lf 2885804043) (lf 2885804043)) (node (lf 1564851) (lf 1130537656821645332) (lf 1564851) (lf 1564851)) (node (lf 15101305045) (lf 11140530214) (lf 15101305045) (lf 15101305045)) (lf 141303956300021)) (node (node (lf 117110136283269) (lf 131955623329876) (lf 117110136283269) (lf 117110136283269)) (node (lf 954875284611965060) (lf 7305541231908302716936) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 7047274535) (lf 140750776483896) (lf 7047274535) (lf 7047274535)) (lf 3244303)) (node (node (lf 1324114368627269638) (lf 9298239971626505338924) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 130306155323595) (lf 936825693676175372) (lf 130306155323595) (lf 130306155323595)) (node (lf 139104396091597) (lf 1153056760912593012) (lf 139104396091597) (lf 139104396091597)) (lf 3342681))) (node (node (node (lf 10000375941) (lf 7084360451406527102992) (lf 10000375941) (lf 10000375941)) (node (lf 134702322573477) (lf 8855392030659290234956) (lf 134702322573477) (lf 134702322573477)) (node (lf 122609976533143) (lf 9076536757075279380502) (lf 122609976533143) (lf 122609976533143)) (lf 139104933028053)) (node (node (lf 112711552835717) (lf 136351119769646) (lf 112711552835717) (lf 112711552835717)) (node (lf 8389107757) (lf 1130538757407031332) (lf 8389107757) (lf 8389107757)) (node (lf 14967038111) (lf 8707908129171172032550) (lf 14967038111) (lf 14967038111)) (lf 1711436585662906428)) (node (node (lf 118208171532435) (lf 7895990176750040891422) (lf 118208171532435) (lf 118208171532435)) (node (lf 1646665) (lf 1153012773199069192) (lf 1646665) (lf 1646665)) (node (lf 15503777959) (lf 7674737355146901635140) (lf 15503777959) (lf 15503777959)) (lf 3309861)) (node (node (lf 127554490237064) (lf 7379562419573154644020) (lf 127554490237064) (lf 127554490237064)) (node (lf 8707800064226900869260) (lf 7305577264003856629774) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 7584210991) (lf 3178857))) (node (node (node (lf 4764917767) (lf 9298023783451228373008) (lf 4764917767) (lf 4764917767)) (node (lf 65424633159703) (lf 9298239993616737894484) (lf 65424633159703) (lf 65424633159703)) (node (lf 8120967253) (lf 140747555143702) (lf 8120967253) (lf 8120967253)) (lf 8121147479)) (node (node (lf 6420178585566483398790) (lf 117659958689846) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 516127) (lf 15838961772) (lf 516127) (lf 516127)) (node (lf 1925349) (lf 17181474884) (lf 1925349) (lf 1925349)) (lf 141304224751841)) (node (node (lf 1269899) (lf 9298059819944828796958) (lf 1269899) (lf 1269899)) (node (lf 7047094345) (lf 8560172030501967134728) (lf 7047094345) (lf 7047094345)) (node (lf 16175145189) (lf 1153052359644790852) (lf 16175145189) (lf 16175145189)) (lf 3178809)) (node (node (lf 59926403915789) (lf 8265096207105371308084) (lf 59926403915789) (lf 59926403915789)) (node (lf 12396716465226405969936) (lf 114358739402766) (lf 12396716465226405969936) (lf 12396716465226405969936)) (lf 62129722695761) (lf 3228021))) (node (node (node (lf 9740205138888510980100) (lf 94568603549726) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 35737953558581) (lf 738675560435449868) (lf 35737953558581) (lf 35737953558581)) (node (lf 1827027) (lf 91270471270436) (lf 1827027) (lf 1827027)) (lf 1117028513516142774)) (node (node (lf 14026940553) (lf 123158724870216) (lf 14026940553) (lf 14026940553)) (node (lf 140750441922748) (lf 1130512371275055172) (lf 140750441922748) (lf 140750441922748)) (node (lf 107598678076773038304034852) (lf 135255500439656) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3219847)) (node (node (lf 1351717) (lf 9297969755648862617644) (lf 1351717) (lf 1351717)) (node (lf 8560226109437932765320) (lf 8781713103371979554824) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1941613) (lf 1153056757825585222) (lf 1941613) (lf 1941613)) (lf 3195205)) (node (node (lf 61026049777679) (lf 138550679928886) (lf 61026049777679) (lf 61026049777679)) (node (lf 14295916691) (lf 8560226076996030562318) (lf 14295916691) (lf 14295916691)) (lf 1153054011731837160) (lf 3359103)))) (node (node (node (node (lf 1409359877) (lf 6641539514444890226704) (lf 1409359877) (lf 1409359877)) (node (lf 16308936883) (lf 8855355999663247949896) (lf 16308936883) (lf 16308936883)) (node (lf 1098995421161226388) (lf 1153029266679037972) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 66528305913909)) (node (node (lf 11476787339) (lf 131952938975276) (lf 11476787339) (lf 11476787339)) (node (lf 1466539) (lf 16845553686) (lf 1466539) (lf 1466539)) (node (lf 16980353237) (lf 127554489745446) (lf 16980353237) (lf 16980353237)) (lf 1153058410315284712)) (node (node (lf 47832447049751) (lf 136353804124246) (lf 47832447049751) (lf 47832447049751)) (node (lf 1630279) (lf 639585917635510280) (lf 1630279) (lf 1630279)) (node (lf 7986798663) (lf 1098992666072973368) (lf 7986798663) (lf 7986798663)) (lf 3277077)) (node (node (lf 15503581351) (lf 105564793733166) (lf 15503581351) (lf 15503581351)) (node (lf 130305886871693) (lf 8560172032700990390284) (lf 130305886871693) (lf 130305886871693)) (lf 139104127590573) (lf 3375457))) (node (node (node (lf 13221666949) (lf 9150395787665754980368) (lf 13221666949) (lf 13221666949)) (node (lf 134702322458773) (lf 9150666036628746534988) (lf 134702322458773) (lf 134702322458773)) (node (lf 999917328870719638) (lf 107762206408726) (lf 999917328870719638) (lf 999917328870719638)) (lf 136905641074869)) (node (node (lf 918828891648401546) (lf 112162266251316) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 12685058221) (lf 1130512369261789222) (lf 12685058221) (lf 12685058221)) (node (lf 15101321425) (lf 13288128568) (lf 15101321425) (lf 15101321425)) (lf 141304224719037)) (node (node (lf 118209782210711) (lf 98966650126366) (lf 118209782210711) (lf 118209782210711)) (node (lf 40136939708425) (lf 114358336749576) (lf 40136939708425) (lf 40136939708425)) (node (lf 13282196226605860044900) (lf 1153030369411907652) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3227943)) (node (node (lf 1400875) (lf 9298023803242437673012) (lf 1400875) (lf 1400875)) (node (lf 1712209) (lf 7674521152677973508110) (lf 1712209) (lf 1712209)) (lf 132507192090799) (lf 3342697))) (node (node (node (lf 11208302727) (lf 8855337954478412857360) (lf 11208302727) (lf 11208302727)) (node (lf 93696104730988573316399126) (lf 10402988040) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1549304248956272724) (lf 8707745990788493377558) (lf 1549304248956272724) (lf 1549304248956272724)) (lf 7986798679)) (node (node (lf 783713206245908614) (lf 109964048269376) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 12819292319) (lf 16375832692) (lf 12819292319) (lf 12819292319)) (node (lf 1990891) (lf 130855172161606) (lf 1990891) (lf 1990891)) (lf 141304224555201)) (node (node (lf 10671546511) (lf 131951999451166) (lf 10671546511) (lf 10671546511)) (node (lf 114912455614661) (lf 7674737322161552801800) (lf 114912455614661) (lf 114912455614661)) (node (lf 136905372803273) (lf 8707800060372300988486) (lf 136905372803273) (lf 136905372803273)) (lf 3359035)) (node (node (lf 95119232770189) (lf 9298239976024551850036) (lf 95119232770189) (lf 95119232770189)) (node (lf 132506252353741) (lf 17181032462) (lf 132506252353741) (lf 132506252353741)) (lf 1657386792527921232) (lf 3252619))) (node (node (node (lf 9731907719) (lf 109961766567966) (lf 9731907719) (lf 9731907719)) (node (lf 1405189058262908980) (lf 140747891376140) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 1728715) (lf 108862657576996) (lf 1728715) (lf 1728715)) (lf 1112522164304265398)) (node (node (lf 14161191059) (lf 1671244) (lf 14161191059) (lf 14161191059)) (node (lf 55531042021381) (lf 1130533262130511942) (lf 55531042021381) (lf 55531042021381)) (node (lf 15638241445) (lf 17181802604) (lf 15638241445) (lf 15638241445)) (lf 3350935)) (node (node (lf 1315106069726666756) (lf 8855256905078282829868) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 1663051) (lf 1153055654153191432) (lf 1663051) (lf 1663051)) (node (lf 62129722466349) (lf 9076843033735778336848) (lf 62129722466349) (lf 62129722466349)) (lf 3162439)) (node (node (lf 105015105872015) (lf 7822320312737077985344) (lf 105015105872015) (lf 105015105872015)) (node (lf 1089988771796639890) (lf 90169885884436) (lf 1089988771796639890) (lf 1089988771796639890)) (lf 1153054011597586640) (lf 3506559))))) (node (node (node (node (node (lf 155659) (lf 98965710602256) (lf 155659) (lf 155659)) (node (lf 1071961176664260774) (lf 8855355995265201438784) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 5704818709) (lf 114359142055956) (lf 5704818709) (lf 5704818709)) (lf 16443662515)) (node (node (lf 13490004101) (lf 131951999451166) (lf 13490004101) (lf 13490004101)) (node (lf 417835) (lf 140747891392526) (lf 417835) (lf 417835)) (node (lf 9224371956932425629850) (lf 135250937036836) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 8121147497)) (node (node (lf 10182981059645083369476) (lf 138552156323916) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 117111747322053) (lf 140751448268880) (lf 117111747322053) (lf 117111747322053)) (node (lf 16443547813) (lf 891820483057057848) (lf 16443547813) (lf 16443547813)) (lf 3178761)) (node (node (lf 12148056197) (lf 8855301941074556616748) (lf 12148056197) (lf 12148056197)) (node (lf 128656552321162) (lf 8559928838321111941132) (lf 128656552321162) (lf 128656552321162)) (node (lf 132507057873069) (lf 1153056758496673872) (lf 132507057873069) (lf 132507057873069)) (lf 3195211))) (node (node (node (lf 2483200005) (lf 6641611572038928285712) (lf 2483200005) (lf 2483200005)) (node (lf 1482805) (lf 138551887888456) (lf 1482805) (lf 1482805)) (node (lf 5839052823) (lf 9002947938064399990804) (lf 5839052823) (lf 5839052823)) (lf 139104933028083)) (node (node (lf 42334217707533) (lf 109962840309806) (lf 42334217707533) (lf 42334217707533)) (node (lf 9224227824150015983770) (lf 1130537656955863062) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 794719) (lf 7674728331454972461094) (lf 794719) (lf 794719)) (lf 140754200461544)) (node (node (lf 10671546503) (lf 138555109113976) (lf 10671546503) (lf 10671546503)) (node (lf 127008023060679) (lf 8707529810309797806088) (lf 127008023060679) (lf 127008023060679)) (node (lf 15638257863) (lf 1099005860212703288) (lf 15638257863) (lf 15638257863)) (lf 3408159)) (node (node (lf 1035927981531652230) (lf 116559910174766) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 121510062301325) (lf 9002947933666353479692) (lf 121510062301325) (lf 121510062301325)) (lf 8855504637150434525356) (lf 3539297))) (node (node (node (lf 1543577607) (lf 8855256889685120040976) (lf 1543577607) (lf 1543577607)) (node (lf 1098981675319459988) (lf 136354475212896) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 6510272597) (lf 130851950936086) (lf 6510272597) (lf 6510272597)) (lf 9298276040563618513108)) (node (node (lf 25840603750411) (lf 136351522422836) (lf 25840603750411) (lf 25840603750411)) (node (lf 4362592303) (lf 16845930564) (lf 4362592303) (lf 4362592303)) (node (lf 1153045214564942032) (lf 2097208) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 9445872513900345000124)) (node (node (lf 1237129) (lf 7822239229252087496734) (lf 1237129) (lf 1237129)) (node (lf 57729259986953) (lf 17180983304) (lf 57729259986953) (lf 57729259986953)) (node (lf 136905372803303) (lf 9076734940747651481668) (lf 136905372803303) (lf 136905372803303)) (lf 3391789)) (node (node (lf 11611234443) (lf 9150485879449511854132) (lf 11611234443) (lf 11611234443)) (node (lf 53331750395921) (lf 7674593210272011567118) (lf 53331750395921) (lf 53331750395921)) (lf 131957436268718) (lf 3342703))) (node (node (node (lf 11208417415) (lf 116557896908816) (lf 11208417415) (lf 11208417415)) (node (lf 135801968320663) (lf 1130512367248523272) (lf 135801968320663) (lf 135801968320663)) (node (lf 778315) (lf 1153030366324899862) (lf 778315) (lf 778315)) (lf 136905775538359)) (node (node (lf 44531361898505) (lf 131954281152576) (lf 44531361898505) (lf 44531361898505)) (node (lf 1441187619047702584) (lf 2097307) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7047258181) (lf 129756331606096) (lf 7047258181) (lf 7047258181)) (lf 1157563659344281792)) (node (node (lf 1302673) (lf 9298113863140357341214) (lf 1302673) (lf 1302673)) (node (lf 128106595147913) (lf 8707800026287440527368) (lf 128106595147913) (lf 128106595147913)) (node (lf 7449976939) (lf 8781695123058330501190) (lf 7449976939) (lf 7449976939)) (lf 3408193)) (node (node (lf 846771849111306380) (lf 9150449851752004452406) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1008921229187940496) (lf 7674728318260832927758) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 132507192074449) (lf 3219847)))) (node (node (node (node (lf 1204357) (lf 112159850332176) (lf 1204357) (lf 1204357)) (node (lf 8781505959233624260750) (lf 9150539929242110165056) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 117112149942421) (lf 134150351650836) (lf 117112149942421) (lf 117112149942421)) (lf 9224480056519836713138)) (node (node (lf 1646729) (lf 98967589650476) (lf 1646729) (lf 1646729)) (node (lf 1548459) (lf 137998641856532) (lf 1548459) (lf 1548459)) (node (lf 8389402717) (lf 9076689887159191650340) (lf 8389402717) (lf 8389402717)) (lf 66528306077753)) (node (node (lf 12147925125) (lf 1966192) (lf 12147925125) (lf 12147925125)) (node (lf 125908377247941) (lf 140754334695542) (lf 125908377247941) (lf 125908377247941)) (node (lf 7449944167) (lf 936857579513495608) (lf 7449944167) (lf 7449944167)) (lf 3326217)) (node (node (lf 125905692565637) (lf 9298059827641410191404) (lf 125905692565637) (lf 125905692565637)) (node (lf 59928551661581) (lf 108861046964236) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104396091621) (lf 9076897090125446414440) (lf 139104396091621) (lf 139104396091621)) (lf 3211609))) (node (node (node (lf 10000343173) (lf 8855220860888101011472) (lf 10000343173) (lf 10000343173)) (node (lf 64324987297813) (lf 131955086458956) (lf 64324987297813) (lf 64324987297813)) (node (lf 118211661586583) (lf 1153055654958497812) (lf 118211661586583) (lf 118211661586583)) (lf 139104664576181)) (node (node (lf 95117487743109) (lf 117659421818926) (lf 95117487743109) (lf 95117487743109)) (node (lf 8389140541) (lf 891802896575283236) (lf 8389140541) (lf 8389140541)) (node (lf 778271) (lf 8560226090190170095654) (lf 778271) (lf 778271)) (lf 2072701)) (node (node (lf 14429642887) (lf 6641611579735509680158) (lf 14429642887) (lf 14429642887)) (node (lf 126457260597382) (lf 8707601867903835865096) (lf 126457260597382) (lf 126457260597382)) (node (lf 16040911015) (lf 1108019656671526968) (lf 16040911015) (lf 16040911015)) (lf 3178789)) (node (node (lf 15637717129) (lf 8855392014166615818286) (lf 15637717129) (lf 15637717129)) (node (lf 130305886822541) (lf 1153051256375050252) (lf 130305886822541) (lf 130305886822541)) (lf 1957999) (lf 3309923))) (node (node (node (lf 2617368583) (lf 105562780467216) (lf 2617368583) (lf 2617368583)) (node (lf 65424767508519) (lf 9150593983432754987092) (lf 65424767508519) (lf 65424767508519)) (node (lf 8120967255) (lf 891795194289520662) (lf 8120967255) (lf 8120967255)) (lf 9298262528114529304756)) (node (node (lf 96216999387271) (lf 112162400469046) (lf 96216999387271) (lf 96216999387271)) (node (lf 516151) (lf 16846028880) (lf 516151) (lf 516151)) (node (lf 942187) (lf 129755526299716) (lf 942187) (lf 942187)) (lf 210014640521278)) (node (node (lf 221203) (lf 7822284265248361283614) (lf 221203) (lf 221203)) (node (lf 7047028805) (lf 140746615619592) (lf 7047028805) (lf 7047028805)) (node (lf 16712016103) (lf 1153049061109858372) (lf 16712016103) (lf 16712016103)) (lf 3457327)) (node (node (lf 15771984011) (lf 9298077846437966217268) (lf 15771984011) (lf 15771984011)) (node (lf 62127843385361) (lf 9529917454) (lf 62127843385361) (lf 62127843385361)) (lf 62129856946281) (lf 3482023))) (node (node (node (lf 1122313) (lf 9150539902853831098384) (lf 1122313) (lf 1122313)) (node (lf 1107986125593821334) (lf 1130537656016338952) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1810635) (lf 8707908120375079010326) (lf 1810635) (lf 1810635)) (lf 135805995245751)) (node (node (lf 9731956877) (lf 1638472) (lf 9731956877) (lf 9731956877)) (node (lf 175926223011896) (lf 138004547862584) (lf 175926223011896) (lf 175926223011896)) (node (lf 7852564549) (lf 17181573200) (lf 7852564549) (lf 7852564549)) (lf 3162371)) (node (node (lf 1843345) (lf 7084360466799689891884) (lf 1843345) (lf 1843345)) (node (lf 128107132035209) (lf 1153035862943596552) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040943819) (lf 1153051260267364422) (lf 16040943819) (lf 16040943819)) (lf 3522881)) (node (node (lf 8707709974640019669132) (lf 9150485880549023481910) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8855446076609772716176) (lf 8560181040999756775438) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 141303419347153) (lf 3473789)))) (node (node (node (node (lf 80273610948740) (lf 131951059927056) (lf 80273610948740) (lf 80273610948740)) (node (lf 7717953587) (lf 9298122889031309770816) (lf 7717953587) (lf 7717953587)) (node (lf 1098999269653364932) (lf 7305793440084505690132) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 68727597867093)) (node (node (lf 9597722763) (lf 112161729380396) (lf 9597722763) (lf 9597722763)) (node (lf 1564843) (lf 1130538756333289492) (lf 1564843) (lf 1564843)) (node (lf 15101305037) (lf 107763280150566) (lf 15101305037) (lf 15101305037)) (lf 136905775554793)) (node (node (lf 954862087049461892) (lf 136353669906516) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1026932878649892996) (lf 7674476113383164837896) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 7986864231) (lf 1044949469739221048) (lf 7986864231) (lf 7986864231)) (lf 3326223)) (node (node (lf 1324114369164140550) (lf 7084369475098456277038) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 114912724082829) (lf 140746884055052) (lf 114912724082829) (lf 114912724082829)) (lf 139104396091565) (lf 3391835))) (node (node (node (lf 11074117765) (lf 7527082309176361648144) (lf 11074117765) (lf 11074117765)) (node (lf 134702322573461) (lf 9150539935839179931724) (lf 134702322573461) (lf 134702322573461)) (node (lf 135804653068439) (lf 91269531746326) (lf 135804653068439) (lf 135804653068439)) (lf 139104933028021)) (node (node (lf 774698310208405636) (lf 138550143057966) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12953559221) (lf 140748495478820) (lf 12953559221) (lf 12953559221)) (node (lf 123160269340830) (lf 1153049059096592422) (lf 123160269340830) (lf 123160269340830)) (lf 1711436585126035516)) (node (node (lf 118209782145171) (lf 8855220868584682405918) (lf 118209782145171) (lf 118209782145171)) (node (lf 44535120453701) (lf 9127264264) (lf 44535120453701) (lf 44535120453701)) (node (lf 9076870068535266164902) (lf 8560181070686570725444) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3326245)) (node (node (lf 127554490237064) (lf 105565196386356) (lf 127554490237064) (lf 127554490237064)) (node (lf 8707854109071898132620) (lf 7674512145478718750734) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 7449960495) (lf 3211625))) (node (node (node (lf 4765048839) (lf 7527172381168909221904) (lf 4765048839) (lf 4765048839)) (node (lf 93694038668630720082395158) (lf 9298276029010826690656) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 8120868937) (lf 7305793441184017317910) (lf 8120868937) (lf 8120868937)) (lf 8121147447)) (node (node (lf 711647915559436422) (lf 131953610063926) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 12953575607) (lf 16846258284) (lf 12953575607) (lf 12953575607)) (node (lf 1990885) (lf 114362497499206) (lf 1990885) (lf 1990885)) (lf 141304224751809)) (node (node (lf 10551816850382935736334) (lf 112160789856286) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 5436416009) (lf 8707745983091911983112) (lf 5436416009) (lf 5436416009)) (node (lf 136904835899593) (lf 1153055658179723332) (lf 136904835899593) (lf 136904835899593)) (lf 3211577)) (node (node (lf 11068316684945203691532) (lf 9150539922645040398388) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 123709085556937) (lf 127552879132686) (lf 123709085556937) (lf 123709085556937)) (lf 1657386792662171752) (lf 3277173))) (node (node (node (lf 1188989884648439812) (lf 95668115193886) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 66524279136309) (lf 10403020812) (lf 66524279136309) (lf 66524279136309)) (node (lf 1827019) (lf 1153012775078117412) (lf 1827019) (lf 1827019)) (lf 1117028513516011702)) (node (node (lf 936828446616682632) (lf 131954818023496) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 1613893) (lf 1044942876092203076) (lf 1613893) (lf 1613893)) (node (lf 15906709733) (lf 17181769832) (lf 15906709733) (lf 15906709733)) (lf 3285391)) (node (node (lf 29140078338053) (lf 7084369473998944649260) (lf 29140078338053) (lf 29140078338053)) (node (lf 1044945627757707400) (lf 9003074032256896827400) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 68726792478765) (lf 8707908152260916215888) (lf 68726792478765) (lf 68726792478765)) (lf 3260741)) (node (node (lf 11142112669538808283150) (lf 9150548930943806783542) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 16309215443) (lf 1153035863346249742) (lf 16309215443) (lf 16309215443)) (lf 1085498367919587536) (lf 3383707)))) (node (node (node (node (lf 2483101701) (lf 6715326490739862650896) (lf 2483101701) (lf 2483101701)) (node (lf 12282388627) (lf 9150503904843137646664) (lf 12282388627) (lf 12282388627)) (node (lf 1098999269653250196) (lf 7674737328758622568468) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 68727329300533)) (node (node (lf 13624270987) (lf 136350985551916) (lf 13624270987) (lf 13624270987)) (node (lf 1466523) (lf 137998776074262) (lf 1466523) (lf 1466523)) (node (lf 16980353229) (lf 130853024677926) (lf 16980353229) (lf 16980353229)) (lf 1153058410315284712)) (node (node (lf 10256777044238822162438) (lf 138552827412566) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1468229559387750471) (lf 7674485120582419595272) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 7986798631) (lf 1107999865461932088) (lf 7986798631) (lf 7986798631)) (lf 3162391)) (node (node (lf 12282290311) (lf 7527172397661583638574) (lf 12282290311) (lf 12282290311)) (node (lf 121510062301381) (lf 7674737324360576057356) (lf 121510062301381) (lf 121510062301381)) (lf 130307497500845) (lf 3408225))) (node (node (node (lf 13221798021) (lf 9297969740255699828752) (lf 13221798021) (lf 13221798021)) (node (lf 846776247694688404) (lf 9298239989218691383372) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1108007568553951382) (lf 108861718052886) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 139104664461525)) (node (node (lf 918828891447050372) (lf 1474612) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 16980091061) (lf 140748629696550) (lf 16980091061) (lf 16980091061)) (node (lf 17248821471) (lf 13959299128) (lf 17248821471) (lf 17248821471)) (lf 141304224653501)) (node (node (lf 118209782145159) (lf 7822230222052832739358) (lf 118209782145159) (lf 118209782145159)) (node (lf 5436416071) (lf 127552476479496) (lf 5436416071) (lf 5436416071)) (node (lf 13282160193960349040712) (lf 8560226106682844512324) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3260711)) (node (node (lf 3154485291) (lf 7822320306140008218676) (lf 3154485291) (lf 3154485291)) (node (lf 53331750395977) (lf 91268994875406) (lf 53331750395977) (lf 53331750395977)) (lf 132507192058031) (lf 3244397))) (node (node (node (lf 13355786375) (lf 9150485859658302554128) (lf 13355786375) (lf 13355786375)) (node (lf 100617327796375) (lf 16845438984) (lf 100617327796375) (lf 100617327796375)) (node (lf 1549304248285167688) (lf 1153029266813255702) (lf 1549304248285167688) (lf 1549304248285167688)) (lf 7986798647)) (node (node (lf 783713206178758790) (lf 112163071557696) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 12819226783) (lf 16846323828) (lf 12819226783) (lf 12819226783)) (node (lf 133056612319460) (lf 134153707094086) (lf 133056612319460) (lf 133056612319460)) (lf 141303956250849)) (node (node (lf 14966579351) (lf 136350046027806) (lf 14966579351) (lf 14966579351)) (node (lf 128106595147973) (lf 8560181037701221892104) (lf 128106595147973) (lf 128106595147973)) (node (lf 16712081641) (lf 8781587036667273412678) (lf 16712081641) (lf 16712081641)) (lf 3391803)) (node (node (lf 130303739125925) (lf 9298276004821570879540) (lf 130303739125925) (lf 130303739125925)) (node (lf 132505178579089) (lf 891790796243009550) (lf 132505178579089) (lf 132505178579089)) (lf 132507192107241) (lf 3277175))) (node (node (node (lf 1122439) (lf 112160789856286) (lf 1122439) (lf 1122439)) (node (lf 1405189058732695606) (lf 747682759824424974) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 2056403) (lf 114360215797796) (lf 2056403) (lf 2056403)) (lf 2039929)) (node (node (lf 14161207443) (lf 116561923440716) (lf 14161207443) (lf 14161207443)) (node (lf 11953868503918762827780) (lf 1130537660177088582) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 16443613413) (lf 135255903092846) (lf 16443613413) (lf 16443613413)) (lf 3482023)) (node (node (lf 1315106070263537668) (lf 7379562415175108132908) (lf 1315106070263537668) (lf 1315106070263537668)) (node (lf 1486246156249423882) (lf 1153056753664835592) (lf 1486246156249423882) (lf 1486246156249423882)) (node (lf 68726792233005) (lf 1153049061915164752) (lf 68726792233005) (lf 68726792233005)) (lf 3211591)) (node (node (lf 131404458746023) (lf 7896107289032050409536) (lf 131404458746023) (lf 131404458746023)) (node (lf 1744981) (lf 91269397528596) (lf 1744981) (lf 1744981)) (lf 1990771) (lf 3539327))))))
set_option maxRecDepth 524288 in
private def p28278 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x33ac3c9822d09ca180431286fb0fb12ed60ab807101c22ed25efc54102fe2f2e5e087b6976b010c29a8045176a2f445e4c35d065d2f16284803f062d2ed60218535008a05741008df71c4a38a4197833306ba10d421c842f158e32ec6688ccd19a6121c34984c10f52333c1d283eb0bde33523d4c51709c6159c2a087b50de21ea432d84d08ef31e6c3bc4bb18a5a0cca0abc157049203a402380490096010c5d88bb518c2382c61c4bb581d2012c0a18cd701d201c40708049008a010c7058bc7180232940ae80d5002a05042108439020a1a2c6584bb182ae0924023804b176230fc12481571762011c02480431c1630da5d8c0e102862ec47188bb4820b101c002800102092f063f38730976b01c4024804b008a010c5e28bb517be069c203852f0a522fc45db8bee9763010c705807101c201240228043000238947188bb117822f2420384e70d262edc1818bcb0eea14b437a83330f1e108422f4e3182ba036a712c3631c13149c1974e0781f60a9a6f9c4e7000a00042038df306051cde28784e70002381c2a080a70f7a05f437ec6fd0e6d028e0aa80a2977b101c5dbc00109ce143c3498e0882af2edc6f2815701c205ac1f585cd07ce0b7c0748071008e01240258045008600045de8c3f186e2eec1b182011886311c273850f0a7e1edc37a87310eea0c04181838f014e101c2028c4502fa2fe46248c31007613fc11e819103c638926f2c0e900e23792717c4e71c1315046ee8302820b117c3c787e70e3604126f2c2f7008e0124025806f0086000466b8c411936050c29a8c07197e0cbc199840706f6108421c81ab19da31fc34584f308be37941814157976e01c407080470092012c022804302ae0f9c71084c5098212f40a18ce300860cb419785270e39055e0708157008e38240b984c5189938b63dc8e2b8f8a1e4270dc60704493826124804b0286386c26284c1097a338c03880e10092011402183630e3a050419980150a6a035c5df471d808603846fb8421085e1c742438e291c111c76546871d15a538a604f80d69c132ecc5eb871d880e1c723bbc22d13ad1c76273800500020c0c3ba87770dea1bdc3c7871d08be04143498c02976f03a40238049009601140218bb71c122ef46204e09808e01240258045008638245de8e209c130e2403880470092012c0228043177a30fc61b8bbb06c608046218c471c0e37ee3498c3a977b05740958bd31c1a2efa5dbc38902ae0bdc074807101c2029402380450086382425c84971c520ecc23e838301ae2ef40a18bb708322f8420388e304f237ea714c3d711dd386e0ab8e0981c205ca6fbcddb150523d61538487093e126c37286a310fb08d428386070c9d1cb60c180168e4b00540a047059c361c92201c5af0415055e2018169059e03a403880e1014a055c1c481710092012c02188990e0a0f9c66b8e1f19351c160e282b903ce0bdc024806f0e0a326c0d5837a8e0b05c41f582d90572371c2f782f48e0337dc392440382d20b3c074807101c2029c0abc045008e05c4704887d11ea053425781570e4a1cb438287010f3a1ff425d86cf0806195c3308de69c13010c022804b0092011c7048bbb17aa2f4c7158bbe9c13010c0258049008e092406b80151c12326c61b8c9902820d8c21c8c9d1c463282704c171008601140258047040222040a684af02ae1c94382879d1c12335c6208535066610bc0a18e2c9c13011c0258e2902e20bdc124804b00de010c0a18141084238bc65e8c0506ee101c0d58de71c1231f2717c42f1c5b243417b84bb0912100c20c89089c570d8c29a833317ae10e47118bda9c5330fc61d8c4706c6310c3498e069c4f15a42e04e25838a05440ae80d1188230fc61b8a9d07d6005c29a82a70b0e088c26f4e238d0e14446ef4e21987e30dc70fc535065d38760b5887a9c371fdc3ce4e198216044400b4e1789ba192270ac1c50415384e24d84189c2314c41994e0f9bea12ea706c5350665382e29a81a69c1309dc6f84e078a1e377a702c7c50e391efe3ee87be9c07180c3234e01892e0eca22dcde508b537fe24c82bf1bfb1aa43644dfb8002118c6f282fe9bf31f9c3ba47478fda1d1a6fbc7050f3a12ea6fac7eb0f3d37ce3bb86f70e3a04126f8c00109e60c046f7c17f1bdb1de43cd87349bd70ae46e34de98ac60dea6f3c00105fe117c6f2c7750fce1e3a6f1c1c51b7d37862b186a49bbf000427383010a8237763ba87e70f6d376e0a8815501ad266e16582d31335376630c82b30d6917663e685d89baf07141034dd58a4a15926e9c1c50b3e37460c281e89b9f134c33a4dcd89b613742e04dcb89a613542e047f58a5619d23e6c7f50fee1f2237fc6ff0f9937266d087e884e709cc14e820e9b8f07140f64dc58706121a6e1c6a9058216843654dc19b720b9a6dfc181057a079a3a8c7ed0ea136f610c8dbb838a0af41534db98fd61d9a6dbc505063136d639785c98fca1ce22e3c5c709b2172206dc0db002203726d9c76505cd36c63ff876f85ce1c0e381876e8e9f1f3c3a7474d8fee1d326d7c3f1083536b60c381b68fd71fb43f54dab829a0b24175815b1b531d946d3c7f70e4936963fe8da38f4a1cb26d0c7f70fe9367e15e81e89b3b0bac177c7f50fee1d92176c4a912bd0a06177828105d9366e0a684a9059205626ccc3810761365e2b982a3090d) (q (ReplayFast.packedGroup 6 0x8a4274802702fd327e273834f0a811ce613e87390fca1d5264ec1c5013a0352624c6430d8d030609584b502c902f605e800d0181311e24d8307076531162ae83d90bf92f261638bc8987318fc31684de98230ad42bf86b6981b0abc24784a5181712ec604c2eb17ff1e8c3d2876c978f1aa424e86350d951b2624f86c897871aa436386c90c0613fc26f4bbf807a0c525ddc3f9002610fc21e8531065d1bd600a8013096a035a379c0090dea1bca540c56f070d1f6604d839701751bde03486f68eb312ec36887379b421e7237bc4391c21132e660868b19e9055e34986871989041627d831281bb13a40be4071808e012c0ab8c3f02ae03a40238c4102ae011c0248c3702ae011c02180711c4a37ec6214071899614d40ab80470092012c0228043177638846238e2506660d741008c3d1c16055c0238071084204145fc80451776010c070820101b2027400a800d01ba058c0b0806f0376108454e8a9b0dee098415385c70472178c08b8c4507fe0e3c6f346f784da10fc10c83f1022d132e29a815701c2011c024804b008a010c5dd8e211c4a0ccc1ae8c43084230f426580d9001a00546fd8157008e01c46218df317f2143c5ff873707fe10146188c490de308f408b44cb82ae011c0228bbb00e207e40fe8dfb0a1e2a7454d8ddf17fe1cdc082838f080a30c45fc8c45189200ec11e84ff032206640f182a704ff03ec70d415781d2012c13f8cd704fe01240258157193110462068411090d10de25c817282af09fc025804517a6012c13f815715962b2402180e102ba10dc71880d703fa00540a0825f054e03842658173098a338a265c2f319c5055e0ab867f04fe01c4070804b0286301465e86930d2233646718cdf0a5213142f884f90aca06ac1b48c7d199208a46f8838907d510de04e81f901a9055e210827f02ae01c4070804b028604c46028105199238c40fc820100962b2c564815d0086035c714800d086e0da45df89ef097a157c1f644378096337465e8c0500de33645e18c7d0a12337466c850f197a2b2c5648421033a2f1c54084bd086e33843ec87550eb21bc437b87db0f72198c2658540978f0fdc1f884df178e0c6a600c01501ad2ffe0008e2e97e308841534bb789360eda5dac63d0d4509fe0a1827f01d201c40708049008a010c64d8c9517fe2ed42038e25193a1a4c5db8105193e10845d84bc9855e0baa47ac8f51a2e1a1c68f48f58d261a2c6be479197821d5a13fc535179209fa1d2c2bf0582064213fc3a501d23024665804517aa14d40ab807101c201bc0218e0b040207e40fe8c01037600fc65f8ce50d2633a4287815d159a2b3c1998e29084210d421c842f090e09fc2e685f70a8630e437dc7b907fe1aee37b879108bd09fe5678acd090e33bc2618cbf19ca1a4c5f8828d04fe1bb437586bb0d4509fe01f850905c605c417a827f11ea1d6c18d86fb07fe1e4c22f4bf18a1232fc672869319d22b3456782a717e2339c2b985cf09be27e430786a50d760bcc26186ea98130e946f24bc980862ef609883328e3b2414053889e874b03840228043074a2a14541871d19622f4238ec045074a14d403880431c4a0ccc5eb842108722f6c3438143020a2eca1d2c53502ae01c40708045008605747188e291bee0cbc199820106ba10d421c842f0e3a334c6688ac7090e13047128ccd0d0e145c0ae8cbb074a0fac2e685430f721bdc3ac87d984fe1ea61718172874b13041d28ccf02e6173c171854304fe1ee43e287588e3b010c29a833301c238c4100815d087210d421080431c4a01c402281430e3a13043ec87a91986303467f868902091f666048cc119ea1a2c08247a981c21ea4711868707120e3c08283eb181617bc60947a9998a2ef4608415781d2011c02581570f5230fc0238c41008e012461b8047008614d45e48c3c8f5303a402587d919ae012402587d90f523262716c03f002d2efe1b484fb177e0c645efc3f1090d1ea63ec80e1009601143d48e3117a51ea63ec804b008a1ea45e94bc384522f0a3d4c20103f21ea25e3c3a10ae52f0e000850f0d2613a45ef47a980961f6465e8143180a055c6648cdd15960574124807101c2029402180d71c52003400a81410f520da427d8529177e0c5c18c83a107e2106c0d58cdb0ae631f40f584df0452075431889708f5310840258cbd15962b240378cd90a1e1a4c5e18a81097a10dc67087a919b614041d083eb063617341ff85431c5a117a540ca81090d2f0e21883f119c21ea466d850107420c6a540c42109820e7c1f585cd0a8606ec3dc85090dee0c6c3c883ff08bd1f660ab824901d20384024804500861f647058a811c622f1a540c2491c1603847188bc3150229fc658c35d065e0cb426984d9086a10bc5df848707260e1c652c00d062d2efe260839f07cd1f663ec815701d201245df8c9a992f0d7c7044c398a020eac18d4bbf81c201240228043176b325c55c8bbf15760d740ae80d71c520cbc196800d09a610d421783170632126c24347d982ae03a403880e1008a01bc0a18bb517aa010c29a8ccb180e1f646728c0186be0cba38dc7e70e351f661008ce9197e057429a85390376142401f87d88f831f943e04bf1807e14241d581e30636064424a82b702e51f663498acd159e010c1998e29084210d421c842f19da121c3d48ce707560c6c1ff841108be) (ReplayFast.packedGroup 6 0x17942b24a238a4a399a41cc83910d609ec42747ef884e10a464745459d161fbc0a38a228a87151426485429447288c63e842718613a5e20a8db69d17017c1964e6b80be1f9a3f7c07f0fde1f9c63f833f18f9399e30186970ce51fbe63f8e6700be1fba558c38301452abe5578ab1090d09ce16d82729ccf31fc19687ee9c870e2c1804e1d89ee15926cbc38b19a5337e35386030d49323628083169893372c66f473d81961cf40ca47ef86aa0cfc64647ed8a6a0cc23f3c52706611f9602b8e8a8fbf14cc72147cf8092399a3e2c3471cd51ece024807a8f630ad43f747af8d5a365a3d6c0531d691e963548c488f4705c470e415b829a056a0acc14d02b11e6e1a78ee88f331a5474b47638f4a1e8a38bc7630e2d1c3e3b1870e8df31e6c37c47938f361e4a38cc7cf0e311bbe3f686ee85131fb414447978f8a1f7a1bfc7e706fd00263f2800889eb1ecc27a44d18f6213423c3c7af09a11d7e3d684d088d31e6423446ef8f2e11a21bfc78706fd0a263af828880131bbc00446f98df2002273ac6b909fe39d277bc52d06553af60288ebc9d470d147514e3d8d5638f2728c4ed1ca103060a880c08d931aa4364410382a6040a307c6ab0c1d15ce35685728d8f1aa436346c58d521b12361c6a90d8505960a881648d971aa43654ec98a623b22705c06b1c15370e24f8dc29deb0e8c18b4ef3853a0a5c1354e798a2639e418f4ef187e210ea777c121002d07c629981f08fc30d3c3f04eed8dda18d437541f18c0619f20f5c1eb051e07c2732c361065d39860298e851cc2399276fc34f1dbd3bae02f832e9dd300a476f4ee780be3b96296832e9d5b14047564dbd85b636f23a1c7630e853b8e1c183b69dc314ac3394ddd8ad2137a3f0c029193e377476f47238cc61f843914e779cee14fa76fc4e71cdd3b76667848701fe0ff276dc015022d3b6607e84869cb7104c72d4ed783ea065276ac06906653b4e28a8eb29da3038c03a4ecf80ce099c7254e9789fe3a5a766c01d00ed3b2e03283329c1b01ac7064ea988663aa2764c06908720cc23e1c5670f5716ec26887c30fce1eaa731c0531cc53b1e24d841a800f001c06544cf8b76133c3314759894e1d6239cc2d704d901ee127873900f51c463f287108fef005406f475d8fee1d741444ec58ab2137a74ec5271d393b0e30186728e2b1c5475e4ec18ec61c8a75fc5690bbe169a75ec51906453aee2938367065d3ae633187e10e85107e336826e883b1074236841e8f0b015c3c247818cda110238ac0cb0e2a1e0275bc47d08ee10ea38fc7e50e3d3ad62648eb3849a065a756c0391d591e1628e878500f51dd63ba84070fce1e3c23145818ace1602758c42706493a1607c811e8f0b3a143c24eaf8eea1f9c38480769d5b0ebc18b4eab875a0e6c2434e9d89f63a72754c42d090d3a9e01a80b89d4b1f9c3ba84429d47012c28e4ea184c209941534e9f8bbe3a6a3f0c7630fc138de3f387ab09a11f6e3f287da8007000c08f407b8a3e38da03cc079000201ea74ec35f0ac93a6e2b485c49d33177c29185c49d2f180c35c86469d2b07341534e219c421dd2749c02108853a4628f8255032d3a3e06c8e8d82ce037a745c521032e0c9412484210cf1147628e842506493a2601e814a8f7b1ef43a14e87849a1a3c11687391cc93a163cd87409d0711dc1d84e818a561fd473fc4dd0b8539f627185409cf713742e54e798a8239de67f87b49ceb169426e8646888713bc20283028883110423a84429c3f01ac70f4e7387e210fa738c6030a0a137a737c407060539b612a8e648f7b1d8c3de853c8857147421583249cd7397c02587bb00ee1c363cd870c9cd314c4138c05f066109be137829504e11f76323821d0b591cf639e87158fba1c52733c1951c5e01da732c51500a6065a731c0f9049a065c08f8e618e7e1c863e28720942301941974247830e0454122c247051a09124bac14d094e0b543678da502b125be09584b5087d19461b484fb0ac9192e32589bd056a25ba325c2af05560ab44ba45ad8ca2135c32545a98b5a13542d447ef8926029c608857f03b61fbc3a4c7cf0e911dc630c861d14211d2e3b8874a9cbf144c2a04e5d8a12064272dc40f090d396604b80b69caf180c3244e558c0614143244e538b9617da68dc2db04d1345e7278d1b1c9e345a68dc6911af5346668b8d1b0b9e34625d5c6930d222eaa728c02303aa05f2727c6930d1a347233dc09701a902ee04b80ba8cef19dc26d867a9c9b339c67485cf19c9392e29981a69c930b6470a41ef81b2071c04b81ee9c8f125424b831a8ec31ffc14487710ec11f8e3fd87538fc61d4a722c1e903e2071c05c4e438cea19cc133843c9c83025c05c4e3f82aa02e271ec3f30c1d1f4e3f387d28997025c06b415782ae132a71dc1c7002d38e60258df29c6f093c0cb4d2f8d1a1a4c6974e358e661f5e3e287d69c6708641534e318a5e137a717c5c90e0d21c602c8c9c907f21c441f8617107521c630c861d10e1388e03a87318e6238863f387089bf717243da4df799fe1e2a6f9c3231be301d43bec77d0fca1c1a600c01318012bc60e28204952b2bc41148a949bcf137c3558609090d379614487650fee1d726efc2c705cd1ac624786b099ff1f943be4cf588e612141d94cdf8a461592667c6ab199d334e273834b0601333e30284869963))) (q (q (ReplayFast.packedGroup 6 0x15e17b85ed090a2b140788a5d06a22b6400c84f714ee0a8c14c8a8b008201c43848df91cde0bfc26483890356060c55c82070b4e1f3c02b84d903ea2b2479a8a8281e312145628473090200bc5458419080e19440d68ad905460a6455c820701e22a0c0fa88ac8ca31214562802f006229dc5668cf50716194202bc05702aa054419e8e2f202d19465548a8b05460a4414c829f02aa054404181ad040e2b0411f80d504522a0c0728836890b0bdc53b82a3052200fc0f3803314ba006432884850a52149c2928ab915922b8421285208ca300cc52e84f7066a0c241b4835f159a2b246f98ebf15b112160198a5d007a00fc5548473090212142f683a10ca204142d486350835121600c8acd01d20d5c03c870917822b9c2f58f4715ba3cfc56042f7a0262b5453b82f7158a00cc52e8485066a0d141ad8e84890b00cc52e803f155200647ae8e5085ef29dc56a9013090a11cc24082f7071e0ee480c81d5155200ec5458419080e23fa742ce8515a14066239848505ee0ee453b8ad5071e0a4415181ed112d3a167048ac8808f011c74240f182aa0544078501781be2a0a80ac2c905d1404e0a9901182aa005a078c0f101a9403e0cf81b88f4b127415f87a4a01b066c0ce8332a01706640dc50098226052a803c5850b22137a7d8c48f1f61095e162825705d21da63a98768a00b1ab42b78486a0070f64184837a827704d409d80169b330f642ca849f07e20c1c7fa84171b3230e2800c3f108313ffe11e8fea9ffb072c1054ffb8b1e160c26f46418c5e190426f4ff989b6134c3264ff786f60dcc29383329ee30b3c7b84ff58a920c9c1b84ff388fa11dc21f4ff19a7e2d9419e8d5a869b0d341a58b729fdf35245ad83591a9d3fb62b583869fa702247e94fa1851e0a2c0cd8fa09fd7141c0c84fe9833606c2106c19f03610826106829704113f9e7f389c704f226c27f3c27b04ea27ba7f2cef3040d3f8e17786ce9fc31d340fb4fdf891e37623d8c1bf0f613f761fc81029fb70aec6fe4fd988da10fa7ebc5b51fab0b5425786d08bb30f142ec47618cae084c3b086ce81fb03f4201c60907f90a1e061840284630a1c1184f71894e3dc2608c49318213f4e2af81ba9fa31b547e7c6370d8d3f360d18d1a9f97164c2c384de9f3b12ac7ce4fc985961b3a7e3c2b30c421ad27cfc2c11f3d3efe0578fbe9f8b060411f4fc38a5215927e0c5b50da13efe05480169f7b033c0a04fbb830206c27dcc21904853ede23b83b69f6b140418c4fb3895e3dca7d8c2e71f5f36e435b4fad88fa0eda7d5c4990d8d1f8e3f186ce9f53044c20d4fa783260962394c7530e513e7e24c8f9e9f4b141418b4fa387ea040a7d0c0cf04093e7e36c8f8c9f3b19543674f9b9bea1ac27ccc6b903d13e5e0c082409f2b0fc421e4f939bb222ea7c8c063002d3e3e2da85d89ecb135c7b24f8d8b2e37f27c5c5991f1302cc0f645d98bb21b42783c52b1e0d3e1e16a86cf1b4a056a7c2c53106553e0e3fc87eb1bb13e0614e81e89eff0fc420b4f7d852e07a27bdc4910c2e1ad27bccdc90d693dde16c820a9eeb19843674f73859e3dc632b86ce9edf14c47754f6d870e121a7b5c1e70392168a7b4c41b082e3d9e01e8c8c9ecb13742d14f638232194c1364e6b833208125d7c57f175d1df6034832c8a4301241a2852100ee1df4192436786ce39aa3c8cf3f04561e427b0c02b1e7e37b42214f5f81f60892790c0631e411fde0ae80610fee05027aec7350e1a01c603880769eb7025c07780d89dbf01947724eaf80423abc2214e21803a3b347108ede9df7102c77d4f598a2a1a4c64f4e7f89b639fa737c01d06a239ba7abc76505d53d362848f4c8e631cc40bf4f5580720c527a9c43506653d46284803f06353d3e26e84d50c993b4600d80451da101c603880789e9b00fc18c4e059c0a05fa73bc50f0ba639da05dc4f3060205f41c481d301753d2e27d83691de93a5e01e8e969deb00e477a4f3389f63cca7a4c4210665325e0358c969e7f08ac79f4f4789f21a6c2b24f4580d238227a1c4f306013d062938f349c5f146c00d80e31c5d3cfe278817e9c8713cc7214f3d8226090a79dc3810ae53ce610c826c8f231e4413e4e059c0a041a79bc51b0092039c717c1f500ea38bc0ca4f3586c62842799c35f062d37ce28c804b003603a46f94e779cee0c8a014c029045205fa759c0531d652f2e015833b02fe2f2c72f4f3184320b6c1364f2f88d610fa796c4d3065d3cae15e8dc69e53044c6d74ebb824a040a6f7c02b09e639bc1148dee991f148c647478380be3aea35dceb1084e1aec3c14f2780be3822792cbc102fd38167028732877713141f643b5876a11bc1dd42ff80520bfa791c5990bed3c86100852f034d30d62138c349e3f0b741364f1d8cfa0fec30581029e3733fc191431f9e120c7a758c0551d613c6631384de9e2f051c6184f15843208fa789c2211c793c460e684de8cc710a43314f0f882a0c6a786c4d90b4530ce04c81d08fdf1fbc6194f0b8d32322217fc40705fd3c2671587829e0714742128f029e0f373433e4f0589321b0a781c7831c561182769c0531da51dd63ba879a8a8b023c2a24f01892a106277fc49707613bf608681029b2f13943478540804b00946cb4efb89de0c0a77cc429190d3ba60198eb589f60c5a61ac4251869399e04d80b8991f) (ReplayFast.packedGroup 6 0xdc0f2819089930e641d5848686eb13fc03843598042139c28980770f8a1c243838df919fe0c0c22582f6864700f4787430186da3c9a17fc15302aa0c020cac5690a5a17020bec00b065d03c6183837a81bf18d436340dd8742168a03ac06101bd006e00d8a5d00fe01d480940bb828e10fa03ac00b005a00a2012c02b09e605f200dc02515aa03c456a801b00ea037456685a5032a2b242d4804b02aa14646f98e39064629dc07080e70efe3ab405b8a831bf22f0456281e501762aa200dc01b06ea29da03ac0dd159a2b542d28195159216a4012806f06e601d453b8df301e30d6456c407595aa16940ca8ac90b52012c0aa8375075e02fc71f81d303ca038455480750e122f040be84c91c71037656a85a5032a2b242d4804b004a05542e28ac501ba0084564804b08f61204014805b00ea147438380f105fe2b842e48cff0a4a1f9455c819f00ce10f433c45c586d233d22d4c335067a0d0472141958b4a2b540ca835706a22b3441b8ac4832b16a40328a830532169475182a3040a2ae402480250a4e2b540ca8a771c5e17120cac5a90532169475182a300ca081455c8049004a149c56a837500ee1c1c2e481950b8b3a7c56c45a9a0261696005802900722b141a8800b005200d45458037155200e45628def158114fe07784ca86b3177c2918e268087168c05a85a4804b2b540128043066a3ab42e2404380862b42180c037002d03761d48fff017e03840e981e51c462aa2021c0250086002c01c8035158a2a2c06e8a83008a388206ec0ef02a2132a021c359004a2b5406e853f00860c0403a404382a6055402180168a7f2b540aa80e1016e1bf46f6874086031c246fc874081bb0c047518359004a055405f8e3f03a6038429f80dd0e6a1c3403a8049008a03bc53f453f95aa055405f81e515510d66012837515a90c060128ad506b215a456a81551592012c289830106ea01d4384870d1bf22f043dd86fd0e8202fc01c80350ca22b14545853f1cbe0c0c77d85cd0cfe0ffc56e8e750b511d061c483a9075e2b346698ac48dfb2b540e981e501ba2aa21bac1550e810c060258ad502aa03841808019004202e41d78ac48603038456a8155060202e47ff80b707120ebc56681d303ca2b146698aa90ef61bf406e430181c2144c01b8aa9133200e456286510a260e241808f1b0ee50d66012806f15aa0d640708ac915b2012c1ba801915350dd656c815501723ffc05b83af159a0dd42cc90169537144c56a80370ca22aa473b8acd0752266605e81d301ba3c6c3974359804a2b540aa83590e830064010801f158a2aa41d781e5017d00960128ac915a21d0400d8a768e830d1c289805b1c7113962b485e10b850d664cc8ac915a22b642878e38804b0094014806b09ca0a6403282a3040a002c56a8359106e1d0455c483786ba33d23a0cad9106e00a4021805b032a1d0438680750b8b2b441a98ac4832b146c0ca81f51505139614c802900ca0a8c035820500862b54012835909ca2b645628ab915062b4453b83531c5d13961ae901886b315a429685e30b89009614c802900ca0a8c035820500d22b5455c8a8315a229dc54d8acd0a2a006c1ac8f371da22b6438487070e1a15a42968df90b921eec0128e6d158a2b847388add09ca14fc2e685c29c1f383c35b501987422f12003c007023d405e2e98a249fff0ea471f45a9852211cc2d485a709fe1b1a7aec45511111bc620a86f09c0b13c41178e049e6b36d40be4ebf85460a440aa80b9017a00dc0f44ea382a6055403580169d330d7c6474e2389e600ac711817c8e7b07d428d873c9d2712bc0ad4db380c6037a4cccad1068e2b223a4c7490ed525266d38db280b700a4151847b0532120453b8e931506038c52e805b00ba017c54d8205159210f42138ab915360a6414f8151158209a41268949018a2662749c05900ca018c0308a5d15922ae454d801b084e1482742c43f1d151216280803306d61212737c1311ca319b41364e178ad23a626f8c15302aa00cc00b4ddd8c4e183a64fc131029529d670b85a4906f007c00d8a748f9f00ec7ff451d809637c475144438bc214ac71342f780960c92038c5691c6100a617b8a7700522b44560883714ba006c1ad80710e121c346fc8bc10f761a4c28e8ac509ce110c64f87cf15ba14342878ae109fe180c6ee8ad88a3b054c0aa851d002d20de0148ad115820bdc41b9013006600c40178ac5155237bc5454837869e20dc19a834f06aa390e5628acd19eb1404242483780662b123e7c5110d0e1502328c4e709d22b1401f8aa88a3b00fc01e8aa919622a2a242c3a1062d00a60a981550052005a1c5c04b00ed03c61a887090e0e37e467f8e931d462b7434b8ae080af13642d54029890a2b1400c82f709ee0a8c14880570bbe15a40788a5d006200bc0f38aa91516169c279840707120c143bd86fd00522b02078c0570a460bdc27b856909be177c2428ac5003229dc1a880f11c4a2b2403882ff80960d4438487071bf233fc749851d15ba180c57040f180de2b1453b8acd19ea1f3c2d381830081015e2428ac5003229dc0788a5d06a2015c566838b0f9e2a2c32882fe8f9f0d4400c803b1552390c328c77b0e1e01c202bc485158a03c452e835100320bdc53b82a3052217b402b803b03ce2aa427980710e1237e4749830115ba0e242d486b915cd)) (q (ReplayFast.packedGroup 6 0x3c62b080f0a21b18d4353510b8c6a1b0a884c00b01b104f616e813ca20f180c7fc8674a20b066413951038ac606e27f2c2db0332440c6d187fd15823f5432985af1fc9440e16a84af1d26056406181190efe0a7454d5101843e2a6a53fc2c714fd43fe0188fea94eb13fc53a50fd8346081287dc21f054d43e63148e3ca1ef369c749502d87b240b2623d0d708fa311a87ac6110d41142e187850aa1e700c40a5428785aa0a1a74fc2cd1d3d3ece26986488e533e0c7d944ad8a4a19f212dc11d095a096c3948158a1e313e432450ef85b20bd2876c63909bd43ae01b8035047d42fe85f8764972b2e545a580e317c1076615681d8a1d33f8c140403b848600ec12050e7805e06c2831c18720c5439625782d502b1438e15f8643093a1b2a53bc2d514ed3a4e16a8e92a1c30c9c1bc42e5858a0b9286fc6532089437627e84f90489436e2d780c3041143661f890d7860e384a86acdb10da1434e02c84caa1a3067410450918b5e1b3274ac6ad1d2904e61f8849b060e105a099c1390266005a129c2cf095e2b0412981589f1f1aac7c74bdf89362f7a5c0d0911702038c0738b90a19f180c6e78646a19b0fe424350cb85de432615682eaa10b0b748424f63895e0b546d38da11ec5431e11f8507048543160af8edc9dd30864774405d836606ec02e81a6a18703146f650c1893e165436550bf9b422b0285ec19304d542c685886b6a0d7043c83550bb85960baa0ebc1bf03ad42e629481a6a16f12d40b250b58aba1a9a859c55f0d4d42c623286d0827b12d409e8164a15f14c433a50ad8abe17f2855c7f508812c76235841881d303a458e412d825a3f32854c20b00e20812853cf7d05e9429618d8f510072079a82dc6530232416a851c6551bd942861fb86650c56407284fc69b0dc942760a38c4ca137051c220505985aa12bc82c8fd4a133052c11e86a2a12f0cec5ae499985aa266284ac21904d141fe83f8b46a127163426f4b8196362e040748bd4a1232c6c58880e51679423e2a584de993b327433d81eca11b05a406d4a87950e29cc0718a7ca0ef41dc5cb508b8a4a19d2843c4ad05aa2a2c08e90589b4b0b44843423384660a9a4ccc1c5040a375c06185af1b4a3a4a2c3ce390b0e2662844c1bb0366017472550878b6a3e1c6d2cda51fa938e62c98e38a10b19b409e826c9c6b38d43125083855e1ad2840c5970da61c22458c8b10b6a248283fcb9301c62f7283ec5af0be541ee31e90798226091283bc0e3169d41d62ae8378a0e718ec0c48244a0e316640f5506f80c201640a5506d88fa10f26d5c4ad1b5541ae0c38244a0d3190c73650678326030c0fb5065811e0f9a831c10f047d41862ca86c8a0bf00e420c505d825e0ca4220505b958241666d281589ec72b047b18158a0af3d34236847d0771415616f80c0a0a7157c2fa41218226086c090504985964122143cfd5050e3a4a7dbc46b1f6d41462cc8e40a09f19ac826c6ad03920a9a0c6c2bd031a18ec1204f87895e3e1a825c5af0bed41263f487f30edf29dc3b75047855e3d5a822c55d0d453bbe0938eeea08715ec0df81d8824304847d1504185ca40fe6d48158a07b06040d9503b85a2056a81cc153043636ea811c0d32045062e0c5810f048940de06282d11e1d40d603180d8a067062c7204fe1858e2f240df8fe10ec940c63238242a05f126c79b4f1f8ac23c7a7abcda71ead1d0610c81990e8140b618383b4a05736a40ad50299ea206ea813c1190295409615e829d0466079a811c0d1002d40860c4808f0375407e2b186a6a03b0874307501b8ac61a8a80cc6110d45405e35b8efb9df61fca7ffc18104891bf615e86fc9f8f086c00b4fc19b76087426f4fb189360c1c74c84169f53027c04b83b29f2f0ccc1bc41d187020e0c0e84f919e220a9a72cc0371cb13e3e10e82a69f0f03140ad4f81831a07aa7bac03906353d0e30484de9e6f0c1c1d84f27831607aa78fc199011e06e278dc1c91e7537061628dc09e1f12b40ad4efb8e060baa774c2dd054d3b460c08707047d39762b08e5c9d3f047425681589d3311f41d84e778226107273ac219025209b2736c307083919ae333866b09bd39ae10c8f1e9cbb023c721c181037538e615e818d1c5f07140f44e278b7a16fc26f4e2385a63e3a1acc33b06b11cf6027873c97970abc7d8438b868a0e2a28ec3450a391c56028871489e713cc5e54775869e1dd2710c2d31f8137ce27d8e98841b01fc1064ded895e3e1a697c2bd1f2d2b062578ac095170b3c5454709857e1c2267ac02b1e85139629584e499a712447e34ae18a5a3d4a215c05508552b763438d2e8b4b140c2d2427f846e09fa191c50506452b661b68ee88fdb01ac3f64ad1807e3972566c2d51b4e36842578ac102b2194c08c843e959312341e284ba846308c40eb4ac58fe61c0c5e44ac185aa1b3a55cc2bf0226190c1214a9b8332346a545c4ab1ee92a0e24b83dd098d29fe15682e494ef12bc6d38da102b2094436743318a6210b41984a5d8c7a106a4ccc83709be1aac10e8dba906f06742df8dd68fcb12a425d87590f3a16bc6d38e490186056a3e2c7370d9d1dfe16d8e6a8ef711ac23a87738c7a3ea23a0c12905ba09a2384c6370d891c1e14e828d0dfb06040f44679840e082c04b8f908ca30af47c08f968b8b0a5c145859903d916a62d086c88b4b) (ReplayFast.packedGroup 6 0xe7e65185590d2e149418c8317073e0e4c72d9224994710cc7c240239e961a645c98699246a328c91981af0d323c2c0118c889e1748cc34c869724463c2c681867f0f22093484e4f0b835e3c2a919d2370d3248ca91bc699168d48d60d68b4724670d146715231a4620d141ab8d64a4632dbc19f8b62a44348846b283491a7930be114822b185d48a69148ce2a45f0d4469e522da45a2d6c1a48b6ea45b0d5c1a88d48a4570ce41a28b5aa4530ce466a5221863a0cfc91052278602338a912cdaf0655488e34c8cc6a443352419c8d649d6734346ab8c8b18be32ac126822b04f9133631284cd1d65347663f8d1d243f08bc60a521d80be38927f1c2cb09563f8c8dd5185894e46147e4521b995a0ce4655521996720ce459d5217895212ec39b8ac088df11f42378416a42b11ac20b521389623e52431c475098d2176909885d077e218a909c3cd078e2872908c2cf241f129c3e2520d8936105a42bc3cb07a2215a905cc7f1b0a08ac69050a78572429a741c4971d06131a904cc910672322a903c4951b5d481637090b4a1ef43dc1405203894e0abc25d879d0f3e36843f58fc90d6a406632990189e7b086479e4faf855e15ec7d790c8a4031b5c7ed51ff8c6e47428fec59523e947ee15d86db20c1458e36b9162a3f3116440651f78a4e0caa8fac6d3221547ce40c880b1b630aac13d8db0a3e3166c31f86caa3df0b547ce511985564462834c11320d10d6602583588717007c1c55171858245c289bc223226d2b860348ae0a3db0a8c00d8575052207b23f2c2d50fc908c615882309c1f123c70751eb920247a622388fe932f0b3c4cb513382a644ca8f3cac51821479612091e39d2e08fa526c2b50d691e06098878094532934516844714512936226845314994786298867ca3bf004400580be9ebb3d744414ebb82123aea8dec4fb23794776282831aa077031481d51db8022002c05b47058e0a12ea8ecc53509bd475e01c83169eeb0ebc7ba51d5839e15ca8e9c47d08de106a8e8c2bf0d9546168c287fc8f8b1f1425d51cf894e3f228e6c295051609028e5c4a70596302a819c2bd03d240cc0f651c985961d628e3cbc50839471624788faa387382c0dc51c1878e0f344764efd87ea3bf28cbc21d232d3ba60a88ee8a37f165c87151bd80720c628ddc2af217546e67a683b49d770fe475d51b7912a116444f51b591da116448251b3914e116445a51b18a6a401a50fc1312129286e1e683c71436115450f51af978a0c4c5df8505048946b62a581a6a35713e427e824090cb219442f4a1589f60c623f1c6570cc2285212ec7e304b936a66d490c8a3530b2c77d51a785ae0b6470551a5891a122c47f51a3857e190436551a1893e0ec2432c3bf10c901060c3804093ff27fc22c8a14816302c400b4efd84363bf275dc21b1d75015e2698056a33f113c474519d85920baa8cdc64504814666247848d120d465e3188e3ca32b123c2458918a32714041894f758a023dd28c8c2ad055e2282382c70502b1463e053887ea0570b24815518d82ba052a8c5c5050c8d462610d81090205018603080632129461e7e382a6a30b1d8c25d518389b6134c3234efb855e3bec841518189520b248bfc4bb0e0a056a4fec9fd141e114c50049499292056a4cfc3cd078e267a4fec45908aa27f28bec48f091a122c51c50318486180c8639030850f36846d381c505b60a1a876c0130016045a314c62921d936c61658db11f39442e24e910a94a30fe48b649db8a0e19224eac9d514a2276a4eac61913a93bce0cc8ef30efd45ee2818190a2f3019c0d3507795a2064428183b097c741dc5f15177805a3902884c00d221145d600a801301a93d0e7a18486a2e7089415351718b3a18cc3624c0f845608a4607516f830e02140d8516d8c16089212dc213059a096a880c123220145ae157827519a636e46ef51698c7a3cf276dcedb1d4d3e1e1698f86a2cf12d473949d58c2e27528b2c2bb05ae448a8b1c2bb01bd45860fa8ca2a2bf0aac175515d855e1ada8a9c66522a5456e1fb8486a2b319941fb843aa2af2cfc1a18b3aa2ab19943348fcaa2a719a480350bd8a62379a82dc1bf05620a223a7c4db1cf51cae16d819905aa12bc54d905b04d507de393872b05121d3c10890bd03ed16a616085a88ed3084c16282e50ed2096289fc183227d45462d79138a29f0b04153514d830a07aa8a1c49b0772450c1db514b830a06ca847c555211d45262af81b8a28f027c1c35145802a004c06c5143860e0fb2528c61d14a145063038648a27f02d40f350bf8cae42fa89ec22104d544ee0cc82db133144e60cc82db1bad435616590d4a26f0fec3074257842609d412b5135844a182c35151338d56088c1535131802a003c05c512f9b4e3684143511b8556446a896c5610be944ae31a8dc2a253060c04281baa24f061432751258b8e3402891c6d705e9037e24e80dea243060c05a81eaa23f1b8417a511d805a02e22e1c4d30b8543de87b8764a2370b2c88cc27b05d1445e2ca86c2837b195c0de5115811e052a87fc4c9082d3c6624f8f189f4f06cc87f81b88ec318d435041bd859e09dc109814d095e2b046f687610ff6030c0de87531f4e0812889c2bb21dd444630186749e33166c31986c28c37127c36486c70b12166c78c461385ae0bd2268c6130c361342887c52709bd)))) (q (q (q (ReplayFast.packedGroup 6 0x36f61e88c0a8e5b07b40f480970e59018616d81c5043236f481c815523da43ac00b806121f9495614e828f047d1c560498714816302ac05842ff8a0601c2014c2ff00510a0e14182e8a4a70aac583525185964322927c6551f91482e6d38da11b36482c7e4425d84260972926c2d71e71492e2538e20a4930f44596c2d3165945865ee91611a01491e16c8dd6a47b0f8c91e5245894e4822921c6d70e1149062478a4ca47f1b842ae86a4a47b15742fd523b83aa339a91bc2a5246d48e66e48c109b2b16bc8e44d3389720f9a19dcb5b06762d8a698c2c921911a166988d331b261a146954d338d021a3c6994d319a6236543448d9086770cec5b95237804207a21a6c34d1fdd3f3e15f8fcea4670084152829303d12176247923290af21741e28856a46b0d1c5a95233855e2c1a917c2c705d539d616e8e749cef18f473b522d8582165c3624f8d85823e32915c49d0db6165c7ed52298b2e38ba913c6db0f4936e66dc9014a43b18dc15f8242a43715742fe520b8232194c2205209878e12ea901c653239d4766258843aa2ff193c353510f896210f266dccdb18fa07545c74af181ea0fb23e3c2d915e11c5e3e38717019542be66c834f1991425e24c87d78962131a311c01f1e7e13c411587330fae188a7f3c34506b60d4469b4f5986720d0c5aa4ebd869e2d7a382c4a9059a1c12752cdb51e7d2c761a99096961f0d2419c8b5c8fa70b443e94b01856e32e256fc18103d52b6e2b4856d04152b5e26984d90b4d2b3e1f88b1d1f292b1e3218f3c957b0ad42bd848f0d6d2a1620c8fa50835170e2b485c30b450c0e015830294bf14c473847f79d622a7a273c43d0ced09ae2e8858081bb16d4512402184d6008419a8e1f14bd008606e8acb0fee2af413581ab0a6a139c281850715a600845428ad6804300845618adf0d1e150c75287b6950b1ab42e685cf0b822b6a3fbcac701ba1fdc1354a5f81ba2b2a3fbc5091596139e35686ab23b1037627380dd14bd10ae247920281bb09ac0d58ad304d61ab43558513068e2c042848e31158610ac3498e7d0a8617343fb86ad0d522b5c06e8ace8fef174c56d442b84d62c0490485330342067435686ab0a1238c41a385130f6a33fc17b842115c62b6c2158ebd153a1fdc54242678d5614cc133867c96030d6456349eb8d5614cc33947e38d5642ba3c2c06501b109ae27381b9157a2b0c23c829b054211fc27e8abb0f0a153c2a585250aa209ac580843b05260a6c7ac82f51fce1f8c4f58655161d1f8e13c87e3161d3f9e4f78a2b0cc22c3a7acc6a91d0b1b940b886e693c33f9c4f089b504ee2802580c4fd15760d145654abd89ce297a55dc6ad0d56443a378c03f0de12a8e29381b88f671a2c3d949f789c6173c29e478589fa0e7a273c4e7066a1e144fb8f6f06862b2a4fbc1470f0a139c0d481af1d0a11e423f844522fe0a8414d8269066a2aec1a18f4d15da2af45518b011b2e09342148e6313ee2a4c20a86a29d0b051c273833508f211fc7424d978d0e1a4c5794abb86860d3c57a4785835e2b4a273c1af15a6139c0d48abb0b922b0c76981471539139e0d481af0f6a2b4c55d8ac309ce2b8c28a8d9715be1ab47ac8693158e150c73e8e7115ae14ac2428adb0ba62b3a273c5150d12150c2a08e7d09ce2b5c5639209090a2b3c3c285d3159614b456d52098d5a1aac28484dea2ff144c28a8abca13b3d341eb8f509fa336d40124f0b80220e1a5c9c3e507ba02f42f48b929d6714149034cb98dc243ba63bc3c50af2383a614c6971cad2cb62da87588fa70f4406287d2960f0b242548c0a95cf0ad42bd8e0e8fa712a4247917e8eab0afc24c8fd0804709e41724003a4461a5c34c867f066a157c01180030eaa1f4c0d781ad196632ac65c8c7709de101490d802b1e7e0d9c3998735084238ac3bc845d060a12e41c480f507dd1f4e34c80230fa62ade915922f16c51f4e34c833500461d5466a83510f5b387c59a47558d32008c66a869900460cd43aa8ec924511d5634c83510f5a1d540d78b468f5b19fc34c86972446008c001833906a235cc6c2921d16f91d5633f86992446008c19c84050eaa48246338757845613323aac67f0d32488c20283510eaa08ac2668c4c8eab1a6419a85251dd62cc2001c335077a48b491081af035a0d9c76484210eae0d246ab8c8b1d66317c3aa824d00a61c7c00187908eaf0d2465540238d32008c3ab87ad067e1f4c91881ad19591f4e1808357192e2cd23d6ccb3035a325c918475780460cd491185590d2e1a643ab9231006606bc18c87ad241636141ff867f099a051c63647ad80461a643ab9231067e489a3abc0230d2e1a643e987570f5a2c1c55b8357035e29ca3d6c6990d2e008c57387d30eae0cd47648b2d24461564292867f1e160d5c63f8f4d178a0ffc266822d0f5a30a2785cae706021a6434b80230fa61d5c19a8ec9165a488c2ac85250cfe2cc47a68bc507fe13341168b290f5b0cac3328433213a137a266c24d04fa1d5426685c90f591f4e6c2835706022df23abd2230d32008c19a8ec9165a09342ac867f045613c4785831907fe09f4266c7570eaa1f4c2e484cc965b31b41ab83011659489614f829904d142761c08e5a9e1700643c84ae78ab214941cf40238ab21494011839f8d561ab426f40238d322b9c19a8023073e008c19a852502f9) (ReplayFast.packedGroup 6 0x1ede01087b68a0312742804b1d894e493a4fbc3451eb10d2e1a58b1c8a1f143c4fb47d7892a1f5a537c49d14dd04d625a8134986b0ae48774c29892a3dfa563c2bf158d303e24f91f0873b13e46144303873a0c0a602c58d1e352fe61b28ee68ed309d43b442578556095a5e1c2b52085183e110860e9783458c0b94b0f858216847c44b0d816641c257ec6a9229d2b2e565901495eb0b049144af3894e388a577c2ab1b792bb624787de95d73f642634acb8eca369c6d08aa4956b1b7c5414aaf855e370435a4aad891e0abc13d8db91bb12a9e2479082954b3a4c86d8fd49543056c06180f683eb07d464d4a9f894e1b4254ec48f1df514363b290c884a32a74128850d1875094612a825119292a76662825118952a6615a857b0796383a54bc3d91e6d2a4e36885d109752a466078cbe951f0c5c20c4a8d85de377a140c27505012a2624a84c694e30f5c26347ef986a1fba20fc131083d29be31a8dae94cf0cbc2204a658dda37f2530d02b0501296e145826884b709d412d49ef810a060c0d849c38c863ca214fc85901df0f341e588688087010c15b829f01de3f12383c47b090210ea021c9c305b236ec38382d9056e0bd40778de303ca09140e28f8f09fe270c854804313de05a429f4043812e079412284ff0d7207142b485e1008641bc8c34a2d8b421b92515c3c711f927be7248063248d03be0e289c3056e0b64077902523da0a9a077c1c501de1bf24f6cfe7161e08de7ac8b5081df03bc27b81491c8503be16c89c30aea006c6dd8237038a0adc7c78035207219e417a85e10ad23f04718852b0a461f1c0778e410b421a8c55649c382e20a8415b802104821aa416c82f513861b9484f863b00421ab435581b3033a137a4e1c2d9056e0bd437089c29393408c10549c3856e0a84010823f0482000435586a90226191c8d590209383004400580b8936b39dc5e2907a936708647e649b185923d5c81d497197f2109c60247f7891a0b242bf87de8fc713e4701413587f204d421f47e1895240ea3efc2af202d0bfe0e282fe8e2f071470a82ff840a371c17f81e68b771c5c2dd4197860e27b2024c01f00923cd40cb47b783be078c15345418a4a182c26f425184a20934650450d9896093c61b45018c8636ba279c58b09bd13a62958dfd0ad22f0a241c3750ad218b42d54471855e467222fc2a10d520a4c010823f0c9d0d662588ef0863f141436543038ad6026c1c342f7865e13641c3426780be399212ec033062900063f18e1f060637243f189b30a72008435684830d5611e4238847f09e60004557851304ba099c113831f0a66137c73884e11512397c3da8cff1d620bdc54c814514b50c7e23f8483004211e42388aaf04ba1aac354843b14561a8c282864f07fe0c7c22f42678fc6000423f8483004211e42388aaf04ba26cc27983031b9214e414982a104ce194c21d8a2b1382478c35142678fc6000423f8483004211e42388aaf04ba26cc2798dc90d5a1aac55a853309be138473c425d804210842128427156a099c54c400193661f8c27983031b92008435686ab052611e4150847f09d200042828e9709be08fc28685330a8210ec3db8bc104ba27040bf81a1004e26c43308a9684bb26cc27487e309e6372435586ad0606000428284df1d2e14cc12e8359084a39e21accaed04522a4a12ed25915e500064d984e90fc613cc1818dc9032614e401086ad0d560a4c23c82a108fe0904000850109be1434299854108761a8c3da8a2b138e33fc25581a1153a3ac44f78425059e0972000c02105420a4c12089b309d21f8c2798dc90a720d645778afd161a144c72f822b0f6e1ed44e38bc119fe1a8c0bf8eb100022a94192842104cd0d664d984e90fc613cc6e48359153a2a242898e5f0f6a1eec67f870d1d621f7c0a18a9e8fbf08ac1c58aa7028a29ba1acc02105420a4c12089b30fc613cc6e48539138e1a8c3298359246e25c21accdc90d522724574857b138a1b7c37089c3136a129c16590cb1f910c0e6e487e313662ba46f28aab09d213cc1818aeb15ea144c72f87b70f6a1eec5e08cff0e1a32c4758838b15222a840a28a64860713cc1818aed0a2613a41ac8e5f0fc229843da8a8f028a33fc3fb44f38d5611e423f867f0fbe365a181c6931ec22a34181835915950c0e27486ab08f21aa423f8a6714de13cc72f82270f6e37e45e0830319ea00941ff864f0b5a13fc34a8a6d087629c42bf842514592a366f7814915192aae0108aaa9bcb387c3f14dc993661f8c1a18de495ff129c3f487f11b421d8c36885d309752b8e6e48ac095a71c0c13a82e489cf11e423f84e68fc726cc29c80210365139e3f184e695871aac23886a908fe19242d6850508312ace34a85ad1caa106254ecaff04562bb24d9cad313662a7435586ad24b52a763548ae9153a15547424aad82e21b9254ec0210d5a1aac26f8529036126ce5698ae900421aac149829b0d520a840a38149047e06b4134905b13662a2454ac69b21e126ce23f8479087e00841508293047e2b0c14d82a104d22a745718251085226ca544c021152a2ab4559822d15112a5654a822b045e2a3a92dc54f1d8949660108ab504522a5a82dc69921f93c0e02583451e05379670f8aca85cf379417349a1a0b61d9a06ec0dd1341495e292867281e703cc05e50fd8d56422a875c4d30ce5)) (q (ReplayFast.packedGroup 6 0x256e25482ed08aa256a4a0c94112c926e609f8137002d1dc63b889bb1432188450747718ee226f430b89b8905721a42da882aa51f1154435528d8f02387c20f476f85961e743b787a69e5f11b4797528b90e6188441e52898ae6137a849c4a70c49167e2cf9092a4e749cc00b52878b9617d2942c6371b854a0e7f98572945f0f441e38a2ea5030c9c2a8837081bb171c06e8d808467008411952358bde07b27f8c0a31fe60e1487f434b9fe20d2c91a8d34932f0b4c4cb527f8a9a155c26f4f3785be3cda93ec3f7087d49b670d86a28f0b1aa425a83f122ce3de431684870a6219d461c813d070a1e125f1d16724da2f1a1a3c2f7090d0cee1a3833a93c32f8c4f083cd24f72dbc5fb80e3175149e68028c04a4ef0fc431490ff24eb0c3c90652739c762ac2938c5b5145d49be2538e5f09760f44517526d8b3a162c87f526b8cda45b276fce1f1dbe375a934c0dd23913cc60988f30a4cf060403f8fe888e311c43f94837825e20da932c6212351498e50684551411371e2cb8dc6a4c30e1c26e84d90ce9493615791caa2e307140f35091878e280a4acc48b091a2562816c3c714613e66098924c9e6b0fc424d87729283188430b8940906f049400b478980ca005a3a5c6532122082237cd2551f320912233c6d30b2e48b48b886271e69053e0a7821505cd0e468168a971c1e476c7bf42859b862bd428381c502a20b7c57e88370c0e389c0bccc0509bd05de0bb81790df1076e15683d1091a029c2be82851592119c1c887890e061d2c0ed4285855a1e7c3d387470e06076e0ed82852191076e053857d03b5497e246890089e716742794ad385562b4a92ec5330cf9449e0cd807f22912bfe2af86a515fe1a9c66f91272111496e824915ca4131f846d3879d0952123490447879382132a118c3110839029605282308df31be43c34df5891e12ec6fa8c10a4b306040db869b04891c0625487010fc148a636f90ac97e3145c30087aa8f7f157c34f46ab8d562fc23afc7bf0ebd0ff61fe8318a0730ae49144f2b85be05442cc82bd038a38e47958f8f246602d471390391391493e2b085f6a48316648164c77891a39523eac55f176918961598c768b0316043ea86249f833f0435a4577856a0b5424784bb0eb21e743cf8da10fd62b0452686b70c02145c27585770f5537061578dc0988b166462241f785aa05347c380c5037e37b432981f69e5318449204aff8abe3ca435243fd801e0ff2553c2cb1b3a38823e5c5a91dda370a3e4c7cb1791175e3e48aff0bad2a76713820a85d31d943f482e90d222a9a3e1c6111d8d094e16a814d1b4e3684129875c8e57086439540239ee60bbc0114615895e0b5415582eb0eca368436886cf0a2e2a7457687cb0c2a187c3e1523b8f9646ea91bcb0102e548a63708612a3e30c247fb51ed87ee137a8f1c1811fa51b1616085a90626464c28286c4a39b141418951538c6e0afc7dc4ddd8c224112110c2211bb9453e85087090c6e3fec33486a0a22f2a042c7858321ff19a433284dea1f70fdc80e50df8b3a1b2a0b2c6830d6904ee25a813b02c93db60e481c71ed9436e86f91cea1971574352915318891f3618387cca1630f1c215509f8d520fc431a90ff178d398612a8e60a10b0e0426f50838db21e92838d1db0659416e2588e72a097386400b83110831410e01c8db6a06b10a4560502b8002121a812c32b065a134c0058316a0430c5c61450178e06446a800c53114213fbe18a831300163cb27ecc4d5070d3f3618690009f8b08648424fc18c221adc2ba8fb09f1310a47f14a71892e29c2238c70308e13e0e045814a9eff0e0c70c4f79896a3e527b0c2b71c6526a64d480c512b93d662988266809309540244f57830a15540dd4f37a0460592173c2cb037e0ab4173435385b60664103829d0e550d1e1a38d4f067a35b21a3c353068e34f279ace2720a53ca60c0908894af162426f47cd8aba0f641bd45db8bb61f347ea4a4f89321b2a4ecd1cd212927564ea89d9149e188452b4f1b8402025c81a4ee78bda3752758c3a123253abe2478f831ee13a4616582af091e0ba434586911ef2473a742c4a7097539e62cc8dea9ccb0b1c6054e5f891a491272ac2ad2395313e2148425189d2a4e6e186ea8f971db43b187651b420b2c253848f15262bb23e4c7c90f9636843f590b09bbf15e46ef4c53989e1094629422f845e38d2331c6010d06198a71ace3502fd38f629286990ac9388e27f856b09bd014e0298e909c2b15d48254e0f952e11f486b4e05893e445a67fc409004e33fa6fcc48d1bdf0aac8e54de589620cca6f1c2bf0c990d367f7834d1afe0d4c5b74ddf89261f7a6e4c4a715cd370625489b095cf0f445734dbb9ef247ba6dcc1851c5d186e36b82bb0c35365e24f86ca84c717ec2b485fc84bf1b547824031837200c40d940f984c6097c153400981f201340044731844e16921c5c21f1fb9007e278801f071608ac39847d58f7e1f5267fc0f91c0933d6333822104d92a0624e86350da647d42c785830d8e1a7414685471c7a137a1cbc09b072e2a02662c6a100061a9a658c4f909ee1b0a650c3511d5d1c5e0f081dd1d41068e16d81c5040a068c35482c10e2e3efc0a990fa8e2f0b0435482db038a47b45f88716992b0b6c14e8221215130de91d8b908ed30aac3b44a9789362a5a22fc6ab08bd) (ReplayFast.packedGroup 6 0x28bc8ac895d0b6a33a28acc0c517a926961e883c71349452e87f916d2099451609b8e3b01f1442670586990a5245e422050db8aaa452a858c0c512bd427e15988eaa0df0ca41bc4db98b2613542698db9250d415e1ad834f16a541561e28b2ca08712d40958f368007000c47049c3893a270a142c28512993a662368e98827f04fc09b9272a02f044c86c5001870a3aa27e2c1c909bd3ec61bc83770bde3d440f580391c893e362e38c049da30af47684f7d8a6214941bc4dc7938207b2001c003102125be1f8843b00d239ca4adc3f112dd000e25c817312b60fc4001896f825625bc7bc8d99a012023c7b74d7f8a4e1102579c3d115e52f8e493827911b526764ce845511061f84456499d916a1f84444495b93fa2674001895b250a465400192850f4e1c0c3cf87eb057a244c5e4915d115615d40c08e2e92b712e44ad817297774a4c351495b92b6000c5dd855d210223f485889129777000c4ce8fc512b61e746d088fd121e23441628ddf1226158c31b92030d452bd644387e111652a4e24f91a2933b26744fe4a1b8c2e3bea4fec909137f1154488499d800626748ca92852349267625c817312b6000c92288fd250a3a141e88913121e3cac4558bc923521d943088da121b51fce3f9845308b2245a3f9c8f108aa23e2238c92708b223ea001c81111c2000c23887f307a20f1c48888bf121e23f488d876708aa1fac4848fdf1b32244a467c48d119d1fce23880030972244445f87f312261154484899d091a23f42d48d990dd926766f788be8fe7123c6ec90170fe511c6001899d077a0f441e389bf117e220448788fd05561a74489848f08e23f046698908937f0f1c1e883bd117e243c47e89bf12121a748ca9265122526fe2cc84b502a20fc47d88307093649e47fa8628933b12e40b988bf096a05446f78489091e1234245891311fa2424160909e932f47e440c4003800620424a8c95f08b225424adc90910df114c477478592b612ea3c0c48f11d51b1624588e2800712e40018172850b03144ce4003869a000a06ec1ef22cd000e00183f101ba12d40a8800109720a14362812b14a225bc7bc813d0a623dbc374832f2222004400587810f091b1600183f1096a05440958a5112de3de43348f6f065e004400586c50f0b12e41f380b917010a160a88597093a0b0494e86cb02560a143c24781893648342438eab072649ea362c49b24f207be334927680070d340f7800313f907be36280dd03de0a1616082df050a2bd46e392a1018107be25c80dd00061b1416085970f020f9c6e18ff910de441c33792970c9a45148848507022e41bc0f7486f9ff204ac4b7844107ee284432680c10a0e3df23c0c0dd00061b1409582c10b2e1e0409e8a5108da0fdc365864d1ff23d3c2e589c68f03286c6e1849f220e3fcc8d09043076d1b1600189fd0256465436282df01823b7c220865323091b164df800380060d361e688ee8007037425c834d07ce000c34ec6d30b51000e8ca80dd069a12e41f38003094e12ec3ce8da11776166443783f90d8a02b405a80171526129c09589970d9e194c2208e1f00be4522001d1950b321e0434e800317c52eee0958599096a0b7c0608a5117761b1405a8f368007154c2a380030bce25bc60291ec97c736542fa469d8f0217c434e4a93833e107a437c12b096a25bc21e86691ede1f161978737a1da052a362d05703d50d3606e84b50e6e1b4c23386c50b523e3491691a508da04ac4b7843d0ca61a5c7b7834d0f891cde39b878108a646549268a448d3b114c2158a4481bb12e41f680ef0d3a04ac43791671ef20fc47b7853114a24a5c06086ed09ae0b7c5b7856501ba0d6c6bf486f8d3a27f425c869d10de1bb42d48a1a94a304ac25a896f200210f24ebc4fd0ac921be077919513ae1e068ca886e8d3b03bc25c83ed0d3a0fc45f1812b12de3de4334928b1422415406e469d8d3a1cde46e845311c51a7634e80ef14a216a43c0873694a31a7407784b907da04ac3c087371b86168424f8a931fe646841db80b51b6d1e0609584b502a2071416f80c115fa4564952878114a210f28acce1f083e284426d8669026a089239bd1a5254e49a234ec69d01df03bc1e88a248d3b12e41f686eb02561cdc25a869d0882456421e86690b3e11b423e83f907620edc05a8f371b6e331406e469d89721bac095869d21da017c0a54737a32a12e41f686eb25520b7c06080d30d3a4a9432984a724de1cdc7e4469d865e382426d84d30cd2193c34e52a989721bac517919501ba4a9e2298def11814a960ae8440a54712348da529f99de2f740738b469097214c22c884a938f15542fb49bfa32a4a7c95189bf08aa271a951c2ab232a46cc16382eb0ece1fac951845319a623ea951c9191bb2245a950c0371c81286e8d28a1b253e21be6f788ba907f20fc437529f879a275a94ec59723e94a6e1e387008a430074290529980663232945c0031afe0d3c1ad8d491eb22dba5f1c12b0dd60b045f1486fa51621ba4ebc9fd08b2114c6f789d6a52f04f433a50cd82a64332549c69515254a561fb859ea1bf0b0431990de93373a9c0a547c5894e266c3e252938582153434d84f30d9549ce93980ad002d21a643483c510c14a461649118934f03144d351479c1606da507cb6516d2173c5b349bd84463f724ddce4d13522f524b2c56f228d))) (q (q (ReplayFast.packedGroup 6 0xae41c5802d011e051c0a4911d1c7e00047aa91ed002a071c86d82a70fba470430384411ffe45b21c5ca6701f62acc1c58950956727048f6814b13de3eec76d4951800605a436d917d00ba04648e08e850f3a369c8728950871715848e1838a8c0f01fc0478f6f065e382447a91830c0e290a4ebc46d08d63cbc7b7843c81f7000c178805d057212e43f989d714ce02d4056808f106e2acc07d8adb8652067c03640fb9566023c05680b5106e052c939815301f6413413682690dca3df433786a909be1c5c2ad81ba9567023c05680b5106e052c551832920ba43b41b98f7d1d0206047ba8c051ce21942551c0b524e647b40d88021151f07742e14a678fe6023c5c049d7945e000c02e8169234a26763c2879d1b4e26721c5c37306f200e42ad831a826f04dc1c549ad9b861b923f9c05d0fe524e60d3885692632a8c42b487182920e2c939460f8cde183a42bc1b913ae06c23acc2b90262052c01a8ea71c8a00540c081168cf706e40d884fd191d19e67c988f8872f2acc20d405d80060ae402e90ef072d0e9e6f592a103d10e5e02e8003057212e430983970b520bd414b86790b2e07b44e0855f215a1a941f38e4b011e440a1cbc6790abe017400182b905ea0a5c33c86130d4a455433481ed072e31144e081a7011e45221cbc0030972017415c86790d4a1a9c8aa90a70a0e17f42fa82f5052e07b41cb85af077a0b0c14d82990c260f9c77a83a71d522bfc1f8841902920cec8e287588cf3017400184b90cf20ae40b480db0b8e184c6f0856322ce023c60283eb170206e44e08e4a8cf303bc25c83ed00ba33ba281c5030d4d193e1e8890e8a070dc428183788c0f181c20284070292309a303cd450292102460c450380664772272cf4508750ec635b81038566231202ec00300ba140c1d8810305b2071415c85631ba6023c0dd81b9004208040ce8063180a376c26f90ff054e181c35143b18206158c272808f004206ea081c2d9038a1b8415c8e490f8e14bc0818dcd0b820bfc35680b5015a20dc0cd808f0296170c93941038f8e392429782d90086071436b86e10572040c6e68dcb0b8242a435681e903561dfc1d845a381b605a4001450380ba000c25c816901b6158c04781bb030a06e472191290dae1b8415c85c70a060ca470591a70cda04c4737901b19ea052c10f864f082a49cc1f58de88a070ddc1bc83eb074630141d090ff03da110482e81251c7503562698f0c80bb000400186e100ba0b6406a816909ca140c05a80ad180220dc0e28679002e3b7c78d807f08821a640dc45038572374c0b482d9038a37ac02d91710b1a0a9c87f8c0100864a341128e1b1b9a1a8c0d5924689cb0b6402181c50dae1b8415c84e513823904007912913de1cb42ac81990aea168c00d84dd044a3a52272c2d9038a0ae46f5805b22e2140c2d182a709ba15a489c9247044a3d7c0d481250295035616c81c500020ae472487c70a5e066c06a84e5016a02b493988370b8644cc0a5859f035238ba272c1c522e20bfc55881832266005a06ac1c50efe1f1c16c804300021b5c37082b902060ec42ac81ab01aa38ba1d8d1291c7e02e415380151c3644d2081c2d9038a0ae46f5850301ab2b6c2d1405d8006000415c805d0762040c02c816922ea21c464e80d50cf6140c6df81e70b1a05540d781a921fe107c3518e1b05e20a9a081c3b100ba021403f9273024a040c34c854f14cd040e27283b1010a017403f9273024a0fe400181690dc212e40a48103043e47b40d981e50b8e0fb407789ba89cb0ec40a483b1010a017403f9273024a0fe400181690dae1b8415c8103053a07b428185750b1a43fc351843f01de1844251892f09763e6c4d6870112c10ec6001908d00ba000c37084b909ca1a6c34c85590a9e24e405a80ad106e052c7978ff307da20dc00181690dae1b841d88e73094603bc42b892f891e244a42bc4bb0f3a369c6d08af51c4222aa1d8c3190762167c8509137022d139600082b91c8606ec0dc9129030a139405681dd106e052c17885c324e6045c0cf806b1f2a110423d914a8b87054c70344e58dc224e202ec0030dae1b8415c805d0ab213940d785c322ee3dac0f545c380ba13940d7854f0d32000c370885709720fbc36b9199057205a4042807f1c8a170c1979159088224cc08c893089cb000c0b480db0972000c37083ef1702270402e869910ae00042728e090881139600182f1170227040b486d723321b8415c81190262050c092910924b206c401481dd054e089473f9159126224ba02ec003211a000c25c91290dc20fbc8d4805d0292051c272866d0d2a471c84444e587e21a8c7978639151d017600182f10972000c37083ef235201fc15c8149028e01740c0903d047e08648f6405d800612e437083ef23520ae40a3912900fe05a400086d700ba38fc88e8015038e0a9c93586a323f213fc6e8405d89ca134c0c2850300ba0a7472844e5a3f243fc0e481ed09ca45644568453114d47e635184410c9e136c19751a9a252000415c8e43037606e45c081e51d7e27040ee80b905e20a9c00a91a9251a47b67058e4b088146a60988ecf24d945fe2fd82630b9545e666f917ea2cf378480f85632112141c87f5093a1fe1a92281c1ed0a06079a49cc3ed170124de899859e926312a425d879d1b4e4392497c939125e24dc8498930a2b3) (ReplayFast.packedGroup 6 0x39243e3852f05fe173436d85e90bca178413f8deb246607a44e0803703523d5c36691410c16055c8cc8421197e33941f782ed09761e7c1a5833506f6150c37d90a486970cbc18b834b0cf10bfe01780031c92016c02182d9038a017415c84b90dca2bf46e6822522620bfa1f7c6890d1e360a1d3c1a500d90e2e4af893d12c23abc4a243639462257c24687e4869b071415c83a684ff0b640e28afd04fe16fc372427f85b2071415c8e95054e17042f0923284db1664516405b8036016c2ba8ebe84d318744b34183864e149422040fba32a03ec3c2413f87ee132209dc4d71b9d03ee3cf87eb0f3a369c8ca8269027500be001908d005d01b6338826e806b0fdc33a402f806a023c017803501f60fc4001805d00da1b6c2cc912100fe051c0a4865124e647b47638ed11fba436c8a0406d805e00d407d83f10006017415c84b902d2021403f8147029249cc7098ec71d763f74187829d22820fb407785a10b8e07a40d789ba805f00d407d802f011e051c1f88085029201b42358a8480db1f747ca402f806a03ec02e806d005d04ee55188b480db0fc4047808500fe051c0a491ed21b60c5c20c841d159e3cbc033c531222100be07d8067093a00d41f8802f011e052420c841b0c7e0c5a017c033005e1062033c05d09721b9201ac0fb00060bc402e82b9097200d4033806d0b323d5c890813f12a219bc338826d09be07b460280ad0bca052c8078e1880db1b946e185a1224204fc4a886711f1a30e2033c0fb006a126c1f8800300ba12e403386db1eae1c1c0c185f10372390c705806d074602b441b84171cae1102036c0350972000c02e80fb00ce060c1ec83bd0b321c1c36d82f1057207b40e3813b00d909a63f0895f127a3f7c4b0406d80ba01b20c1c0030972017407d803500ce1c1c36d82f1170202b409d88370296386405c856120dd02e61a6806da36601b4247847080db1c04440406787e20bc415c80671702016c1f68139060e435c13f904d0dca30e4193855106ed019e05a80ad106e052c70c8067065224c2033c44100da14cc88889ac806b03ec00182f100ba0ae425c8067006a1b6c7ab80b90ac206ec0dc8021030606840cf8029228a09a42f785e904da1aac750928309bd09a60148021027a01745c087172332055c47a82691169055e0ab902c84d323d4380895e817302e41f38b80817304c40008f570172068470f8f95088211ec3378fc51d4102e67ab909504de06e40d8867b04d2395c2f58bc503ba15042378572806b0bc415c83630dca0fac24e82b9170204c401a8e3f0b8e2b6c0a5810b017238ec04d86ab07163df41938551034214da1c5c49d09e61b2c2b98c3886c700041f78b810dca127409880351c7e0e2c220849d0cde19c427988570d963a840e48c38806b0fc401c80350831019e07d800300ba12e41b187590db63d5c2b081b91c86382c1bc83bd00ce3e542208f790946194c8cc84bb0f3a19266d08ac11101019e70583f11d9e019c21d81a708d6136c0a1864908351d6657f82f105720fac5c08e3f0dca1aa424e85c70eb23a9c4e08a67002a071c0c081e5054e386c3654759893a0fc420d84190d721d641bc8551187244440e48eb70ae51d667058e9d03710d8e25c83e706c63d5c0018707062e000407d83f105e20ae45c08e3f1272270405c85eb002a071c37e82a722da382470d921508751c1e0058183037646b40d843638006017425c83ef0e0e2e0207dc75906c603ec328c131010a21c207dc3630eb203ec00182f100ba12e432883d90dca171c2d09121180a04fc4a8866f0ce2137c2ad89ca8ca30d8c3ac80fb00060bc425c813107da16642f885e91eae44840dc8c0512a20684559436386c6023c3f943638eb203ec02e865107b22bd40a5899d1b86127c2d085c7180a0d8c721855123450d8e876910723da11041b181b8933b000c0b483bd00ba46544ce4aff8016060c5334af5825e0494533818324e519463ac80fb00060bc402e82b915ea1b6c2f88e43037216648908651246a071c41b873723d92bd607d84b907d92a8e45b8dd911451d6607d800309722a8c832813105e20ae41f383eb0be23d5c7d88759246a0c9c136c29d039209b4559c66f09bd183e1fb860e954703ec25c9065000603ec15c84b915460fac2f891c31f612a8e69980fa951f3b3c21e4a67837606c42a881a692a309bc4a8826c939706140dd4951843e067c93946f983021be2498ce0b126119e647d87eb0cf124e64e081b90d9a136c0d3470793820004178893909b60e2c36685250a521c1c4f781b11f761b9405c81dd15fa005411246cd85e20ae489481bb1c8638fc05c81dd002a45ca1c5ce1f1261088e1e389ca81f7000c178805d057203ec36d838b0b32448436680ad106e088c4a8887180fe21c24a8c0030b32448436680ad106e48cc17882b902961fcc72e8561022e2a3c0dd42238b32448405688370ca2023c03f814924e63f7414e822303d206bc2fb8ee52155194689080ad106e052c55190ed0302390c7dd86511c161f8c22046cd970207ac1da808f1e990e2e00180fb0db60bc415c917d14ce0e2c0988759005a023c88e8e3f0002071c04d86ab23823a143ce84a71b421f7422086530ce23a843668fcb21b616bc94447dd9c3e3dbc13747598eb217ac303c1e503750e2e5338003138203ec36d82f100ba)) (q (ReplayFast.packedGroup 6 0x159c5f84581891e30341e384470b0112b631e91691e7a1a9c350821d0959092e12588108b030abc25282eb1df62bb42c087648497092c33384a503a60b1c33f8913091e2f246068efb15da1d941e384470b0336842758fe30da219642c0424b84962042325c2eb0eca111c6d08a8b1089092e12588c505c6192c91787651b420b1c464848f1df60e2c8e78611079a194c82288ba84970b8c25c8af30dd62b946639191245e1d946d082c7239e194c73a824b132a123c87a8efa849706fc3ae824b11ad2bce5b2890b094e464491787651b422a2c8e786531cea2bcc24788da95e70b1c60583cd15e52d9625a812b232248bc3b28da1239e194c7399191094e0b1c8ca8c0b079a48bc3b28da1239e194c579c91311de377477d4aaf8b9a12e49248af3091215d453247ab855a2a9a32fc6d3093e3f3a172c4a7058a0abc2478bcb05ca2abc86a84eb0eca159c6d091cf0c02197c3d54af5a00e2bd25aac3e306f52bfe24d904a95fb0b6c7b14af5876a2edc1879084801f003c005814092ef2bd482b897695eb0d241aa835716a92b6e5b2834316b92b3e01e8316815f02bc7934aa38a56137a549c677222214c47bc45a3893a18b42d14a8f8ade38c2546d1df017e386482f4a5b819a3ff21a9c28d14b5087e10f810b1f45012616d80890332402c1a980490aaa389a53fc6d305b647d406f85830b1e3254147866b21f242a234fc69f1871299615f91ff14c9299e1da83b706220e0c00b4a2d8c5e43ea31fc63f24e927be2cd8a9283b306fc23d874903b1272e14a89c9853a08748544939843204c454d46cb802e386436547bf8da61efa3b0d1f512721d824ddc08922910e9e31b9267074e26ec7ff49c79d760e9a4ddc0150211055e0cc910102ae033c06689ef002d0e9e0e283a680fb01f47f441098212043c00b43a7a4ce0e9a4d6c619056636ea3fdd2391f391d4e7eb82ab04f62a32141c4950835096625782c90cae09e46f68fc901861fec3ff82090ea61c0c0c9828304b126a68c981050bf926867fd8dfc84270b1c13a8213134229fa4ced0bf22351b7636e8c3492ef34fc1a88b64846f3f9c11b49618a5a257e70f82088d3f0dec293837283bf077c92a422f89e208ba1bac55f0bf617f4131858f0cd61a7c31383751f4d1efe31b87090b1e160c33587be92a3165c85648599d3e25da0e3c1cb10b100ee10c82dd02a22bf40e382bd209a00ea49ec29d051e090a3a5c6d30f4904ce0cc874b1de500ee31b818d007619ac0998f389273163c2c1866a82cb0abc1658e9105d21d9c6d087eb02ca473a499c6d71f9d24c61f385fa91eb061c0dd4871878e37d2434c5bf21a1216616d8e329047033406780168feb066404691028fe70abc44547e39a62223a3e3c3c5121d1ede1df83c710b11e161df88ee8e9f1d3c8cc47598cda48fa3a7d16323491c5e05388748e0f164c7c0433b83762f1419d41f599d207d45ea41ed8c6e1a820c7cfbf09e607b40f581c91c76063c26f46fb951e10ea366c64120391b2e24e8fcc853f424442740ef81de0a7a355c593138d1a3e5178868846708e41194231822208c2344c6d3229d19ee16b8f608cf313dc77346678006242a110c667044119d634b87e280b7038402d465185924102309c4a72415181e16f89c8890713fc2414061857a01822f7d1bf1179168e16085970d9515fe50583c51405150624688a88a6f15e4576452f916e3044446447b858e4322237c8a50502228a1f7d11723e90ea61f1921a874f3efc6df438b891e49321b1c48d241d0d36430857f10450d2e70a90d485ff0e148ea42f5a322427c325427f8352052a136c08f0ac206e20c2c653241d03ee293843a817300cc18d4071891a415202ec3cb16590126337913c8007000c408402f8a3e0122001c05d000600bc61a405d805e01c402e8003017205a406d82b905ea0a5c89f808f02d216a483f929f015a0ea41de8837214e052c0c2818101f604e470c8e5720b902e6001802f00e216a402e8169017101c602e802f00e2000c0b480db04da09fc0478561225a181c83f426d81b612e41f5826c84ff12e48e083e719dd00d601a844084db28bc5fb8d811a4226a42da8933134626ac16a848d0d16483a0d3d0b1135501c62d1802f00060ae403885231c2e171c2e585e703920bfc0f44071800600bc02e82b90c260bd414b85c704da1d3c6dc8071037209fc84d40718a5e01c46e381a685ff06bc94f427f97f214b48bf426d8fea14ac73d40b585ae1aaa031cb3b01c62e3a01bc22b243d00be25c800300ba00bc01b80b502d209fc9238063099609b46f5427f8972000c02e802f006e02d40b482d90402266444040b585b20ae472487c705fe39e405a81c51ba6066c13f8e2685ff39243e38043038a0ae43728dcb04da37346e18deb03d2193489f819b015a06a470c82ed906e052a13fd13324e500de001802f05b2071402e82b90972016c01b81310d560e9c13f834d09e63f2c372427f805e00dc0abc1c50efd00de00182b9005e016c02181c505b205a402e8037069a09fc36d85930bd617bc8cc87871802079c3db914122da055c68b82ed09761e74897838a84ff000c0178037069a016c021816905b2071402e82b909721b9457e86b90f0e0fac5178c0103ce08946e692470356345c1b14037800600bc02d804302d2071402e82b90972) (ReplayFast.packedGroup 6 0x6dc11e8235133f0a9c0e58eef0295093e33b8d8719663484127899e872b18bc4f7858909be067424f86a907da0e540478c4517fe06dc11e814a91eb31b42148d868d9b12d40958ebb1e6e043c042814a85cb46ec1728a770ec9045624782d51f5e2382055d08711a5020e0e580cd070602ac05140418162005c188811501060102014c1b90376066c01488f50372005c7e39187033a3a5478883fb0d9927be26984d513dd08de11b8fe713ee3af24cac995204536e60ce854f037102362af83df011a06e48068378998f18ac11d8cc699d311b47d648f5810623d2291c209040a148c7884cc790fa3e42285c2b710d2331c8038a01040a082c2de8e310c8a06242854a01853a28047884cc7856e17947bb8209053a073429491ab09bd31162a8855b09bd2ffe0a890c497ef061c873925497530b7c0a88e950c82090a069c0d301a20b7c0a881bb175206e238ad27b0e292ea60fc8187230d00d601a843c932f0adc87747159aca2fdc5d487151b0125ae0e58ab092ab135c269867c925b258c55e892c92030b1c23d8f89207d1ec62b181ba8cbf093c46b457d8166490229bd25f110a4a6c48040af921602bc29b857d02da00ec455865f0f6124be2b083788f6305b400187b1244e1a247ae457d915614dc246857d253602bc0b688108afb02bc29b88ab007605b4001857c8f63200443a87b1111515f643a888705a615f2430c80f2492240a29bc0af02da14dc4558cc7015e23f443088290952204481d8da30ffa2b044b986531f3121868fd8003232a27f4254881120761c041e6872711de1fac44c89131e52481237dc10d04d914de057816d198e22ac29b86fb2332270c8d246fb90c228bc3804537807622ac66384b90df614dc79a90170dca036c07783ed17ee03144cb46fb815e331c4558af31386374c49784550df62902497ca491b7221aa383c81b1b72249229bd1950a6d1bee6dc88668a6f2044327870083933cec26f405d92d601744aa40af921614dc455803b015e238444081c923c6000a0e4c6890391197e246929b1021150631e89b50226157404583e31f06411421c8378815f23844558537015e33a432f891108b2150232fc89923ce244a057c0af11f9043670586fa815f242c470810d214214dc32f8cc711563aec79a80af039346440e48bff113206fc23d876504a623420e4c4a9232226c440840af857a199c2cc8f8b016602bc3838e3b07be07240978dc721fe3112086cdd1198e22ac08682d1125e27f41f8849b0226405c20d86111df611c2086c4b9021a27f26e9c48b12113746931901713f7283422c89fa9b9f0a5c1458f8b0ccd371e40186669b77123c44542ed81160bb242ec48b110514de29b890a8f871f0c48a47c78f8e240a29bc537121d1f0e2298a248a6f1f0c455803b11c236ec29b8dc7114a21744894dc7938646944acc8a5165914de4ac82c70a6d25666e389c312b22cb26e3c3c512ad36ee5f887c912252fc685082bf0c6e365c2cd858921fe2fc426f4db987a21c023e1c90b1156331c67488e105a2244c4fe848f10ba3bec1f881130f862292699c48b122933a64e189fc998f00ec440453790fe14dc4454c9d843245a2414c2b7105245a264ac4470ccd31167f98f2f08820edc193859e986b043c0a54c098faa30164dd80891d9e4022600c2c918112ffe33681310112157c84c8fd297e3153c3514bcb807610da5c7cbff1a612d96098867104de14d42204829852a447a142c28510512bce24f893289b7136c7d942258c1a0892018c1b3006245ea576c7a502261be615e86f8940306248cd49ff93fe113c2268a0095cb492c54589e4807700ec557c16911c12996223844f122d2396474844f11c9267e32a88d8932b057477e497392223dcc46848c3a496243a456c2d324963e74491403b82ce00ea2ecc8c3089a22ea2bec4a70b6a15f42ec4803816616648dc8b0c821b0afc40140ff9dfa043407f8ec6914b1f1c47e488d91fa479c44c482f893e1684532482781463bba402c90b088e24220ebc2ad03ad200e32187a521821bb201dc03b1155192e22388ac807700ec45f4581889e24422a0ce5d11dd092e24689048077092c01d891113fa270c227890a85c7113447c42c5889e2062125c2c70076244c247891114362424488844f12b6242a01dc811058a199c12582e311464204942803b134a1504165888d11490b8e17188bf058e199c84092850076240c51788d7091a2232162c2c50c962014401858108f5192e162824b11560b8e45f82e3155d0b1612582c50c9620bc41386d30d121e9448584471059192e162824b100e205c40187bf0da61a2415687a512160b1c325488d8cc2483a162c24b058a228c31b88b3111a197c36990b50a82267c72a42c5849622fc162890b12e612247e786d3121d25ce4b9889d1caa0f34517844711ee41a448a4973894a18dc16387bf0cbe1b4c85a91c10976302c3ce82ad1b422a2c44842c58d12243a125c24b058a25cc333880711460f441638c0d119125ce12582c511460b1c464848f1f5e25ca162c995031a244c40882af091e199c25283d11b7a39941624995932a48ec45b4995a3220b1c17585818eca368492544eb85961602125c24b09d5063615e815105ba086473a818d209d0b1616288a489d722dc16584a7091e3bec57691bb09d61d946d086d1239e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x27f208ac08d034a24244fe80b9055a12a40f9848b0236235c3b790870976246c3e181150f8d046e24582c9055a12a48648dbd160e1d9438183c51b4e36846cd815b1faa16c42d985d10ba623446d08ac1009a0534129811b0cb60704065871306fe1bcc71b846905fa05ec20084f481730afc35480b922a50696484808d034a243c24581cd02da23820e6c4a9003e12e440883d109761e8437f81730c6e490c36b85750bba14e435341a5a4c605b416c81a508aa248a0d2d28f091602341e88e850f3a36846d3912f154a072c0e6819d03361904084893c822b428431b82bf13de365c2c490ff24fe1a8a069c8591309023644c801f1102244c484811513fa034c22981a5102223bc11d808d0fee47aa11dc55d07c6022c1bd83791d760ca411d9028834b2c044704115922627f4069919509720ad4408816d0dd604541648faf0f862454223891b034a235c8248a4d0c22407a08ac11511cd091e70f86128477020c801801681a7034c4fe4163803e12e4372899702e5034e44c80d302c62c0448984a9038f2b9c4874163895246540f9816304762b9c0e38915034a111c485423b924a23ac1e88e54838f12a457388e705ca235a0b1c1f30b9a071c48584471232238c1728d3111a6058c3b241c783e6069448985cd11c20b94468416384322bf2069c01f1256058c00f80d31602222c6e4888681a7038406941a58cda3cc20b1c01f1eb9057e44d8455113d016602c853e824f111c44d4121889e227a087c717231e24a205cc219025a02e408440d38972007c0b940b982aa071a00fc167003d012e22782e2803f1d040d2801f233205a416f81510972012c0a3808f02920214000824701a602e44da9073048a24f425081af03521a9c3518205040e1bac0b185bf12ca16f47a140b982d2069400f91990096051c0478085048e034c03f832d094e242c25c83e70c7618f405c862f09761e7c3f5810f24421112087c63d0c5618ec30884b90dd61a6c71385f70aea1ac451440d3921612e41f386e90cee23d414f91c110da0594432404b803e12e4069906b048e043c09086a70d42407c2af8f85136a0f9c8d7868f1aca36146a48b6f00963282090d06b048e06940b482df02a212e43759149224e157c80681bb0a46091c48580bd05be463449e814b04163bbc2f480a306f22e048e991af046e216a087c16920d6091c485801f034a0b7c25c86e90cee1edc127811320f2465c4ca893d03122a72069c01f017a069425c80d30d9a18ec315863d1216128409381210376158c511854f09be057c2af83e70286043a0afd1af05be07cc25c918d0296117c5ff9255153a3d1434783eb156e15bc38a41278c7a18ec16f81510d3636e40dd8021198d034e0af80d302261eda069c01f02be06940b484b90dd2242c12780bd231a052c434907f024e0ccc069856107ce48c4227885e81a7007c0af81a502d212e4374890b049e4634434814b024e0ccc05e907f094e466406984bb089e0ef41bc886482bf04ac61a824681a706940b484b90dd2007c05e81bb004208ec069907f13ed043e34788f4803f043c0d2816905be12e414e839520d6007c0a38149048a06bc0d486a70d461bac49e8207040a16fc78e9022803f0e54485867f0972057c80f8cc50d4e1a842af92231f0a3c1c07783ed1b0236145b78d650a32111c35d801f18da31fc0ae81ab0411057e835839505be054425c86eb2292449c2af900d0d4606ec92e80210c12057c291c233039604220afc4b90dd6242c16f815102964634763815f1dde3ff44b585e91d5641d44f68445888e288214ec10f034a18f4366890b089a111c478808f0ac606ec090c18705be0544010823b10fa08f44cf410f834a05a425c86e905be043c8358247121619dc25387b70242044c736919720f226540c4829d0d0a1dec29181cb088a2a7407784ba8a47005c03f819b03710a760d58522848f3aec821410f834a0b7c087890b094e091c09081130c8a18c4227877b104e26544ad81cb088a2a7425d83bd053a03ba4adc1211dde005c03f9008904f06943bd8113094e242c16f800b010a061c8c69255153a111425d83bd23e203ba3bdc48f124d11163ce8da10ef5091e0d287b7021f0b7c25a812b01823aec4ad9043219e460c0878085030e091c508844507ee191c86e81ba8ef72a2c46c429d860e435c623847523b63fdc0a380871e6d091e043814a834b1aa415f8247043204a40968ee91a36072c0d281091751091e123863720d60afc65980bd053a12e465982471a420fac3bd863720d60e544858827089a216e223885a9a4318dc36990b2904f023c2b18de90d46255418d477b9966091c31b877b0d1e4704369901e8ef732cc05e82470c6e41ac1ca890b057e111c690829d82421dec0899169132a3cdc8e9829d104d348625291a509761e746d08a8b11a532ce123863720d60afc6cb8cb302421dec73b89951e6e0ebc4b58eee99670e544024a77888e204a1cac4b502563aec79b810f21e60912123c3950d9a19dc3db82df21c6190c12391971572163c4ca829d215127de3ce8da110162a2c58e88488f6f2994485462f8f6e4704407439582d212e437686cd12160e54127c67709721a3c1f58d87049e38342128d64872b0afc24f86c70c5e27bc364858909be06743d286a905be054425c8395049e03bc0478c451b5a) (ReplayFast.packedGroup 6 0x33c4148028819f089c00f80af088e02ac01d8882817302ac11380ce815703bc113801f019a02bc05591952332044c31e81a4815702e40778227003e22ac05784a50156244c48088e0815702e40778227019a007c05788ab056e02ac10c82d722d2111c0b6891910260ad40fb40ab819a089c00f80af088e03fc41480aa81ff089c00f80af088e0adc05c80ef019a22ac055907b22d205d4108816d037e0b440a68707056a0a243ae87270e8a3a7c81b8bc3108d02e607f80ef044e007c45580cd015e1294210803b0972045422684470172048444d40b989721bac05c9191024e18f480f898f0f922632093caa7132502e605c897f0c7a407a08ac219044e033400f80af056e45a409340ff819a089c00f80af007612e40c280ff022a04863ea8c0502e503fe0c280ef044e033400f80af115612e4375811501fe18f40e686a1023204820c2c227003e03340578185105204520c2c227003e02bc455816d01ff421c4108da512f903be0668227003e02bc25288ab01a603bc07f848909163f3c369819b030a2b1c36287ab1a65066e44d8ac7210e224207fc0cd044e007c05780ff0e961efc22380aa81ff03fc0698227003e02bc25288ab088e066c56389150f56238a0cdc227003e02bc06980ff088e03bc0c2c227003e22ac16880af094a02ac0e6811902b2369c6d187650ffa11ec57241639c4228d207fc0cd0c6e089c00f80af089a111c07f874b0da642d44c540ff844e007c0578447089a22ac44d889d112a2cb41e29069112d03be113801f1796034e11380cd003e02bc210893308e62bcc36b92430c6e1aa435086a70ab2157c56b85a709ba15b433d867c819f007c01d8874819b089c00f8581015d023623d874903ad010622788888053222c4438ae71001007e014801f110100a60468113003e12e425480d3005218f483d81cd028e062406681191b72033c0208d9b1b4e1e740b180ef028203fc8cc89b50976158c1de8f9682c718f40b689c31e6a15044da86eb203d0106069808d0052033483d8189039a18f40b68113003e010424487811b5e03ba020c08d01a600a406781cd0232033431e816d003e01040a080ff136a158c5da81218ca625d2067c1130c7a24f4067819b1f42081414a916881df438c90e829504363ef44e44041839a0464254804102c612ea020cf350a8215fa014c0d3019a00a40c28121055a0234069804101de123c0f6891d11b2047474f87050e4e0ef422687eb11f230447e0890483db02340698029030a048402080ef055a0b241748da71b3604640e640ef924e113c48f4041855a0b242548ebb039a04640978d9b0ca21c9c6d387eb17c60ba4608890501060102014c0d301de02344e18028839b02248044185811a034c0b684a90226022406688931196239416689c3029623ac08c81590e4e27ec3f590d91822237a014c0cd01121aa415f87a521c62ae42f085eb0b1e19dc14a8a5b005104b61e588ee81df0234069816d022612e404480ef039a03340f682c9025a052c08c8da91b3504b61648185204e366a066c21903324404096916f002e03340e5877e83db1e0425481ed040e12ec1de89ff0296046411d824f0fd2369c0ac82cd13c6113c4f3424f856a304455e8fc1140d08ee50b844f1431081e3ce879f02c6369c3f58207157a279474f8a12840f285c08e89e883db26242278984839b05b437687a481df034c044808d0226270c49c814b023203bc1648d9b1b4e14340c2d047114103be069816d011a270c0b183f10952044c3c084bb030a23ac15a80ef1d8e15fa077c6110d6a1fa46d380ee830b26244c38459159225fc86c898082c712a43ce8da71b3603be0ac82cd1195034e0b1801f097248dc0c284b9003e02340b181ed121612a40698173022618f407784bb0e9e06962268e6d238903be3478e6d01dd034e00f84b90f521cac0c284b9003e02340b181ed12161e746d38e9f0f3e044c0e681a501a507b60898f35136a158c0478173176a052c580843907d60de20b1c01f097205cc0c2824f1216058c247872b210e236a0b1c16305b20adc0c2824f121607b409084a9011a044c25d844f077a08ec3f48927149a0ad430886b720f2090c49e85750312087471385f70356081a127c01f097205cc49c808d07e2058c0c28113056e0b64877824f0912123c3bd91990836236c32b86311bda030c285424f856e02341f881ed0242058c254811309760ef414e82b5049e1fa452686b70c2215d483c8243083a3b1c0c4821d178a389c927429d927202340c28113053a368c3fe89271ee227d214ed0e50232052c0478470849f023411dc113034907b63ce808d0226007c25c8173034b0b6415b8da11b4e44bc552819d034904860f68121121507b604681131272264422c89790cae25d408c814b011e22520e6c7eb11b62af446b4163830a058a0d2ca010c6224f20c2c08d003e12e45e08185244e05ca0c2c08d095206944e1890b030a41a402541a5811a1e743218113127a2ae414a912e830b1a3c227824b09750456223908712f502e64c184471309023644c808d003e045405c88831eba111c34488848173007c08a885d011a220c44380b910f60ab47ae8447110a2fc443f83c5239502e608a801f110e2174046816d10020f447ae80b90dae21e40f682cf030905ee4b1844712d1045604681151a42)) (q (ReplayFast.packedGroup 6 0x43641b983291c3101f600f86350462020c1f88a6f0c7e38640c8807c826734c43b28da71b36368421491ce8237123443f41158556300204acda71b4240d4872400791c204ac08d801f000e226c229815f02a62252003c909000e025415691a508aa2c1c47e808d02ea3f4c488408d811a0e340ec4095824e001c8d282c90952007c04a87271b4e1fac3b2879d0502446425d8453077a04cc08a4095859202542864115915211bc2978115116904ce488811f91de1fd446840959b3612a4164815b024e0ab42e680e1088e11546d0804d029a1b443678517012a1d740658253042e1c8a04ac1c1038616ea003c8991ba624242548b8f0976049c1c485cd05920384223845508a60f543c587c10fb602543b2847b0502001c6d187fd0da21b3c28b84ce800f0b242548d9b000e056a04ac4a9171e114c1c485cd01c212ec1ea878b0e3e111c09382ad0592369c6cd815b009a02540df80cb829a094c3ae8215023d025602683890b9a03841ea878b0e220ab400380cb012a094a003c04d07aa1e2c388871f000d046e44c8909024e04ac25482ab023622ac553890e823704ac25481f31a621d946d0890f0266046a0a9c08b0aba2d545688fd28257021c44041158da60dd2086c08901ed03fe08b81531db1037638e88188183126c243838315fd021e0b480ff010e242c25a812b1ce6030406e810d1456466432984a7003e12ec8c281150f3e19b43f588e91126075c7ef8210822b461490782cf1195043606080ff010e059c48580dd2332007c17a84b5025639cc329810d10da0a7c8e787f90fd60d3435b410d818203fc04381671216037425a812b1ce6194c8cc91851015037607f808702ce242c1f880c1003e12e424e810d07de18d453783eb0d1e105c088810b15a2410c63f803b19d608ac65f40c182d203fc0b3808701ba054400f84b9121612d409583f1087a39cc0ed86e9022a030485b813d05362a4c5ef8139241a3dbc755839313c1030606081db07e212d4095843d14a2019406c818502720e0c04b8a752285045607f8167010e242c060803b03b612d40958e730ca6037425384b9022a061485b813d05862a4c36781390ffe212c5698842830b03041f884b5025610f424d8a5100ca036418383d91f5103061f884b5025610f416f80c114a20194068818483b70fc425a812b087a39cc29881510d522f7c1c08c390272483452884c9216e0a2c6cb410d896a04ac73983f1087a0544354849d1d52043409e821f14a2019404f86ca821b12d40958e7307e210f424e8a930836105c088810b15a23d6479b8f33021a06da06ec90b0936054425a812b07e210f473980dd0d5a0e0475441d7844626dc72a838b091a273a043c1db010e28ac0eb4087810e076c44b848d02d2007c4478def1125021e0b4808703b6007c0f6919f1b62092c72a408782d2076c04384a501fe007c0f681d7040e466410888711caa237a108ce5511d5081e54086d30ca61d8410388df11961234908420781a6233c72a41ed917a31dc45c41db913205a40eb8087003e076c45f88e11b62244407f91fd05620f341de82cb21921d9c3f58913091e3f0447741db83da076c247844f1caa23a20edc1ed01fe021c00f81db233e059c07f8db1124e16541c882e283ef36c406988d883db03fc043801f03b607b42478e5511c107b607f91fd02ce23ac16580d32192236c3b2812905ba368467a91cf0ca61134212842904de23ec1ec8391236231820edc8b9059643246068765119236848fe8b1d118d021e04381670d1e05a40eb88e103b6240c63b889c83b7007c0ed888f1bf2225a0edc1db11f9075e0b38810819b47cc403408782d20334043801f233e22fc09acdb11221033601d88e105560b2c17587651b420332043c4b901fe059c09a816911a204a410f80871022193c79b847503ae239c1658c0d124a18d4906844d060e23da0ebc4a503ae22645738912810f126c006800b02220c4457f814b08fa00b40438af10765075e07f863504623cdc23a920d060e069622688ee833731042138cd6830b386486b417b98d6109c6b1413582d2049c06988e0824f007c45f412181161f3208ac5c70dd620ac68040ff92122abc07f82cb00760aac0b3811505d6111c4fe8765121622ac44c841f0e9a04f40df9066822b204425382ab09160b2c4fe845318160bac1de864f14561d9445588d111de36848b589130aba2a7c369859520f903fe0b384471216007c0b488bf11c22264253812b091649443b287670eda36843f5876319a612ec22983bd12263f243298ff3026a410c40888ef0c9e28ac2ca8309234103be54588ca81a72a2c1778280819f09d413d88d8819b230c45540b995ae3872055c00f23be1c9405f405d9e2215ca00fc05d091202ac0668227003e02bc252803b115636ec4998fcf0da621d443d87ab110d017607780cf017202ac11380cd003e02bc01d88ab022a0174604844701fd0176113801f015e22ac01d80ab0172033c08a844d019a12e437580d30c7a1a8480f865312963f8c02e4115844e007c0578447019e02e405580cd007622ac441907b21c605d42ba81d910f503fe22680d3129e254c4b382c71fc63bec2ae901881df089c00f803b086e033e0b680ce81a71084223817b12ce24b42bd85b505a60ad42eb40cf844e007c05c80ab019a02bc252803b01a6) (ReplayFast.packedGroup 6 0x12348cc85ef2349057e0b688e10052020c0af818f0347397445f418f84f60aac041815f094e059c014888105922ab480a8455089e1d946d0899d0d9e242c489890911a2194c30982c10b4601f482e8327031d05de157925a825b020c0b680290582165c34e8bc70da60ea48d28089215a26ec2af83bd1c3e0cec2fa8d9511b9020e0b688e1121e06fc0bb817501060aac014812d091a12a425c81c11b8616a47768dd2825b00a40e28b0f091a23f2041c0830556068c01482c9095202cc92983bd025a244c04590471541070e1de8fc083472294583408389520aac0d1808283832a9c45441a38052071458784a9114a460425d80c30f4e068c381828111a105de4878177037f48ec4894177837e0704455848d005205dc4ac41c1917e12e40e086ed0f4a299401489c7121507061d38028837f00a447e81778166168456f88be82eb059c44040c181822bfa078c54d01e1054e79a8540829f126c533413387be200a003c1d3000d02be11380ae82030404112412b8dee3662065c491143502962788e34804f009c11740299132001e095813302ea001c24788111456032a003c029014a054c1ec8175056a123c7e087e90266001c1c885910d5e053c095801f02ee113c4858139228236842548ac112e604c4329873882ef053c488417582ea244c0a98007026604ac408817711fa123494d88aa82ef1b6c889417582a6001c8fd891282a7243c0038133029e04ac00f88111b4a244445f88ab05620b647f281bd11a1053e003802922c602940958153240a48fc30886531226123c0a74153825605dc25481c702e9053e5718a4c814b23bc0a9848f026604ac254801f014a06fc3cf87eb029e201c6ec8818814b054c24780a5026604ac25480070dc233143088a4d0fe21d8c0dfc4bb079a20420a9c0a502ea11c400381330052007c25c82bb0db647ec24e86c71fb618b47fd854b1f4e120c49840a5826604ac25480a502a602942478133025612a454c814f102d061661b8c7e814b001c099812b0052007c05288bb11ee203447d82b122c623e46d288a705b23f940de88cc814b02940bac0070052458c489415391ee2b9c40640299132242401489be810f1e0c220402990de00a4003920502a61b8400f855d22f213fc308923f0ca6122c099808702ea0ad435a87e91b42111c4858185017a06fc560918f175e21fa0dfc48b056a481430886b50fd2368491f8653158220020c2c6e1219500a601481770952071c0bac153122500a60998153010e129c0144153800e054c437848b02ea05dc22a818523f61b6c15d8905253643bc45a4185800e122c91f8653000e0aec65c91fb218622a41e3921682ef04cc408417590de054c0ba8455010e2224223800723f60aec91f92051972180c0bb87590cd23fec900846d08d61bea0bbc0870a6e24d20a9c45502a624420bac133010e20020a9c86f091604cc003881102ea06140a981bf078e07040bb886113490706223891a837f1c044594185800e0f4424586d71bc2194c90b41778dae0aec30d8f190d9216242a6909282eb04cc4088087110e001c36b82bb0916021c877815ba49221da0a9c0070dae444a0a7c3cd019504ce0b68006824f23045718f7a82471ed428741218aba2d52078c6690d49032e2548ae70e0215da064c447089e28da063c9d319a6290a046cd771a7e0e3c5d24007800e238203ec123043d001e09584a9000e030c164815b1b4e1d9400f915f0fc50126044900a800f021c25c817311c2032c043804900fa001c25c80f101160f8c046812111562234489408d810e2204254814d003e23f445f848d055622ac488889904f62c1c87b90d505ce053c04680c9018e16e42db821702ed048624e8a810da647d41f790751efa037c2c78583096e0ccc1488f0b217903c60248087003e03c417a9199110223f408ac8ef077e2c1a078c07d000e05d454086d307de194c3b0801f121604ac2ec825b11a1032e03e80cb000e01240788087110207cc093811512261fdc44c41158c2a241a078c3e3011603dc8ef849d01e2049c1558087110212a448881351216267413d83f111a2435454682db0b5e296a078c3e3011641d436983ef176248f2065c00700fa012409580f101960452078d2a3236e12a48da8b8f0f0a12ea065c49d15021b4c8fa863514fe0fbc4aa80df05160a3c85483f31ed1029622c8910809304ac024807d000e0f7c0658121014a22aa065c0f12366029600f84a9029a0b2c44c8911117e0ab40df847b155a36c413d87650ece2984489890b0ca2053c86a82e70e8e1d4406480c70b2a0fc406585b90b6e085c5668ec109a205dc0528fb681e323bc00f814d089a242c94688ab113222fc10988d08093001c03e83df0092022c078404980fa007c0958153030a012444a88bb11e623e415681c2809304ac0e08459123a012415588d9019e04cc14041c3a23609ec09941c1803e11644634185803e04d422788c682a7001c03e812b23fa0452099c765048e2b2a08ac1f3003e22fc30a891280fb2384487807d022a04aa060c1550181045644c82ad0952020e55388aa80fb243c095807d0952007c0418897111e04545644083895234c43b68763159223f203ec12b00fa226469887670fd62af4489407d9132001c09581330106242c03e815302eb24440afc45911dd054e045830707b6))) (q (q (ReplayFast.packedGroup 6 0x23843278dee81bf00a4001880481a70c1c3e6855d07b202047918bb106e101c602084a50052012c01d80072332244c4088071057232e40b48a2f09761e7404a887f0c4a221a038c041089a20448cc807101a623748e08dee81a71574515842b11c101c602088110566466425284b90dd628bc25d879d0f3e36843f586b50c221a843298fc911c1012e2c08040807700ec15d800705b2448c0258041089e00ec02088d9210e05a4444404b8082113c01d802902d2001c8b2913b111100ee03a804b00e200a402081f7000e119c06982cb094e00ec40488d72256233c5774071809601c2057c2cf0cc20f449074071901601c40148041088e03bc47187fd22561d8c72f88de80e323a42278040809701d40a98447005201c448482c1093a18d40258bc680e3113c00388e914ca0334038824b120a0f1c8a891c880e30b046e18071181e18b471391388097437c2c5866b1e261a8c2a784f28077034c003880911a6122c01d88d70052119c0fb4041805201d43334007800e22aa01dc4a705962bba003c04101920384003803b0052199c47082ab015e1d9c3b687eb0ec6397c22684470096123c1c5890911fa070c477404b81c200a43338007007602bc3b687631cbe129c16987651b421b446d882ab154e012c06f84a705562a9c0148667020604d48fe891281bf28cc938929d1461012e0708667088e2904521804b0d3a2912064c075102101c625c87ca8097397c8f4404182d2001e03a888111562044014866700e20104254814d000e1f8490480c50e4e368c3fe844d210e37b48f780c9091e370421186ef06fa037c2cc8a970096233481c88dc81bf48240148667018a37b46e08653089a037c476923f11bd037e01486670fc2368c3fe91ef24122412064c029120e1664525812d144d01c64558029008212a4003866724564a748df8071018a37b432a8a0d13620aac46340718cce4a7416240418082192c0a9404181be01c400380c9232a1c043f08da30ffa12a416886d10b5e01041de80290cce166448c811b0bf21b84532411b9b82238a06fc86701933254014404182da242c843917d09521f8490480411b4e00a422387650f3a28e44f88bc9207205d2038c007097201c48fd817280e305b400384b90052199c06480df089e01c445a40df82da48248f540c9800e00a4333816d09720b14038c6d3024205ca020d2090191001e003895d02a6046c06f8071000e01046dd815a808300a489580408237001c038887710ba492206fc071000e21dc08d9248815f0aac91740719002001e2548007003e0af445580af05a201c40ab87e12412368c3fe8447089a421c7ce816301be248c8b48e770432065a0b1c01f057a27cc0b18c9d1479055e40b8071800e22ac6d280af003e0af40389087089e202464e881880e329dc0574007915601c440887e11b461ff46d280071a66123c081c0290cce22b48958924800f20443f08da30ffa3f540628ded1b4a1c9c0388701079a05dc1de85b70b7212a40a680070052199c32c84230dde0df408185a1205e2892081c3bd0fd6055c4ee89c502063f020abc7eb07121c1c15986b502ae0ec20bbcda50052199c06fc447148101c603880df134605b44578e5f012a1e7206fc16d0fc2482406287271b461fac3fe80df091e1f4c4858701139a37b47ea82b3000e196432e85b70d6a1adc0abc61f0ebe09aa06fc7e11b461ff40629209095236946f68a3f1476194c3308655088e113401489f3147a058c50e82c101be18d424e8f13177501c6455880f00e2055a0bac16d1216111c25d8851078e28120b6c0030051057e062881082af240c40b88b32412221a0a9c667005104ce294826e825b1f3454b8e0f01023dfa090d03912a20f9c91f920503e209b208fc66b0d49045606289aa821b0ebc558408b9c1a06e2041c7e91f8101d60b688e10052020c03a808b091a23f42be8dd28117020c03a83e3011600a40ba810d025a047c086817500ea04cc041808b02420f8c83a8029022a071445f890b057a38e40a990a48267057c488412d816603dc2e285611e3e26647908f22823f04340ba808300ea0f8c19a84a702be2444096855d0556020c489811f11a209d41a58176823f092408f41158842421c706899905b62342086c08300ea00a40d182ab02ea0b2c041807507c6057c488812d0aba22ac4898ac522ba15d42fb85af1b3a3f5203ac1150912020c0148075031e166405983df02662edc23e81c080eb0b2c08a81a5091e129c0af802901060aac03a81c5037e02cc1ef8b0f021a055c46d80c304ea25220dfd19908ce092a03ac2ab059604540d2848d094e059c041802911fa166405983df02662edc0868383018636cc03a89491bda26ec329826f019d06960af8167111204b46dd4115810600a408a81a5038e07140df85990dfa22fa0dfc8fd022a06940e381750592129c3c284bb23024724907879d018616bc3298da70412366c70f8119037e0abc0eb812d0882247a0ebc1c702be00a448e89c7118d06fe0df8028838f02bc45f41c182be22fc3b98910822b05d416484a70052020c15581a5022a166458680b307be04cc5db8dcf021a0e040618e93129237b46d186530ffa2a7c2d78f230abe06ac847913d019d045608a88fc837f12ec8c091c90f3a1dbc06185af050e082412388d4822b0aac08a8174831f) (ReplayFast.packedGroup 6 0x12c4866418d9ea201ac0c8927303c207740a585c303fe171a096c021007e3a8c29a826700d6052c70c840f0826026c2438333020f12c400340778b4a40247ba4005807e142429a82671c3e0d74021833500d606ac0028b3d167e1a4c022831b07fe04b43c987bb0a8617342e985d516862d042b481e50b4d01161d782811681001601f8ea3004214d41338e1f06ba010c19a81ab000a33945ea8693008a050c6038ecd0e161c3471587bb031a04d42a183ff081210847a88f7519d60eb41cd8e4d15c23b72002c03f0a1214d41338e1f06ba010c19a806b0356039c5eb81430d262ecc00e82c706360ffc096878f0f2a1e4c38d870f0f7601dc2a180050baa041c3988bd8858f0ebc5ec82818baa150c3dc8e2b1e9204d2021ccbf00862cda074cb95050203a45c142c587e23adc24341a7834e21aa161c5b513550aee4bb837b11dd0ade1e088ee856b330465f85d319850ace0108bc51e9a0e4c5ef42b18b22401c1cf915a854705ac003428181ce0394589427f857e1b6483041db86f2076a117c2f911dd085604f878884270bc417982a683e312c436c8a82839312bc16a8da71b42439436791ef0232194c82d890a823f11b4431411d89622baa087c55f000e0724369910d0d4e1a9431981f107ba0c4c0878ec9028e08da087c6d3023e001c35286a70c66072488681f107ba0c4c25e8f9f077a337c0b8816f02d61d5433f821512163e1492e827f029601bc0038f9f11de084c0878449045e0474469410f821e200407587190ed621ec2248947050224fa13fc1490f9e06da10ac1c9000e12643698755042a43fc33485831bfa0a3c2b9847d087a3bac3e2422f845e316c19c8c62845f055c1a18c56821f043c40041f18da608542fd41c9823e001c369821507c215740f881c90be6160c88686a70d4a140c52f822e8443029c47f41c9842a1b4c2ca81c90be5047e13f85830b1e1b4c08f8007093209fc36985ed0a8e3fec4318220846f08dc47742a197320a7e1a788ee84ff1b4c10a90528393151c2a982150da638148308627051e072210ac007042a157c369827f0d821a9a13fc55f0da6126427486a4842b1b4c2af82150bf9076e0ed88ee84bf069447742158bc6001c1ee83e51f3e0f845c982150da6442c12f863306261c242f3827f1c3e3b945fc800b1fd606d213fc27f215d097e2f1825f000d0a767a691e4852b0c5c7598314851336dc2828e7108220e0418b42878f7a3b4a13fc3390686333213ac6d9212d058e0328bb0805300a448b8621124d00a6014817102c500a60b1827502d600a213ac9df0ee20abc03a4247918a091c52c862114a509ae05082a684d332f42138c3a840b072c7fe80a3040a372c6e68a8e84b72584775425383763f0c0d8424f924e187448c424b89ae43aa123c6190c3a295211dccf10ba233ca118c499000d085610a88ec845f1b7c1f0855d06e21a9466f91e0844b087c81042238a363b5a10fcc29007a481a10bcb790b9e2dea109c213182e0d3c6104215814e2032109c3430672306a108c31323260c7a053c0a71131082e88e899a840f166c52b41f780663a220f9cbbf062a00cc0a540038b9a1bac001912483e312c406441ed9a3207b469685d51a4907b668c81ed0ba6348a0f6c5d11a31076e0ed835706aa0cfc5af41db95b60d6c1a28d5a83b3313c68941d7884a109c63841c78006171c6c641c385463db20e0cfb5062a36dc6cb41bf82de205a0d2d21906a20d1466441a3a2ae0d141ad8cd8832f10c49308486831f09e432b90e8831b1a4c0964083810600a20bbc2a1004208fa0bacbf7039e005a0b6c13104fe107a0b4c36d00660c620b2c69302ad000e00188b082c7000c4ea415b80063c0a0abc0030ee9054e00183d2829b000c22e413580061182096c00308c504a600188148243000c490411b8006291a081c4c506f503be35186e681db0f0c47740df8b264532069c09701da4472064c4990daa131a063c6fd20a236fa057c00302de243204ac307205e1ae420b4083810624fc30b894281071864134407585920bac3b387eb018e292a038c07115ba349c3458d8e80e318443418add0d2234a2025c3a31ea9010e0738bce8083330465d834f0006330465d8c030f36101c22d403b9422257a014c94112d9007e2498728800f2434001c03b02a2001c16f8029003e000c0e28f2b00ea0af47c78e391c4e082c2c39032800700a400f8041094a074c11380710596012c2478165055e000c6de84ea800712e4014801f000e010c02586af0dd601c4247816500ea000c02082bd103212b453b404b8052007c03a80030082001c02182bd097203240258a8b0ffa1d8c2238e5f089e020c3758919095a249a041c029003e001c02184b9105e2bb447f404b8052007c00381c500ea000c01d82df00962342038c071091e00a400f8007038a01d4001803b05be012c02080431196239c057880a80e300a400f8007038a01d4001803b05be012c0208043097223ac46588e7101620bc167866107a20d8c46f404b857a063477481291cea27ac84a403b805201d400f8007008610da014c8bf00ea01042268029009600ec003807101be244c15980d3057232e40b48083091e0104252864f09761e7404a88808107001c16c848f038a203440087e5225e0ef404140d3922600a4001881101de034c47740ef891e)) (q (ReplayFast.packedGroup 6 0x201c4048769109a214c00f8854816b106c0a586b90c520464400880701de21344298855003e2102054c00502520a04284803f1c8e00847518e1f06ba000c04b8079063601ac00b83f5013f3fb424340798a6a099c03583af07320eac07b896b025201e400b4097813e17340108509007e06ac70f80050006025c0ff81fb0a6a099c06881910152391c1408101029602d47a880ff0702170205ac53504ce052c0ff806b1c32103c05a82048203142401f81ab1c3e00140cc809703f607fc0688191015205c40b781930232201c40580ef84ae2022054c003000a008401f8e1f06ba14d4133806b025203dc0548fbf066607842e182ec81a30084284803f1d4614d41338e1f000a027c2e681ab0006066404b81ff03f6390c119814b015e07fc035812901a22ec4102883681a305ac03580b7016a00542178140813f027c0108509007e06ac7518e1f000a025c0ff81fb0a6a099c03580d10466052c00380b5085e0cca068c1ff03f606640018005004200fc751806b0a1206440f082a7020202d409481211f7e44cc54e40b59d46391c140816f1d56399c243409f8a1200fc0d58ea31c3e00140018199012e07fc0fd85af06ba14d4133806b032603dc0948817050205ac0b88a9d24520ccc04f811920b2200204fc3f70042052c21f82330ca6182c15382a91002201c04f88530ed2212204fc1bd1011025e1ae85f7013a06fc0904045813a0e6c0ee4003800a00fc70f835d0356000c10080450bee02740908817104601ac002816f012d027672682cf0475025e00a812902d6035a022c5351d9601147a883ab000607e40fe8005004200fc75185090a6a099c026809708ea027c04e819103c624da04ec21b04663f7204bc3ab0732008424383f70b3e2b44119814a80f30ccc14090cc800701147a88005004200fc7518e1f0a6a06ac2848e0b01a203bc0ae839902c23aa400184b51cd6121c94a81908007008401f8ea31c3e05840228f5102ba0e6428481ab000a03440778e0b0a6a036c6d9809d0006060458781e30b3e166405a83f70c1e121c2d682810dd645e2001c021007e3a8c70f8f5107323aa4705800506ba0cd429a826703562b44113867b00f2000c29a9007056245fc85082810dd1000e29a8e9b000501e651682068007000c0b781208007382c12480030502131c37382b50cfe09f43ad870d00f2025a0b0c5351d9505760108509007e06ac7518e1f000a01147a880d101de0d7429a8ecb1c1614d40358f5b025b33a47db83b7087e0e0455940ef9c160d7429a806b092e0eac24f81291d963cbc33782610cda137c07785c70ae217f410986e881df0bfc74640d19c1614d40358bbc809b10bc21a84c8808b011420780ef004200fc002804d0216027e751806b002e208c04f81290502121a026c06b004200fc75180ef008a103c20a81ab1d1e14d40358333013e121c75482810d4601c408d40458a6a099c0a58021007e3a8c29a80ef00d6057402280d10099011601f8e1f0a6a01ac0228e0b1046049419940ef807e387c002853500d61254209812901de208c19981251f0503be29a8e1f0826001424a81291c1601167c181311d950016010803f1c3e0d74284853504ce03840028b81008a03bc18d40f983c603e2077cea30a6a01ac06880ef0296386404f8e5b01fb0a0400340ef8286057402680d9892a001a026c41b1ea60132068c3f11d9501367148410808b0084284803f1d4614d41338e1f06ba00145c080e100d6011456880071c8e0a04026848706660e041c18e2909be005c06c816102ba26f40fc8232809b008401f8e1f06ba142429a8267000a001c7238281170211f402690cd1d9501360228ad1007e14d41338e1f06ba00145c0806b002e01340b0815d01a20ccc705842d1e71013601f8ea30a6a099c70f835d000a2e040358017013a011456880e1009a08cc0fe80da812f2cf459f85d3168501de63484291af901365c0814b085e3b2a022c021007e3a8c70f83070a1214d4133835d000a2e040d58181009a005404e809f022e0114236847519d216642c6859f03c6168485e86050c1a0a9c8d3800701de047a022c35d1702038429a806b008a01dc21a814a80ef1324243872d092e0ae48c68172809b14d4133835d1702038403582a301ad01161ae8ecb17010016070803f1d4614d403585090042001404b8017008a39640268eab0dea0cca026c3f907f6058c0bc404581c23902002c0e1004200fc7518e1f06ba0cd4284853504ce01ac0d58043000a0b34349812d009a011403b831a809b04b400280e1004200fc7518e1f0a6a099c026830700ef052c105809b1cb50136010803f1d46387c1ae8bd5000a3104026853504ce2cf4096804303560b3434983351ea23aac03b85430f721eec715870d026a3b342108429180e03f46764077807e3d441d68e1f06ba14d4133800500ee06ac16685cd059e4a7c0c68e43000e06ac0708ea3004202dc04c814b02e208e411e823323a207fc0778ea11c15063601f81ab0042387c1ae85090a6a099c0028077059a0b3c2e6818c825b00fc75180210a6a099c70f835d008606ac1668693000a01dc19a806b08d611dc0968f510666108475481350f261eec0228ce719da144473e4045808a039c16342cf9c9a174c2ea8cf8859b2f5c59f80e719c90a0629a806b1bc907762fb81210666) (ReplayFast.packedGroup 6 0x335468191611a0200ac09a89aa84f709ec0bb81a51a790bbe2658e2907710bb62aa855b01c20eea111c51f0445058e0b18b5302ee34d2174cea91f090b9e0d28b6a82c72cf40b18cd685cb1554172812109f613e42ad855909a62924173832b1852068c52042e785ce13ec2ad816719910b9e2ad80a885cb0b9400342df8ba20b7a172c16f0ab60b8e0cc881085bf33440ae8cdc85bb2b3c72d82db89a60b661678011065d0b5e566895683bb04ac0ee42d38daa442a127c24f119109ae135848685a335dc0b98d5c82d3347c5a681691a250b3e26a830f070d0b361568898858f0b1c6a4819116b50b1e05481a516dd0ae60d78244856b2f540548bd08563310c09e8c4083e7001c24a81310982125c0f981bf000e04c410040418082304c66a816519ed0a960ed84c504b309640bb8b63028235b20ebcb4702ee338a0e6c1d7053e0732150cc4d084e338a143c3e1000d039e5a280e719d90a06208918a82f705ec214842518c108a61148c2684ff2c5c0a08ba484fb2e7c0b98ba484f72d6c0b08b6284ef2dcc14f8b5a84cf099c5fa816717dd099e09e817317d909861308be5053e2fba130c16102e62fa212ccb7302e62d8a12bcb85053e2e1a11dc173054108565cd829f1749084e20486910eed070e24a83f11f2a085424341bf837e06440548b38837f2cf40d28cca837b06f459e817719ad06f60b381911675054e5a3819119dd04d628d81010ace1cec3a184d11e4904966da810080a301440a981bc80ab04941b7836506d6320463e8c7b18f205945fe81c3024a0dbc6408c790d260dac63d836518fa144c0b28bfd028a30c409a8055037d070e2138145186104960928c7d02e632040b38c7f0426049463e81c302ce2bc463f41c3824a31f40b98c8102c231ec56c80d102ce31fc1c98aab155208e40e1890a847312c45ef41c383863c5a092ceeb047231fc5fc8c850a4e14c429a8c81190e31d414f81470d0e31ec61884851906138c2e7812518f108e6054813d18f60c0464041c38842070a119c11f221d06fe78481be8447014c12a8eb882a737dc0a9421b9c3e06c2109c5f11911077615b808c83b3314c21381d88043077401041d183a230cc1db40c18d4e1a9410985fa812b35740b08d4081030c1c35480950182105c1c080810d3d084e3018aa2841714ac738420580660a52100c46d1e5e3dbc88741ff91fa243c6ef891283fb2fec2138c1e83f72e7c2138b8a83f32e8c2148b8883cb07940b381611a89079669d80a91ac1078e24a8a8483c302a46a64185830a059c66d40b1896202c47ca41dd884e109463941d7999a058466c41cd82e633220e5cd7502c235620e1c4271df239a463e4153866a054a09ac335026906fe19a8324837b0cd419041a586a223ba039c07311dd068e22b88ee83330f3c477419585f623ba0c8c35711dd063622888ee82f311244774177868a23ba0b9c34311dd05a61a088ee82cf0cfc4774163867a23ba0b0c33911dd057619b88ee82830d6c477413d86aa23ba095c53b11dd00160eb8004824b14541434115854a070a086c11510d50406027822281f309fc00340f7a106001a077c29302ed034627d8168817f08c48e840b59d1647dc15d40b389f62b3a058c4950962416c1f892070a621064197800b051102ae47781a5020a068a054c34911dd028e73983f109c90286217814a812f37f46f186c280f30fc44b78e73024a0302035c66524f901162138425189500866b88c65088210a4485401f987e10a46704015892e07ac84e83b6800b318c2148d6a800700fc284806b0a6a387c133835d00060054705800501ee007c18d802100fa3efa010c0151c162b44284803f003e0c6c29a800500d62ef40e6401f804200fc7518e1f06ba000c29a8267000a03dc03581ab016602c41d783ad15a2011400f83f90665007e7558ae12311001629a8509007e06ac75180211c3e0d740028079014601ac00181291c8e0a0400a8e0b012e0c6c00f856b09be0ccc1c3860f0cde02843188ff301f2064200fc01f090d028e2fb809d102d025e7238333012e137c1c090cd002e073c08682fe812f183c3378ccf1fe60e0c4dc40798a6a01e400a85ca80f301e400281290502142401f8e4700423a8c70f835d098e005470580030a6a099c03581ab03260e042b48571200a0ccc1fc813d1d5210bc9398ad10cf6052c2e387cf0db248a4038883110e628340d38fe1104901e600281290502142401f8e471d46005429a806b0636172c802801f87e20cca00ac003000a008401f8e1f06ba142429a82670332025c03c80150ad2007c0948e470502131c2f08194803f142401f831b02ce03dc2d281e5039a044c2d5850101550056284803f0042387c1ae80050006025c03c831b0a6a099c00a80f70b4a07944e5801f06ba14d413380f702ce0c6c0cc80ab2011007e1ae80f71d460c0c05f8a5b0516007c72d84110485007e21a9008802b008401f8e1f06ba0014001809700f200540f280bc802b001409482810a1200fc72380211c3e0d742638003012e01e418d81990a6a099c03581ab032602a40e580a30ad60ccc26f80150256465a00ac1cb014615ac23e8f77007e005430385090252391c18d80b50286416c7f88653003e1b6440b82b501a203bc41a883d04b22072077c76904ee214a068c841109209ec419401f9002)))) (q (q (q (ReplayFast.packedGroup 6 0x1314081406d85862922024c06d02de04c4946810300da0bcc024805502590126081806d05e6048494680490256046a024c10300da0bcc02481c680db01b40038103012e04c482d9213185219c470f832f244a00440b58393000208e20b5cc29240e087c2588001042901b608180970c1e4a34098800702d612c40b8806d048205243ee84410ca619c40f98a83033e09dc109868d02e634541328c22842734ac1098c2c84ef35cc0b98d9083e70fa410281f3024e093e6b981611aad049e01480830ee2093c1578619024d01b6098827700da0a9413d828983ee2852036ce1f00da0cba13bc10302d6025c098800b193e43b44d984c104ee04cc152909d1c3e276213bc00101b6285413d8e1f04de48944ec8ea903021f6483f881083e73fec782413384ee05040d28d4e8207040c00384b103e6131a096c19f02661592081c103026204b4110d213000d040e9468131025a110411081db033e17ac0228001012e183c144908f000e12c488784c308fa15cc147810301fe07dc0df4289826208840a5426d8322059c0548b5084771b640034221826204b422080970c1e4a34044808500fe001c909910f048205241fc80170442067c11d826b85c6243a11dcd17047a08ec6878c1f04cb10243bb423b82c205cc69f8c69184a3d3467f8c7e84431b6411d82211a2e00a411ecd6102e635ea110c13d02ce02a41108d690d2200a211dc0450bd60bfc84742219a220344683412d82621f740988e1f04de387c09681b8842b2efc18b82cf1cb504b62168671065e10cc70f928d033e04b4003419f80aa3752096c4c30002025c2f5812d001628540df416d832202a45ac412d8262106c61480b309f64894755812c812f04c404b8001000e12c4262816d20b6067c7ca866f0ce23dbc197800b03ba3d1c36c8a9483bb0aec14481c183822c140a08a688383064409e8a6a82db04c40b684411c3e09ba0b6c097047a1af400386d9098a19c47a3816d1ede0cbc15d800b038105b604b8007047a1b643388f470cde1af435c84c502e202bc0b5928d0262443c0ed847d029208040b691a11e9e19342e0850703ba02f43c382672272069c0d18883134e205c41d88510ea620b20eec1eb0476085406e8221102e0774407423d812e001c2628171251a04c42d6918304321b9c11e8eeb0882380c3cc867509aa099211dc0bd0346037410ac23b042a059c5d042659536394a11ed28d012e001c262813102963a5c15d82650cea1102100c0330381025e003928d026212c41008097092a05bc3eb8e731f2a19bc3388e1f0296044c1a9823d13b643c40db423d9bfa0c0410383e8812f0804946813102963a5c04b82371c3e09bc338832f21da08f40db4097812e099422086790465099627c8e1f1c12149c13790ed0aca19bc1358674812f12c404b8e1f1c1209bc8768dff0ce9025e27c8441087a19bc33a846d012d0806258928d0262080426387dd0882484c337826504da32c433c809684db099409887dd088219c4337921304024a341368207012e14140e6426d84ca04c43ee84410ce219bc909816f09620804263928d07d209ac7fd83011e9e0a34136426582621f74220867124264a3470186750b5a135427f821904ca09b654d928684d70afc180426582621f74220866f03e605bc5b284b1098e4a341f48265040e37fa132c131096210f4240847d088219bc0a480ef050201ca120c1491f72091414581a9143d05b610c819f16ca12c40988c9f1f723c5486384c502da06a484a826f1a360a5c33790310f32137c13a85c70fba41b42b9419f896204c40898f950fba327a081c6710cde19b410c81310206425414c829b04da067c08980b0833f0c04818829d029213140df41038cde19c4180866d043204c40cf8287222a158404781130206076c001918b0481067e75d821920c6067c00b815504ca19bc3388301096219b400081f31d4209ac0e783f1085a423c818829d029208da180c6d906010c9663384291ae90c8669e829f1ada015468a8dd50d16072a175c1eb1131098e36f855f07ba030613180c081d7387c01a406f85e6204403782fb077a0c7c47082c9059a0bac075431f814e23f2181cf9f021e0372180c49913410bf6087881885f705c400342f9845e355a179c3e5000d0bc617880a9053e3392178cccb027a33320d0d007034200c2175c7190ed60baa176c4ab059636747e442e786360aea022c055191d007e022801e812b025405481671a710b960cc80ed1205064e0b08c90825304a4684412585ce351202ac2e509f6156c02a8125035a387c0b1412580aa15542ad855909a604947758856826b329c6a1810117cd04a60d28b4a824b0b9427d855b01eb332c0b08cd680ab015409a855b09a63bac092405580aa03d4262812881eb03d409ac0070ab604d470f84fb098a09ea09ac5550ab61564269885681c304d45be405589f6156c02a82ed01c2064c70f827a83272cd40d28caa81c3156c176805509f6134c0d68eeb1956058465640558aaa156c07083ed098a134c2ad80551422049627d807399c6058466a40558ab2156c2aa8c4909f601540398b25034a2faa039c4fd09f613e40c98073026a13f427d81a51a1a322c6aa81251e7d064e5a78b7b16fa2d6c598810100563a9209ac1a51aad015662484f709f213f427d84e100aa064c1048bdd19fa) (ReplayFast.packedGroup 6 0x124508803b1022010c4408ded02be228c067828481d3041c08e83490286044c1ce8e7280f301e408e8149057501e603c8147030501e61f8800303c1017e06c81e3038200341a3405787e20364083805700be05240a181111ce608842988079000203ec0e081dd1d520aec16c822480f3017c0a18221020e39cc29881110216044c0a48057069a036415183f1015e01341948e1902aa01e415d832306160e7c0e18ea90dce0e1404d86af06aa137c2e082a9074a0b042ff810d01d204dc48180a71756292209bc107026e07fc1e490bb05ae1d9209bca0f1a2e31fc06e8623174d043640b883903d901e60aa853101b23ccc1a4839d0d52400461c405f80ae0fc41a1836f00be0c3403c8f3301030d2c11085250262444203cc3f106de017c18683430a0a041c0f0832706520e7c03c8a5f202610441c28017026e444203cc34307e20dbc282805f03c20c9c1cf830d020e0d4441b815508220e1461c86e70699017e1f8836f0686015c083800101f608140f181e10382003400582f70821015e1f8810700ae43641a1836f000203ec188807903c214c477581dc80af0d341f880d9020e05240a18113021639cc02b8139060e02041ce82ba80af050c11081071ce614c40888149069a0fc40268049000203ec0ee81c11c3e284415d8239061e0e0426f8dcd0dce0d54145828f074a083c8a3404d820e015c060818b042201341f88139241a0d0c00080fb099205240e0404d80be01340c582c70b121684083817105f631141fb8acd0eca2384081c2cd2175017e02681710182015c0248383023224448728da30ffa2b0432b88d0809b041c0c582c305fe0b1c35f85a10422030402b82a3015e04fc024804d028e0804081805f006a078422082bf08fa110c299869106da0ddc8ed853f041201b202fc13f0422041c0c582c305fe0b1c35f804d040205c406082a3015e017c7758f6f046201c41b6853f04b6043415a404d827e0b1c354818b03b60aec0e08fb5009a07da09fc2c70d52062c04781db057604fc194830920260132163c18b05f6041c16182ff0182015c37342318316041c23e83991d6e02ec29382ba843b0b0c0aa8dc48423041c0c582c305fe030402b82fb0d721b9a0c5c2fb031623820ffca03109e0f24505418b82e2015c0c582c903fd062e47e80c11222041c11882ff0d72027c02b85750316243c1e48e4f0bb9062e0b887d10e0634c49488899117e16744e1810704620bfc35c818b0636162c35f80c100ae34bc0c0821d048a137c0a4814325020842130c1071ede02ea0f0c371028e076a07dc107042a067c07d417185462202060c0c1020e032448940c185f615d406088e105aa041c8dd87650fbe2b3424883f11211030619b82a30aea0abc85d82cb0eca1d9c3ef8da10fd6119424984910d663f24441887f0c22194c1a4830705321a8a04fc0af1021015e04f814700ae17ac3c1823280af027c060808f00ad03060b586a709fe030208ec3f106dd015e02b809f028e041c0248eeb0069015e163809f028e09d415180af020e3fd41308e731fe60474220816b0bd605c429a9183020600a481e805706da016443481a70569040e081813d03c109861638ff5013e051c13a86690a621494299837104420afc23e918303ca1a4401482a3015e40f402b836d00b221a40d38260858f027c0a380330306023c7da418384423d641a8409f820e060c163839103b607041ca80d907e20004264809f19190e568c98fb503ee00040264391820e17ac1a6833d13510b1e2b08183040f076c001c0030371027e083800d03ee10bc04f4129825202a40c88b4883070aec2f58561058d04fe0ed82bb0d52041c0c183090652081c809813e87172fd40a08b1e8307060c87042118462084415d8383842a067c6bf437f817a02646cf437d820e104215fc37d02ce0afa1becd0902c2343a07ac0f502ce02a4664437786ee04f40b98d5e86ef359c0b38d7882e314c48c18070800f05c4003416f82de001a096c12d000d098e131800686070c0c00343759bfe001a169c2d3000d08161028006846708cc0034371a21e001a0f1c1e3000d0dbe7808006847308e400340b18162001a0e4c1c9000d005600a800683e307c4003436d9c02001a1b1ceff000d0a0e141800686b729c4003411f823e001a14ac295000d09d613a8006844b0894003411d823a001a1acca89000d0326064800686af1b740034355949e001a1a8d05b000d0d3e55a8006869b1f5c003434b86b2001a1a4cc29000d0d165c980068687481c00343419d06001a19fd09d000d0cf6541800686773e7c00343399c8e001a19bc7a3000d0cd6259800686671b8c003432b87ba001a180c3d7000d0bfe263800685e7131400342ed8986001a172c4c1000d0b8e25f8006859f12f400342c3892e001a15fc0a91a0d0a9600384c502650a760a0829f16710a6e32a82ec8533001c25887d70d32028a01dc52700750a5e8ec8006851b134c18c42658abe0fa2090c2e50242203a11bc377046d090615280068387001c25881c2843f31542138d14842b01542b241f38fce071e0058eb480cb0194714417189321b64263416f87f2443a0b6c5610091000e00181ba82d71b7c003412d85823eac6fe84f30c0649f2092ccd5034a2d1a090c2b702370b9440b41039af60a7c6a2409782da0492024c0070092)) (q (ReplayFast.packedGroup 6 0xbcc0a484210f06010200ac08f00fe02140a380151ede0cbc1a8828c802b01fc042808f002e00241d181071be20acc24282f3072600a4161814702920a8c17d822101a236dc36180150d4e091417a827701061dc4123807900e9005e03f80290012023c0248085028e052417d80af020e013402b822108820dc40b780d106323d346db865319d2005c12280ad0276372c064837705ea01bc85d88e71412202c0cc82d1047a173c2048c2480df0a8c324876480af023c000807f1be202140a38149065e02c414640298012023c024807f010a051c08381f1069e0cac04480250632134c0144025809a00240478147020e3a64130843c8013023c0428149052a0024179802500ae1a947b781cc80af0094004808f015e099201ac67f2446307462f8cab081200c611684cc804b023c024807f028e041c01283830a9600a61978034804b009400482e505e605240478085052a0474024807f028e0a8c05780290d52015c043803100de0cbc7fc807080630cec0838441006a441c29980310d85021e19d80bd020e0c0c1a28097010e00c40ce80ea80af023c05783e9001100a6012800905e605240478085052a04742d68057012200a417c8916812305240478085052a047401285ad00120bcc024814705460bec038865309ce01bc093827680f304ac109406f85ca023c03f808500de01e48088ea880af052402b40878bea0fa203cc47d04c101be1fc8260804b00241798149011e021414a811d028e02bc03c806f06ea009404380911a1a1a4c6a7409185e602441c7808d1da203ca043c295023a0bcc1ba8025010e0fa204dcd3d013305cc6a740919b160a7c6a940879da203741a285f480df01e403f8085029200240478295023a01240a382a3015e02441f485ed010e02f406e806f110608bc5c6409781b6069c12b409180f2002404780af07d200241798149011e0214024807f028e02bc2f68087017a02340538810811b2e5c3498bac80f302140a4808f00f1021e2c981df03020af4063903d047e272c8f64081815e0fa203cc29500af047403c4025835e091433a8086801305240478085052a0474012800900ae01e648281a311fd009602b8149011e021414a82fb015e203c012812104ea203c08e8049015202042d6883f00f2342a040c04d003a3b4405e808c804b052408e808f00920bec05780251a1201e640c81a3108a09e44284057815e01e40408057102d0236054813d1a960e345ce408180f205240478085052a04740048057120501e6047808502920a5408e88fd010201e2044c10701b20fc41a682fb029202ec01d8a5d072d0206047804d07120adc2bc825d004a350203cc10701920024044881a80af023c083816b05fe051c4eb402581120024047822f10250026047838904ba0224042804d01da015c0d7805b18fe332c0ca822f00f2074c91981eb004a44c488e80d30132026c1bf872f0e6602440f481171c560b040408be1182a051c0048c50810310840a6867f0d161a442d68d851b0607941768ea880f3023c044838901da02f40538b9080af023c03f80570712097407680791dca014203cc08f07120974076805700fe34fc0b08ee51ab5015e04780ed07120974024804d00ae034c0468051053e387c7b78d431a82329c6a385cf1a1217dc32f4057811e03b41c4825d0112015c63f80790102387c028809582c2356a040c389053e02346bc8caf17ea02f408081d31fa101e66a18d411a7e014470f8f6f026a351c2e486870245015e04780ed071209740d485f7041207d404e89af045e332a028c173053e34d2021c0431b5a0b9a021c18900aa06da00ec01d0a4e00ec021817d1429010e028801d0092013402186fd1f7607147054043815e014400e804315760134083821b030e015c05e80b71d32087202bc01d0a4e0144057821b02523d14508814b17021f3c04b869110d501463c1801c8087010c0a490dc808713ec0df401d80f2437403c80571d7600ec0268107019e007429290fd2222067c01a80bf0101007602680cf020e10ec08f86e7017e1af41fb848108fe11b4220812f028e046475b82a3015e01e402b8ebb0076108437c80ab012a15446228f110ae616bc00e81b11e422044021805120b22532028d059128a09e4488401d86e6089c0d582351ea20a9c1c4820301d203ec00e80e712210076028801c81f72cf465f8c9b0f6633b2074ccbd167632643d98ce0803b2ecc5e98bdb1636007428e40ab85c242e40d88235054e05d462281d10155039e0d58235054e080c021868b01ce2ee45e68b230a422fca04ac215008a094c29482091e9a0bbc04a816305be046a040c08f025e02041b940cf84ea01e402b8ebb0076041c06780e90a4a43f401a8147025e020412f40e984ea01e401d8107088210ec0a383f70c8e09147a6825e819f09d475d804d020e152401a839f028e04bc1b9808108763adc240811f07ee0a042f284df127a15ca040c107086219d41228f51043a38b203cc057020e050c22085250069015e75d804d020e01240988b6506e208cc220846d08fa11fc240805702920dcc27d8de702da1b9c05f86bd0de208340d88109039e3a8202bc131222900ee02b827500f203a401d83430102041c293835f00924444051403b80f2015c13a80e9069a17941518107015e05240a181131ce60884329853106be) (ReplayFast.packedGroup 6 0x2c0278e090375013e04b801d0656013400c8011020e002419e8333007600d47a68185113101260248107063220dc09d843e806b02bc01c91db142a0c647968240803b004404b801d012e013c043809f00020c7c04b80af009e021c05e83f1006a004400c8049020e019c04180a30119013e00c804e806b006405780351031013e19982f3007500d604b8011006a01e4179804e80f3025c00080110032012408380d900b601e4110834b027632940cb4035803202bc01a808701ba026a043c0d907e2004404b8bc5003201240578107022a025414182250286134c21e8e7309ce0cbc04389c10522079a04ac10707e2036408a834d178a3a5c28281e31dea00340f382910526025416281970161026e01a80af017a019c04d8011012e3a5c1f880190092041c04e80ef010502761f8809700223a5c0f1800b001a041c77882f701de29f4208409b8022025c74b83f1003201240838ac301063bc453e809481073a5c0f1800d222213642988525070e104453c817314f5019e00483f10022025c5e28283016606ea01ac0970022007618984d3062a002c19780970022041412e82408023025c00e8009054a004200ec009012e00442f881248023004400c809700ce002401a8e091e8a0bec00e873680cf002415d401181b20fc420b8019012e012408380110146180c845401181b20fc420b811d0032025c02481070136004400486a90106121c0a180671fe5026e08e8221028a08da008c11d0226006406c83f1082e136c04b8049020e3bac197808305760044097896f0656139c72b8fd91d5100660b58097003200242af86a50dee090200cc009029605ac04b90b30abe3a5c00c40978ac20024143820705750096037809702d600cc01280d11b6e1a9a012c02500de025c1878262812f02bc1358093828e00240cd890a81130fcc3018282804b02bc019825d25323ad45e28317136a0b4c2698639011209c44858149028e1a9c0b5812118fe00944628dcb05a20ddc2e78d5b084e31a2042c5110a7a37ec0294025804a3472041c0830282069457b408394d60a7c5314027804e05dc0414027804e011c04181911ab9020e013804716c2059c5b34047804e011c17981771add011e1798b78804f009c02380a9034a2d9a023c2f3004e06945bc4027812e009c04980830136027470f8cb505862b540c88d770726021467d80470efa242c2148c6e808f147c56a8421020e121c2178c6f04aa014c39f87210f2e011c3318c2b1d2e362204ec09b012e009c0498ad50a4e47dc7048f450016285411c839300d60d3474e83330075026e0138d4b0a4e3d1462e91f70842387c65480970586024c56a809b0656085433f806b1d5233ec11186011aa21a6c6a9406b820e01ac1c08ec48137026c0414097804e024c0418ad500f2352c04b809b8322350204bc0af07d217c46a94079a04a041c03c8295001a002c19782f709a60c4c208822481272c2457c84fb1575020e0138b5716e213ec293808302fa0c5a041c2c30a4e13ec5368ad523ee382470f8a11020e002c5998b21063208e41c9839b16ce0bfc14c8b1901ca37cc049873d16e9009e56a814116ae29b409e8b67004e2ddc74b8b27012a0b0c1c980851c3e33ec59980830842041c243842f1cc22caa04ac505239a0c5c006800b204a0bdc1be4027827a2d9c5368ad5004e33ec048cca3010a021e2988f8500f20cbc0058294810b0b0c1c982e8804f04f45b38a6d15aa180401382c30726387c59980830842041c243842f00f62caa041c90b0efa10a459540278d1a29b456a8bc5165e3fbc1ff8027164e4094083807880f71a0402e407985ba2efa03ac16b00db01b40c881771ac901b65b1816716dd017e06c82c31ea90176300822280ab015467e40599c3e3bac0da405599ee173c680403789a6156410a4019853a33340d28b3e801f0bcc026805d00b217ac179805f001e011405781210032357c0bb8b6880330bcc02e8059001e017c01a85eb042a035475680b9178a1afc8b8890b031a01b2007c05d05e6017c01a8c8d0032464c1ff8f67178a016427b80550bd619fc34d80af024231fc0a582a3001e092401b8d6102ee2daa01bc0370f220294300816880bf017402c84f700aa17ac17980af0242242c0a3817a80bb0bcc02e805f00df0024745405f80a20aea02ec2f3009a47da02cc2f3002e4a6412040558bd638f2028c051038e3822028c04f204a00041f8810701b2070424382db062e2b3c005805e809f0414189825d062a134c0be81da808300d400480351216010402a8e3d028e007a020c03500ba157c0d68075008a0104485804f00a20a8c02c820900dd01d601a805d035a157c16182ff06820cd408385df00b2242c027820900a201be054818d034e2fb202ec2c3076a0ecc2f5847705fd01460ae82c3006a051c0a482bf02f607f429286731446182420b81e50572102c11689d0809f00d44858cc9028e059c2138c588083002401ac26d02c500ae027807a8053137c713805c804b00dc1144017802e04f40284017802e059c0548d36802f025469f4015853e35b2004c1470292023c00483890052005401282f3002e1104020867f00ae06bc0d686972446093c01a84ef032630bc015817f0e6a1de4202830480af026c0b08c2302ae35b2020c383013605846118d6d0642055a00bc015004a))) (q (q (ReplayFast.packedGroup 6 0x109c10f8cad0eae3242005c1530022002c12c802902660004048402994e60504585400b802204cc626802b0852242c08384411ce60cfc758804b008e00a46db800b1c3e3b940168b73166a085c2718687010900b60a08c93175a32dc27681d5005d00a601584290d0a00a2015cb7f0282364a014ce1f0052050465b805d1b2100a65b98b7d005a2cd2008c011063a09ec6268427121608841444011800a3134008802904f600f401f8c231922010c48583250056067a021cc4d07061104015c69719fe35ca014c01100163892008c045008606940088107084209ec7a08b25000a00a40008c4d00921a5c7398ff31e5e1eb45bf8b4f0cfe00ac28f82271cc603fc5944049834a0044002827b00521084539867f0a4e02bc0008c4d01c210140a6878d0b920fa470f82c300d62cd4754805316fd0116002804500520e0c0cf8325121501166268ce31d6a13ec19c8a1507420e4c7a58539000a0ef405780011e82325c8fb810701460fc411c81ef244619b40a88a87157e1ebc12688170b5e176c40f4043800a02bc1f4800504f600a4626852715f600041618e1f23ee32ac0358ea91ab2095413788d080833aa4708403b999e1414243841107f900de5b6842516b900ce1a58297237a33a200dc5751eca388c00d8486805b10a403d401f811e00cc1de801f015e0014004890b006e00940b3818d027a336473487ed028e0944137802c806f0ef41784033806e007c0a4803b00660d940a38009121609a40a38149006e007c01d803306ca002448589710082059466c8427188500ee01b836b06c2024a01bc01f0012242c01b8e8b007633642138147188500ee0048e8b02e60bcc67140378012242c00f8ce502e6335c734814719da10a4158401f8076023c2108367000a051c00f80371c7a0a82020ccc9084e30f201dc009121500ce6658ce5197e0594603402d909206644fc40138662004c20140298a4e0852010c00507d100660028080802f0aec02881da802347dc13d400786c60d04020852723ee3d140354005800a001c2ae8287011e006400182ba800f001c006c2fb11c1001e0028287001a001c19d823b011e158400c82bb01fa06dc56880f90f4a010a006c0050022003400b89110caa428c8438fe3018a22dc78f88da802f004415187f305362222008c011121500360578017000a158417d800d02d61a943298fe310150036010800d103100860028561050e023c15d83070546203c40080170926001416a88190ff626b444c8e5d100d005e00b881a80330014143808f125d005e17d810f002e03dc066401785fa00362258812800b0044485818d000a005c057855f10d5001600280170656006475a800d015e0a8c00580d7178a17b47a581eb15b200448fb802100c62f4a010c177063e2c4200cc017002200148fb85f100e5005e00880050656005c74590250549005e008890b0482001400b82f30292063402b40178482005c0088005065600cc5e283170a0a092c179814702921a143f78021048a013200bc01102d6005c3528f850481005e0b5800506561a9c00b80331f49005600c80151a7900660b08098802f0044745816b0cfe052402b4005802200140b58019004a00a400b8e690d4900a62af8004803300140b58011003247dc0364019800a05ac00881db1f0a1a92002c2fb0052001400891f71d16000a002c011121600ec00c81db028e001409e817a803300a401d81db006600441258319005a00ec0ed807f0032004433b807d029e16642c28029073200cc18782c31be2000402281a920ee044c10c808909be14ac2fd80490486051c1a9404985c61042022c03b0022011483c8ec30a6606ca022c02d0076076c03f8019002219dc03e814f0b3206840a48088805b00a401d81db006600b400880af1216006418b80df031a037201dc54b0052006400880491e9a2f1457a803b03a62b440898039232d00ee00c802900922f1415181ab007602bc008804f1f6e0cf402288990b8a3eec6eb80db1702033448540498032012401d804f8bd601b2024c18505d500ee0148011121603440a381490072007a016c019006a00ec0d781ad005900ee13e8167027a2e8201ac035173e05dc58b40358322059c58a402d805200444858019036206cc0688147029207ec01c816703f100a600880b501e9007603487e6803300d40168011015e0064024801700b2242c00e8147005202f418b8bc509ae14142a290790d563b840278020805300d400c801d0092005c02f8ead00b202bc15190d3073601fc00b830f1be2052413380af0022242c151803b031a069c01485fd05c6333a01dc267015e0a0c1f9803b005321a40144059802200640248017121600d4016801d1b6e0c647a684d709a619cc0a3814900421fbc122804f80e201360ec822b13a5012601a802d0092285400c80f4809300d400e80110092052401c4049806a051c00c8011003e242a01dc18d034d00e60449256806b00640de401d803201d4012855f002d00660088019015e41c200cc011003202bc4e0832c803316640088ef723ee17da008c107012e0064008801d06560cf4199800900763d3401a8039142a0c6412084d300b100d601a8011012e00741958019020e0cf4199803b1e9a01340f540358022025c00e832b0032041c19e833300763d3400482c3009a00d47718ce90092) (ReplayFast.packedGroup 5 0x2600a8001028e158c00e81bc800b158c02840038002158c00580010d3200540148051000600240a3836702f6242a001c00d0052005400580010d321a6c0078027037e01440298bc509f604140598c7f23ae0d0c4da8a91121600ac4648037006a0abc2bc803d1b5624ea000c00b002a00a40018001000a005c0288009028e0524012890b039a1fb47348011053e01da002c0050012009474581cc800b0bb412081c10576001400c86a300263b24207814a803311f474b80a10075001615d81c100a20084021804b0702015c13f838b007a283c296800480070054047837900060dea008cd0918b234fc60c8ca708523a1c6a386951a89002e00a80190016006c00f801106f5007e00c85630015006e005802f0036155c0fb8338803700bc161804f03ee47743534019802a051c0a980190ac600bc161804f0a0610e43524019805e0b0c02781530032140c35285311da900662b18152802b00641798301005a051c00a8f4503ad005617980151d921a9200cc0190036007c1b5835d05e60b940268031203e1ec41058f51081a010200fc01900360dac1b4835d05e600a40268ae90062015480f87b10372337c7a885331c46012200dc0390036007c0458236804300848154057815e019201dc0210075001e057800680a7008406440518332027a027c02106b1013602d809e80970084755404980421042023cda5013d01167c3809e8087008426440418042401201fc021087d001600285c0807b038c04f402f80420bfa00dc029007200f400c82f305ca002411b86f7203e445400d87cf0f61006e04f80050042407c194842d0dee03c4096805b15d2006c020802f00a900f600c82f31bc100e62b1801880632d1c671815b1a0900be002856f0b81005600a8240805b00841ad800a802710b4009402b86be07ca010c2fb00420cd44404021800a243c04f80211b4a22aa010c8e1020e242c84382d50946234401587651b4e368478781591faa2b0406181190b5e194c17182731c1a0082015c479233a040c1558061117d00a6002890e804331342138324802b0bcc0a3800a8023023c005c00b0042004403780148023002c3c1800b035a00840058009121600a4002819f0d2e093c0d78010805300840e5842506490086057800b189a00840a480250012242c745842700520c9401c80d08053359409e8d6c8043002c172800912160b3c0a4802107263a2c014833f03520ffc0008c4d031a109c10f8b03184632b401d80311ae500a6005800900423a2c1c982e512160b3c0a48001189a00a40d6842700222c0c01d8d72805300042138b031922308c01d8cff04ed00466268179031a)) (q (ReplayFast.packedGroup 2 0x1644c913b0052011c455400385f623840008d310eca36846d382ad095e008c8728e93008a3f247ea88d10232030c45586530b5e4412000c2a31222005400580010d32000c00280c10012158c0038f45006500260608441007e0d4474c835f0511001601480150016000434c8005121600240bd856323ed) (ReplayFast.packedGroup 1 0x2a31102000400182fb11c20b24157919d01961d940e489088007244c00180050052226402383571155001600088e1059212bc002818f11a1))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28278 : (runProg 6 (evenMask 217) (s28278,get4 s28278 0) p28278).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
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
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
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
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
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
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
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
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4157 := (m.poolC true [13, 38] [16] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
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
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h14 h24 h39 h44 h63 h64 h76 h78 h80 h84 h88 h92 h103 h108 h127
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u17 := (R (R (R (R Z4157 u14 14) u39 39) u78 78) u103 103)
  have u81 := (R (R (R (R Z4158 u14 14) u39 39) u78 78) u103 103)
  have u33 := (R (R (R (R Z4159 u14 14) u39 39) u78 78) u103 103)
  have u97 := (R (R (R (R Z4160 u14 14) u39 39) u78 78) u103 103)
  have good : Claims4 f s28278 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4751 u14 14) u78 78),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1193,Z5714,Z1193,Z1193⟩,⟨(R u44 Z2139 44),Z7219,(R u44 Z2139 44),(R u44 Z2139 44)⟩,(R u49 Z2895 49)⟩,⟨⟨(R u76 Z176 76),(R (R (R (R Z5065 u14 14) u39 39) u78 78) u103 103),(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R u29 Z1468 29),Z6120,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2324 109),(R (R Z7506 u24 24) u88 88),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3054⟩,⟨⟨(R u65 Z452 65),(R (R Z5159 u14 14) u78 78),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1735 u33 33),Z6596,(R Z1735 u33 33),(R Z1735 u33 33)⟩,⟨(R u113 Z2554 113),(R (R (R Z7684 u24 24) u64 64) u88 88),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3337⟩,⟨⟨(R u84 Z920 84),Z5455,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u109 Z1905 109),(R (R Z6889 u24 24) u88 88),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2757,(R Z7814 u64 64),Z2757,Z2757⟩,Z3645⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4801,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u93 Z1293 93),(R (R Z5761 u39 39) u103 103),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2189,Z7259,Z2189,Z2189⟩,Z2965⟩,⟨⟨(R u65 Z239 65),(R (R Z5100 u14 14) u78 78),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u93 Z1495 93),Z6256,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R Z2381 u78 78),(R (R Z7576 u24 24) u88 88),(R Z2381 u78 78),(R Z2381 u78 78)⟩,(R (R Z3101 u92 92) u108 108)⟩,⟨⟨(R u76 Z539 76),(R (R Z5183 u14 14) u78 78),(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R (R Z1787 u33 33) u39 39),Z6743,(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,⟨(R u49 Z2591 49),(R (R Z7711 u64 64) u92 92),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3427⟩,⟨⟨(R u84 Z971 84),(R (R Z5543 u39 39) u103 103),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1962,Z7003,Z1962,Z1962⟩,Z2780,Z3761⟩⟩,⟨⟨⟨Z87,Z4838,Z87,Z87⟩,⟨(R Z1355 u92 92),(R (R Z5819 u39 39) u103 103),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R Z2239 u108 108),(R (R Z7335 u24 24) u88 88),(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z2990⟩,⟨⟨(R Z299 u78 78),(R (R Z5120 u14 14) u78 78),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u93 Z1535 93),(R (R (R Z6450 u24 24) u88 88) u92 92),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u80 Z2476 80),(R (R (R Z7637 u24 24) u88 88) u92 92),(R u80 Z2476 80),(R u80 Z2476 80)⟩,Z3202⟩,⟨⟨Z564,Z5244,Z564,Z564⟩,⟨Z1825,(R (R Z6824 u24 24) u88 88),Z1825,Z1825⟩,⟨(R Z2652 u20 20),Z7743,(R Z2652 u20 20),(R Z2652 u20 20)⟩,Z3505⟩,⟨⟨(R u29 Z1050 29),Z5611,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z2042,(R Z7096 u92 92),Z2042,Z2042⟩,(R (R Z2834 u103 103) u127 127),Z3818⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4868 u39 39) u103 103),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1401,(R Z5988 u92 92),Z1401,Z1401⟩,⟨(R u44 (R Z2267 u12 12) 44),Z7362,(R u44 (R Z2267 u12 12) 44),(R u44 (R Z2267 u12 12) 44)⟩,(R u63 Z3018 63)⟩,⟨⟨Z353,(R (R (R (R Z5140 u14 14) u39 39) u78 78) u103 103),Z353,Z353⟩,⟨(R Z1604 u127 127),(R (R Z6486 u24 24) u88 88),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2522,(R (R Z7658 u24 24) u88 88),Z2522,Z2522⟩,Z3308⟩,⟨⟨(R u80 Z758 80),(R (R Z5290 u39 39) u103 103),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1848,Z6851,Z1848,Z1848⟩,⟨(R u84 Z2673 84),Z7773,(R u84 Z2673 84),(R u84 Z2673 84)⟩,Z3596⟩,⟨⟨Z1138,Z5653,Z1138,Z1138⟩,⟨Z2073,(R Z7120 u92 92),Z2073,Z2073⟩,Z2868,Z3857⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R (R Z4756 u14 14) u78 78),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R Z1197 u88 88),(R (R Z5725 u39 39) u103 103),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u44 Z2152 44),(R (R Z7232 u24 24) u88 88),(R u44 Z2152 44),(R u44 Z2152 44)⟩,(R u113 Z2933 113)⟩,⟨⟨(R u84 (R u76 Z184 76) 84),(R (R Z5070 u14 14) u78 78),(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,⟨(R (R u29 Z1483 29) u61 61),Z6180,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨Z2329,(R (R (R Z7511 u24 24) u64 64) u88 88),Z2329,Z2329⟩,Z3061⟩,⟨⟨(R u76 Z488 76),(R (R (R (R Z5165 u14 14) u39 39) u78 78) u103 103),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1751,Z6656,Z1751,Z1751⟩,⟨(R u113 Z2558 113),(R Z7689 u92 92),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3352⟩,⟨⟨(R u84 Z924 84),Z5461,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1924,Z6923,Z1924,Z1924⟩,⟨Z2768,Z7834,Z2768,Z2768⟩,Z3679⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4815,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1321,Z5772,Z1321,Z1321⟩,⟨(R u44 Z2199 44),(R Z7271 u64 64),(R u44 Z2199 44),(R u44 Z2199 44)⟩,Z2975⟩,⟨⟨Z276,(R (R Z5106 u14 14) u78 78),Z276,Z276⟩,⟨Z1500,(R (R Z6354 u24 24) u88 88),Z1500,Z1500⟩,⟨(R u45 Z2386 45),Z7592,(R u45 Z2386 45),(R u45 Z2386 45)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R u76 Z544 76),Z5213,(R u76 Z544 76),(R u76 Z544 76)⟩,⟨Z1800,(R Z6763 u64 64),Z1800,Z1800⟩,⟨(R u113 Z2605 113),(R Z7721 u92 92),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3463⟩,⟨⟨(R u84 Z1018 84),(R (R Z5562 u39 39) u103 103),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1966,(R Z7015 u64 64),Z1966,Z1966⟩,Z2784,Z3765⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4846,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1360,(R (R Z5832 u39 39) u103 103),Z1360,Z1360⟩,⟨(R u44 Z2244 44),(R (R Z7340 u24 24) u88 88),(R u44 Z2244 44),(R u44 Z2244 44)⟩,Z2994⟩,⟨⟨Z317,(R (R Z5125 u14 14) u78 78),Z317,Z317⟩,⟨(R u29 Z1556 29),(R (R Z6458 u24 24) u88 88),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2490 49),(R (R Z7643 u24 24) u88 88),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3208⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z5252,(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u44 Z1829 44),(R Z6829 u92 92),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨Z2660,(R Z7747 u64 64),Z2660,Z2660⟩,Z3531⟩,⟨⟨(R u93 Z1077 93),Z5615,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2046,Z7101,Z2046,Z2046⟩,(R (R Z2838 u103 103) u127 127),Z3826⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4879 u39 39) u103 103),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1407 u92 92),Z5998,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R (R u45 Z2312 45) u61 61),Z7371,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,Z3033⟩,⟨⟨Z366,(R (R Z5145 u14 14) u78 78),Z366,Z366⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R (R Z6492 u24 24) u64 64) u88 88),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2526 49),(R (R Z7663 u24 24) u88 88),(R u49 Z2526 49),(R u49 Z2526 49)⟩,(R Z3313 u127 127)⟩,⟨⟨(R u80 (R u76 Z809 76) 80),Z5299,(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨Z1856,Z6859,Z1856,Z1856⟩,⟨(R u113 Z2708 113),Z7784,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3616⟩,⟨⟨(R Z1143 u88 88),Z5661,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R Z2079 u103 103),Z7131,(R Z2079 u103 103),(R Z2079 u103 103)⟩,Z2874,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R (R Z4760 u14 14) u39 39) u78 78) u103 103),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1254,Z5736,Z1254,Z1254⟩,⟨Z2179,(R (R Z7236 u24 24) u88 88),Z2179,Z2179⟩,Z2946⟩,⟨⟨Z194,(R (R Z5090 u14 14) u78 78),Z194,Z194⟩,⟨(R u93 Z1487 93),Z6196,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2335 45),(R Z7538 u64 64),(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R u44 Z3068 44)⟩,⟨⟨(R u76 Z500 76),(R (R (R (R Z5169 u14 14) u39 39) u78 78) u103 103),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1756,(R (R Z6719 u24 24) u88 88),Z1756,Z1756⟩,⟨(R u49 Z2577 49),(R Z7699 u92 92),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3382⟩,⟨⟨(R Z934 u81 81),(R (R Z5485 u39 39) u103 103),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1948,(R (R Z6974 u24 24) u88 88),Z1948,Z1948⟩,⟨Z2772,(R Z7841 u64 64),Z2772,Z2772⟩,Z3729⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4823,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1329,(R (R Z5793 u39 39) u103 103),Z1329,Z1329⟩,⟨Z2231,(R (R Z7308 u24 24) u88 88),Z2231,Z2231⟩,Z2982⟩,⟨⟨Z286,(R (R Z5110 u14 14) u78 78),Z286,Z286⟩,⟨(R u29 Z1505 29),Z6368,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2409 109),Z7610,(R u109 Z2409 109),(R u109 Z2409 109)⟩,(R (R Z3179 u61 61) u64 64)⟩,⟨⟨(R u76 Z548 76),Z5226,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R Z1815 u97 97),(R Z6805 u64 64),(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u113 Z2615 113),(R (R Z7731 u64 64) u92 92),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3489⟩,⟨⟨(R (R (R u84 Z1036 84) u88 88) u92 92),Z5588,(R (R (R u84 Z1036 84) u88 88) u92 92),(R (R (R u84 Z1036 84) u88 88) u92 92)⟩,⟨Z1971,Z7040,Z1971,Z1971⟩,(R u63 Z2789 63),Z3774⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4852,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1370,Z5845,Z1370,Z1370⟩,⟨(R u44 Z2250 44),(R Z7345 u92 92),(R u44 Z2250 44),(R u44 Z2250 44)⟩,Z2998⟩,⟨⟨Z340,(R (R (R (R Z5130 u14 14) u39 39) u78 78) u103 103),Z340,Z340⟩,⟨(R u29 Z1567 29),(R (R Z6470 u24 24) u88 88),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),(R (R Z7648 u24 24) u88 88),(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z5269 u39 39) u103 103),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u44 Z1833 44),Z6839,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u84 Z2664 84),Z7760,(R u84 Z2664 84),(R u84 Z2664 84)⟩,Z3564⟩,⟨⟨(R Z1091 u81 81),(R (R Z5625 u39 39) u103 103),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z2050,(R (R Z7108 u24 24) u88 88),Z2050,Z2050⟩,Z2843,Z3832⟩⟩,⟨⟨⟨Z148,Z4887,Z148,Z148⟩,⟨(R Z1411 u92 92),Z6024,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u109 Z2316 109),Z7386,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3045⟩,⟨⟨Z386,(R (R Z5150 u14 14) u78 78),Z386,Z386⟩,⟨(R u80 Z1642 80),(R Z6524 u92 92),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u49 Z2531 49),(R (R Z7673 u24 24) u88 88),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3318⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z5433,(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨(R Z1865 u108 108),Z6869,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u113 Z2720 113),Z7794,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3620⟩,⟨⟨(R Z1147 u88 88),Z5673,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u109 Z2110 109),Z7141,(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z2883,Z3878⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z4765 u14 14) u78 78),Z35,Z35⟩,⟨(R u93 Z1281 93),Z5750,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z2184 u108 108),Z7249,(R Z2184 u108 108),(R Z2184 u108 108)⟩,Z2959⟩,⟨⟨(R u65 Z226 65),(R (R (R (R Z5094 u14 14) u39 39) u78 78) u103 103),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u93 Z1491 93),Z6240,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2358 109),(R (R Z7569 u24 24) u88 88),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3083⟩,⟨⟨Z512,(R (R Z5176 u14 14) u78 78),Z512,Z512⟩,⟨(R Z1762 u97 97),Z6726,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u49 Z2587 49),(R Z7707 u92 92),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3395⟩,⟨⟨(R u84 Z967 84),Z5526,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1956,Z6992,Z1956,Z1956⟩,Z2776,Z3741⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4830 u39 39) u103 103),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1350,Z5800,Z1350,Z1350⟩,⟨Z2235,Z7324,Z2235,Z2235⟩,Z2986⟩,⟨⟨(R Z295 u78 78),(R (R Z5116 u14 14) u78 78),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u93 Z1528 93),(R (R Z6402 u24 24) u88 88),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2435,(R Z7631 u64 64),Z2435,Z2435⟩,Z3195⟩,⟨⟨Z555,Z5233,Z555,Z555⟩,⟨(R u44 Z1820 44),(R (R Z6819 u24 24) u88 88),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨Z2628,Z7736,Z2628,Z2628⟩,Z3498⟩,⟨⟨(R (R (R u84 Z1040 84) u88 88) u92 92),Z5601,(R (R (R u84 Z1040 84) u88 88) u92 92),(R (R (R u84 Z1040 84) u88 88) u92 92)⟩,⟨Z1975,Z7051,Z1975,Z1975⟩,(R u63 Z2805 63),Z3797⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4860 u39 39) u103 103),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1382,Z5869,Z1382,Z1382⟩,⟨(R u44 Z2259 44),Z7354,(R u44 Z2259 44),(R u44 Z2259 44)⟩,(R u63 Z3011 63)⟩,⟨⟨(R Z349 u103 103),(R (R Z5135 u14 14) u78 78),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨(R u93 Z1581 93),(R (R Z6478 u24 24) u88 88),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2511 113),(R (R Z7654 u24 24) u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3304⟩,⟨⟨(R Z747 u16 16),Z5278,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1837,Z6845,Z1837,Z1837⟩,⟨(R u84 Z2669 84),(R Z7768 u64 64),(R u84 Z2669 84),(R u84 Z2669 84)⟩,Z3585⟩,⟨⟨(R Z1117 u24 24),Z5644,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z2068,(R (R Z7113 u24 24) u88 88),Z2068,Z2068⟩,(R (R Z2864 u24 24) u64 64),Z3848⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),(R (R Z5061 u14 14) u78 78),(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨Z1420,Z6066,Z1420,Z1420⟩,⟨(R u109 Z2320 109),(R (R (R Z7501 u24 24) u88 88) u92 92),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3049⟩,⟨⟨(R u1 Z408 1),(R (R Z5154 u14 14) u78 78),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1723,Z6552,Z1723,Z1723⟩,⟨(R u113 Z2550 113),(R (R Z7678 u24 24) u88 88),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3325⟩,⟨⟨Z901,(R (R Z5446 u39 39) u103 103),Z901,Z901⟩,⟨(R Z1869 u108 108),(R Z6877 u64 64),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2748,Z7804,Z2748,Z2748⟩,Z3639⟩,⟨⟨Z1186,Z5702,Z1186,Z1186⟩,⟨(R u109 Z2122 109),(R (R Z7176 u24 24) u88 88),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R Z2890 u88 88),Z3882⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4753 u14 14) u78 78),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1194,(R (R Z5717 u39 39) u103 103),Z1194,Z1194⟩,⟨(R u44 Z2147 44),(R (R (R Z7227 u24 24) u88 88) u92 92),(R u44 Z2147 44),(R u44 Z2147 44)⟩,(R u113 Z2921 113)⟩,⟨⟨(R u84 Z179 84),(R (R Z5066 u14 14) u78 78),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u29 Z1469 29),(R (R Z6122 u24 24) u88 88),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2325 109),(R (R Z7507 u24 24) u88 88),(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R u44 Z3055 44)⟩,⟨⟨Z455,(R (R Z5161 u14 14) u78 78),Z455,Z455⟩,⟨(R Z1736 u33 33),(R Z6598 u64 64),(R Z1736 u33 33),(R Z1736 u33 33)⟩,⟨(R u113 Z2555 113),(R (R (R Z7686 u24 24) u64 64) u88 88),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3339⟩,⟨⟨(R u84 Z921 84),Z5457,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u109 Z1906 109),(R Z6890 u92 92),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2762,Z7815,Z2762,Z2762⟩,Z3647⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4805 u39 39) u103 103),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u93 Z1299 93),(R (R Z5762 u39 39) u103 103),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u44 Z2192 44),(R Z7264 u64 64),(R u44 Z2192 44),(R u44 Z2192 44)⟩,Z2968⟩,⟨⟨Z244,(R (R Z5102 u14 14) u78 78),Z244,Z244⟩,⟨(R u93 Z1496 93),Z6260,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2382,(R (R (R Z7577 u24 24) u64 64) u88 88),Z2382,Z2382⟩,(R (R Z3102 u92 92) u108 108)⟩,⟨⟨(R u76 Z541 76),(R (R Z5187 u14 14) u78 78),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R (R Z1788 u33 33) u39 39),Z6746,(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,⟨(R u113 Z2602 113),(R Z7718 u92 92),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3430⟩,⟨⟨Z979,(R (R Z5551 u39 39) u103 103),Z979,Z979⟩,⟨Z1963,Z7007,Z1963,Z1963⟩,Z2781,Z3762⟩⟩,⟨⟨⟨Z88,(R (R Z4841 u39 39) u103 103),Z88,Z88⟩,⟨(R Z1356 u92 92),(R (R Z5820 u39 39) u103 103),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R Z2240 u108 108),(R (R Z7337 u24 24) u88 88),(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z2991⟩,⟨⟨Z300,(R (R Z5121 u14 14) u78 78),Z300,Z300⟩,⟨Z1553,(R (R (R Z6452 u24 24) u88 88) u92 92),Z1553,Z1553⟩,⟨(R u80 Z2477 80),(R (R (R Z7639 u24 24) u88 88) u92 92),(R u80 Z2477 80),(R u80 Z2477 80)⟩,Z3205⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z5245,(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u44 Z1826 44),(R (R Z6825 u24 24) u88 88),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R Z2653 u20 20),Z7744,(R Z2653 u20 20),(R Z2653 u20 20)⟩,Z3506⟩,⟨⟨(R u29 Z1051 29),Z5612,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z2043,Z7097,Z2043,Z2043⟩,(R Z2835 u127 127),Z3820⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4872,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1403,Z5990,Z1403,Z1403⟩,⟨(R u44 (R Z2268 u12 12) 44),Z7364,(R u44 (R Z2268 u12 12) 44),(R u44 (R Z2268 u12 12) 44)⟩,Z3023⟩,⟨⟨Z354,(R (R Z5141 u14 14) u78 78),Z354,Z354⟩,⟨Z1606,(R (R Z6488 u24 24) u88 88),Z1606,Z1606⟩,⟨(R u49 Z2523 49),(R (R (R Z7659 u24 24) u64 64) u88 88),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3310⟩,⟨⟨(R u80 Z759 80),Z5294,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨Z1850,(R Z6855 u64 64),Z1850,Z1850⟩,⟨(R u84 Z2674 84),Z7774,(R u84 Z2674 84),(R u84 Z2674 84)⟩,Z3613⟩,⟨⟨Z1139,Z5657,Z1139,Z1139⟩,⟨Z2075,(R (R Z7127 u64 64) u92 92),Z2075,Z2075⟩,Z2869,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4757 u14 14) u78 78),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1198 u88 88),(R (R Z5728 u39 39) u103 103),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2156,(R (R Z7233 u24 24) u88 88),Z2156,Z2156⟩,(R u113 Z2934 113)⟩,⟨⟨(R u76 Z185 76),(R (R Z5071 u14 14) u78 78),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R u93 Z1484 93),(R (R Z6186 u24 24) u88 88),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2330 45),(R Z7530 u64 64),(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R u44 Z3062 44)⟩,⟨⟨(R u76 Z489 76),(R (R (R (R Z5166 u14 14) u39 39) u78 78) u103 103),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1752,(R Z6670 u64 64),Z1752,Z1752⟩,⟨Z2574,(R Z7694 u92 92),Z2574,Z2574⟩,Z3355⟩,⟨⟨Z926,Z5466,Z926,Z926⟩,⟨Z1937,Z6924,Z1937,Z1937⟩,⟨Z2769,(R Z7836 u64 64),Z2769,Z2769⟩,Z3689⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4818 u39 39) u103 103),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1322,Z5776,Z1322,Z1322⟩,⟨Z2209,Z7278,Z2209,Z2209⟩,Z2976⟩,⟨⟨Z277,(R (R (R (R Z5107 u14 14) u39 39) u78 78) u103 103),Z277,Z277⟩,⟨(R u29 Z1501 29),(R (R Z6356 u24 24) u88 88),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u63 (R u45 Z2394 45) 63),(R Z7596 u64 64),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u76 Z545 76),(R (R Z5214 u39 39) u103 103),(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R (R Z1812 u97 97) u103 103),Z6774,(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨(R u113 Z2612 113),(R (R Z7722 u64 64) u92 92),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3464⟩,⟨⟨(R u84 Z1019 84),(R (R Z5563 u39 39) u103 103),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1967,Z7024,Z1967,Z1967⟩,Z2785,Z3767⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4849,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1364,(R (R Z5835 u39 39) u103 103),Z1364,Z1364⟩,⟨(R u44 Z2245 44),(R (R Z7341 u24 24) u88 88),(R u44 Z2245 44),(R u44 Z2245 44)⟩,Z2995⟩,⟨⟨(R Z323 u39 39),(R (R Z5127 u14 14) u78 78),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u63 (R u29 Z1557 29) 63),(R (R Z6460 u24 24) u88 88),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u49 Z2492 49),(R (R Z7644 u24 24) u88 88),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3209⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),Z5258,(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨Z1830,(R Z6831 u92 92),Z1830,Z1830⟩,⟨(R u84 Z2661 84),Z7754,(R u84 Z2661 84),(R u84 Z2661 84)⟩,Z3534⟩,⟨⟨(R u93 Z1082 93),(R (R Z5617 u39 39) u103 103),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z2047,Z7103,Z2047,Z2047⟩,(R (R Z2839 u103 103) u127 127),Z3827⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4880 u39 39) u103 103),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1408 u92 92),Z6006,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u109 Z2313 109),Z7375,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3034⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R (R Z5146 u14 14) u78 78),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R Z6496 u92 92),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2527 49),(R (R Z7664 u24 24) u88 88),(R u49 Z2527 49),(R u49 Z2527 49)⟩,(R Z3314 u127 127)⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z5308,(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨Z1857,Z6860,Z1857,Z1857⟩,⟨(R u113 Z2713 113),Z7785,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3617⟩,⟨⟨(R Z1144 u88 88),Z5666,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R Z2080 u103 103),(R Z7136 u64 64),(R Z2080 u103 103),(R Z2080 u103 103)⟩,Z2877,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4761 u14 14) u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u29 Z1255 29),Z5739,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2180,(R (R (R Z7237 u24 24) u64 64) u88 88),Z2180,Z2180⟩,Z2950⟩,⟨⟨(R u1 Z195 1),(R (R Z5091 u14 14) u78 78),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1488 93),Z6200,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2337 45),(R Z7556 u64 64),(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R u44 Z3072 44)⟩,⟨⟨(R u76 Z501 76),(R (R (R (R Z5170 u14 14) u39 39) u78 78) u103 103),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R Z1759 u97 97),(R Z6720 u92 92),(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u49 Z2578 49),(R Z7703 u92 92),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3384⟩,⟨⟨Z936,Z5490,Z936,Z936⟩,⟨Z1951,(R (R (R Z6981 u24 24) u64 64) u88 88),Z1951,Z1951⟩,⟨Z2773,(R Z7842 u64 64),Z2773,Z2773⟩,Z3730⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4826,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1341,(R (R Z5794 u39 39) u103 103),Z1341,Z1341⟩,⟨Z2232,Z7311,Z2232,Z2232⟩,Z2983⟩,⟨⟨Z289,(R (R Z5111 u14 14) u78 78),Z289,Z289⟩,⟨(R u29 Z1507 29),Z6392,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2412 109),(R Z7611 u64 64),(R u109 Z2412 109),(R u109 Z2412 109)⟩,(R (R Z3180 u61 61) u64 64)⟩,⟨⟨Z550,(R (R Z5227 u39 39) u103 103),Z550,Z550⟩,⟨(R (R Z1817 u97 97) u103 103),Z6813,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨(R u113 Z2616 113),(R (R Z7732 u64 64) u92 92),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3493⟩,⟨⟨(R (R (R u84 Z1037 84) u88 88) u92 92),Z5592,(R (R (R u84 Z1037 84) u88 88) u92 92),(R (R (R u84 Z1037 84) u88 88) u92 92)⟩,⟨Z1972,(R (R Z7041 u24 24) u88 88),Z1972,Z1972⟩,(R u63 Z2792 63),Z3783⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4856,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1376,Z5847,Z1376,Z1376⟩,⟨(R u44 Z2253 44),(R Z7351 u92 92),(R u44 Z2253 44),(R u44 Z2253 44)⟩,Z2999⟩,⟨⟨Z343,(R (R Z5131 u14 14) u78 78),Z343,Z343⟩,⟨(R u63 (R u29 Z1568 29) 63),(R (R Z6472 u24 24) u88 88),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u113 Z2506 113),(R (R Z7650 u24 24) u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3301⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5270,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1834,Z6840,Z1834,Z1834⟩,⟨Z2665,(R Z7762 u64 64),Z2665,Z2665⟩,Z3575⟩,⟨⟨Z1095,(R (R Z5629 u39 39) u103 103),Z1095,Z1095⟩,⟨(R Z2052 u39 39),(R (R Z7109 u24 24) u88 88),(R Z2052 u39 39),(R Z2052 u39 39)⟩,Z2846,Z3843⟩⟩,⟨⟨⟨Z154,Z4901,Z154,Z154⟩,⟨Z1412,(R Z6026 u64 64),Z1412,Z1412⟩,⟨(R u109 Z2317 109),Z7395,(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R Z3046 u127 127)⟩,⟨⟨(R u80 Z394 80),(R (R Z5151 u14 14) u78 78),(R u80 Z394 80),(R u80 Z394 80)⟩,⟨(R u80 Z1648 80),(R Z6528 u92 92),(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u49 Z2532 49),(R (R Z7674 u24 24) u88 88),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3319⟩,⟨⟨(R u80 (R Z827 u78 78) 80),(R (R Z5435 u39 39) u103 103),(R u80 (R Z827 u78 78) 80),(R u80 (R Z827 u78 78) 80)⟩,⟨(R Z1866 u108 108),(R Z6873 u64 64),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2731,(R Z7795 u64 64),Z2731,Z2731⟩,Z3632⟩,⟨⟨Z1148,Z5676,Z1148,Z1148⟩,⟨(R u109 Z2115 109),Z7143,(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z2887,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z4766 u14 14) u78 78),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u93 Z1286 93),Z5754,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2185 u108 108),Z7251,(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z2961⟩,⟨⟨(R u65 Z227 65),(R (R Z5095 u14 14) u78 78),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1492 93),(R (R Z6246 u24 24) u88 88),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2360 109),(R (R Z7570 u24 24) u88 88),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3089⟩,⟨⟨Z524,(R (R Z5179 u14 14) u78 78),Z524,Z524⟩,⟨(R Z1763 u97 97),(R (R Z6736 u24 24) u88 88),(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u49 Z2588 49),(R Z7708 u92 92),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3413⟩,⟨⟨(R u84 Z968 84),Z5532,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1957,Z6993,Z1957,Z1957⟩,Z2777,Z3756⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4831,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1351,Z5803,Z1351,Z1351⟩,⟨(R Z2236 u108 108),(R (R (R Z7332 u24 24) u88 88) u92 92),(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z2987⟩,⟨⟨Z296,(R (R Z5117 u14 14) u78 78),Z296,Z296⟩,⟨(R u93 Z1530 93),(R (R Z6404 u24 24) u88 88),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R (R Z7633 u24 24) u88 88) u92 92),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3196⟩,⟨⟨Z556,Z5238,Z556,Z556⟩,⟨Z1821,(R (R Z6820 u24 24) u88 88),Z1821,Z1821⟩,⟨Z2645,Z7738,Z2645,Z2645⟩,Z3500⟩,⟨⟨(R (R (R u84 Z1041 84) u88 88) u92 92),Z5605,(R (R (R u84 Z1041 84) u88 88) u92 92),(R (R (R u84 Z1041 84) u88 88) u92 92)⟩,⟨Z1976,(R (R Z7056 u24 24) u88 88),Z1976,Z1976⟩,(R Z2810 u39 39),Z3799⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4861,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1383,Z5976,Z1383,Z1383⟩,⟨(R u44 (R Z2264 u12 12) 44),Z7356,(R u44 (R Z2264 u12 12) 44),(R u44 (R Z2264 u12 12) 44)⟩,(R u63 Z3012 63)⟩,⟨⟨(R Z350 u103 103),(R (R Z5136 u14 14) u78 78),(R Z350 u103 103),(R Z350 u103 103)⟩,⟨(R u93 Z1590 93),(R (R Z6480 u24 24) u88 88),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2512 113),(R (R Z7655 u24 24) u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3305⟩,⟨⟨(R Z748 u16 16),(R (R Z5285 u39 39) u103 103),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u44 Z1838 44),(R Z6847 u64 64),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u84 Z2670 84),Z7770,(R u84 Z2670 84),(R u84 Z2670 84)⟩,Z3586⟩,⟨⟨(R Z1119 u24 24),Z5645,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z2069,(R (R Z7116 u24 24) u88 88),Z2069,Z2069⟩,(R (R Z2865 u24 24) u64 64),Z3850⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u20 20),(R (R Z5062 u14 14) u78 78),(R (R Z167 u12 12) u20 20),(R (R Z167 u12 12) u20 20)⟩,⟨Z1426,Z6078,Z1426,Z1426⟩,⟨(R u109 Z2321 109),(R (R Z7502 u24 24) u88 88),(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R Z3050 u127 127)⟩,⟨⟨(R u65 Z440 65),(R (R Z5155 u14 14) u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1725,(R Z6566 u64 64),Z1725,Z1725⟩,⟨(R u113 Z2551 113),(R (R Z7680 u24 24) u88 88),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3326⟩,⟨⟨Z902,Z5447,Z902,Z902⟩,⟨(R Z1870 u108 108),(R Z6880 u64 64),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2749,Z7805,Z2749,Z2749⟩,Z3641⟩,⟨⟨Z1187,(R (R Z5709 u39 39) u103 103),Z1187,Z1187⟩,⟨(R u109 Z2128 109),Z7180,(R u109 Z2128 109),(R u109 Z2128 109)⟩,(R Z2891 u88 88),Z3883⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4754 u14 14) u78 78),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1195 u88 88),Z5718,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u44 Z2150 44),(R (R Z7229 u24 24) u88 88),(R u44 Z2150 44),(R u44 Z2150 44)⟩,(R u113 Z2927 113)⟩,⟨⟨(R u84 (R u76 Z181 76) 84),(R (R Z5067 u14 14) u78 78),(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨(R u29 Z1474 29),(R (R Z6124 u24 24) u88 88),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2326 109),(R (R Z7508 u24 24) u88 88),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3056⟩,⟨⟨(R (R Z481 u12 12) u14 14),(R (R Z5162 u14 14) u78 78),(R (R Z481 u12 12) u14 14),(R (R Z481 u12 12) u14 14)⟩,⟨(R Z1737 u33 33),Z6606,(R Z1737 u33 33),(R Z1737 u33 33)⟩,⟨(R u113 Z2556 113),(R (R (R Z7687 u24 24) u64 64) u88 88),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3341⟩,⟨⟨(R u84 Z922 84),Z5458,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u109 Z1917 109),Z6891,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2763,(R Z7816 u64 64),Z2763,Z2763⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4810,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1304 u81 81),(R (R Z5764 u39 39) u103 103),(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨(R u44 Z2197 44),Z7266,(R u44 Z2197 44),(R u44 Z2197 44)⟩,Z2970⟩,⟨⟨Z247,(R (R Z5103 u14 14) u78 78),Z247,Z247⟩,⟨(R u93 Z1497 93),Z6276,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2383 45),(R Z7580 u92 92),(R u45 Z2383 45),(R u45 Z2383 45)⟩,(R (R Z3103 u92 92) u108 108)⟩,⟨⟨(R u76 Z542 76),(R (R Z5188 u14 14) u78 78),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R Z1789 u33 33),(R Z6747 u64 64),(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R u113 Z2603 113),(R Z7719 u92 92),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3460⟩,⟨⟨Z980,Z5555,Z980,Z980⟩,⟨Z1964,Z7010,Z1964,Z1964⟩,Z2782,Z3763⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4842,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1357 u92 92),(R (R Z5821 u39 39) u103 103),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨Z2241,(R (R Z7338 u24 24) u88 88),Z2241,Z2241⟩,Z2992⟩,⟨⟨Z308,(R (R Z5123 u14 14) u78 78),Z308,Z308⟩,⟨(R u29 Z1554 29),(R (R Z6454 u24 24) u88 88),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u80 Z2481 80),(R (R (R Z7641 u24 24) u88 88) u92 92),(R u80 Z2481 80),(R u80 Z2481 80)⟩,Z3206⟩,⟨⟨(R u76 Z593 76),(R (R Z5250 u39 39) u103 103),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u44 Z1827 44),(R (R Z6827 u24 24) u88 88),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R Z2654 u20 20),Z7745,(R Z2654 u20 20),(R Z2654 u20 20)⟩,Z3527⟩,⟨⟨(R u93 Z1070 93),Z5613,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z2044,Z7098,Z2044,Z2044⟩,(R Z2836 u103 103),Z3823⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4873,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1404,Z5992,Z1404,Z1404⟩,⟨(R u45 Z2297 45),Z7367,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3028⟩,⟨⟨Z357,(R (R Z5142 u14 14) u78 78),Z357,Z357⟩,⟨(R (R Z1627 u16 16) u24 24),(R (R (R Z6489 u24 24) u64 64) u88 88),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u49 Z2524 49),(R (R Z7661 u24 24) u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,(R Z3311 u127 127)⟩,⟨⟨Z776,Z5295,Z776,Z776⟩,⟨Z1851,Z6857,Z1851,Z1851⟩,⟨Z2675,(R Z7775 u64 64),Z2675,Z2675⟩,Z3614⟩,⟨⟨Z1140,Z5659,Z1140,Z1140⟩,⟨Z2076,Z7128,Z2076,Z2076⟩,Z2871,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4758 u14 14) u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1199 u88 88),(R (R Z5729 u39 39) u103 103),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2170,(R (R Z7234 u24 24) u88 88),Z2170,Z2170⟩,(R u113 Z2939 113)⟩,⟨⟨(R u84 Z186 84),(R (R Z5088 u14 14) u78 78),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u93 Z1485 93),(R (R Z6188 u24 24) u88 88),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2331 45),Z7533,(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R u44 Z3066 44)⟩,⟨⟨Z495,(R (R (R (R Z5167 u14 14) u39 39) u78 78) u103 103),Z495,Z495⟩,⟨Z1753,Z6680,Z1753,Z1753⟩,⟨Z2575,(R (R Z7696 u64 64) u92 92),Z2575,Z2575⟩,Z3357⟩,⟨⟨Z927,Z5469,Z927,Z927⟩,⟨Z1940,(R (R Z6972 u24 24) u88 88),Z1940,Z1940⟩,⟨Z2770,(R Z7839 u64 64),Z2770,Z2770⟩,Z3725⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4819,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1323,Z5777,Z1323,Z1323⟩,⟨Z2229,(R Z7282 u64 64),Z2229,Z2229⟩,Z2978⟩,⟨⟨Z283,(R (R Z5108 u14 14) u78 78),Z283,Z283⟩,⟨(R u29 Z1502 29),(R Z6360 u92 92),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2395 45),(R Z7604 u64 64),(R u45 Z2395 45),(R u45 Z2395 45)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u76 Z546 76),Z5215,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R (R Z1813 u97 97) u103 103),(R Z6778 u64 64),(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨(R u113 Z2613 113),(R Z7723 u92 92),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3465⟩,⟨⟨(R u84 Z1025 84),(R (R Z5564 u39 39) u103 103),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1968,(R Z7026 u64 64),Z1968,Z1968⟩,Z2786,Z3769⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4850,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1368,Z5841,Z1368,Z1368⟩,⟨(R u44 Z2247 44),(R (R (R Z7342 u24 24) u64 64) u88 88),(R u44 Z2247 44),(R u44 Z2247 44)⟩,Z2996⟩,⟨⟨Z329,(R (R Z5128 u14 14) u78 78),Z329,Z329⟩,⟨(R u29 Z1565 29),(R (R Z6462 u24 24) u88 88),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2496 49),(R (R Z7646 u24 24) u88 88),(R u49 Z2496 49),(R u49 Z2496 49)⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z5260 u39 39) u103 103),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1831,(R Z6837 u92 92),Z1831,Z1831⟩,⟨Z2662,Z7756,Z2662,Z2662⟩,Z3536⟩,⟨⟨(R u93 Z1083 93),Z5621,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z2048,Z7105,Z2048,Z2048⟩,Z2840,Z3829⟩⟩,⟨⟨⟨Z139,(R (R Z4881 u39 39) u103 103),Z139,Z139⟩,⟨(R Z1409 u92 92),Z6012,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u109 Z2314 109),(R Z7376 u64 64),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3035⟩,⟨⟨Z380,(R (R Z5148 u14 14) u78 78),Z380,Z380⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R Z6500 u92 92),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2529 49),(R (R Z7665 u24 24) u88 88),(R u49 Z2529 49),(R u49 Z2529 49)⟩,(R Z3315 u127 127)⟩,⟨⟨(R u80 (R u76 Z820 76) 80),Z5310,(R u80 (R u76 Z820 76) 80),(R u80 (R u76 Z820 76) 80)⟩,⟨Z1860,Z6861,Z1860,Z1860⟩,⟨(R u113 Z2714 113),(R Z7786 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3618⟩,⟨⟨(R Z1145 u88 88),Z5668,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R Z2081 u103 103),Z7137,(R Z2081 u103 103),(R Z2081 u103 103)⟩,Z2878,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4763 u14 14) u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u29 Z1260 29),Z5740,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2182,(R Z7240 u92 92),Z2182,Z2182⟩,Z2953⟩,⟨⟨(R u1 Z206 1),(R (R Z5092 u14 14) u78 78),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u93 Z1489 93),Z6224,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2356 109),(R (R (R Z7567 u24 24) u88 88) u92 92),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3079⟩,⟨⟨Z505,(R (R Z5174 u14 14) u78 78),Z505,Z505⟩,⟨(R Z1760 u97 97),Z6722,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u49 Z2579 49),(R (R Z7704 u64 64) u92 92),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3385⟩,⟨⟨(R (R Z959 u17 17) u20 20),Z5504,(R (R Z959 u17 17) u20 20),(R (R Z959 u17 17) u20 20)⟩,⟨Z1953,(R Z6984 u92 92),Z1953,Z1953⟩,⟨Z2774,(R Z7852 u64 64),Z2774,Z2774⟩,Z3732⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4827,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1342,Z5798,Z1342,Z1342⟩,⟨Z2233,Z7318,Z2233,Z2233⟩,Z2984⟩,⟨⟨Z292,(R (R Z5112 u14 14) u78 78),Z292,Z292⟩,⟨(R u29 Z1509 29),Z6396,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2421 109),Z7618,(R u109 Z2421 109),(R u109 Z2421 109)⟩,(R (R Z3181 u61 61) u64 64)⟩,⟨⟨Z551,Z5229,Z551,Z551⟩,⟨Z1818,(R Z6817 u64 64),Z1818,Z1818⟩,⟨(R u113 Z2617 113),Z7733,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3495⟩,⟨⟨(R (R u84 Z1038 84) u88 88),Z5598,(R (R u84 Z1038 84) u88 88),(R (R u84 Z1038 84) u88 88)⟩,⟨Z1973,Z7044,Z1973,Z1973⟩,(R u63 Z2796 63),Z3793⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4857,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1380,Z5848,Z1380,Z1380⟩,⟨(R u44 Z2254 44),(R (R Z7352 u64 64) u92 92),(R u44 Z2254 44),(R u44 Z2254 44)⟩,(R u63 Z3005 63)⟩,⟨⟨Z347,(R (R Z5132 u14 14) u78 78),Z347,Z347⟩,⟨(R u63 (R u29 Z1569 29) 63),(R (R Z6474 u24 24) u88 88),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u113 Z2507 113),(R (R (R Z7651 u24 24) u64 64) u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3302⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5275,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u44 Z1835 44),Z6842,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u84 Z2667 84),(R Z7765 u64 64),(R u84 Z2667 84),(R u84 Z2667 84)⟩,Z3581⟩,⟨⟨Z1114,Z5633,Z1114,Z1114⟩,⟨(R Z2053 u39 39),(R (R Z7110 u24 24) u88 88),(R Z2053 u39 39),(R Z2053 u39 39)⟩,Z2852,Z3845⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z5058 u14 14) u78 78),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1414,Z6046,Z1414,Z1414⟩,⟨(R u109 Z2318 109),(R (R Z7489 u24 24) u88 88),(R u109 Z2318 109),(R u109 Z2318 109)⟩,(R Z3047 u127 127)⟩,⟨⟨(R u80 Z397 80),(R (R Z5152 u14 14) u78 78),(R u80 Z397 80),(R u80 Z397 80)⟩,⟨(R (R Z1654 u88 88) u92 92),Z6536,(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨Z2548,(R (R Z7676 u24 24) u88 88),Z2548,Z2548⟩,Z3320⟩,⟨⟨Z883,Z5441,Z883,Z883⟩,⟨Z1867,Z6874,Z1867,Z1867⟩,⟨Z2734,(R Z7796 u64 64),Z2734,Z2734⟩,Z3633⟩,⟨⟨Z1167,(R (R Z5685 u39 39) u103 103),Z1167,Z1167⟩,⟨(R u109 Z2116 109),Z7146,(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R Z2888 u88 88),Z3880⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4771,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u93 Z1287 93),Z5757,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2186 u108 108),(R Z7256 u64 64),(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z2962⟩,⟨⟨(R u65 Z232 65),(R (R Z5098 u14 14) u78 78),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1493 93),(R (R Z6248 u24 24) u88 88),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2361 109),(R (R Z7572 u24 24) u88 88),(R u109 Z2361 109),(R u109 Z2361 109)⟩,(R Z3099 u108 108)⟩,⟨⟨Z531,(R (R Z5180 u14 14) u78 78),Z531,Z531⟩,⟨Z1765,(R Z6737 u92 92),Z1765,Z1765⟩,⟨(R u49 Z2589 49),(R Z7709 u92 92),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3417⟩,⟨⟨(R u84 Z969 84),(R (R Z5534 u39 39) u103 103),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1960,Z6995,Z1960,Z1960⟩,Z2778,Z3758⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4835,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1353,Z5811,Z1353,Z1353⟩,⟨(R Z2237 u108 108),(R (R Z7333 u24 24) u88 88),(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z2988⟩,⟨⟨(R Z297 u78 78),(R (R Z5118 u14 14) u78 78),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u93 Z1531 93),Z6416,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u80 Z2470 80),(R (R (R Z7634 u24 24) u88 88) u92 92),(R u80 Z2470 80),(R u80 Z2470 80)⟩,Z3197⟩,⟨⟨Z557,(R (R Z5239 u39 39) u103 103),Z557,Z557⟩,⟨Z1822,(R (R Z6821 u24 24) u88 88),Z1822,Z1822⟩,⟨(R Z2650 u20 20),(R Z7740 u64 64),(R Z2650 u20 20),(R Z2650 u20 20)⟩,Z3501⟩,⟨⟨Z1042,Z5606,Z1042,Z1042⟩,⟨Z2030,Z7060,Z2030,Z2030⟩,Z2817,Z3800⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4864,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1386,(R (R Z5982 u24 24) u88 88),Z1386,Z1386⟩,⟨(R u44 (R Z2265 u12 12) 44),Z7357,(R u44 (R Z2265 u12 12) 44),(R u44 (R Z2265 u12 12) 44)⟩,(R u63 Z3016 63)⟩,⟨⟨(R Z351 u103 103),(R (R Z5138 u14 14) u78 78),(R Z351 u103 103),(R Z351 u103 103)⟩,⟨(R u93 Z1591 93),(R (R Z6482 u24 24) u88 88),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2515 113),(R (R Z7656 u24 24) u88 88),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3306⟩,⟨⟨(R u80 Z755 80),(R (R Z5288 u39 39) u103 103),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1845,Z6848,Z1845,Z1845⟩,⟨Z2671,Z7771,Z2671,Z2671⟩,Z3589⟩,⟨⟨Z1127,Z5648,Z1127,Z1127⟩,⟨Z2070,(R (R (R Z7117 u24 24) u64 64) u88 88),Z2070,Z2070⟩,(R (R Z2866 u24 24) u64 64),Z3854⟩⟩,⟨⟨⟨(R u76 Z172 76),(R (R Z5063 u14 14) u78 78),(R u76 Z172 76),(R u76 Z172 76)⟩,⟨(R (R Z1437 u12 12) u20 20),(R Z6098 u64 64),(R (R Z1437 u12 12) u20 20),(R (R Z1437 u12 12) u20 20)⟩,⟨(R u109 Z2322 109),(R (R Z7503 u24 24) u88 88),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R Z3051 u127 127)⟩,⟨⟨(R u65 Z441 65),(R (R (R (R Z5157 u14 14) u39 39) u78 78) u103 103),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1732,Z6584,Z1732,Z1732⟩,⟨(R u113 Z2552 113),(R (R (R Z7681 u24 24) u64 64) u88 88),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3328⟩,⟨⟨(R (R Z906 u17 17) u20 20),Z5450,(R (R Z906 u17 17) u20 20),(R (R Z906 u17 17) u20 20)⟩,⟨Z1871,(R Z6882 u64 64),Z1871,Z1871⟩,⟨Z2750,Z7806,Z2750,Z2750⟩,Z3642⟩,⟨⟨Z1191,Z5710,Z1191,Z1191⟩,⟨(R Z2133 u97 97),(R (R Z7203 u24 24) u88 88),(R Z2133 u97 97),(R Z2133 u97 97)⟩,(R Z2892 u88 88),Z3885⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4755 u14 14) u78 78),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1196 u88 88),Z5721,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u44 Z2151 44),(R (R Z7230 u24 24) u88 88),(R u44 Z2151 44),(R u44 Z2151 44)⟩,(R u113 Z2928 113)⟩,⟨⟨(R u76 Z182 76),(R (R Z5069 u14 14) u78 78),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u29 Z1477 29),(R Z6166 u64 64),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2328 109),(R (R Z7510 u24 24) u88 88),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R u44 Z3060 44)⟩,⟨⟨(R Z483 u12 12),(R (R Z5163 u14 14) u78 78),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1749,(R Z6626 u64 64),Z1749,Z1749⟩,⟨(R u113 Z2557 113),(R Z7688 u92 92),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3351⟩,⟨⟨(R u84 Z923 84),Z5460,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R (R Z1920 u97 97) u103 103),Z6895,(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,⟨Z2764,(R Z7817 u64 64),Z2764,Z2764⟩,Z3663⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4813,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1307,(R (R Z5766 u39 39) u103 103),Z1307,Z1307⟩,⟨(R u44 Z2198 44),Z7269,(R u44 Z2198 44),(R u44 Z2198 44)⟩,Z2973⟩,⟨⟨Z263,(R (R Z5105 u14 14) u78 78),Z263,Z263⟩,⟨(R u93 Z1499 93),Z6284,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u63 (R u45 Z2385 45) 63),Z7589,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,(R (R Z3104 u92 92) u108 108)⟩,⟨⟨(R u76 Z543 76),(R (R Z5190 u14 14) u78 78),(R u76 Z543 76),(R u76 Z543 76)⟩,⟨Z1799,Z6759,Z1799,Z1799⟩,⟨(R u113 Z2604 113),(R Z7720 u92 92),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3462⟩,⟨⟨(R Z988 u81 81),(R (R Z5559 u39 39) u103 103),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1965,Z7013,Z1965,Z1965⟩,Z2783,Z3764⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4845,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1359 u92 92),(R (R Z5829 u39 39) u103 103),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u44 Z2243 44),(R (R Z7339 u24 24) u88 88),(R u44 Z2243 44),(R u44 Z2243 44)⟩,Z2993⟩,⟨⟨Z314,(R (R Z5124 u14 14) u78 78),Z314,Z314⟩,⟨(R u29 Z1555 29),(R (R Z6456 u24 24) u88 88),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R Z2482 u108 108),(R (R (R (R Z7642 u24 24) u64 64) u88 88) u92 92),(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3207⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z5251,(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨Z1828,(R (R (R Z6828 u24 24) u64 64) u88 88),Z1828,Z1828⟩,⟨Z2659,Z7746,Z2659,Z2659⟩,Z3528⟩,⟨⟨(R u93 Z1076 93),Z5614,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2045,Z7099,Z2045,Z2045⟩,(R (R Z2837 u103 103) u127 127),Z3825⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4876 u39 39) u103 103),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1406,Z5996,Z1406,Z1406⟩,⟨(R u45 Z2303 45),(R Z7369 u64 64),(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3029⟩,⟨⟨Z360,(R (R Z5144 u14 14) u78 78),Z360,Z360⟩,⟨(R (R Z1628 u24 24) u64 64),(R (R (R Z6490 u24 24) u64 64) u88 88),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u49 Z2525 49),(R (R Z7662 u24 24) u88 88),(R u49 Z2525 49),(R u49 Z2525 49)⟩,(R Z3312 u127 127)⟩,⟨⟨(R u80 (R u76 Z808 76) 80),Z5296,(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,⟨Z1854,Z6858,Z1854,Z1854⟩,⟨(R u49 Z2682 49),Z7783,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3615⟩,⟨⟨(R Z1142 u88 88),Z5660,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R Z2078 u103 103),Z7129,(R Z2078 u103 103),(R Z2078 u103 103)⟩,Z2872,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4759 u14 14) u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1200,Z5735,Z1200,Z1200⟩,⟨Z2171,(R (R Z7235 u24 24) u88 88),Z2171,Z2171⟩,Z2942⟩,⟨⟨(R u84 (R u76 Z187 76) 84),(R (R Z5089 u14 14) u78 78),(R u84 (R u76 Z187 76) 84),(R u84 (R u76 Z187 76) 84)⟩,⟨(R u93 Z1486 93),(R Z6192 u92 92),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2332 45),Z7537,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3067⟩,⟨⟨(R u76 Z499 76),(R (R (R (R Z5168 u14 14) u39 39) u78 78) u103 103),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1755,(R Z6712 u64 64),Z1755,Z1755⟩,⟨(R u49 Z2576 49),(R Z7697 u92 92),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3359⟩,⟨⟨Z928,Z5471,Z928,Z928⟩,⟨Z1943,(R (R Z6973 u24 24) u88 88),Z1943,Z1943⟩,⟨Z2771,Z7840,Z2771,Z2771⟩,Z3726⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4822,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1327,(R (R Z5792 u39 39) u103 103),Z1327,Z1327⟩,⟨Z2230,(R Z7291 u64 64),Z2230,Z2230⟩,Z2979⟩,⟨⟨Z285,(R (R Z5109 u14 14) u78 78),Z285,Z285⟩,⟨(R u29 Z1504 29),Z6366,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u63 (R u45 Z2398 45) 63),Z7606,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,Z3158⟩,⟨⟨(R u76 Z547 76),Z5222,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R (R Z1814 u97 97) u103 103),Z6801,(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨(R u113 Z2614 113),(R Z7730 u92 92),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3488⟩,⟨⟨(R u84 Z1031 84),Z5568,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1969,(R Z7030 u64 64),Z1969,Z1969⟩,Z2787,Z3773⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4851 u39 39) u103 103),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1369,Z5844,Z1369,Z1369⟩,⟨(R u44 Z2248 44),(R Z7344 u92 92),(R u44 Z2248 44),(R u44 Z2248 44)⟩,Z2997⟩,⟨⟨Z332,(R (R Z5129 u14 14) u78 78),Z332,Z332⟩,⟨(R u63 (R u29 Z1566 29) 63),(R (R Z6464 u24 24) u88 88),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u49 Z2499 49),(R (R Z7647 u24 24) u88 88),(R u49 Z2499 49),(R u49 Z2499 49)⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z5261,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u44 Z1832 44),(R (R Z6838 u64 64) u92 92),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u84 Z2663 84),(R Z7758 u64 64),(R u84 Z2663 84),(R u84 Z2663 84)⟩,Z3540⟩,⟨⟨(R u93 Z1088 93),Z5623,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z2049,(R (R (R Z7107 u24 24) u88 88) u92 92),Z2049,Z2049⟩,Z2841,Z3830⟩⟩,⟨⟨⟨Z141,Z4886,Z141,Z141⟩,⟨(R Z1410 u92 92),Z6020,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u109 Z2315 109),Z7383,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3041⟩,⟨⟨(R u80 Z381 80),(R (R (R (R Z5149 u14 14) u39 39) u78 78) u103 103),(R u80 Z381 80),(R u80 Z381 80)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R Z6516 u92 92),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2530 49),(R (R (R Z7666 u24 24) u64 64) u88 88),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3317⟩,⟨⟨(R u80 (R u76 Z821 76) 80),Z5432,(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨Z1863,(R Z6862 u64 64),Z1863,Z1863⟩,⟨(R u113 Z2719 113),(R Z7790 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3619⟩,⟨⟨Z1146,Z5669,Z1146,Z1146⟩,⟨Z2082,Z7139,Z2082,Z2082⟩,Z2880,Z3877⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R Z4764 u14 14) u78 78),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R u29 Z1261 29),Z5741,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R Z2183 u108 108),Z7248,(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z2958⟩,⟨⟨(R u65 Z221 65),(R (R Z5093 u14 14) u78 78),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1490 93),Z6228,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2357 109),(R (R Z7568 u24 24) u88 88),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3080⟩,⟨⟨(R Z510 u78 78),(R (R Z5175 u14 14) u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R Z1761 u97 97),Z6723,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u49 Z2586 49),(R Z7706 u92 92),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3390⟩,⟨⟨(R (R Z960 u17 17) u20 20),Z5521,(R (R Z960 u17 17) u20 20),(R (R Z960 u17 17) u20 20)⟩,⟨Z1954,(R (R Z6991 u64 64) u92 92),Z1954,Z1954⟩,Z2775,Z3735⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4829,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1343,Z5799,Z1343,Z1343⟩,⟨Z2234,(R (R Z7320 u24 24) u88 88),Z2234,Z2234⟩,Z2985⟩,⟨⟨(R Z294 u78 78),(R (R Z5113 u14 14) u78 78),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u93 Z1527 93),(R Z6398 u64 64),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R (R Z2433 u103 103) u127 127),(R Z7622 u64 64),(R (R Z2433 u103 103) u127 127),(R (R Z2433 u103 103) u127 127)⟩,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨Z554,Z5231,Z554,Z554⟩,⟨Z1819,(R (R (R Z6818 u24 24) u88 88) u92 92),Z1819,Z1819⟩,⟨Z2626,Z7735,Z2626,Z2626⟩,Z3496⟩,⟨⟨(R (R u84 Z1039 84) u92 92),(R (R Z5600 u39 39) u103 103),(R (R u84 Z1039 84) u92 92),(R (R u84 Z1039 84) u92 92)⟩,⟨Z1974,Z7045,Z1974,Z1974⟩,(R u63 Z2802 63),Z3794⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4859,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1381,Z5866,Z1381,Z1381⟩,⟨(R u44 Z2256 44),Z7353,(R u44 Z2256 44),(R u44 Z2256 44)⟩,(R u63 Z3006 63)⟩,⟨⟨(R Z348 u103 103),(R (R Z5134 u14 14) u78 78),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨(R u93 Z1580 93),(R (R Z6476 u24 24) u88 88),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2508 113),(R (R Z7652 u24 24) u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3303⟩,⟨⟨(R Z745 u16 16),(R (R Z5277 u39 39) u103 103),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u44 Z1836 44),Z6843,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨Z2668,(R Z7767 u64 64),Z2668,Z2668⟩,Z3582⟩,⟨⟨(R Z1116 u24 24),Z5635,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z2067,(R (R Z7112 u24 24) u88 88),Z2067,Z2067⟩,(R (R Z2862 u24 24) u64 64),Z3847⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R (R Z5059 u14 14) u78 78),(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z1417,(R (R Z6054 u24 24) u88 88),Z1417,Z1417⟩,⟨(R u109 Z2319 109),(R Z7500 u64 64),(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R Z3048 u127 127)⟩,⟨⟨(R Z402 u88 88),(R (R Z5153 u14 14) u78 78),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1712,Z6546,Z1712,Z1712⟩,⟨(R u113 Z2549 113),(R (R (R Z7677 u24 24) u64 64) u88 88),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3324⟩,⟨⟨Z900,Z5443,Z900,Z900⟩,⟨(R Z1868 u108 108),Z6875,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2743,Z7803,Z2743,Z2743⟩,Z3637⟩,⟨⟨(R Z1169 u24 24),Z5695,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u109 Z2121 109),(R Z7151 u64 64),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R Z2889 u88 88),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4772,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u93 Z1292 93),Z5758,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2188 u108 108),Z7257,(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z2964⟩,⟨⟨(R u65 Z233 65),(R (R Z5099 u14 14) u78 78),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 Z1494 93),(R Z6252 u92 92),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2363 109),(R (R Z7574 u24 24) u88 88),(R u109 Z2363 109),(R u109 Z2363 109)⟩,(R Z3100 u92 92)⟩,⟨⟨(R Z536 u12 12),(R (R Z5181 u14 14) u78 78),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R (R Z1786 u33 33) u39 39),Z6740,(R (R Z1786 u33 33) u39 39),(R (R Z1786 u33 33) u39 39)⟩,⟨(R u49 Z2590 49),(R Z7710 u92 92),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3422⟩,⟨⟨(R u84 Z970 84),Z5542,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1961,Z7001,Z1961,Z1961⟩,Z2779,Z3759⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4836,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1354 u92 92),Z5812,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R Z2238 u108 108),(R (R Z7334 u24 24) u88 88),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z2989⟩,⟨⟨(R Z298 u78 78),(R (R (R (R Z5119 u14 14) u39 39) u78 78) u103 103),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u93 Z1533 93),(R Z6446 u64 64),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u80 Z2471 80),(R (R (R Z7635 u24 24) u88 88) u92 92),(R u80 Z2471 80),(R u80 Z2471 80)⟩,Z3199⟩,⟨⟨Z558,Z5240,Z558,Z558⟩,⟨(R u44 Z1823 44),(R (R Z6823 u24 24) u88 88),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R Z2651 u20 20),Z7742,(R Z2651 u20 20),(R Z2651 u20 20)⟩,Z3503⟩,⟨⟨(R u29 Z1044 29),Z5610,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z2041,(R (R Z7095 u24 24) u88 88),Z2041,Z2041⟩,Z2820,Z3813⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4865,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1400,(R (R Z5984 u24 24) u88 88),Z1400,Z1400⟩,⟨(R u44 (R Z2266 u12 12) 44),(R Z7361 u64 64),(R u44 (R Z2266 u12 12) 44),(R u44 (R Z2266 u12 12) 44)⟩,(R u63 Z3017 63)⟩,⟨⟨(R Z352 u103 103),(R (R Z5139 u14 14) u78 78),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u93 Z1593 93),(R (R Z6484 u24 24) u88 88),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),(R (R Z7657 u24 24) u88 88),(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,Z3307⟩,⟨⟨(R u80 Z757 80),(R (R Z5289 u39 39) u103 103),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨Z1847,Z6850,Z1847,Z1847⟩,⟨(R u84 Z2672 84),Z7772,(R u84 Z2672 84),(R u84 Z2672 84)⟩,Z3591⟩,⟨⟨Z1128,Z5650,Z1128,Z1128⟩,⟨Z2072,(R Z7119 u92 92),Z2072,Z2072⟩,Z2867,Z3855⟩⟩,⟨⟨⟨(R u84 (R u76 Z175 76) 84),(R (R Z5064 u14 14) u78 78),(R u84 (R u76 Z175 76) 84),(R u84 (R u76 Z175 76) 84)⟩,⟨(R (R Z1438 u12 12) u20 20),Z6118,(R (R Z1438 u12 12) u20 20),(R (R Z1438 u12 12) u20 20)⟩,⟨(R u109 Z2323 109),(R (R Z7504 u24 24) u88 88),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3052⟩,⟨⟨(R u65 Z447 65),(R (R Z5158 u14 14) u78 78),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1734 u33 33),Z6592,(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R u113 Z2553 113),(R (R Z7683 u24 24) u88 88),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3335⟩,⟨⟨(R (R Z907 u17 17) u20 20),Z5454,(R (R Z907 u17 17) u20 20),(R (R Z907 u17 17) u20 20)⟩,⟨(R (R Z1894 u33 33) u39 39),(R Z6883 u64 64),(R (R Z1894 u33 33) u39 39),(R (R Z1894 u33 33) u39 39)⟩,⟨Z2754,(R Z7807 u64 64),Z2754,Z2754⟩,Z3644⟩,⟨⟨Z1192,Z5711,Z1192,Z1192⟩,⟨Z2136,(R (R Z7215 u24 24) u88 88),Z2136,Z2136⟩,Z2893,Z3886⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28278 ok28278)
