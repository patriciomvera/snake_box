import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s24896 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 774708756306296856) (lf 57349) (lf 57349)) (node (lf 1269907) (lf 139648178307096) (lf 1269907) (lf 1269907)) (node (lf 581699) (lf 10403020812) (lf 581699) (lf 581699)) (node (lf 893029) (lf 1062931982679998486) (lf 893029) (lf 893029))) (node (node (lf 1122313) (lf 116559171977256) (lf 1122313) (lf 1122313)) (node (lf 3825541159) (lf 10603528222) (lf 3825541159) (lf 3825541159)) (node (lf 1712209) (lf 936833944711200790) (lf 1712209) (lf 1712209)) (node (lf 17249001705) (lf 8560036937906308562980) (lf 17249001705) (lf 17249001705))) (node (node (lf 96216999387271) (lf 15033720928) (lf 96216999387271) (lf 96216999387271)) (node (lf 3691421747) (lf 17046683688) (lf 3691421747) (lf 3691421747)) (node (lf 1827037) (lf 1130534359494672422) (lf 1827037) (lf 1827037)) (lf 3277079)) (node (node (lf 6641530511650192507012) (lf 7822230214356251344912) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1515703) (lf 9371900851529957670964) (lf 1515703) (lf 1515703)) (node (lf 1990885) (lf 81372987424776) (lf 1990885) (lf 1990885)) (lf 3490139))) (node (node (node (lf 1204359) (lf 963853888912908312) (lf 1204359) (lf 1204359)) (node (lf 10551960982613777399830) (lf 900805692213231644) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8412670170696942895236) (lf 1130534357749841932) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1144045712696983726) (lf 129753513033766) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 110511187370117) (lf 819750800632234030) (lf 110511187370117) (lf 110511187370117)) (node (lf 1400875) (lf 8264925058224903012382) (lf 1400875) (lf 1400875)) (node (lf 64327403610181) (lf 573467) (lf 64327403610181) (lf 64327403610181)) (node (lf 208914457788476) (lf 8781587019075087368230) (lf 208914457788476) (lf 208914457788476))) (node (node (lf 5435957263) (lf 684626310882066448) (lf 5435957263) (lf 5435957263)) (node (lf 93091568025198314593337364) (lf 8264961094718503436332) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6510321749) (lf 1130537659237564472) (lf 6510321749) (lf 6510321749)) (lf 3326245)) (node (node (lf 100615582834835) (lf 702645107438092312) (lf 100615582834835) (lf 100615582834835)) (node (lf 1564827) (lf 123158724870216) (lf 1564827) (lf 1564827)) (node (lf 7047258181) (lf 8707601867903835865096) (lf 7047258181) (lf 7047258181)) (lf 3309929))) (node (node (node (lf 4630618117) (lf 13087506460) (lf 4630618117) (lf 4630618117)) (node (lf 1400995) (lf 95667980976156) (lf 1400995) (lf 1400995)) (node (lf 57729259986953) (lf 137998239465486) (lf 57729259986953) (lf 57729259986953)) (node (lf 7852679253) (lf 134153572876356) (lf 7852679253) (lf 7852679253))) (node (node (lf 1155085) (lf 954862082686738484) (lf 1155085) (lf 1155085)) (node (lf 130303739076749) (lf 117658348077086) (lf 130303739076749) (lf 130303739076749)) (node (lf 9003002017000365523092) (lf 16510050422) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17249067233) (lf 140753326932056) (lf 17249067233) (lf 17249067233))) (node (node (lf 82814444134824463330082835) (lf 711647908646338576) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 65424767508519) (lf 8264952088618760306734) (lf 65424767508519) (lf 65424767508519)) (node (lf 8523603999) (lf 114359611818054) (lf 8523603999) (lf 8523603999)) (lf 3391803)) (node (node (lf 7896026202252887867526) (lf 810731499300388888) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1548469) (lf 698136016694919176) (lf 1548469) (lf 1548469)) (node (lf 16443547813) (lf 1153051256375050252) (lf 16443547813) (lf 16443547813)) (lf 3506557))) (node (node (node (lf 1006706695) (lf 10603749406) (lf 1006706695) (lf 1006706695)) (node (lf 30239724199943) (lf 8265042150715703230492) (lf 30239724199943) (lf 30239724199943)) (node (lf 127557309112516) (lf 936833944576983060) (lf 127557309112516) (lf 127557309112516)) (node (lf 69826975031351) (lf 15838576728) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 702640716170477700) (lf 1144021519950659638) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 131404458746023) (lf 1008901980485435432) (lf 131404458746023) (lf 131404458746023)) (node (lf 1108007568553951382) (lf 1107975678689460260) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3547567)) (node (node (lf 83418980840614172431630340) (lf 1143993478645350416) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 135801968320663) (lf 8265096203806836424750) (lf 135801968320663) (lf 135801968320663)) (node (lf 1585320401323098192) (lf 127553751547992) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3342663)) (node (node (lf 10330573028832560988168) (lf 6715398552731947221016) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 2089151) (lf 85221278679048) (lf 2089151) (lf 2089151)) (node (lf 16040911015) (lf 135249863294996) (lf 16040911015) (lf 16040911015)) (lf 9664225296)))) (node (node (node (node (lf 90119) (lf 819744752580083736) (lf 90119) (lf 90119)) (node (lf 10478164998020038606868) (lf 9371954879332323426328) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1663171) (lf 828747552983023628) (lf 1663171) (lf 1663171)) (node (lf 130307833233580) (lf 101166076067876) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 40134926082057) (lf 783720896249823267) (lf 40134926082057) (lf 40134926082057)) (node (lf 57728185999399) (lf 1144001175226744862) (lf 57728185999399) (lf 57728185999399)) (node (lf 14027399313) (lf 1071941933532561430) (lf 14027399313) (lf 14027399313)) (node (lf 17248985273) (lf 8707691955289546227748) (lf 17248985273) (lf 17248985273))) (node (node (lf 11745239183) (lf 17046683715) (lf 11745239183) (lf 11745239183)) (node (lf 12282388627) (lf 1144037459110920232) (lf 12282388627) (lf 12282388627)) (node (lf 1810587) (lf 140748629696550) (lf 1810587) (lf 1810587)) (lf 3440925)) (node (node (lf 7822230220957683957892) (lf 7822239221555506102288) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12416622745) (lf 7822320307239519846454) (lf 12416622745) (lf 12416622745)) (node (lf 1990887) (lf 90169080578056) (lf 1990887) (lf 1990887)) (lf 3408225))) (node (node (node (lf 1335435) (lf 1144021517937393688) (lf 1335435) (lf 1335435)) (node (lf 122608365592727) (lf 1008892084880736284) (lf 122608365592727) (lf 122608365592727)) (node (lf 12027736542807803314182) (lf 698140415144149006) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 909393) (lf 114361557975096) (lf 909393) (lf 909393))) (node (node (lf 900803497552822404) (lf 963865988708352046) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 11611234443) (lf 7896017198347805163550) (lf 11611234443) (lf 11611234443)) (node (lf 102762974726248130400632900) (lf 16846028880) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1720444884563640382) (lf 1153049059096592422) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 5435957257) (lf 83572547584016) (lf 5435957257) (lf 5435957257)) (node (lf 134702591025301) (lf 8265042159511796252716) (lf 134702591025301) (lf 134702591025301)) (node (lf 6241820701) (lf 138001863196740) (lf 6241820701) (lf 6241820701)) (lf 3309863)) (node (node (lf 118208171548823) (lf 6715317487938654404632) (lf 118208171548823) (lf 118208171548823)) (node (lf 2056371) (lf 9371900862525073948744) (lf 2056371) (lf 2056371)) (node (lf 7315693605) (lf 1153012773199069192) (lf 7315693605) (lf 7315693605)) (lf 3309941))) (node (node (node (lf 9463472261) (lf 1008913529384468508) (lf 9463472261) (lf 9463472261)) (node (lf 88253503491431971867082756) (lf 9371729701549977747484) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 57730333745221) (lf 1130485979774369812) (lf 57730333745221) (lf 57730333745221)) (node (lf 13724904574675183108148) (lf 720966) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 24740957921293) (lf 1144021519816441908) (lf 24740957921293) (lf 24740957921293)) (node (lf 1062952877763674252) (lf 9371900839435329765406) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 48934106488855) (lf 747687708499165220) (lf 48934106488855) (lf 48934106488855)) (lf 3195139)) (node (node (lf 7748434236364146507923) (lf 7822131135164449013776) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93694038668630720082395158) (lf 7822239238048180518958) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 15101321375) (lf 127553751547974) (lf 15101321375) (lf 15101321375)) (lf 3547567)) (node (node (lf 13745439023113) (lf 963853888912687128) (lf 13745439023113) (lf 13745439023113)) (node (lf 12685058205) (lf 10402988040) (lf 12685058205) (lf 12685058205)) (node (lf 7047274567) (lf 17181032462) (lf 7047274567) (lf 7047274567)) (lf 3408255))) (node (node (node (lf 1543626759) (lf 963877533244899358) (lf 1543626759) (lf 1543626759)) (node (lf 100617059360903) (lf 123155772080156) (lf 100617059360903) (lf 100617059360903)) (node (lf 127557309112456) (lf 1071941933398343700) (lf 127557309112456) (lf 127557309112456)) (node (lf 16577880279) (lf 2097240) (lf 16577880279) (lf 16577880279))) (node (node (lf 774704907479523460) (lf 954873083104755784) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 1071952929991475342) (lf 954862082686615592) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 53332287348809) (lf 882796796832153638) (lf 53332287348809) (lf 53332287348809)) (lf 3260681)) (node (node (lf 99516339626131) (lf 94567664025616) (lf 99516339626131) (lf 99516339626131)) (node (lf 9076626847213796245654) (lf 8264961099116549947444) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 140752589668572) (lf 17181139032) (lf 140752589668572) (lf 140752589668572)) (lf 3375445)) (node (node (lf 101715094446217) (lf 8264925054926368129048) (lf 101715094446217) (lf 101715094446217)) (node (lf 12819226783) (lf 1130533257969762312) (lf 12819226783) (lf 12819226783)) (node (lf 13282128667113555558440) (lf 101165136543766) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 954870333050617872)))) (node (node (node (node (lf 548883) (lf 900803493190197272) (lf 548883) (lf 548883)) (node (lf 121506572181645) (lf 7379409283991684235292) (lf 121506572181645) (lf 121506572181645)) (node (lf 11953940559313576148996) (lf 137998105100300) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1957999) (lf 129753378816036) (lf 1957999) (lf 1957999))) (node (node (lf 79791760605869319544422404) (lf 819749701120606252) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 7046766629) (lf 8264916051025648255006) (lf 7046766629) (lf 7046766629)) (node (lf 5839167571) (lf 11007123492) (lf 5839167571) (lf 5839167571)) (node (lf 135256306679992) (lf 1153049058962374692) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 11745222791) (lf 1008922877850550356) (lf 11745222791) (lf 11745222791)) (node (lf 31339638579237) (lf 8264925065921484406828) (lf 31339638579237) (lf 31339638579237)) (node (lf 1826971) (lf 101165472202808) (lf 1826971) (lf 1826971)) (lf 3408159)) (node (node (lf 47830836387863) (lf 9371846788543219826704) (lf 47830836387863) (lf 47830836387863)) (node (lf 11584834534455200006170) (lf 123157516910646) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1925315) (lf 9127378952) (lf 1925315) (lf 1925315)) (lf 3539297))) (node (node (node (lf 7158066364012550996100) (lf 774708756574732316) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 999903581552459918) (lf 7379472334386467536924) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 48933166964805) (lf 738675560569667598) (lf 48933166964805) (lf 48933166964805)) (node (lf 860241) (lf 130854232637496) (lf 860241) (lf 860241))) (node (node (lf 1006739467) (lf 1144021519413788718) (lf 1006739467) (lf 1006739467)) (node (lf 1417261) (lf 100066161770526) (lf 1417261) (lf 1417261)) (node (lf 117112149942421) (lf 15570526312) (lf 117112149942421) (lf 117112149942421)) (node (lf 141304358953199) (lf 1153051259327840312) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 114908697043081) (lf 6346382602065745772560) (lf 114908697043081) (lf 114908697043081)) (node (lf 9002857885867424759972) (lf 139649520484396) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14832803997) (lf 138001863344196) (lf 14832803997) (lf 14832803997)) (lf 3424565)) (node (node (lf 100615985488019) (lf 9371648634557661675544) (lf 100615985488019) (lf 100615985488019)) (node (lf 9224227824150015983770) (lf 123159530176596) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 15906709733) (lf 8707908112678497615880) (lf 15906709733) (lf 15906709733)) (lf 3309943))) (node (node (node (lf 10000375941) (lf 783715955963707422) (lf 10000375941) (lf 10000375941)) (node (lf 125906229502117) (lf 8264952078723155656732) (lf 125906229502117) (lf 125906229502117)) (node (lf 48933703852041) (lf 747682760227078164) (lf 48933703852041) (lf 48933703852041)) (node (lf 16443547829) (lf 13959364688) (lf 16443547829) (lf 16443547829))) (node (node (lf 86321394720907) (lf 954863187500105782) (lf 86321394720907) (lf 86321394720907)) (node (lf 7449468971) (lf 11543085096) (lf 7449468971) (lf 7449468971)) (node (lf 103366625961301253300994070) (lf 90170355925028) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 3285391)) (node (node (lf 46731190509587) (lf 783705503087001616) (lf 46731190509587) (lf 46731190509587)) (node (lf 93696104730989123407757334) (lf 7896107279136445759534) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 2089183) (lf 138004682096710) (lf 2089183) (lf 2089183)) (lf 3260741)) (node (node (lf 48929945346057) (lf 6641602569237720039448) (lf 48929945346057) (lf 48929945346057)) (node (lf 4228309023) (lf 1130494775062216712) (lf 4228309023) (lf 4228309023)) (node (lf 7449927719) (lf 6789077440436839301140) (lf 7449927719) (lf 7449927719)) (lf 1597475))) (node (node (node (lf 4764917767) (lf 107213926793256) (lf 4764917767) (lf 4764917767)) (node (lf 1035927981531652258) (lf 9371900838335818137628) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1663115) (lf 738675561106538518) (lf 1663115) (lf 1663115)) (node (lf 17114783927) (lf 135255768875116) (lf 17114783927) (lf 17114783927))) (node (node (lf 25840603766799) (lf 1008916280780783688) (lf 25840603766799) (lf 25840603766799)) (node (lf 385069) (lf 1144014369366392872) (lf 385069) (lf 385069)) (node (lf 53332287234073) (lf 936839992360697894) (lf 53332287234073) (lf 53332287234073)) (lf 3244301)) (node (node (lf 99516339658901) (lf 6641611572038928285712) (lf 99516339658901) (lf 99516339658901)) (node (lf 31339772813353) (lf 8265042163909842763828) (lf 31339772813353) (lf 31339772813353)) (node (lf 843877) (lf 1130537662458789992) (lf 843877) (lf 843877)) (lf 3408215)) (node (node (lf 828746454143238280) (lf 8264952076524132401176) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12752224440) (lf 1130537656016338952) (lf 12752224440) (lf 12752224440)) (node (lf 7449976939) (lf 127553416003606) (lf 7449976939) (lf 7449976939)) (lf 1143993478645309456)))) (node (node (node (node (lf 1204357) (lf 13087473688) (lf 1204357) (lf 1204357)) (node (lf 990895282651873420) (lf 8264852999531353325596) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 125907571875973) (lf 1044920335097200652) (lf 125907571875973) (lf 125907571875973)) (node (lf 16040943791) (lf 101166210285606) (lf 16040943791) (lf 16040943791))) (node (node (lf 110510650499207) (lf 13087637548) (lf 110510650499207) (lf 110510650499207)) (node (lf 3825541129) (lf 7379481342685233922078) (lf 3825541129) (lf 3825541129)) (node (lf 14430134419) (lf 12349300792) (lf 14430134419) (lf 14430134419)) (node (lf 2056435) (lf 8560118003799113007142) (lf 2056435) (lf 2056435))) (node (node (lf 9346855575561) (lf 1144031961552699459) (lf 9346855575561) (lf 9346855575561)) (node (lf 64325255864341) (lf 8264952087519248678956) (lf 64325255864341) (lf 64325255864341)) (node (lf 2056395) (lf 1044936279022436408) (lf 2056395) (lf 2056395)) (lf 3178789)) (node (node (lf 47832447049751) (lf 139647641436176) (lf 47832447049751) (lf 47832447049751)) (node (lf 1548443) (lf 8265105215404137693238) (lf 1548443) (lf 1548443)) (node (lf 8929278100447367282850) (lf 129751499767816) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3309923))) (node (node (node (lf 2483101701) (lf 819744752848519196) (lf 2483101701) (lf 2483101701)) (node (lf 352291) (lf 8264916049926136627228) (lf 352291) (lf 352291)) (node (lf 57729796874311) (lf 1130511268139532302) (lf 57729796874311) (lf 57729796874311)) (node (lf 16577880275) (lf 13153910852) (lf 16577880275) (lf 16577880275))) (node (node (lf 13624254603) (lf 12080930868) (lf 13624254603) (lf 13624254603)) (node (lf 7315234853) (lf 7822320294045380313118) (lf 7315234853) (lf 7315234853)) (node (lf 1098999269653364932) (lf 15973179502) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 9445881521099733975230) (lf 8707908152260916215888) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 114358941237384) (lf 7379400270195359711248) (lf 114358941237384) (lf 114358941237384)) (node (lf 9002857885867424645268) (lf 9371954890327439704108) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 8523620447) (lf 1071964473856475204) (lf 8523620447) (lf 8523620447)) (lf 3424567)) (node (node (lf 118209782210711) (lf 86871619387416) (lf 118209782210711) (lf 118209782210711)) (node (lf 499765) (lf 139653010145376) (lf 499765) (lf 499765)) (node (lf 16443613413) (lf 114358605185036) (lf 16443613413) (lf 16443613413)) (lf 3375485))) (node (node (node (lf 13221666949) (lf 819741998096760862) (lf 13221666949) (lf 13221666949)) (node (lf 1026919682161262724) (lf 9371765730346996776988) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 128107132035269) (lf 882790749048438804) (lf 128107132035269) (lf 128107132035269)) (node (lf 69826975260759) (lf 134154378182736) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 95117487743109) (lf 1008906378532012067) (lf 95117487743109) (lf 95117487743109)) (node (lf 25841409253391) (lf 900815587817930792) (lf 25841409253391) (lf 25841409253391)) (node (lf 122060220809366) (lf 1062939682415673380) (lf 122060220809366) (lf 122060220809366)) (lf 3350935)) (node (node (lf 46732801155093) (lf 9664004112) (lf 46732801155093) (lf 46732801155093)) (node (lf 135802102669479) (lf 117659421818926) (lf 135802102669479) (lf 135802102669479)) (node (lf 12986944728738600517712) (lf 114359611883600) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3211591)) (node (node (lf 48932092846101) (lf 7895981166252251250712) (lf 48932092846101) (lf 48932092846101)) (node (lf 8523341855) (lf 1130511267736879112) (lf 8523341855) (lf 8523341855)) (node (lf 16040927463) (lf 114359142055956) (lf 16040927463) (lf 16040927463)) (lf 89619861667856))) (node (node (node (lf 11208302727) (lf 100066497314856) (lf 11208302727) (lf 11208302727)) (node (lf 2751782949) (lf 774706000279437342) (lf 2751782949) (lf 2751782949)) (node (lf 130855844003982) (lf 1130504671606538262) (lf 130855844003982) (lf 130855844003982)) (node (lf 9372058511608756486326) (lf 135256305746036) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 9961448974183116652550) (lf 14227767363) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 3020234769) (lf 1008916274136809512) (lf 3020234769) (lf 3020234769)) (node (lf 761939) (lf 1130531060959739942) (lf 761939) (lf 761939)) (lf 3358995)) (node (node (lf 117110136316053) (lf 7822203192758487072784) (lf 117110136316053) (lf 117110136316053)) (node (lf 11511025036863824265240) (lf 123157382692916) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 942147) (lf 1130538762373087342) (lf 942147) (lf 942147)) (lf 3277145)) (node (node (lf 253979) (lf 7822320290746845429784) (lf 253979) (lf 253979)) (node (lf 17181425848) (lf 140754333794312) (lf 17181425848) (lf 17181425848)) (node (lf 16040943819) (lf 17181098006) (lf 16040943819) (lf 16040943819)) (lf 702645109250031640))))) (node (node (node (node (node (lf 90117) (lf 878297595049787416) (lf 90117) (lf 90117)) (node (lf 1269899) (lf 7896161310237346398232) (lf 1269899) (lf 1269899)) (node (lf 614467) (lf 738675560435449868) (lf 614467) (lf 614467)) (node (lf 892973) (lf 8707908120375079010326) (lf 892973) (lf 892973))) (node (node (lf 22541666230281) (lf 123151745089571) (lf 22541666230281) (lf 22541666230281)) (node (lf 2751782921) (lf 954849988058611742) (lf 2751782921) (lf 2751782921)) (node (lf 6510223433) (lf 137998776336406) (lf 6510223433) (lf 6510223433)) (node (lf 17249001657) (lf 8707610890496253411364) (lf 17249001657) (lf 17249001657))) (node (node (lf 9731956871) (lf 15033172035) (lf 9731956871) (lf 9731956871)) (node (lf 12282405043) (lf 963886874261880872) (lf 12282405043) (lf 12282405043)) (node (lf 1810643) (lf 1098969578946330662) (lf 1810643) (lf 1810643)) (lf 3424537)) (node (node (lf 7822122132367603810436) (lf 8264952072126085890064) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12416639129) (lf 9371909858729212428340) (lf 12416639129) (lf 12416639129)) (node (lf 1876163) (lf 666607517547266056) (lf 1876163) (lf 1876163)) (lf 3539291))) (node (node (node (lf 1335431) (lf 963877532842246168) (lf 1335431) (lf 1335431)) (node (lf 10551960982613777399822) (lf 10469310492) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1026937276495052932) (lf 1098963530625744908) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7449976913) (lf 130853024677926) (lf 7449976913) (lf 7449976913))) (node (node (lf 110511187435657) (lf 878301994572759086) (lf 110511187435657) (lf 110511187435657)) (node (lf 3154485291) (lf 7379508364282998194206) (lf 3154485291) (lf 3154485291)) (node (lf 48933972254741) (lf 1269830) (lf 48933972254741) (lf 48933972254741)) (node (lf 1711431637323710524) (lf 1062940778773020710) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 1140957193) (lf 6420151563962208682000) (lf 1140957193) (lf 1140957193)) (node (lf 93091568025196665124454420) (lf 9371765739143089799212) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 794717) (lf 1130538758749208632) (lf 794717) (lf 794717)) (lf 3162407)) (node (node (lf 118207768879251) (lf 6346382606463792283672) (lf 118207768879251) (lf 118207768879251)) (node (lf 2056383) (lf 139651399532616) (lf 2056383) (lf 2056383)) (node (lf 7047258149) (lf 1153011673687425032) (lf 7047258149) (lf 7047258149)) (lf 3285391))) (node (node (node (lf 2483200005) (lf 954852741669879836) (lf 2483200005) (lf 2483200005)) (node (lf 1466531) (lf 7822203199355556839452) (lf 1466531) (lf 1466531)) (node (lf 48933703852101) (lf 1044920335231418382) (lf 48933703852101) (lf 48933703852101)) (node (lf 7852679221) (lf 135253084520516) (lf 7852679221) (lf 7852679221))) (node (node (lf 15944059559947) (lf 963877534721294388) (lf 15944059559947) (lf 15944059559947)) (node (lf 846771849111306380) (lf 123155906297886) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1098999269653250196) (lf 16846340214) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 2105569) (lf 140753863868504) (lf 2105569) (lf 2105569))) (node (node (lf 10134659219) (lf 6420178585559972954128) (lf 10134659219) (lf 10134659219)) (node (lf 65424767508503) (lf 9371756733043346669614) (lf 65424767508503) (lf 65424767508503)) (node (lf 15101321431) (lf 138002668585030) (lf 15101321431) (lf 15101321431)) (lf 3506491)) (node (node (lf 7896026205551489900678) (lf 900803493189976088) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1548461) (lf 698139315229851656) (lf 1548461) (lf 1548461)) (node (lf 15369543845) (lf 114358739402766) (lf 15369543845) (lf 15369543845)) (lf 3539325))) (node (node (node (lf 1543577607) (lf 13087522846) (lf 1543577607) (lf 1543577607)) (node (lf 56628540203047) (lf 9371846795140289593372) (lf 56628540203047) (lf 56628540203047)) (node (lf 114362699776136) (lf 85222083985428) (lf 114362699776136) (lf 114362699776136)) (node (lf 65427854778423) (lf 15972810840) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 774698310208405636) (lf 13422362659) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 131403384938639) (lf 1144009971319816232) (lf 131403384938639) (lf 131403384938639)) (node (lf 53332287348821) (lf 140748495478820) (lf 53332287348821) (lf 53332287348821)) (lf 3178761)) (node (node (lf 86321931657363) (lf 6420241635954756255760) (lf 86321931657363) (lf 86321931657363)) (node (lf 7010591510958326464662) (lf 8265105211006091182126) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 141302345490641) (lf 138004279394392) (lf 141302345490641) (lf 141302345490641)) (lf 3375433)) (node (node (lf 84122774184073) (lf 7379481339386699038744) (lf 84122774184073) (lf 84122774184073)) (node (lf 12819292335) (lf 137997836812296) (lf 12819292335) (lf 12819292335)) (node (lf 16577781927) (lf 17181081620) (lf 16577781927) (lf 16577781927)) (lf 13087408144)))) (node (node (node (node (lf 155655) (lf 819738699561877528) (lf 155655) (lf 155655)) (node (lf 10478164998020038606860) (lf 711654505716105244) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1728707) (lf 882790748511567884) (lf 1728707) (lf 1728707)) (node (lf 15906717868) (lf 114360215797796) (lf 15906717868) (lf 15906717868))) (node (node (lf 79790579942186610048679940) (lf 783720904101576748) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 57727112241161) (lf 7379472335485979164702) (lf 57727112241161) (lf 57727112241161)) (node (lf 15101206673) (lf 1098963531296833558) (lf 15101206673) (lf 15101206673)) (node (lf 16443580601) (lf 1153022670682914852) (lf 16443580601) (lf 16443580601))) (node (node (lf 10671480971) (lf 17047249022) (lf 10671480971) (lf 10671480971)) (node (lf 16308953267) (lf 6641611587432091074604) (lf 16308953267) (lf 16308953267)) (node (lf 1827027) (lf 140754334040102) (lf 1827027) (lf 1827027)) (lf 3490077)) (node (node (lf 7822230220957885309060) (lf 8264961079325340647440) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1515673) (lf 7896107283534492270646) (lf 1515673) (lf 1515673)) (node (lf 1892547) (lf 91268592222216) (lf 1892547) (lf 1892547)) (lf 3440993))) (node (node (node (lf 1597579) (lf 878288799225069596) (lf 1597579) (lf 1597579)) (node (lf 855771350710796430) (lf 1144000075715117084) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 98531217821732469624815622) (lf 1130485979371716622) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7315726417) (lf 12348751928) (lf 7315726417) (lf 7315726417))) (node (node (lf 900803498022609030) (lf 963877534318641198) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 15772000427) (lf 8264952079822667284510) (lf 15772000427) (lf 15772000427)) (node (lf 102762089264516544363790356) (lf 720923) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1720444884563509310) (lf 1153051258119880742) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 79724190736521) (lf 7822104113566684741648) (lf 79724190736521) (lf 79724190736521)) (node (lf 134702859460757) (lf 116559775957036) (lf 134702859460757) (lf 134702859460757)) (node (lf 761885) (lf 936856485035114564) (lf 761885) (lf 761885)) (lf 3326247)) (node (node (lf 100615582834823) (lf 7379400274593406222360) (lf 100615582834823) (lf 100615582834823)) (node (lf 1400987) (lf 8265105225299742343240) (lf 1400987) (lf 1400987)) (node (lf 7852564549) (lf 7231952413996934955016) (lf 7852564549) (lf 7852564549)) (lf 3211639))) (node (node (node (lf 10000343173) (lf 1144003926019784732) (lf 10000343173) (lf 10000343173)) (node (lf 88255274378863047984037892) (lf 7379508363183486566428) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 48933166948361) (lf 10403086356) (lf 48933166948361) (lf 48933166948361)) (node (lf 16443662549) (lf 15570108486) (lf 16443662549) (lf 16443662549))) (node (node (lf 24740957888517) (lf 900819985864613942) (lf 24740957888517) (lf 24740957888517)) (node (lf 8707709974640019669132) (lf 8265105202209998159902) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 65426915254295) (lf 828752501791981604) (lf 65426915254295) (lf 65426915254295)) (lf 3219847)) (node (node (lf 1220629) (lf 8264852992934283558928) (lf 1220629) (lf 1220629)) (node (lf 93696104730989123407855654) (lf 7896026214343152943150) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1827031) (lf 138004279394374) (lf 1827031) (lf 1827031)) (lf 3178821)) (node (node (lf 31337759301653) (lf 1008889885857480728) (lf 31337759301653) (lf 31337759301653)) (node (lf 12684992669) (lf 16845438984) (lf 12684992669) (lf 12684992669)) (node (lf 7047274535) (lf 7674593210272011567118) (lf 7047274535) (lf 7047274535)) (lf 3441023))) (node (node (node (lf 2617368583) (lf 1144001175226966046) (lf 2617368583) (lf 2617368583)) (node (lf 127005875364007) (lf 139648446742556) (lf 127005875364007) (lf 127005875364007)) (node (lf 1044949476249731208) (lf 1130537656821645332) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 16577880247) (lf 129757942218856) (lf 16577880247) (lf 16577880247))) (node (node (lf 1171471) (lf 954873077803057219) (lf 1171471) (lf 1171471)) (node (lf 1071961176664260750) (lf 1008905279020367912) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 53332287348761) (lf 1130511269750145062) (lf 53332287348761) (lf 53332287348761)) (lf 3293449)) (node (node (lf 117108525670547) (lf 7822194185559232315408) (lf 117108525670547) (lf 117108525670547)) (node (lf 9076653869361651826838) (lf 109963242962996) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1153045214564942032) (lf 1130533264412213352) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3424597)) (node (node (lf 828746454143238280) (lf 9371729699350954491928) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 17114325167) (lf 1071941932593037320) (lf 17114325167) (lf 17114325167)) (node (lf 15638257865) (lf 10066903062) (lf 15638257865) (lf 15638257865)) (lf 963859940119330832)))) (node (node (node (node (lf 77978150488493595035746308) (lf 10200834072) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 846763051944411276) (lf 86871887822876) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 97926681115941660810297348) (lf 936833944040112140) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 8523735147) (lf 134151425392676) (lf 8523735147) (lf 8523735147))) (node (node (lf 79791760605869320014209030) (lf 11543085091) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 31338833158153) (lf 9371720695450234617886) (lf 31338833158153) (lf 31338833158153)) (node (lf 14430150867) (lf 16845668388) (lf 14430150867) (lf 14430150867)) (node (lf 140753999036600) (lf 1153051257985663012) (lf 140753999036600) (lf 140753999036600))) (node (node (lf 11745353871) (lf 1144030862041055299) (lf 11745353871) (lf 11745353871)) (node (lf 64324987412501) (lf 9371729710346070769708) (lf 64324987412501) (lf 64324987412501)) (node (lf 1728715) (lf 138001057890360) (lf 1728715) (lf 1728715)) (lf 3440927)) (node (node (lf 47832447000599) (lf 116557896908816) (lf 47832447000599) (lf 47832447000599)) (node (lf 1564861) (lf 139650191573046) (lf 1564861) (lf 1564861)) (node (lf 1925283) (lf 114358336749576) (lf 1925283) (lf 1925283)) (lf 3162467))) (node (node (node (lf 1089541) (lf 878296495806578716) (lf 1089541) (lf 1089541)) (node (lf 8191210140077751713934) (lf 94568469331996) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 57729259987013) (lf 747682759824424974) (lf 57729259987013) (lf 57729259987013)) (node (lf 7986913395) (lf 134152767569976) (lf 7986913395) (lf 7986913395))) (node (node (lf 5033287691) (lf 819754099167117364) (lf 5033287691) (lf 5033287691)) (node (lf 3020251149) (lf 7822239229252087496734) (lf 3020251149) (lf 3020251149)) (node (lf 134705007206597) (lf 16846225512) (lf 134705007206597) (lf 134705007206597)) (node (lf 141304358953151) (lf 1153052358839484472) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 79724123619464) (lf 6420169578360718196752) (lf 79724123619464) (lf 79724123619464)) (node (lf 9002857885867424759956) (lf 9371900847131911159852) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 123160135106716) (lf 1044942876092203076) (lf 123160135106716) (lf 123160135106716)) (lf 3506485)) (node (node (lf 118208171532435) (lf 711652306692849688) (lf 118208171532435) (lf 118208171532435)) (node (lf 1548349) (lf 139652204838996) (lf 1548349) (lf 1548349)) (node (lf 16443580645) (lf 1153049057083326472) (lf 16443580645) (lf 16443580645)) (lf 3449251))) (node (node (node (lf 11074117765) (lf 878297595452440606) (lf 11074117765) (lf 11074117765)) (node (lf 810742502000967812) (lf 9371756723147742019612) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 57729796874249) (lf 1130494775867523092) (lf 57729796874249) (lf 57729796874249)) (node (lf 16443416757) (lf 127557308317776) (lf 16443416757) (lf 16443416757))) (node (node (lf 95117487743115) (lf 954863182198366262) (lf 95117487743115) (lf 95117487743115)) (node (lf 3154436111) (lf 963864884028997672) (lf 3154436111) (lf 3154436111)) (node (lf 103367511432038939215151126) (lf 137999715713060) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3293443)) (node (node (lf 15944596496389) (lf 810727101253877776) (lf 15944596496389) (lf 15944596496389)) (node (lf 93696104730988573316399126) (lf 8265042160611307880494) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1826975) (lf 134150821412934) (lf 1826975) (lf 1826975)) (lf 3293509)) (node (node (lf 48932092846103) (lf 6715389545532692463640) (lf 48932092846103) (lf 48932092846103)) (node (lf 8523341879) (lf 828747552714588168) (lf 8523341879) (lf 8523341879)) (node (lf 7986798663) (lf 675621313871790100) (lf 7986798663) (lf 7986798663)) (lf 734170311808974864))) (node (node (node (lf 4765048839) (lf 95668450738216) (lf 4765048839) (lf 4765048839)) (node (lf 1035923583015338118) (lf 8265105201110486532124) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 16040730767) (lf 747682760361295894) (lf 16040730767) (lf 16040730767)) (node (lf 16577781975) (lf 17181802604) (lf 16577781975) (lf 16577781975))) (node (node (lf 25840603750411) (lf 1144024264971190339) (lf 25840603750411) (lf 25840603750411)) (node (lf 3154452497) (lf 13422362664) (lf 3154452497) (lf 3154452497)) (node (lf 12691792317210438565960) (lf 91269867700262) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 3162383)) (node (node (lf 117108525703317) (lf 6715398548333900709904) (lf 117108525703317) (lf 117108525703317)) (node (lf 31339772813337) (lf 9371846808334429126708) (lf 31339772813337) (lf 31339772813337)) (node (lf 942181) (lf 1130538761970434152) (lf 942181) (lf 942181)) (lf 3424599)) (node (node (lf 101165338640520) (lf 100065759117336) (lf 101165338640520) (lf 101165338640520)) (node (lf 140750240579768) (lf 1107970729612066824) (lf 140750240579768) (lf 140750240579768)) (node (lf 16040960235) (lf 129752439291926) (lf 16040960235) (lf 16040960235)) (lf 1144003925214478352)))) (node (node (node (node (lf 1335429) (lf 954852741401444376) (lf 1335429) (lf 1335429)) (node (lf 1302559) (lf 9371657643955939688476) (lf 1302559) (lf 1302559)) (node (lf 1026937276696404162) (lf 1130531059214909452) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 17114718439) (lf 114360350015526) (lf 17114718439) (lf 17114718439))) (node (node (lf 110511187370119) (lf 1008900885470511148) (lf 110511187370119) (lf 110511187370119)) (node (lf 7046897705) (lf 95668115193886) (lf 7046897705) (lf 7046897705)) (node (lf 8929188018558074372242) (lf 16845832248) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 2056427) (lf 8707691956389057855526) (lf 2056427) (lf 2056427))) (node (node (lf 1140973581) (lf 1144031966183538774) (lf 1140973581) (lf 1140973581)) (node (lf 64324987297813) (lf 9371756731943835041836) (lf 64324987297813) (lf 64324987297813)) (node (lf 1663131) (lf 1130531062167699512) (lf 1663131) (lf 1663131)) (lf 3195173)) (node (node (lf 84023517546404981246148614) (lf 8265096187314162008080) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 2056381) (lf 9371909859828724056118) (lf 2056381) (lf 2056381)) (node (lf 1876069) (lf 134149546344456) (lf 1876069) (lf 1876069)) (lf 3178857))) (node (node (node (lf 4630585349) (lf 900805692213452828) (lf 4630585349) (lf 4630585349)) (node (lf 417827) (lf 9371720694350722990108) (lf 417827) (lf 417827)) (node (lf 44535120453641) (lf 85221681184782) (lf 44535120453641) (lf 44535120453641)) (node (lf 16309182643) (lf 114362363281476) (lf 16309182643) (lf 16309182643))) (node (node (lf 11476787339) (lf 12080144436) (lf 11476787339) (lf 11476787339)) (node (lf 7315234829) (lf 7896107270340352737310) (lf 7315234829) (lf 7315234829)) (node (lf 990909030104334484) (lf 16846274670) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 9445881521099197104318) (lf 8781695128555888640080) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 114358941221000) (lf 85771570872336) (lf 114358941221000) (lf 114358941221000)) (node (lf 1499191) (lf 6715425586424339398702) (lf 1499191) (lf 1499191)) (node (lf 6510338079) (lf 1098986071620747332) (lf 6510338079) (lf 6510338079)) (lf 3178809)) (node (node (lf 6715326495144419672198) (lf 8264852997332330070040) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 4094009373) (lf 9371909876321398472788) (lf 4094009373) (lf 4094009373)) (node (lf 15906676933) (lf 9395961868) (lf 15906676933) (lf 15906676933)) (lf 3391869))) (node (node (node (lf 13221798021) (lf 878301993499017246) (lf 13221798021) (lf 13221798021)) (node (lf 8412526040113556504708) (lf 109961632350236) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 114912455598217) (lf 1130511268542185492) (lf 114912455598217) (lf 114912455598217)) (node (lf 69826975260727) (lf 135253889826896) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 95118293082253) (lf 1008906378532118582) (lf 95118293082253) (lf 95118293082253)) (node (lf 61026049777679) (lf 11677319208) (lf 61026049777679) (lf 61026049777679)) (node (lf 1108007568553951382) (lf 1071946881670430756) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3416479)) (node (node (lf 29139004465157) (lf 954842291477217296) (lf 29139004465157) (lf 29139004465157)) (node (lf 135802102669463) (lf 123156980039726) (lf 135802102669463) (lf 135802102669463)) (node (lf 1585320401457348696) (lf 138002668650576) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3227975)) (node (node (lf 48932092846089) (lf 8264916047727113371672) (lf 48932092846089) (lf 48932092846089)) (node (lf 1564855) (lf 85221278531592) (lf 1564855) (lf 1564855)) (node (lf 16577798375) (lf 9932832788) (lf 16577798375) (lf 16577798375)) (lf 810737552788455440))) (node (node (node (lf 10134610055) (lf 109964249595944) (lf 10134610055) (lf 10134610055)) (node (lf 31338833174565) (lf 783713199668396062) (lf 31338833174565) (lf 31338833174565)) (node (lf 1071978771065159822) (lf 1130511268676403222) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 17249001717) (lf 17181868148) (lf 17249001717) (lf 17249001717))) (node (node (lf 87420906365067) (lf 14228676692) (lf 87420906365067) (lf 87420906365067)) (node (lf 368681) (lf 1144024264971190312) (lf 368681) (lf 368681)) (node (lf 778323) (lf 1062940781927301158) (lf 778323) (lf 778323)) (lf 3277077)) (node (node (lf 99516339626117) (lf 8264925050528321617936) (lf 99516339626117) (lf 99516339626117)) (node (lf 12416639157) (lf 139650057355316) (lf 12416639157) (lf 12416639157)) (node (lf 106994141370981130044981282) (lf 76974940848136) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3293529)) (node (node (lf 221203) (lf 116558433779736) (lf 221203) (lf 221203)) (node (lf 17181409464) (lf 698136016963354636) (lf 17181409464) (lf 17181409464)) (node (lf 9224444023324234301610) (lf 1153012774138593302) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 711652308504789016))))) (node (node (node (node (node (lf 155653) (lf 810737553325326360) (lf 155653) (lf 155653)) (node (lf 1286173) (lf 8265105198911463276568) (lf 1286173) (lf 1286173)) (node (lf 680003) (lf 747682759690207244) (lf 680003) (lf 680003)) (node (lf 15906717924) (lf 1153051257046138902) (lf 15906717924) (lf 15906717924))) (node (node (lf 40133852274697) (lf 123158389325864) (lf 40133852274697) (lf 40133852274697)) (node (lf 7046766631) (lf 963857187447570462) (lf 7046766631) (lf 7046766631)) (node (lf 6510223377) (lf 1044920335768289302) (lf 6510223377) (lf 6510223377)) (node (lf 16577798329) (lf 1153012775078117412) (lf 16577798329) (lf 16577798329))) (node (node (lf 96217938927759) (lf 15033983072) (lf 96217938927759) (lf 96217938927759)) (node (lf 12148170899) (lf 1008922871206674472) (lf 12148170899) (lf 12148170899)) (node (lf 1810635) (lf 1130537658029604902) (lf 1810635) (lf 1810635)) (lf 3375389)) (node (node (lf 7822230220957885309074) (lf 9371756716550672252944) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12416622745) (lf 9371954894725486215220) (lf 12416622745) (lf 12416622745)) (node (lf 1876131) (lf 6789077433839769534472) (lf 1876131) (lf 1876131)) (lf 3318163))) (node (node (node (lf 1597575) (lf 1008913529116033048) (lf 1597575) (lf 1597575)) (node (lf 86441664369572064459407374) (lf 954848888546983964) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12027736550504451858498) (lf 1107970729880502284) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 909421) (lf 135251071254566) (lf 909421) (lf 909421))) (node (node (lf 684626317392527492) (lf 11677491246) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 90068884478223274941366282) (lf 98966650126366) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 64327403610133) (lf 2056262) (lf 64327403610133) (lf 64327403610133)) (node (lf 2089087) (lf 1071947978161979430) (lf 2089087) (lf 2089087))) (node (node (lf 44531361882121) (lf 6641512492847125954576) (lf 44531361882121) (lf 44531361882121)) (node (lf 101716973625493) (lf 109962706092076) (lf 101716973625493) (lf 101716973625493)) (node (lf 6510321693) (lf 140754334187576) (lf 6510321693) (lf 6510321693)) (lf 3211559)) (node (node (lf 87421443301511) (lf 6420169582758764707864) (lf 87421443301511) (lf 87421443301511)) (node (lf 1466539) (lf 7896161336625625464904) (lf 1466539) (lf 1466539)) (node (lf 7852630117) (lf 7231871349203642138632) (lf 7852630117) (lf 7852630117)) (lf 3178869))) (node (node (node (lf 4630683653) (lf 963859940924637212) (lf 4630683653) (lf 4630683653)) (node (lf 1351717) (lf 7895990175650529263644) (lf 1351717) (lf 1351717)) (node (lf 57729796874309) (lf 1071941932995690510) (lf 57729796874309) (lf 57729796874309)) (node (lf 7852564533) (lf 17181474884) (lf 7852564533) (lf 7852564533))) (node (node (lf 24740957888523) (lf 1008905279020367907) (lf 24740957888523) (lf 24740957888523)) (node (lf 1062952877763674276) (lf 139648580960286) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1761367) (lf 2097179) (lf 1761367) (lf 1761367)) (node (lf 3162371) (lf 8781713156148537688168) (lf 3162371) (lf 3162371))) (node (node (lf 12013707411) (lf 6641539514444890226704) (lf 12013707411) (lf 12013707411)) (node (lf 65424633258007) (lf 7379517380278345973806) (lf 65424633258007) (lf 65424633258007)) (node (lf 1843423) (lf 10402594886) (lf 1843423) (lf 1843423)) (lf 3522875)) (node (node (lf 7896026205551422750854) (lf 10200875032) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1548445) (lf 1130484879457419272) (lf 1548445) (lf 1548445)) (node (lf 1892455) (lf 9530179598) (lf 1892455) (lf 1892455)) (lf 3359103))) (node (node (node (lf 2617319431) (lf 954849988058832926) (lf 2617319431) (lf 2617319431)) (node (lf 88859811084653856798556166) (lf 116558702215196) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1044949476249731208) (lf 1044920335634071572) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 13798700558169410289718) (lf 16375513176) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 774704907479523466) (lf 13422362691) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 855780147877691534) (lf 900818886352863272) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 48934106603593) (lf 828753601303609382) (lf 48934106603593) (lf 48934106603593)) (lf 3211529)) (node (node (lf 99516071190675) (lf 6641602564839673528336) (lf 99516071190675) (lf 99516071190675)) (node (lf 9076653869361651925158) (lf 9371954891426951331886) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 141302345474257) (lf 130852286480472) (lf 141302345474257) (lf 141302345474257)) (lf 3244363)) (node (node (lf 101715094462613) (lf 95667712540696) (lf 101715094462613) (lf 101715094462613)) (node (lf 12819292319) (lf 1044920334828765192) (lf 12819292319) (lf 12819292319)) (node (lf 1908841) (lf 936830092259754004) (lf 1908841) (lf 1908841)) (lf 954842291477176336)))) (node (node (node (node (lf 548871) (lf 878301993096364056) (lf 548871) (lf 548871)) (node (lf 85837127663780156267462668) (lf 6641539521041959993372) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1613893) (lf 1130511268005314572) (lf 1613893) (lf 1613893)) (node (lf 130307833233580) (lf 11006574628) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 79791760533807327459983364) (lf 810742494416699427) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 3825541157) (lf 94568603549726) (lf 3825541157) (lf 3825541157)) (node (lf 123709085524113) (lf 1130537656955863062) (lf 123709085524113) (lf 123709085524113)) (node (lf 17248886969) (lf 1062939679261392932) (lf 17248886969) (lf 17248886969))) (node (node (lf 11745222795) (lf 963886874261880899) (lf 11745222795) (lf 11745222795)) (node (lf 8929043885775664726162) (lf 6715398563727063498796) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1827019) (lf 882806692436803640) (lf 1827019) (lf 1827019)) (lf 3522845)) (node (node (lf 1237015) (lf 9371765723749927010320) (lf 1237015) (lf 1237015)) (node (lf 516157) (lf 116560447045686) (lf 516157) (lf 516157)) (node (lf 1892515) (lf 101164197019656) (lf 1892515) (lf 1892515)) (lf 3490145))) (node (node (node (lf 1335443) (lf 89620666974236) (lf 1335443) (lf 1335443)) (node (lf 999886538786652302) (lf 6420241642551826022428) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1646665) (lf 10403037198) (lf 1646665) (lf 1646665)) (node (lf 893033) (lf 127555697705016) (lf 893033) (lf 893033))) (node (node (lf 900803498022609028) (lf 1008901984982138926) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 11745452171) (lf 9371756724247253647390) (lf 11745452171) (lf 11745452171)) (node (lf 102762974726248130400632852) (lf 1269848) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1720444884026638398) (lf 1062950674377670712) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 114908697059469) (lf 9371630615761105649680) (lf 114908697059469) (lf 114908697059469)) (node (lf 134702322458773) (lf 117659287601196) (lf 134702322458773) (lf 134702322458773)) (node (lf 15101305045) (lf 1130517868833275972) (lf 15101305045) (lf 15101305045)) (lf 3309867)) (node (node (lf 118207768879239) (lf 85772107743256) (lf 118207768879239) (lf 118207768879239)) (node (lf 2056363) (lf 9371954905720602493000) (lf 2056363) (lf 2056363)) (node (lf 7852564517) (lf 8707691939896383438856) (lf 7852564517) (lf 7852564517)) (lf 3252619))) (node (node (node (lf 11074084997) (lf 1144021518205829148) (lf 11074084997) (lf 11074084997)) (node (lf 88255274414891845003001860) (lf 7822230220953321111580) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 57729259970569) (lf 738675560972320788) (lf 57729259970569) (lf 57729259970569)) (node (lf 16443662517) (lf 16509747270) (lf 16443662517) (lf 16443662517))) (node (node (lf 80999653353768227677749252) (lf 900827140072210486) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1062952877763625100) (lf 9371909846634584522782) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 65426781003799) (lf 1130504672546062372) (lf 65426781003799) (lf 65426781003799)) (lf 3227907)) (node (node (lf 15944596496403) (lf 9371657637358869921808) (lf 15944596496403) (lf 15944596496403)) (node (lf 93696104730989123407855638) (lf 8264961095818015064110) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 17114587351) (lf 138004547862598) (lf 17114587351) (lf 17114587351)) (lf 3195205)) (node (node (lf 48929945346069) (lf 1143997876691861528) (lf 48929945346069) (lf 48929945346069)) (node (lf 1564735) (lf 738675560167014408) (lf 1564735) (lf 1564735)) (node (lf 7986864231) (lf 8781587005880947834894) (lf 7986864231) (lf 7986864231)) (lf 3506559))) (node (node (node (lf 4764852231) (lf 1144021518340046878) (lf 4764852231) (lf 4764852231)) (node (lf 127005338427527) (lf 7896161312436369653788) (lf 127005338427527) (lf 127005338427527)) (node (lf 1486246156182241290) (lf 1130538756333289492) (lf 1486246156182241290) (lf 1486246156182241290)) (node (lf 17114783975) (lf 135255500439656) (lf 17114783975) (lf 17114783975))) (node (node (lf 17043571204107) (lf 954873085252239432) (lf 17043571204107) (lf 17043571204107)) (node (lf 1071961176664227982) (lf 1144013269854748712) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 53332287332425) (lf 91269867552806) (lf 53332287332425) (lf 53332287332425)) (lf 3326217)) (node (node (lf 117110136283283) (lf 8264916043329066860560) (lf 117110136283283) (lf 117110136283283)) (node (lf 9076653868811560468630) (lf 7822320306140008218676) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 140752589668560) (lf 1071984265065775208) (lf 140752589668560) (lf 140752589668560)) (lf 3490133)) (node (node (lf 84122707067016) (lf 7379508360984463310872) (lf 84122707067016) (lf 84122707067016)) (node (lf 17114325151) (lf 1130534357481406472) (lf 17114325151) (lf 17114325151)) (node (lf 15638241481) (lf 114359276273686) (lf 15638241481) (lf 15638241481)) (lf 963877532305375248)))) (node (node (node (node (lf 1106053) (lf 10939990040) (lf 1106053) (lf 1106053)) (node (lf 990878240020267148) (lf 7822131141761518780444) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 125908377215173) (lf 85221547114508) (lf 125908377215173) (lf 125908377215173)) (node (lf 8523735087) (lf 135250937036836) (lf 8523735087) (lf 8523735087))) (node (node (lf 79791760605869320014209028) (lf 11544059948) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 57728185999397) (lf 6641611579735509680158) (lf 57728185999397) (lf 57728185999397)) (node (lf 14295916691) (lf 11141341222) (lf 14295916691) (lf 14295916691)) (node (lf 140753864818872) (lf 7231952430489609371686) (lf 140753864818872) (lf 140753864818872))) (node (node (lf 6420178585566483398790) (lf 1144030866671910996) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 31339638464533) (lf 98967589650476) (lf 31339638464533) (lf 31339638464533)) (node (lf 2056403) (lf 101165472350264) (lf 2056403) (lf 2056403)) (lf 3490079)) (node (node (lf 47830836371475) (lf 117657408552976) (lf 47830836371475) (lf 47830836371475)) (node (lf 1548467) (lf 7896161326730020814902) (lf 1548467) (lf 1548467)) (node (lf 1990851) (lf 9127526408) (lf 1990851) (lf 1990851)) (lf 3195235))) (node (node (node (lf 872488965) (lf 878297595318222876) (lf 872488965) (lf 872488965)) (node (lf 303139) (lf 7822194192156302082076) (lf 303139) (lf 303139)) (node (lf 40136939708425) (lf 828747553117241358) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577896691) (lf 135252279214136) (lf 16577896691) (lf 16577896691))) (node (node (lf 5033517067) (lf 900818892459933748) (lf 5033517067) (lf 5033517067)) (node (lf 24741897609229) (lf 8264961087021922041886) (lf 24741897609229) (lf 24741897609229)) (node (lf 121510330671253) (lf 15838961772) (lf 121510330671253) (lf 121510330671253)) (node (lf 9445881521099734106334) (lf 8707800059272789360708) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 936828446616682632) (lf 6641530507245635469328) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 9002839869819446395028) (lf 8265105209906579554348) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1826911) (lf 1130531062973005892) (lf 1826911) (lf 1826911)) (lf 3359031)) (node (node (lf 100615985488007) (lf 6420178589958019465240) (lf 100615985488007) (lf 100615985488007)) (node (lf 4094074925) (lf 123159664394326) (lf 4094074925) (lf 4094074925)) (node (lf 15638241477) (lf 78074720927756) (lf 15638241477) (lf 15638241477)) (lf 3187075))) (node (node (node (lf 13221601413) (lf 810737553727979550) (lf 13221601413) (lf 13221601413)) (node (lf 1026919682631049378) (lf 100066027552796) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 57730333745161) (lf 828747553519894548) (lf 57730333745161) (lf 57730333745161)) (node (lf 1103514964915290292) (lf 129756331606096) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 95118293049483) (lf 963870381587324982) (lf 95118293049483) (lf 95118293049483)) (node (lf 7449468967) (lf 1008900880973791272) (lf 7449468967) (lf 7449468967)) (node (lf 103367511432038389123694614) (lf 90170356072484) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 3318163)) (node (node (lf 29139004497941) (lf 819734300642836496) (lf 29139004497941) (lf 29139004497941)) (node (lf 101717107957927) (lf 9371846805035894243374) (lf 101717107957927) (lf 101717107957927)) (node (lf 17114587295) (lf 135250333057094) (lf 17114587295) (lf 17114587295)) (lf 3342661)) (node (node (lf 31337759285257) (lf 94568200896536) (lf 31337759285257) (lf 31337759285257)) (node (lf 4228243487) (lf 1130504670667014152) (lf 4228243487) (lf 4228243487)) (node (lf 7986798631) (lf 101165002326036) (lf 7986798631) (lf 7986798631)) (lf 734172510832263184))) (node (node (node (lf 9597689991) (lf 98966985670696) (lf 9597689991) (lf 9597689991)) (node (lf 1035927981061849222) (lf 9371909845535072895004) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 130856783577290) (lf 1130494776001740822) (lf 130856783577290) (lf 130856783577290)) (node (lf 16577781943) (lf 135255903092846) (lf 16577781943) (lf 16577781943))) (node (node (lf 25840603750407) (lf 1144024269602144328) (lf 25840603750407) (lf 25840603750407)) (node (lf 385065) (lf 954873077803057192) (lf 385065) (lf 385065)) (node (lf 12691760790363645214744) (lf 137999850078246) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3211535)) (node (node (lf 99516071190661) (lf 7379481334988652527632) (lf 99516071190661) (lf 99516071190661)) (node (lf 31339772715033) (lf 116560312827956) (lf 31339772715033) (lf 31339772715033)) (node (lf 827459) (lf 140754334580840) (lf 827459) (lf 827459)) (lf 3178841)) (node (node (lf 101165338624136) (lf 7896026202248525037592) (lf 101165338624136) (lf 101165338624136)) (node (lf 140750240579768) (lf 1130538755527983112) (lf 140750240579768) (lf 140750240579768)) (node (lf 15906726091) (lf 130851950936086) (lf 15906726091) (lf 15906726091)) (lf 1144021517400522768)))) (node (node (node (node (lf 1597573) (lf 954846689523949592) (lf 1597573) (lf 1597573)) (node (lf 10551816850382935736334) (lf 783712100156768284) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 954873085387358340) (lf 1062934733606715404) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 16040911023) (lf 11140792358) (lf 16040911023) (lf 16040911023))) (node (node (lf 84122371432581) (lf 1144008874291871788) (lf 84122371432581) (lf 84122371432581)) (node (lf 7046766601) (lf 7822203200455068467230) (lf 7046766601) (lf 7046766601)) (node (lf 1744981) (lf 13154607172) (lf 1744981) (lf 1744981)) (node (lf 208914994790460) (lf 1153022670817132582) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 1140973577) (lf 5756068777307456864272) (lf 1140973577) (lf 1140973577)) (node (lf 93089501971846011145191444) (lf 100067101294636) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 9224371956932425629850) (lf 1071957876786708536) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3227941)) (node (node (lf 84023517546408279781031942) (lf 9371900831738748370960) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1564851) (lf 9371954895824997842998) (lf 1564851) (lf 1564851)) (node (lf 7315726437) (lf 135249057988616) (lf 7315726437) (lf 7315726437)) (lf 3211625))) (node (node (node (lf 1409392645) (lf 900827138327379996) (lf 1409392645) (lf 1409392645)) (node (lf 1351843) (lf 6641611578635998052380) (lf 1351843) (lf 1351843)) (node (lf 57730333745223) (lf 137998239318030) (lf 57730333745223) (lf 57730333745223)) (node (lf 9224480056519836713138) (lf 13154058308) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 13624270987) (lf 13087703092) (lf 13624270987) (lf 13624270987)) (node (lf 59926403915789) (lf 8265042151815214858270) (lf 59926403915789) (lf 59926403915789)) (node (lf 1098999269653364884) (lf 16375832692) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 17249067233) (lf 8781713142954398154832) (lf 17249067233) (lf 17249067233))) (node (node (lf 1204243) (lf 7822122127965194256400) (lf 1204243) (lf 1204243)) (node (lf 31339772796967) (lf 98967723868206) (lf 31339772796967) (lf 31339772796967)) (node (lf 8523604055) (lf 1130537660042870852) (lf 8523604055) (lf 8523604055)) (lf 3277113)) (node (node (lf 7895918115861830975622) (lf 9371657641756916432920) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 499757) (lf 9371954913417183887446) (lf 499757) (lf 499757)) (node (lf 15906676901) (lf 135249326424076) (lf 15906676901) (lf 15906676901)) (lf 3416479))) (node (node (node (lf 7231862348606289805445) (lf 900806791725080606) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1368103) (lf 7822320292945868685340) (lf 1368103) (lf 1368103)) (node (lf 128106595131529) (lf 85222083837972) (lf 128106595131529) (lf 128106595131529)) (node (lf 65428660084791) (lf 17181573200) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 95118293049477) (lf 1144014371850010678) (lf 95118293049477) (lf 95118293049477)) (node (lf 96218744414351) (lf 954858784151683112) (lf 96218744414351) (lf 96218744414351)) (node (lf 135254360342678) (lf 1098968479434702884) (lf 135254360342678) (lf 135254360342678)) (lf 3449251)) (node (node (lf 46731190509573) (lf 963849490866176016) (lf 46731190509573) (lf 46731190509573)) (node (lf 100617327796375) (lf 139649654702126) (lf 100617327796375) (lf 100617327796375)) (node (lf 1585320401457348688) (lf 1044949473161969744) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3260743)) (node (node (lf 10330428896601853558792) (lf 9371720692151699734552) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1564847) (lf 137997836664840) (lf 1564847) (lf 1564847)) (node (lf 15638257831) (lf 129752305074196) (lf 15638257831) (lf 15638257831)) (lf 819744752043212816))) (node (node (node (lf 11208351879) (lf 1335336) (lf 11208351879) (lf 11208351879)) (node (lf 22542605918217) (lf 819741997224230942) (lf 22542605918217) (lf 22542605918217)) (node (lf 130856783577230) (lf 85222218055702) (lf 130856783577230) (lf 130856783577230)) (node (lf 16577896681) (lf 17181884534) (lf 16577896681) (lf 16577896681))) (node (node (lf 96216999387275) (lf 14362001475) (lf 96216999387275) (lf 96216999387275)) (node (lf 368657) (lf 14362001448) (lf 368657) (lf 368657)) (node (lf 679963) (lf 1130533259983028262) (lf 679963) (lf 679963)) (lf 3293461)) (node (node (lf 117108525670533) (lf 9371729694952907980816) (lf 117108525670533) (lf 117108525670533)) (node (lf 12416639157) (lf 7896161325630509187124) (lf 12416639157) (lf 12416639157)) (node (lf 1892581) (lf 78074452492296) (lf 1892581) (lf 1892581)) (lf 3359067)) (node (node (lf 1286299) (lf 117657945423896) (lf 1286299) (lf 1286299)) (node (lf 1597507) (lf 698139315498287116) (lf 1597507) (lf 1597507)) (node (lf 1941613) (lf 828744800714293270) (lf 1941613) (lf 1941613)) (lf 878288798956634136))))) (node (node (node (node (node (lf 548869) (lf 810731500307120152) (lf 548869) (lf 548869)) (node (lf 10478164980977407000588) (lf 9371909843336049639448) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1614019) (lf 1130494775330652172) (lf 1614019) (lf 1614019)) (node (lf 130307833233580) (lf 91270471270436) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 40134926016521) (lf 139651063988264) (lf 40134926016521) (lf 40134926016521)) (node (lf 31338833174537) (lf 1008893184392364062) (lf 31338833174537) (lf 31338833174537)) (node (lf 15101206729) (lf 1130531059885998102) (lf 15101206729) (lf 15101206729)) (node (lf 17248985321) (lf 8560118002699601379364) (lf 17248985321) (lf 17248985321))) (node (node (lf 10671497359) (lf 17046683683) (lf 10671497359) (lf 10671497359)) (node (lf 16308936883) (lf 1008923970718318632) (lf 16308936883) (lf 16308936883)) (node (lf 2056413) (lf 1130538757541249062) (lf 2056413) (lf 2056413)) (lf 3391773)) (node (node (lf 7822230218758660702340) (lf 100065222246416) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1515701) (lf 109963377180726) (lf 1515701) (lf 1515701)) (node (lf 1925351) (lf 675614716802023432) (lf 1925351) (lf 1925351)) (lf 3375457))) (node (node (node (lf 1204363) (lf 1143997876692082712) (lf 1204363) (lf 1204363)) (node (lf 122606218043535) (lf 963856087935942684) (lf 122606218043535) (lf 122606218043535)) (node (lf 12027664485213765386246) (lf 140747891376140) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 909417) (lf 17181229094) (lf 909417) (lf 909417))) (node (node (lf 900799099506311300) (lf 954858789453594670) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11745468587) (lf 7822230222052832739358) (lf 11745468587) (lf 11745468587)) (node (lf 64327135043605) (lf 13959913552) (lf 64327135043605) (lf 64327135043605)) (node (lf 1720444884563640414) (lf 8707908129171172032550) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 5435957261) (lf 6715299469142098378768) (lf 5435957261) (lf 5435957261)) (node (lf 134702591025317) (lf 7896107278036934131756) (lf 134702591025317) (lf 134702591025317)) (node (lf 761941) (lf 107762541969476) (lf 761941) (lf 761941)) (lf 3227943)) (node (node (lf 100615985504407) (lf 6641530511643681980440) (lf 100615985504407) (lf 100615985504407)) (node (lf 1466523) (lf 8265096218100487585864) (lf 1466523) (lf 1466523)) (node (lf 7315693637) (lf 8707610875103090622472) (lf 7315693637) (lf 7315693637)) (lf 3228021))) (node (node (node (lf 4630814725) (lf 1008895937198424092) (lf 4630814725) (lf 4630814725)) (node (lf 29140078370853) (lf 8264925057125391384604) (lf 29140078370853) (lf 29140078370853)) (node (lf 44535120437257) (lf 1130534357884059662) (lf 44535120437257) (lf 44535120437257)) (node (lf 7852433461) (lf 13959299142) (lf 7852433461) (lf 7852433461))) (node (node (lf 15944059559941) (lf 1008913530995081268) (lf 15944059559941) (lf 15944059559941)) (node (lf 1062944631225090188) (lf 7896161313535881281566) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 65426915254343) (lf 2097307) (lf 65426915254343) (lf 65426915254343)) (lf 3187075)) (node (node (lf 12013723795) (lf 86871082516496) (lf 12013723795) (lf 12013723795)) (node (lf 65424633159703) (lf 100067235512366) (lf 65424633159703) (lf 65424633159703)) (node (lf 17114603743) (lf 16845045830) (lf 17114603743) (lf 17114603743)) (lf 3350935)) (node (node (lf 1253401) (lf 954846689523728408) (lf 1253401) (lf 1253401)) (node (lf 12685058221) (lf 698140414741495816) (lf 12685058221) (lf 12685058221)) (node (lf 7986815079) (lf 135249460641806) (lf 7986815079) (lf 7986815079)) (lf 3383707))) (node (node (node (lf 4764803079) (lf 963857187447791646) (lf 4764803079) (lf 4764803079)) (node (lf 88859811120682653817520134) (lf 117658213859356) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 127556839309448) (lf 1130531059751780372) (lf 127556839309448) (lf 127556839309448)) (node (lf 17114783987) (lf 16509747288) (lf 17114783987) (lf 17114783987))) (node (node (lf 774704907278172292) (lf 13423370312) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1071961176664260774) (lf 12080021544) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 48934106603545) (lf 1130504672680280102) (lf 48934106603545) (lf 48934106603545)) (lf 3227913)) (node (node (lf 117108257235091) (lf 7379472327789397770256) (lf 117108257235091) (lf 117108257235091)) (node (lf 9076653869361651925142) (lf 100067638165556) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123709958095056) (lf 138004682096728) (lf 123709958095056) (lf 123709958095056)) (lf 3342667)) (node (node (lf 101715094462601) (lf 7895990173451506008088) (lf 101715094462601) (lf 101715094462601)) (node (lf 17114325175) (lf 1130531058946473992) (lf 17114325175) (lf 17114325175)) (node (lf 7047028777) (lf 91269531746326) (lf 7047028777) (lf 7047028777)) (lf 954842291477438480)))) (node (node (node (node (lf 548875) (lf 900809545872900120) (lf 548875) (lf 548875)) (node (lf 103914386137229) (lf 6715326497336932417564) (lf 103914386137229) (lf 103914386137229)) (node (lf 11953868501719538221060) (lf 85221546967052) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 15906668716) (lf 127554355527716) (lf 15906668716) (lf 15906668716))) (node (node (lf 79791760605864921497911300) (lf 810742501865848876) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 2751766537) (lf 7822194193255813709854) (lf 2751766537) (lf 2751766537)) (node (lf 123159329702032) (lf 1130538756467507222) (lf 123159329702032) (lf 123159329702032)) (node (lf 140753999134904) (lf 8707908128071660404772) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 10671480967) (lf 963886881576763476) (lf 10671480967) (lf 10671480967)) (node (lf 1482805) (lf 95669054717996) (lf 1482805) (lf 1482805)) (node (lf 2056415) (lf 1130511270958104632) (lf 2056415) (lf 2056415)) (lf 3359007)) (node (node (lf 30238650343447) (lf 109960827043856) (lf 30238650343447) (lf 30238650343447)) (node (lf 516147) (lf 117659958689846) (lf 516147) (lf 516147)) (node (lf 1990891) (lf 107761266884616) (lf 1990891) (lf 1990891)) (lf 3514795))) (node (node (node (lf 1597587) (lf 107212853018652) (lf 1597587) (lf 1597587)) (node (lf 999903581552459926) (lf 6641602571436743295004) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 44535120453701) (lf 16845488142) (lf 44535120453701) (lf 44535120453701)) (node (lf 893009) (lf 129754720993336) (lf 893009) (lf 893009))) (node (node (lf 1138699) (lf 1144009973803499566) (lf 1138699) (lf 1138699)) (node (lf 15772016811) (lf 7379517371482252951582) (lf 15772016811) (lf 15772016811)) (node (lf 134704470319301) (lf 2056280) (lf 134704470319301) (lf 134704470319301)) (node (lf 14093884494345342271550) (lf 8707908139066776682552) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 114908697059465) (lf 5829873768000938803216) (lf 114908697059465) (lf 114908697059465)) (node (lf 6936804533563976614036) (lf 123156845821996) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 15101304989) (lf 107762542116932) (lf 15101304989) (lf 15101304989)) (lf 3375413)) (node (node (lf 118209782161559) (lf 8264843990133075312664) (lf 118209782161559) (lf 118209782161559)) (node (lf 2056347) (lf 117661971955796) (lf 2056347) (lf 2056347)) (node (lf 6778560549) (lf 1153022668803866632) (lf 6778560549) (lf 6778560549)) (lf 3277175))) (node (node (node (lf 13221568645) (lf 774708756708950046) (lf 13221568645) (lf 13221568645)) (node (lf 99517413499013) (lf 7896017197248293535772) (lf 99517413499013) (lf 99517413499013)) (node (lf 57730333810761) (lf 1130493676355878932) (lf 57730333810761) (lf 57730333810761)) (node (lf 16443547861) (lf 2097222) (lf 16443547861) (lf 16443547861))) (node (node (lf 9887652990688889487364) (lf 12214362166) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1433647) (lf 9371954882630858309662) (lf 1433647) (lf 1433647)) (node (lf 103367511432038939215151174) (lf 882795697320525860) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3260675)) (node (node (lf 29139004465171) (lf 774698303698042896) (lf 29139004465171) (lf 29139004465171)) (node (lf 93696104703966975552176150) (lf 109962840309806) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 14967038111) (lf 130852286480454) (lf 14967038111) (lf 14967038111)) (lf 3227973)) (node (node (lf 31337759301641) (lf 6420241640352802766872) (lf 31337759301641) (lf 31337759301641)) (node (lf 4228309039) (lf 747682759421771784) (lf 4228309039) (lf 4228309039)) (node (lf 7449927751) (lf 82473304375316) (lf 7449927751) (lf 7449927751)) (lf 3539327))) (node (node (node (lf 2617434119) (lf 94568939094056) (lf 2617434119) (lf 2617434119)) (node (lf 819750800901554310) (lf 8265096193911231774748) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1925323) (lf 10403102742) (lf 1925323) (lf 1925323)) (node (lf 17114783959) (lf 17181769832) (lf 17114783959) (lf 17114783959))) (node (node (lf 17043571204103) (lf 963880284506996808) (lf 17043571204103) (lf 17043571204103)) (node (lf 3154485265) (lf 1008906378532012072) (lf 3154485265) (lf 3154485265)) (node (lf 53332287332377) (lf 137999849930790) (lf 53332287332377) (lf 53332287332377)) (lf 3178765)) (node (node (lf 86321931657349) (lf 9371720687753653223440) (lf 86321931657349) (lf 86321931657349)) (node (lf 1515577) (lf 7896107282434980642868) (lf 1515577) (lf 1515577)) (node (lf 140752589652176) (lf 1130534363923857512) (lf 140752589652176) (lf 140752589652176)) (lf 3359063)) (node (node (lf 101165338640532) (lf 98966247473176) (lf 101165338640532) (lf 101165338640532)) (node (lf 17248526521) (lf 1098963530357309448) (lf 17248526521) (lf 17248526521)) (node (lf 128108541542600) (lf 10067050518) (lf 128108541542600) (lf 128108541542600)) (lf 1008913528579162128)))) (node (node (node (node (lf 1138821) (lf 10201096216) (lf 1138821) (lf 1138821)) (node (lf 990895282651873428) (lf 7895918118056491204636) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 117111478853765) (lf 137998105247756) (lf 117111478853765) (lf 117111478853765)) (node (lf 17114718443) (lf 17181212708) (lf 17114718443) (lf 17114718443))) (node (node (lf 84122371432583) (lf 11543273516) (lf 84122371432583) (lf 84122371432583)) (node (lf 57727112224777) (lf 6715398556030482104350) (lf 57727112224777) (lf 57727112224777)) (node (lf 16309215443) (lf 16845684774) (lf 16309215443) (lf 16309215443)) (node (lf 2089211) (lf 7674674288259443916838) (lf 2089211) (lf 2089211))) (node (node (lf 1187857) (lf 1008923970718318659) (lf 1187857) (lf 1187857)) (node (lf 64325255864357) (lf 7822230229749414133804) (lf 64325255864357) (lf 64325255864357)) (node (lf 1728667) (lf 138001058037816) (lf 1728667) (lf 1728667)) (lf 3522847)) (node (node (lf 47830836371463) (lf 123154966773776) (lf 47830836371463) (lf 47830836371463)) (node (lf 1548459) (lf 9371900852629469298742) (lf 1548459) (lf 1548459)) (node (lf 1990819) (lf 127552476479496) (lf 1990819) (lf 1990819)) (lf 3228003))) (node (node (node (lf 1409359877) (lf 810737553593761820) (lf 1409359877) (lf 1409359877)) (node (lf 319523) (lf 7895981168451274506268) (lf 319523) (lf 319523)) (node (lf 48933703852103) (lf 882790748645785614) (lf 48933703852103) (lf 48933703852103)) (node (lf 16443662547) (lf 17181376568) (lf 16443662547) (lf 16443662547))) (node (node (lf 9597722763) (lf 900818886352986164) (lf 9597722763) (lf 9597722763)) (node (lf 3020201997) (lf 109961766567966) (lf 3020201997) (lf 3020201997)) (node (lf 134704470204565) (lf 16846258284) (lf 134704470204565) (lf 134704470204565)) (node (lf 9445881521099734106302) (lf 1062963868517138502) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 114358941237388) (lf 6715317483540607893520) (lf 114358941237388) (lf 114358941237388)) (node (lf 9002857884217955877012) (lf 9371909854331165917228) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6510338135) (lf 1130533261996294212) (lf 6510338135) (lf 6510338135)) (lf 3408183)) (node (node (lf 118208171532423) (lf 6641539518842936737816) (lf 118208171532423) (lf 118208171532423)) (node (lf 4094074909) (lf 139652339056726) (lf 4094074909) (lf 4094074909)) (node (lf 15638241445) (lf 90169349013516) (lf 15638241445) (lf 15638241445)) (lf 3219847))) (node (node (node (lf 11074183301) (lf 810734798842003486) (lf 11074183301) (lf 11074183301)) (node (lf 1026915284114751620) (lf 8264961085922410414108) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 99135164195684672269221896) (lf 1130504671472320532) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 2023543) (lf 130855843250256) (lf 2023543) (lf 2023543))) (node (node (lf 86321394720901) (lf 963877534855512118) (lf 86321394720901) (lf 86321394720901)) (node (lf 7449468943) (lf 810743593928343592) (lf 7449468943) (lf 7449468943)) (node (lf 135254830145746) (lf 1044925283906158628) (lf 135254830145746) (lf 135254830145746)) (lf 3326211)) (node (node (lf 46731190542357) (lf 900799095143464976) (lf 46731190542357) (lf 46731190542357)) (node (lf 101717107859607) (lf 116559910174766) (lf 101717107859607) (lf 101717107859607)) (node (lf 1843297) (lf 17181139014) (lf 1843297) (lf 1843297)) (lf 3162439)) (node (node (lf 48929945329673) (lf 7822194189957278826520) (lf 48929945329673) (lf 48929945329673)) (node (lf 8523341871) (lf 882790748243132424) (lf 8523341871) (lf 8523341871)) (node (lf 6912794663) (lf 107762072190996) (lf 6912794663) (lf 6912794663)) (lf 734173610343907344))) (node (node (node (lf 10134560903) (lf 100059182333987) (lf 10134560903) (lf 10134560903)) (node (lf 8486322024707295297670) (lf 9371954881531346681884) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 122059750981774) (lf 828747553654112278) (lf 122059750981774) (lf 122059750981774)) (node (lf 16577650871) (lf 17181818990) (lf 16577650871) (lf 16577650871))) (node (node (lf 81604190059559036492267526) (lf 14228414548) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 385041) (lf 963880277192015912) (lf 385041) (lf 385041)) (node (lf 778333) (lf 1044926383417786406) (lf 778333) (lf 778333)) (lf 3244303)) (node (node (lf 117108257235077) (lf 95667175669776) (lf 117108257235077) (lf 117108257235077)) (node (lf 31339638497305) (lf 117659824472116) (lf 31339638497305) (lf 31339638497305)) (node (lf 843811) (lf 1130534364192292972) (lf 843811) (lf 843811)) (lf 3211609)) (node (node (lf 237595) (lf 8264961083723387158552) (lf 237595) (lf 237595)) (node (lf 17181425852) (lf 140747891343368) (lf 17181425852) (lf 17181425852)) (node (lf 15906726059) (lf 135249997512726) (lf 15906726059) (lf 15906726059)) (lf 734172511369134104)))) (node (node (node (node (lf 1138823) (lf 954870333587488792) (lf 1138823) (lf 1138823)) (node (lf 10551960965571011592206) (lf 810733698323644444) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1026930679425286276) (lf 1071941932861472780) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 17114718383) (lf 127554489745446) (lf 17114718383) (lf 17114718383))) (node (node (lf 110510650499205) (lf 810743601377476654) (lf 110510650499205) (lf 110510650499205)) (node (lf 57728185999369) (lf 7895990176750040891422) (lf 57728185999369) (lf 57728185999369)) (node (lf 64327135158293) (lf 16845930564) (lf 64327135158293) (lf 64327135158293)) (node (lf 208914994659388) (lf 8707800042780114944038) (lf 208914994659388) (lf 208914994659388))) (node (node (lf 44531361898505) (lf 5829855753602429288464) (lf 44531361898505) (lf 44531361898505)) (node (lf 93091568025198314593337380) (lf 7822239236948668891180) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1810525) (lf 1130534360702631992) (lf 1810525) (lf 1810525)) (lf 3309861)) (node (node (lf 87421443301523) (lf 9371954874934276915216) (lf 87421443301523) (lf 87421443301523)) (node (lf 1564843) (lf 116561655005256) (lf 1564843) (lf 1564843)) (node (lf 7852597349) (lf 17180983304) (lf 7852597349) (lf 7852597349)) (lf 3260777))) (node (node (node (lf 2483134469) (lf 10469531676) (lf 2483134469) (lf 2483134469)) (node (lf 1368227) (lf 6715398554930970476572) (lf 1368227) (lf 1368227)) (node (lf 48933166964745) (lf 936833944174329870) (lf 48933166964745) (lf 48933166964745)) (node (lf 2007157) (lf 127556503011396) (lf 2007157) (lf 2007157))) (node (node (lf 7453250302387237781643) (lf 954862087988478004) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 130304812884133) (lf 116558836432926) (lf 130304812884133) (lf 130304812884133)) (node (lf 1098995421161226388) (lf 16846323828) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2105599) (lf 1099008059235991640) (lf 2105599) (lf 2105599))) (node (node (lf 1543675923) (lf 9371648630159615164432) (lf 1543675923) (lf 1543675923)) (node (lf 31339772698647) (lf 7896017207143898185774) (lf 31339772698647) (lf 31339772698647)) (node (lf 6376054815) (lf 1130538759554515012) (lf 6376054815) (lf 6376054815)) (lf 3359035)) (node (node (lf 7896026205551489900690) (lf 783709901133512728) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 499741) (lf 698134917183275016) (lf 499741) (lf 499741)) (node (lf 16443547845) (lf 17181016076) (lf 16443547845) (lf 16443547845)) (lf 3441021))) (node (node (node (lf 1105927) (lf 900827138461597726) (lf 1105927) (lf 1105927)) (node (lf 30239724216359) (lf 7896107269240841109532) (lf 30239724216359) (lf 30239724216359)) (node (lf 128107132035209) (lf 137998641971220) (lf 128107132035209) (lf 128107132035209)) (node (lf 69826975162455) (lf 15570108504) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 6346382602072256233604) (lf 1144014369366499382) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 131403384971431) (lf 963865983540641832) (lf 131403384971431) (lf 131403384971431)) (node (lf 135254830145686) (lf 1130537657895387172) (lf 135254830145686) (lf 135254830145686)) (lf 3514795)) (node (node (lf 46732801187861) (lf 1008885487810969616) (lf 46732801187861) (lf 46732801187861)) (node (lf 135801968418983) (lf 7896161322331974303790) (lf 135801968418983) (lf 135801968418983)) (node (lf 1585320401457315920) (lf 1098992668690514000) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3293511)) (node (node (lf 10330573028832560988180) (lf 6641611576436974796824) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1564831) (lf 936833943771676680) (lf 1564831) (lf 1564831)) (node (lf 16577847527) (lf 134150351650836) (lf 16577847527) (lf 16577847527)) (lf 9663963152))) (node (node (node (lf 11208417415) (lf 1597480) (lf 11208417415) (lf 11208417415)) (node (lf 57727112241189) (lf 900806791724859422) (lf 57727112241189) (lf 57727112241189)) (node (lf 130856783528078) (lf 137998776188950) (lf 130856783528078) (lf 130856783528078)) (node (lf 16577896633) (lf 6789149506826970382372) (lf 16577896633) (lf 16577896633))) (node (node (lf 9731956875) (lf 14362894422) (lf 9731956875) (lf 9731956875)) (node (lf 335889) (lf 15033172008) (lf 335889) (lf 335889)) (node (lf 12765570287955020955674) (lf 1071947981182058534) (lf 12765570287955020955674) (lf 12765570287955020955674)) (lf 3162391)) (node (node (lf 117110136348821) (lf 98965710602256) (lf 117110136348821) (lf 117110136348821)) (node (lf 12416639129) (lf 8265096207105371308084) (lf 12416639129) (lf 12416639129)) (node (lf 1925349) (lf 5534689829625983565832) (lf 1925349) (lf 1925349)) (lf 3391835)) (node (node (lf 1302683) (lf 123155503644696) (lf 1302683) (lf 1302683)) (node (lf 565315) (lf 698140415009931276) (lf 565315) (lf 565315)) (node (lf 893035) (lf 936831191771381782) (lf 893035) (lf 893035)) (lf 89620398538776))))))
set_option maxRecDepth 524288 in
private def p24896 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x128c02281608f6f08dc1418fd28f6316c4781477b8dda1d1c3b084278802109a2b9c3ff03b215ca3a6c1e30151130e02580a4897f12fc28184c28ae7128c02284f50eee1dec3db87850e9a1ec420985730cc93fee02580a89ff319dc26e4421880e10827fbc4291feb03e437b875a9fe7144c28684d68bab1d343db80730ba91bfe1cb82e483370114251813f0826066c3a587b50dfd3fc628984d69fdf101c02a841e9fa33f440484095846e02527f6c32903093fae2c5858d00613fa62e784289fcf06bc0f94fe580ce10a27f1c0671f9d3f862b88f728f2b1edc3ca857a9f1308fc13a45d58eb23e1204ac5d51f11024e049800101293f7e1ac82749e8707947a14fdd8bae3dca7edc7070e213dde7bb874c9fb300ec26f4fd7846e175c1334fd58bba1bf27e9c2d304c93f4637687470ec23e127e7c4010ba6131c2154fcd8f4217a22cec59d0bd13f2e2f48f6b0f353f2616a826489bf0ffc2d584a10825137626e850b09bd3f1e24984da9f8b128c2094edb880e3b6a7e1cfad00ce1e847e0c0910dd71e14375436b80ee02a21b4c369073a0daa7dfc04902563e4a7dec3e11de51c9e39386f78f5a1bda7ddc019002a06ea380c7a30e013ee62458f62867319bc33881be866b0ce41ca83349f6f07e429c83d90d563b2c1104fb58a96135a7d9c1730a6212f22b5c5450ad53c6e1f58f1a9f630124052801f01c5070e0e18dd503ae38aa0e1c1d503b6376a0dfc1c3004206fa36ac6710da93ebe7d78fb11c1e0a4c7164fb1852e0a7c7044faf9b2e363414a8d889bdf36046cd831b1b11373e11e805304a5183e3078ddb1c56072c6f7460f8c1e37540e98dce8c1f07640e68de88c17050c0c045678a5a159a2bfc60f0afe182a7d6c5c90bd1096e2e1825a9f5712c428e4fa9821600c27d3c14303793e962be857f0c413e8e361856c9f43143c23b4f9f8b763c0a7cec5cb00e617a4363c6c70f35092e11a803f057a092a7cdc0b702293e4e05b80e28f770e443dd87b882d705ac7c94f99847e09de2f182768f9f0f747ad456f8a02141423a4423880e14b4211456d8ade14042b647458f9e0e443a487449f2f0d347cac7cb0e731ecc39c4f938a62157a118c3e9046108660fe82189f2302dc0704f8f840607f40704f8d84820aa40184f8b8d6218827b9c0671ee53e261a082669f0f0f741f847578dc61b1e363875708513e162eb8429880210a27c1c40100e610aa7c0c39907560b0a7bfc23f0bc216627beced70dc53dee2f0807904e53de6047871b8e363dde3db86e49eeb3b5c3cd4f73880210a40478f718eae1ed43714f6f9a420c54635476b8f661daa3ddc7c70e7d1b6e3dd86db0f12156a208c3ff0821109620084249edb1c647b5c7b50ead3da67b48e1f04f2383a7b4c291050a381a7b3c23504953d9603a84768c6f1a6431b444587fe168422284109ec715142b346378c6e14727b0c5a1089217a239dc23700de0cfc132872386f21c8c3da873a81770a9c05d811481d3050c0c140e581ca005c0744edd87ca3b727afc1f907a2063c1104f5d87c21a5c33386bf0d7108be0ff822e87f7151c1fd4f5b854e0baa7acc52109da15621fdc6970d820f8435d418b83ee156c2528208830b061400c818a87f308f402685c1064e0962056c3fb07260fe2055c0ad002a02aa7abc07701551b2e02c841c8d93004c36586c89eab02e40714f538aba3d4635687918f8a1e1a381c7b30e05003600680010f213d3e2db85ee9e9b168c1254f4b847e09ca37ec23f06ae09d236ac3e70d6d12ce36a86fc895f12bc259851c9e9308fc2ee82729e0f00340008f069e8f194c3484f4586060d923bcc059030d1b46368877909e93d0e0a181c08e7b1e8c39e426f847e09ba7a0c40708453cfe203823d00b600c279ec49d09e93cee2dd8422988f311c622851c9e73170c02d841e8ea71e143a94f378f6e1c6a79ac4a313f13cce0a283b08e43015c19681868db31b6439040bf840602fa783c5a10bd23c14209479189ea3c1c20947738f461de2387c7730e1d1b8638b855d0dc21e42798c39705d53c8e791870e9e5f18441754f2d8bc609d2795c23f04ed3ca60a381ba9e4f050c0dd4f258796085a791c7c70f0d3c860be816b00613c7e0b381770061085e29882169e3b3c442ae42318aa607fc08982309e371a5c2a8861f0d753c661e283f69e2f1d3c378c7ad0de13c3e0fe8f0e8df71e8c37d4f158f6e1d323b7c7c70edd3c4e38387889e233b3c3c447738f8e1ee236ec6dd0ee53c3e1e282189e1b1d4c3c2871e9e170f0c7774f0989ea3c1e3a687b70eed1ade34b86b69e0b1d343db879c9e0717cc3034f018e621ecc3df4eff854e0b9a77ec5610f813bee06085fd1ddd3be61ec8aae9dd70eec7754ef78f8a1ee277ac3c307e13bce1c286de9de3090412183b09ddf0a9c16447078f7a1c1a776c40908161472775c52b0c061a82774c3031dcf0a9c1e383b09dcb07dc29582089dc70f240b8855e9dc3086410a83c9030d3b7e295869e9dbb07fc0d3822e9db716fc2104ed98e323b5e3da87228f271b1c3c9857a9dab050c0184ed383fe08c2768c49309793b3e3de87ba9d9b1f1c3874ecb8f9a1c563c787148f8b1f1c3e24ec981820b22385c39506c91b7e1e083f08ac31b7c385421783fa05cc10b455f83fa085a27bc56109ee157a763c46f08e9) (q (ReplayFast.packedGroup 6 0x430286dc123012543662ec8f4e9ff700ec0ed8ffb09bd40f6253903ca0c301f483050d78b9617a286ac05304ad1a7639f87b90d39434e2e0825484930c5412450b58b8642d2868c28f0b5a0c6c04590cf8e360932855c057215540762d7901ca19b153c76950cb9e960b7c7c450c980ae17041968258a18f1dc426750c580aa1072861c11d1ee543062d1909ea17f170c85ec05b1e8142ee01a8f72823300d40308118a173050c1928186a16f0c9c12c50b580b610827e6c6eb1f9942ce2d78f6705623e4a858c5b508b23fba857c05b20fd3b6e02c8edaa15b00ec7b94fc98ba23f22855c5b721530c9412c50a7862e16b412650a58b5e1042851c30306cd42062519080a14301fc83f46ef8d8a1bbc067509f807e0adc7b3509d808a426e18a824ca133170412c506ba0d61e7284bc30307c60d9a84ac50109b5424e0d18148a123013403c907ea11f16dc12b508d850a40dc7ba8f60a027124c809508b808e16bc84483150db31d5436c824ca113128c209508780ee0292842d0410e31420e0f180a4a10316bc7b38f0d082541fe2ee85b720fb3e247a5825905be095a83dc5c304b141e61e183f120ef0e7c16446a98e8a1aa2366c6f10d9941d62e18256a0e73eac26486d18da21d72838c07703ce0292837c04d04a541b602780a69ffb01141ff813f00263ff2835cf37049941a62a9822ea0cf013c22e80a6a0cb01d4052501d808e104c126849d2039418e2e5828b04c91cae2eb807305aa1caa795c2e30bc23caa07dc14301f63e9a830c2e30f653eae0388faaa0bf18cc26f86650ece1d4282ec37f07e1416e1ed83f2a0b3156c3968788a0af01b47f482d71fe941563e486aca0a70abc2cc50518a22146c23b504f8b62400a826c4b71e81412e2c38604a0930f7c1fb4f178b4e02c402082bb019e3c5c20847a387be1e8a823c329097141163a18704a087074c1a184cb13e941067b58f849f97172421485a11f9505b60b68148a07f167c2f444458082111281ec5ab08252e2e5578abb031e2e2a557c19303222aba81dc041082140e64e18af7032229fa81bc2d304c940be81780f89cff013c73f5035878a157a819c30502912d165a2819916a140c602480a69d0f01e40534e7f8b6a107a3dac7b51d0e0a1473f502f8dee1b3276dc4b71db5334e6688cd30a3940b62a9822ca01b1b4c39450078b6217ba800c06b05a6172c132470b8e160fca31ac6950c6a1a4a195c32b09713a060368e808e571cac7c24fc38b76107a7bdc50b0a2611da7a6c0d100613b8636180ac9d033e142eb82d30e551f1e3e48ecf1dd51ef62a48ed28f6f0cec33c472781f21c9c132472b8ec21cac13247b585360a0474047b38bc23d2a3d7c55307da3b4a009c6fb00251eb60de81c107ca1e8e2a98ed28f331a1c056419b839a066a0c5c52503151e5e2208fc28f1f07f477040958b9602523c6c06520011e1621e90068f07018480647818bb217ba3bfc0650f6d1df611a8f4c841307dc104421d83f20872111c1f90445092611a8248849b08d4126420b83ee082a106c1f70419081e0fb8206881f0ffc207422583f20892110c1f90441087e0fc821e885710042154265846e09923a4c4491ef51c5e3a487168e1b1d2438647418f1e1d023b6c78f0f191d1e3c7876c8daf1d1c36b46ed8e8e1bb2369c7850da51d7e3c2875e8e631ecc398472d8f7a1cb2367c7bd0d9d1d0e3e3874282831f1c0a047358f8e1cd23b3c7a30f5d1be63d686f88d8b1ed4362457b8f3215ea3b2c7970af513fe3c184fe8e871df427f47418f0213fa396c77f09fd11b63b3846c8df31d9423643918e860e42367c74107210a9639682a482831be40a040138d9e004a366c6cd00251b1636280128da71b4c00946d78dae004a815c58f0c0d3fa60368fe89faf01cc7eb4fe3887e3f8a12dc23d04b5092e2d4824a9f0b01cc7c246cb880e1b2a814c3dd1de93cee2038f3a8dfb01fc37e50278bba3d3a0a4c201029118f634c863c8d6b1a5c35a46b98d2e1ae235dc6970d7509c611f8270842707f4109421583fa085212cc23d04b1095611e825484af08f412b441d880e10722fdc69b0bf50c36121830c8937102c24d4253847a094a116c1ff045908ce0ff8232845707fc1154edf877e3b7a20fc407083d106e203841a9e5b01fc7964fd580fe3f5279cc4071e7140961d2839f06c909ce018858b04e5408e24984d6a043067c01840fb81f600c280cc44920313d5e03b81e701510b360f38f56858f0b1c1cb82cca03f141423d4fc588923f127bdc0451f893ba6280850508ed0b862dd8fee85bf0f8c774427580f208fc7bd85e105be0b8413a501d861e061a80dc0791fbd1cae3a3872a86ab140c26b427584ea0d541d84ec78be63b1a80cc0451ec23c147e2501780f202a204ac289012a40567ba85e89e5b08fc1b08f2ca027152c26d500f847e0d642f182709fbf08fc7ef4fc587fe16847e24fab8802403a25ac4b51f55104e1ff841284cf08dc13341198232023a13bc07f047e0d8413b50118b9210a2807c4c908553f2611b8fc8a01b172c3db500b81721472804c123011d401e2cf8fac9fbf178c7ef50058bea1472801c5f30c093fee7bb80909ea707a47fd447d8a723d4a23cc4790a1a11f2800c28706821c8c04a46f38f6a1bca7ffc0af01f11cfe3e3873f07213ff609f81cd1fa7) (ReplayFast.packedGroup 6 0x13048f4400980123002066c12908e6304a004ccd919f6002461a8c61019a18b42398c42819b019c2008123057600cc058862d19c234cc02d805919ae319411a828f04961c6438e871f0d8a1bc437580cd029a022a670c123086a3c5a630c62d1a91114e2298d48986b048c15d808107320eac1648b17827625a2004c2bb19f600cc1cc83ab05920e9c61a82450b520a3c6708d0d0012019c8708435087634ac6af8059066e318418d8b14801333840198b17051e16a484f871d0de2048c15d90e10012033a686cc35051e16a484f871f0dd6336467d80331a1a438408c806708e630ea686cce1051e16a484f871f0dd6048c0198b1700ce10d421f808b1a5e01646318d6903aa1a3468a4b1787320aec1d582c91aa609141cc8509074e145c6a2844b1a4e016419b8c5d097a0c6c2528b1699c30a3c2d4909f0e3e1bac38e86f102460aec01980cf0012438404586870d1635a421f81db1a2130d661a82bb01020e641d582c919c2476c5684ce1857633ec1cc83ab05920804284851704063cfc02b85b719c234348e884c115a20a0c6748c511a06129c5954d0d857633941418ad099c30aec6704c3585760e641d582c9186a338614c8ad0986b33642ec812305760e641d582c90402080c8308f8919c23cfc87a902706fa10b461a8f171a1933862ec8f8907320eac16485110a2e332c7ea8fdf18e2338466a84db099607441c189d8a3d3129c18d8b16a3cb013464851e386ae3eea8dbc53b236d477e0328fc8a3af080c0ff91de99b3189465c4273847e09ca60eccd923ae307266cc2b7057633628f0d1e105ae0b4c67f51e18a361444284851718660b5462351d98402080c8f14cfb99f60e641d582c923b247948f08c0504f20a14601908f1831479e13c8e0aa3cb47948f0c2bb23c147968f28c03057247828f2c201040608f443f8030a3c7095c11e8583006147861008203112a226401851dba3b609e41478bcea3b733241418bcca3ab475414882851991475666b827919ed33ee1cc83ab059247641008203183a33ec8ea8031047a336415b827910dd47561cc83ab059230748ea91db19b1477e0978114a3b30804101823f0062160c8ec8c1d23b6095c66c51dd8b923dca8edc2b7113147668ec82b9113147662c191d9057622628ecc2571805475e15c8c02a3ab160c12b51d38122019c60746d1898e1b447e751d1864e09528e7c5bb0b7212e22fcc69b0bf214728e6c531017a02dc28e839b0431472e2929122a39306cc0db8030a38f14e40fb85250e5947161f2854f037208ba8e1c3e5034e08aa8e0c54f035208ba8dfc525019146f629280c91e26156a8ddc52501923c4c2ae51b98a26143426d51b7844646d6791855aa3671f1476683d92316088c30880eb08fd46c62498fb78a963ed426c8657031a3eda064c3bb0192082a8d7c0c101d604da8d6c49109ce12b28d5c67107ce46a62a886b8a34f3684747828b1d0546962dc86070b1e19528d1c54b08fd0bb6337854d0d710ba6176839f05d146862a581a309b546161e49184a33f0634075822482e705cc25d519d835a07ca8c8c3e10d8246428cdc3dd05cd46662f18270a32f1b0c884519587ba0f148c9c38b23251cce1c58732a3271b0c1fa517f8a820f64330917ea3230f041c283f4a31f01f4137516fa2de1efa8c6c61523170f642a086aca313151c2b4518788e202fa8c2c171042545060a59140a3070f74779518186ae01fc793517f83321abc76582249e5f03ac797517d8a5e15aa8bdc38707e945e61e29128a2ef0f048774f019e020c7a8bac52d22111d1e35f8f1a8e670f141fa44fd86421cbc399873f0e8e13f425651738a8e1af42b451718602191c890516f8ed612b28b0c47122c145b6369857aa2d718fc76f505d87b641728b4c2a702120b92770c38b1dc1459e1dc86470d3d452e1e580db0426058c0b780971f1a452a8b1c0d922c50fae15381090c3e0fac17551658c2a1ab28b1c0d30061458607f80bea2bf195c0c68368a2bb0d347cacf950d55456e0bc84bca2430ee4890869ea2b31ce438951578bc209c28aac3cb0a5e43fa8a9c38b07e1452e06d821322960b228a8c2c922920b0a8a7c3e10d7e0f0c8a6c38b07e9452e161816f229316f412c5147877e14ac2fe86a0a28b0f0c88a5143892613628a0c63f066544fe12f834aa27b0e2c056456b891615aa89dc179066544e603e8030a26f14bc89ac6c3226715142b451318f821db42ac512f82121f3a896c3e10d7e0fda895c5491db9445e3308301222d44a61ed838107e944161f49104a24f0f6435591259d96088a891c155041144867808320a23f0e7c162511d87c21b041fb511b82fe157a88ccef70d3d445e3a286aea22b0f741fb511387ba0baa888c52f2069443e33086aaa21b1b0c881510b86021cfa884c5430ad1441e0af820ca20b04143de51038a5a15a2880c5dd04e143fe06d8218a1fb0b0c87dc2ab0c091b7e1ed837b0dbd43e602b8252a1ef063432b8366a1eb16dc12a50f38a5e3c3a878c52f043143be1ed837f07e93dc6032843f0bae02447b8842aa1db16bc84f4fa783c63e9a784c1d9094601147848412a1d716dc874c04d04ad439e030811d011543960ea909d0e36024a76ac07b1da9438e2eb8264a1c3427c0918f78a1bf1bac0494145828a0c32795c07d1e55437601c81231ef2))) (q (ReplayFast.packedGroup 6 0x2fbe2c885830c092fae6588be5813e0314004851b075614441d085b108be17bc2ec85dd05ce475c23f409f813e308c830905097bf0e0c0d78bde97c332441468c9891c7146c28885090a2e303c15b8cd290e333dc3138cfe8f67310c1698cf68ae733248ea900119ad103e1008203080e013c018409f99460e641d587b30586329c0628009081e308c43888e3013e10e42178d32813f4754093857315e6027c4ac4573a3aa15ca471d1d5009e15ce64882b70ae521c600485f307320eac3d982c31ac9103e28d85110c62103c60c47b3818a080c100823d009a00c479f8c9d0a12145c43f8c95050a0a046588c99215612ec6568c4b094623ea2b9c201040621bc438803088cb01348ec40cd85063f72062c009019a15cc06285b12006308a207c7b108e9093e66d8d1d215631a2062c20103fa080c0ff8c1917ca35746a48035182610ec2008067049e0adc66b823d1e7e11946998a5b11c6239c062803100ae319420786e5011e02341418299038e072467b87b31a31103e78a86c902a2103a127cc1917ca35746a48c1300ce10ec01a820103fa080c5f08cd7047a3cfc2328d3314b62c94473803100ae093c6328b6b02aa057c0468f77081d2f86033843b006a0a3c7f090e09787111c5e18d5497bf19dc1b34bdb8b620e9c28b85f30b321a2c342863c97af023c7be8fc8979f43b45e1cf0d21492f060998950977f0a6468c47b3a3c632122b9c0cd19621ecc00483ab073216c479582c318c62efc5e78bdb17d6173c10182011e7e2f5c02083ab074217bc2168bc717c22f047f682e71f120cec2b98bf30d022fda2b9c5ef085a131c82f8bef0d1643245e9857317852f3e5f5820304023cfc1d583a10bba176c5ef8bcf05ce015c16a8bc317e62f6c5eb85110a12145c5f084d70976128c2638b5e980b301467f8ced178e30ca631c00918c63f962168cbd8b62412c2f74c0b806a00ec6054c63840608041cc83ab1e560b0c79f87b3193a328c600803b00ce048c7f287590ec23c54376808f0532326434590ab18c632f27f2ccb91946173c7f2509f89461b4282bcc9d086a328a823c51b0a2211fa631d03d1fb2318a813c5cf1ee53fde147829919953fb610181ff1fd7122408a4f2b8afe00226b4c2eb1e95354e1be83328f6700242f987b31aa635962d886069abf00e401a8c029aab0a3c8764d53819a32c2681c4c506b11fa63f684e30fd11ece00485f307320eac16183298b7a1812066c009075608041cc8203019a0ca43c18f3f05863e7a3c1c783089a1104693478397b610cc5eb4329819a0ca422a87828653189c5f540cd819a0ca43c1c6271ac905363138d4e819b2f246aa814d019a048c14e8d0308e630ec058806102321b8c76b86f30f0603e467682cf0f65340e5e4814d019a048c68140cd8406080479f8c0b0c4e307c01d80cc829b2f243138d531806307c01c80cd981e03340a64c8b9f3e302a066c0cd1915354e5e4829d006a048c6a94d558c62329a6a9d1dd053a146c28885090a2e334c86e862700ca01846a78ced20c230ea609c1290246304a681c0350299338604780671945322e08e812317f5308e28d851108e92f1e058811b20ad182e0368ff68b8f0a4486043298402080c19485c7177e2f5c79f8bcd0522430479b879d0406080479f8bcd0522168c7d68bda8b8f327414e8009075608041cc81fd04063cfc16185c71806168c01c8bc70f3a1e8479b86eb049a474c18781c703a2075c5ff8bfd00b2182a5e3c20304023cfc60185a31f5a303a2e3c5bb0b8e080c1008f3f0b76189c7818cda8b8f0a7486e862700ce18242f98d4e86b3019c21543298b8e0a7419486e50dd63c543d08d531ec10ca62e3829d1abe16841948f150f3a189c7b08ce11f5a172c6888c0f1a9e3554676811906b23cac61d4329853a00ec2d087490826137c24e8c990652048c86d808f038e2f1c03281fd1a063fb46284bc7978e0ca60fe8bfd18460ca40c281c703ca02440318bfe978f07f40ff812321b6023c0e381d100ce31748c081850652322a2e3cd5f177e2f4c0208d6905220a145e68bcf0b8e1d2426f8bc321922fba2e3cfdf17e6171c3a58f6b0c4e2fac2f086fd178e3eac5ed4d699ad2171c2e58bf31fbe2f3a6b4c0410b4208040fe85e920321e745e18f151e6e104c26f90ed093a2fbc5e6832900ae06226afc5a1040207f414d8d690bd240643ce87a11e2a3cdc3758d5f177e2f0c02090ed0826137c5e6849d17de015c19681889ad30a6c2e48d690dca357c5ed4d699e2a354a6afc03b03b6436c8e94d538b92171c6a94d578be63dfa6a9cbdb1aaa355c7ec867b1aa53456244813a9a1b101c2334cfb840207f428485170306411c0c04ce18b8e17a266cc4a111f530d60338293186931861438c3583b602425efc20104063faa2c3c5870c192c5e2ee85ee95a30b6c1a08b46829b0a748ee4009996a33ec1cc83ab059200240a68b1717be027c15d896905fe2b425efc5170a12013c02584bb029a0aec61a8b2b18c2318c5ef8c5c98c3128c6564c35809e327260ec0b10236033a5efc43116492c5e67d8cd900120e641d582c9029a2c5c15d84731782046c0998968962f0aec1cc83ab05922f7c0938b168e3b328c2198cb0829b2efc027804d009630743168c19029a1a1c613414d97fa300c60583990a120e9c28b8c23066e) (q (ReplayFast.packedGroup 6 0x5341268033007600e401b86c5023212040fe820301ce0b04667846905c104660378cb503fa080c08c80e70582333c62685bb1e8212dc66a8c1319ba15cc7ba8784849b07f4101824d0876045c070443b8876093437a806f196a07f41018d411f1e04b40738c3b05620b040308cd1011e1c6c3be443b849a01bc094843b0dca338221dc12900de32d428d81fd0a22142428b82031e6e039c15882c10efa1bd4669424d996a17cc1268053002a01bc15880d908763cdc3be8c90887710ec3ac9011194510ee10181ff00ce01940308ced18760b8c08a424d80a6014402a806f03fa07fc0728117049a1b94047809300ce019403181c71a4e31746688ced18fa168487291e31a2109360378cb51e6e10ec62c8ccf0b460934304831b0b7234ea21dcf150dea31743a48d44829b03dc21d811700de07f40a680670b92189c7c780e50066014c1588cdb0efa3db4214443b81ee10ec0a686f580de477208cc1fd0406046407080e7025a0b04705443b996a00cc01c862708751b1628d81fd0a22142428b820301f2334a21dc1fd040603e466d411983fa080c61880f98582039a07bc00901ee01f407c887100de002407b807d01f232d408c843b0d8a00d43138c1e8d8b002402f80c500de023c3718ed720c60b5403785cb018a3dcc6a7443b8012017c0628c1919ee35b401a8bd682332efc08c894f1a91046622086f481f303dc239800901ee01f406280f90232352460c8cf7046b00d4066411980de03e465a85f3018a04642e48f73181616ec30241198c62350207cc43b1aba11046a040f78012017c062806f01ee1b146a48c3b181e02c437a81190dc61bcc07c82d71a9e08d465a46f5885a113479c8d268d8b002402f80c500de1b1422085c921761724220806f17f61d5c37a46f78bae1dfa362ccb5188630644a78bc71ada03dc11ac5bd200506562f98f8a81ef002402f80c500de32d41d583a103fe3e046af8bbf011e1b943718f371ed6238c20086f7059e0b9413482eb00fe03dc66b8c191886321411a90e1056e02c4364857114f2065421540f788020314004805f00de357c04786e30de63dac7c085c908562f046188c0318e202c407b8195033221dc3624bc1818a002402f806f0b9232d486e90ad1915238e6a488e30efa33425dfcf81129e35242268d271f3e05324a7c441087e35823adcc311fd2336a37bc081018a01bc5e08f81018a020409982f1129d1bd608c8c008dcf3c7435044659e221a821d3ccf105a630fa037ccb500de1194373840f00122fcc03e83a68dcf0a741478cd6874f119428d851108fe17cc03783a70a2e2fcc2f08bbf0dfa0a741478d491886321466b840100ce04742de840f001230640128015006a02c47bf8259064a0c9c632863d039204fc80782cf01f21bd437b86c90eb61b9c2bb8d09011a34cc2168f38977f0a745df406f8b62400c5e6840f001201bc5e48bdb17a601f48234bdb8d0a2fbc0378bcd081e2f24004807f17a62f6c004851b0a2201ec23f4bef97de01bc5e485dd17a61a346164bef979a103c00480150b6209640378bc917de1a345ed837d185a0eac1d0807d05d609c25f7c5b1179a103c004801504b200940378bc9047a0eac1d083a70a2e0d9c5e9807d04e20bac2f985990c9a18f25e9c28317dd103e029840e979b01bc64c8bcd00de0a345fb8bd299330a3c7fb868d19c52fde3468bf6982716ec2038cd508aa08fc28d82010a22142428b820300b200c4669807f0b9231c40e884c91f561d743b98f3d1e812f86028813488cb01bc5e4440f8b7a0b0412b406f881e325403c806f001211945f0440f80de0a0464c409f88c2029a037c09f038e07a40f38cf300de08fc7ef840f18261c746378ca3195a312c64e8cc100e2427a609c5dd07063e22037cc1319e633ec68e806f013d3476095800880df1a140f381e9038e419c6378c95194632b46258c9d198201bc218909e99f733cc28d8511182611dc22f8cc9001133ce03a80791826144428d8cfa813f146c288809f19e601d403c807718e60a1468e4cf3813e08040ff8c6f037a06ec1ad8cf288cb0b042324d1d990a33ee5ed847e99e71444628c51709ad027e04f84c1802a0124004409f8982280c26080a5013e04ac8284a038a3614447b244c199e604c4004809900f2280c2de8259064a1302501cf81182616c42c385ee898333cc098800900f204bc3a985090a2e16f41fc82590982002402f818d0a22145c26c8c51046e32b41878a031876349c62e8c0f01623ff2501cc4b14063272679c753031a144428485170156029422f807909b233ec25d8c51050a34cc6328d4914063582628c5170a1212ec288818d09b233cc6768ce918a2280e26484a3039a280a68cc78108fd342621a8428999304c48184ca78b5e011c7bc8f6698d342dc12c8727864a12f22e8c2db0ba21c9a229c541044510ee21d845298c714ac1df86a0985b0a0c6844c1399620a1464a4bf385060a7467b4bef853233925edc023004a17645ed4beb8b621e02009c01302c12f9633784d68b8f07442648f70818b0024600811b024630b403a8bc880130024062809f0ea6171a5e7c047179d1d4e2dd804f08b6107a2e3cbe50b8e08f411f91d510f9171e0628bef009600cc5f591e51802327462585c70e3e1d4c7e28cac97df080c100803117de002238ec71d1939) (ReplayFast.packedGroup 6 0x147c77146518d360aac1d84251878e09443288330986f150461b4ccf834a408265cc075014d32d606085fd0591329e3888ca38e0e3b9264cc10f1f5132562498fb2992314ac3504c8b87aa088a644cecf0d41321610083051dcd31c629583bf18e20822640c6510d2131f61ba8c7384be3862638cefd1dbd31be8e4822e98cb03041d34c618bc2317603f8f4a988b0e941cb83ab188928165028199137531660b28030973327dc5cc8191156918f6183863c989b180c5974c4b8a5629a22fdc46f0bf5311e1738c4305d530fe2af8c3f0431311677890530761310e03e8f88987f01440714c3b8432157c0288f92986f03c41114c3583320872619c027038130c603c826e985b0c9416347978a621e5a614cedf184f052c31f84be87cb0f941d84c25831a07ba501c3c91405308e0cc853f0441307e0bc84be819314ac0644c199dd614ac77e80c88cd71664335826b06c9305e3018e728ceb0e94165466b8cd619d42cc447b8a9611ea60ac6e92295304e02190d0981f172c84642bf88660afa21dc44b0875302e0fe91cc981301946304c05887e30d2601c29121b930062198fca82ff194c0bf4bff87ae459237ac5310de92f0e01c8bc297fb12648d04bfb82363c5a5fbc541224d2fce1db91228493010c1244bef807e42925edc045211107ee0359036828307ec0a042a584720a9237cc4030df111b6201846c8f0715043c1475787a61d5a1d3c3bf074d0e3e2a8838e97af011c8524bd380e6438a5e6c52722cd2f262258fd89783011481e4bbf83ca460256fc0771f4d29e61e590fe940714c488d495d850a40023dec3df0f79253e1e2821680df16fc037494180b641d248ec45d1cfd096e02d825a90ef0f6476687c510ed238e1ef91c090ef15043c1822110e3195c0c684da8f673ce417082c28f2f157c10c80b71e4105fe181817f1aa51e0e1ec86aa8eff0efc29587071d9e08248a08ede8eb7149c0ab83bf04111d5e29e910e8e3f151c1f386b88e3b150476687c504420d0c35546f582fe194c25e46e981b6461236cc67106cd1b2629b85250ab51b1660b8c150a39004e058803d002519b629f81910441186e29d855d08fa1e1c3088ecd0f9e03ac111461787a63be22e8c5530aef041c76945738ab6146e3c886aa8a2315541f686b88983194c8ad44b785ce0bac05b9138874f14ac105438f8c3619b435a435180fa3e621a7c6170b310afe01d85a10f2e17242d08fad00761e743cd8f151ed6104c273835882230d441c7834e81f300e42d1879681cf16f415f8256818b3c5479b901c80df0164826403380ee050c0f181c0801300cc5e480c5001201d468e4009996a03e4216800900de1034073871c80df32d428d851100de34bc3a9847680df32d406280f9001201e403b811700de1d4c160406f8a22145c26c83a107560b94216806f196a12dc17081111a820e9c64084c915bd044602f842d00de32d421b844f1876303c6768d4901622fac2e88d4e801310b4260800902220b8425bc4b71a8a35042218d26896f12dc69784371a5512de218842f1ab10b0664e8cad0862328a07cc0c5098201bc07c80090222414207cc3ab0a220e8428b81ff013201e403b809705ca136456c90390aed031626080c51f1e0022062c0c5098201bc288851700f2026c03a807709b203e41d083ab05ca07fc4a88921128225740c88576818b01bc1608009018a0e8403c83ab00ea0b944a884b7196a1ecc2b989568aef31cc1698c288ae71c743a983a70872113c6a244b78582002465a80e797d6039a160c4c1014e13040888a02832b16bc0238194849f063c6374195a07a0c6c36c411182623e3a07bc0470b5e3d9a073c51b0a2201d423f4033996a03dc073842d0b621e046118cb50066039c07b84b720ad03e67c780c481cf328c07381951816357c85f80f7032a039c01a803717fa3054033806f018a357c8558c0903b6024c3718f6b1f9e30942ed86e90ee63b5c65a803301f2002424e84f509922ffc613807b00fe0444362419581ce00e4648840f196903e601c803b03fa080c25b8c0b01f2333a073c067006603dc0378cb503fa080c0ca8573049e12dc7c7812d01ce045c15882c1011e1b8c7b5875b194e30dc7f48d38849f15cc6114195996a03dc827806700de031404786e90e7a1b8c7b58ed70dca00242008033196a03dc2d8851b075614441d085090a2e065417586c50bba01fc7b985710aee173c60f8c4719124384058875b0d92096409f8271061e093c19d81cf06f11b1660291e121c5065603380c5011e1b8c76b800900fa32e47e48c948223146c2888195022211da25bc4591f8500ce00a80f707560e8425b85dd0ae600cc6b4424d849a07547e0871e806707f400a800900aa01442b98cb501ee12dc36286f501ca0ac4029803300de32b46258c912102327237ac51b0a2204b423a46c58bba10b48034573996a413c07b44b78ae632d407b806f209e0054004805519d233b421a803319fe12dc2e790c3186515ce65a80f700de3f94827825d0066005425b857318761cac622457380ca047404786e31dae3dac7e48f851a9d12de1d583a105ce002410181ff184604b408a443b83ae3cd2126c5af2139046608c892502ae24d208cc15f02b2247207bc081196a03dc08c842d05c21e0c6584119823232c20a6c11d011d046607b8081196a)))) (q (q (ReplayFast.packedGroup 6 0x27dc3668577227a2bbc54383b7139605546538d08a0ab150430a830121fe41527ccc26313b53b9678f81f493ef0e0405646cda296265a131c30102aa27dc366827d04c527de18083b702aa34244fb831c9d670e2c75946cd87b2063c7cc40f58c2a0edc8c587c90f9a1c1c38a83a71dca114c058815b029e033c07a86cc99230efc3838ecf074e324406090e28aef154c1ef85769f333e6468451659dee1a827fbc52b1fee3baa8adc30121fd09a620a84b8835706ac1348368a237373c87c8212973328146fc49f193e22bac4e5837315dd28165028b989f530f4488d424d807609327bac5310431009e0138f74940b3ea4502515987da144417681c0a2a701340524027804e008408a514d84f6382a7fec65706020f447fe514b85fe2bfa883c3b70a52441a8a0c26f186201fc0f54a1983ee07e450c513b8ca644ea759c25f1d66455c74e513983323e5a637c54f18dd08760c7821ca24f0f7c8a6504d87be41a2639c37118e51a761f1904c8623091c70b42b5876a0ad418b83110d39098e1e98541031e098c11051258cee06f2891c057058521de2a58876834f069c0f744978cd2125c26b41a599320694018512182b246b288dc7130e723442887c3d107b22e7287fc2a3076a1b3a87bc3c52091344618083731a210c861b98320a1db3824818d0311dc94396014802302290d361b9834ca1c717f4163463b8c761264186504b87ba0f0c825431f86020c7a80fc501203d438601380e099af3b343e28cd6a1bb191c2938159224143561b9831ca1a3407477e8bcca1873d2434950c187be454a85dc57d0c4142de0c98f96a15b0c241b34bd388022f4a852c53f1779427e39a873f06920a8412e82e4a01b1f145ff4f3d9e7a2d341e98b6497a701cc8068bd2a13b0f9c338908d8d7e1ae2385c3db0d7e19c4385421d87a21cd47668349043a097407582e4a1130f9c33886bf2351077e0ef8708a0730efc81c4f9787a619847cb8756a10f184432b86a6a1030b0c83dc5bd20a541d613482e4a0c70a9c77782c520bf014c82bc5b704b1414e0268258a09b3b343e28cdb074a335a825c2a71df61f243888cd69d6718547595047835e3fe281ec6230d41404e0d79012a0731c1c7678ee506323b7a81bc5b30ca9310e2ee8c42a0630c6c76f50218c9e1a5280ec3b70a52057c1044efb877e14ac3838ecf1df5335e1ec8cd698470f446114efb874e3bec350500f8e0e0822800c05b20f53ff60cc853f069a456411049f78e621c4a4f8c9f116d20ddc4fb49f186ea0dc44f843f387ba0fca7fbc7c10ac22fca7f6c019004202927f2c64f0b313f861b88e9c9fbf0b24162805321313c5e78b8e2c9fbb102c20384b89f97014c028832e9a773f2c69d80e29fb317d423f4fcb803e00540714fc58a820f64110445387b2114a7bec3c91ef93e3e7c7804d065d3df60b88f7d23090bbe1c382ef1f830f047c34fb386ea37a267fc54b19fd3ea60c9818f15953e9e15691869f3f090411f82e69f3345641a44f93a3160f642a091249f1f0cbc7bc825685d71f14175861123150bae1e881f91d9a1f14229834501d61cfc15082ea9f0306d40d88030868b0f4c2a08783068a0882786cf0d05d536266cb8d8b04fe36220efc70303bd2406480890500613df67bc90d5065d336e2a083d91d9a1f1466d4f79865e170419943e586060f92131c7130e060772130c26304c245b27bac07b03753d961ef8ed29e7b0f3c1eb8b9c9e6b154c76e434187be3bca177c34105dd3cbe28a850709753a663548e991b190bbe79782ef05e62b52797cae105f22c42795c48f1cb93c867cd80151f2106960d2902c9e2f09fc70c4f0d8c3a3e241724ef99e8242fc02a82c29aab1944310434186820f746aa4ef181aa02fa74cc29d05063a626d2c2811b493b9e3298f40868335541f083409d973264816464d877e3b9231ec4970cd2193431e43419aaa0f7c1ed82ff068133761ec854119ba462a73fc6fd188608aa695c3d91a5539ce18183629b67154c6d1c22f00f63b4a6aac3871aa905ee1e3817b01ba084a6b6c0a51aca012c1094d698f721f143ab4d65809202926b0cc990455357e5ea829b17cd3576280850508fd0cf603b81ba817702ec7cd82c885b30cf416c4d598a9611d26aac3c707e133c66788da899a7178c66946bb80ea1aec0524d4f80ea029c35dc01702290e3e7dd9086869f15441c7834f0d75352629f83d90eae066466e4c3787aa30da6a2cd4505260a1c7034d459b1609ec6c446a98d520a241438d968d53387c14f8d8a86832b845778a8716120f3c61b42d9879e0d0416c86a8833f154c117819f1da53506181867106c932d61df8cb48d5f195c3574d2b854e0b9477f80eb0c2234ac2294d3b8032070269cc0791f1134ce7658bfe986f185461b8d2b9d96462a288c6710a21349e252869e9a3b14f45ff4d11831e0d32679d15719e534262a08f5e99ef403c67b46f589261bd267fcf7b09b133ee8cc8cf784de01fc26e4cf3a31e11e2678cda304fe36ca335c30304a20b7c34c866a99db063426e466b86060b7c1f1869b0cd533a6329833499c7194c0bc83348ceb0f1c33a832e833f067c64c42af855e17ea670c1ad09b93376765822099b71e0c87b822099af462c797845299ab3bf41d34cb59d9e1c1c1e3852b0efe0e9c35083a51969334e03e8f4a99a3) (q (ReplayFast.packedGroup 6 0x10f43628cf519060cfc14487228d8b10b4283851523e6344c85a83f90e4d1306659801300ea10b409ec5190a1e16dc68c40a78bb211fa009c42d0026101c2c1858b23e617bc6b18d4b086234d2009c42d009a029c1d6851900261304664812f017d004e026842d0152071c053869b075a146434c839b0a1e0e8c28383a90a2a08f4018813d0982332409780cf061e31640a481e703423e3c7bc8f0d059216648a0875323e6004c6a38d630d8a34c46208d1719ea176451c804101620a04035c23717a5004e3d28cef182230f46948c5f046e01ac1ff84a300251e962188c0d187233ac62d8d0f007a02c411b82d305022f4a260c42d009a02a428385150f4a400426090b48f4b1e943d38d47085e356a3d3c4430862350a3d2cd291a5a10dc69840cf875a0e6c12982590b7a0b22007c7a50f4e1e4c378800f019d47de3138bec884b131c212459d8d36167431386051aed1b1e03386c6a173015c85c4fc98d3618b43028be89adf33e40328d6f1f921ca43af8f851a95023e01a8125011d344e68b843d1a2547d633984d6a3e747cc219843d1a6147ce6a384491a5147c634d8699047a101c2e185989db317242e58cee985f325c4ae8c2e8b3f16842cf8d3c81ef175c13c81fb1db203da8f7c2b91ecd47b61e28212a3d7131c2e98664a3d3362414b828b1c0d2f860258be0a3cb185423e51e1890a03c48f051e3877a180c37351e18a76148c50c51dd8a761b9a8edc3c31df547663838ecf0eda475e0c58edea11b0f8484650a78a920f7c117474d80ee012c3a6471b8e36429a391c7231fad4756216841ea01300d41419008a3a7074426484f4a3a30194141808e9f07175c7c151cf8d021a1471b51cd857203da8e5ce091c3209f46c651b58a5a12e23c8c53b0aba1e443c151b3878a3dd28d6d1ad1b4236b413d8da6a35b46b414982871d0546b6744827d1d35146e29c851aa3531a1434080aca343120c242898ea30f01e47a5518187823f941fa4c6f87be31ba8bcc3db07020fc28b7c18f07a22ad28b6c52d1da145a600b801501423b92802d1cf0c0a1a6c8024fdb8c9a3f6c110516797e63f6c33650b7860242da8a4c4871ec51d16151874517fd42ce5e6864722dd3e9e1db82089a8301f47a4422587b2089212ac25304aa00542be8f8898970df46a041738a6205ca07cc29701f1301601c8c04986b0f4461a43c98a46312a0bfc3c902fd0eae1db91ca821b04347d342af8c320aba1ccc3ab001217f41cc82c88c370f6430d4f9f808e42ca25bcf9f096d44fe2a091b2a22f0f4c88b40fb80f603ea0cdc3ff03351b9e29186e69ea314e47a8855a9af7152c6bd50ffa1fe13c42778af4a1ff271c27689c2a1c70ef434f509f8776082a74ac5390a762a22232c4650ab539ce73988ef09c623b2671c38919c539ce27484ed121d36ae0b28e729b4b369474a82831b55369614c8da4a12714e429d853715993d062df8f409d9314e429d894c9b6b1dfc1d383a51d91322e0788c8a9afb152c26c496d8a1625b25cccb990ab9046e08d8d7d024636d282ac95b09de24827f8cf2d09ad388e7118d7d0252370a28dc51b0ab93f961ce839306613e5611e8f949f33143c28c8474892b0f64571416d892a05b21f2c1ff07c9357e6af8299053a346a7cac24105893cf60338c009ce712647394f2387a63e541a9491f923e13bc4a445738a7215ca13bc27709ad3ace1ea8ab4860b14ec370821e82db0c140b64ea58b7a43a2739c3052125161e2be8586865b3ce41964e23823a04846c9432d89760cb425c4db9802e005408a4d7b9fe211d2653ce5f0b92392262cc04b18b202a2651ce631c3a383472482790e55046e08e811b1af530ce0cc8ab497333c8c1104ab58a7646d41104a77809a32e2539c5370ab529be0ba81651931049e0938db90246364a093c127025235ea52bc07b00fa39ca523c2d705a6388a51cc2d705a63a9250cc55d1e46088a4f8c3cf227d25b6289847e91b71db427b48d9803e30ca3d7c53114f11cde80e8fdb18451cbe01080150311192e3258fe4863b041c3d740f581ea3c6c18e857707c21cbc176913d037e2e62397d1ab01e90c768a5873681eb03d41e2831d15d6445417a8b40863b03d41e2831d222a2c2417a8b64863b03d41e2914b0e5e0c748a2873792be0bd44bd472f8e5e03d41e287370aee445479e83c5222a23645618b5b11b625b41b88b9092db3acc5c848db93e215045c8830105f6097c4ed818f06921ce43e58bfe91b32a1c5778ad515c207e482a473781ea452c4af896d048e0f1488d914b12da180c2bf8e928e5f45e407a431d81b6084c78c839f0586098e1648057229103d65bc89f70d9a15dc07a8b0914ee2b3c5ce910f06e2098c397831d227a282218ec301031e0c741a4472f84ba097c5b283dd22d10c760aa83b719461cda131d13d16122ce41238b9d06020dc42bb8acf221e29dc1db8a1921c628241ee810902aa063c18e909f0e5d03d689e80f5135e098c4fb8a57060228a41b886cd21ba42dc5378a730a96124c46c83dd02120a9c1728f0d00fe136246cca2905ea291a131c0f514720bec51440f5a27a3e6465389f70d9a15dc4f8914b01ea451417a8aa104c627a207ac2b111b2236c55a80f520962d327ccd13d194e27dc366857713e243fc17d8f99152143fe17d8b20a1c70bd417d8b10994f) (ReplayFast.packedGroup 6 0xe6c1648481033a00048f8900100b6101c28c850f0752145411e84770c3a01d409580b7022a029479f8a6f199e052202fc0010902017c8f842338bbe3e620f8c2831a0107a604084810002400418791f11e7242fc0f4862308d217642ed85dd1af2359c68f8d0103b61e320f4c0010b86016c283851518d1079e20884bc833b12047cc41139e720002005c62f0015033e3158be6813f01dc841400180023292005c3291a99001626f8f051ec1000600580010d36146434c850f0d2e08f40f380050b6e17642cc801d211e188423b906102260e8c34b890b1a56218a002c329000a18bc6b5400580020ca40f380cf002606748308005088a1d2c7b58f850c5633f2002c005000241840f4805303e20a7404f8bd083e30a14002409f80ea04ac04f41e9850a301a067c69b019e34d42db81e90c0a34da0f4c0010c5e34b20f3c0011f31067628c8fa0819f00043188d2c814f01b4808405f8bb23e62006cf7f1f31002e0008ca8800b000443f801315e61a6c34c823d08c216dc2604001802632bc000833f0b9200148648c9f1ec240643cd8f6b1f5631240058c6d1e5a3e14629400b8b921092002c33f0b92000465780a700261a6428386970a2a08f425c859f001a34f42f4879b0f3e3b5c7b5873d1f5631ec00584a518b600142338bd90cfa3f8c1ac830f064a34fc26284e71a1e1b141bc857d0f6d002e69e85150a0e12e4009839b07522bd4233804d000a316c02f800b1a1d017e1d683a309e641c40978c2e801b0cfc0008caf057e145428384b90b92004c00684a109462fc463580051ec232343cd8f6b1f55003619f8001002617247838c0080170ccc18c8ae8800332bc05380130d320004233800b1a6a2f9c033800d0b8243247978c670caa10ec0eb84a3064e07c43688d1b1ae60a1c7968cf8801b029c0058d3500022f9c01d8caf002635c42508bc90e961d443aa8f6b0ee61bb47f191d31ae6321c7968cf91812346c3418d7480170004005829d17b1002e05380010d32357c00585c121920c9c79786548017029c657800108ce004c34c85070a2a12e400585bd053a2fc4250828511da2f446ab91f680170004316829d17d10006053800121920fe4659800d00160a6c62b400d814e00041fc87a51965002e00980a7195e00041fc8cb30b921d243a58f6b0016003433d8d24801b1094691400b8026029c657804d000242641878cb30e921d2c7b587510df607647e9800b2021000605380011965001603b804d0736141c0f1915301d204c410c4001995e145428384b9009a004c1d683a30b92167c0008d3d000a3eac646800d09e60a14682400d80020032002c0130eb23c545ed8c6b000a003614d8d20800b104419281e90b7a08cc87c4001800a0004006805f0d060a14685405f995e004c2e4828519ce33ac2508726801b00140068c970512326a006c00d050a31d2006c04d00ee079c838848901510006002859f195e145428384b90026003400084a1094a34fc63d8c5b08fe079c85c4001800a0034657804d014e1a441a1800118f6033c8384001898e004c02f87770eea3c547b584df00023f3a02fc05f03390d0e1428d06833b0134009870109e9017e02f807500ee30ac6078c74801b143c657851509ae172428384b9009a029c00983a3075208f40c684c91f560db43ae8767001a1284839890f033a2e540c780211d962b1a006cd3f19d618cc1a391ea800b32bc2e485150a0e12e4053801300f200140068fab0eba1d9c0ce84a1094a34fc62d863323d60cec1a18d391a1e15f4208419d809a004c83987010d21003665785150a0e12e42cf800500f2013400983ad074606742798c8f18f612840068701838e033c052400d898e003436840cf809a04c41c380ce89e701e48388357025e3c34618419d8a2a141c25c8005014e1a42002c5c9195e004c80d8f2d000a3eac27940058bc634e419d85150a1e32bc79684d92036195c24080130d2e1d643ae8f150e021dcc39d80710f4a128426f800503391e9614d8d0e8e773cb480d84f3853631e20cec4c9177613cc0ce85230f211c9e0e990728e470cec26280328d8b3dac34d869910f616642f18f8519d517562ea8bc08cfb2bd43238ae483d3013419281e91fda061a23fcceb1a1e0256039809486531a6c194441180ae42a219fc0a7196504f678a8410814f029c2db869b0d3208f42f58599003a415c1c3839b07460fc2053c5b70f0232ec1d6813d0b6e1e041d18f4f0bba0b9c0538013192e0b546a08ad90506325a053c5b7014e11fc19f8be888ff16dc28c850f08be43ac3c0823314ee11fa119c3ad073608ca19fcbd90b4e0cfc33e8bf50d022fe233ecbf117b216dc009869b0d32143c2838515047a195c25c8be309ae12842638ba5121e13062f58598867f2f6400990c9178a2f8c345867d17aa2fd42638f08814f1a6c3024013802632945e5843f195d004e026801320ae400405391f31a9508ce09882c8814f004c800804d20ae029c2198cb2814f47cc69a4013802601d4287851908ee10b41d6839b014e02ac0988ca5098210cc64f89410ea60b22053c01300ea143c012869b0a321a6411e87230466352c2db80a70b3108ce009807718fe01e46778075187a025c0e3830f0a1e0e8c1d48ed90d8a08cc1b78289067e0d8c4aa8a7d01e21cea391c013038e0c3c03b80790982))) (q (q (ReplayFast.packedGroup 6 0x101c20581730caa0da404a8887122a191c2718e3312360dc482388e0812b1674205840702e614e404a864711f502560f3859d061e16542c1840b080e05cc32a81fd0a460ee465f8e7b0d3e02543e08eed0eda152c22243699cca38ac18b8e0c83cf0e2c2ce830f00be0da42c1859511e213044a788ed0caa191c7198e651ce6079c82388e311ea233442f86170e3a1ee45e644c186d213022cec59d0b3f0da4473459d864e22f47718095227915966a291ca8ac71e24299cecf179911161b48533080e156c2ae848108c61114739454d89c6156a299c8ef1ce629ca28cc3e71895131e8c5886289830d0c41e444f8caa1a52212c60311310ff61ef90cc86d30da4212843d07fa10b42c58583080e17bc71f4425880e38e41fec369086211242638e4a86f316a48f743698b0610b42c585ef080e38f42998e488423063c0c9886883cf153426041078a760f445cc40958b22160c193860500be041c0f385310a12141c280842d0b16160c01285950caa19ec3448687061e113c1088e491cc2399c7158e5f0c02180c04a889921963872108c40b09ae23ec27188fe83cf041c2c88583064e1814298842d07fa101c1b48e3d1c92398473286010bfe1f4447d84a70c82376c1088dbb03ce1d2c3c985d3194e1a0473343698a62147c02f802f004a0074203802b0fc6240447d8485022613bc212821110321e248c28ecf179a22f2083c5910b060c9c30285310a02162c0178025080e102c244856f1dd2041c084846308c2188405186b10d0e418426b868d06f206f41b4862f1cc239c471790431be50de62038e511c76336472c432786862102160c3e91da5017e1a1805f0a5e210202fcf63090e239c203832706f20b0402f4379994a10cc2638cb280bf0de428c84c700bd1466204840b0ac6159428e4379864e393c2188e68864f0c9c203837886870d0c20384c70a3238e471f843d1c7914661a184c70a3210c4299c4331cbd14661a184c71c96112472444c7885a162c2c185ee86f338e421b8e3c86db08e411d86ce86b30f548f0434391ce0de41ac836d0686131c48890d10652113c28c8911040a00bc00e840708c6028c412818302ae379228cc36d098e0d0c48890d1089e122447344c786860d641bc84c70a320ca447d45199ca2159473444c786b2131c1948caf195a151477644c791f60d0e1a184c689eb0f04279c30306f61dfa263c36d120913062058be4820f1224083436d86f214ac1b684258aba14d427a436d86b2101c3c4836d09810d661bc88e7077e14ac0fb83fd064e131c24484bd0fa21f8c21285350aa2152c2a983590aba1b9c48588ff10c61e1c30085ff0f220f6427184910cb2197c8db87430eca03b437c442586f20c9c25e852b040a101c27a87890e0e3b3c212864d1dbe14cc47d84a509e513d6205855d0a6e14e447f8be5121513ce6988d2f1dd90d66203853506f214ac28083590aba1e24260c42511f50d662638379064e239c203840b0912113c868891106b23f72193c4c1064e101c2b18565193e327477644df8ac213260a5864c898f0de4260c4071c750de61bc88e6820f10242a9810708ed128e1e083f686f30de425184bd040a00bc00e83430306101c47d881902ae375c1948dda897b00bc012801d00562402251c481080e118c05183a8889f1fbc17788c6875321fc17f87e286f312042038463089e0de43c48707084a23ec3ad83a888ff12143f1444f8a6a102c22784d70a721204203846108c6121423f80a30cde473c33b888710520dd4470447f8816135c33787f4889f14dc29d8535090210244348477020e12143f643798902101c231852b0ab60de421d4445889e243c2778485088a208a227c4e309d6207c242844581461fa221dc8ff09d60ea6242881901461f8a1bcc37908163ed4337890a86f3120420383a911f60de4212c7071d9e30a432643a987520efc3838ecf23ad0ea624083798f9210242058fb5210e35621b6c7071d9e19342538ede8687101c205852d06860d6625d863f029631c21a1c407081646d219fccd518c50ca625084a318e10c9e2038e44864b05640aa8a24857f2ba450f8157138108d603c8f528467018c01c81cf052602420f8cd95023a37120f4c3bd0c06148c35041e78b4e40ea02fc05f1cbe394421c8e48833b06746f584cb1c99067626484c71bed044e0898dd70942377a089c4a509463902067ce5f053638aa02fc05f1ca610f4723405f889e10dc725401385220a34716400b8be642ec3024001801632a400090010026170c02d8ee68027000400985c30822141c28a84bd2179004e00090bf000247c402f85e30bbe044c22c845b0026357c0678d6f17cd033e000811308b611646af91f100be178c2ef85c50b86004c067859d0f363b5c0ce8cef23be35420cec00123e2171400986c6819f06745ee405f8002044c22c81e6801700048f8800b090208ca005c00b019e017c2f2800103cf3d1c800400b819e002c00085c30a0e14541fc81e6819f42fc000405f80160004089845d1965003632983328017002c240869b0002101c34c85c3001a00048f885c300be3f243148be70bb22fb202fc05f002604a4318862903d235dc68081f1081e08d406741e9800247c400985d91ad633e42078235183506765e88bed050a1caa067c72b1841017e0f4805f019e00044a085fd075a) (ReplayFast.packedGroup 6 0x33fc23c818d0c2233723f1c4eb0ab51ed61e2852f21e21ed42af473b9da6368c39d47d18a6e1dda3dbc4eb0d911ed685380b70f791b6e29c85210db62f32126c2a71eb60b94777824d05851e9e1c481ee8d83151c36083e10d711e962979188811f111c047479f8aa23d72050c0a1013600c23cccf7b1f691e5e0208412816f02dc028801c8f273b4c1c982188e3f19c438f414d80c20532257c637095e19523c6ce5b1b8e047c6ce47778a42156a00ec01d1da91dd600e8c6e8ee700748b44767803a3b923aec01d18b1192e00e864a8eab00747c041a5803a06923a8c01d199d1d2e00e8eca869f00741a74749803a35820cfc01d033d1d1600e8c988e7b0074622466b803a19aa39dc01d0f2d12de00e84b68e6700748e4471d803a3c7a363c01d22c51b1600e8c1481f7007407d46b7803a3e322ccc01d0b3100c600e80308c83172c03285a3052600e432082670d6e02441b9906b21ad1ade2d18fcc8c83172c2d182932029003e00786488c1704bc65c459f80ae41fa232c5230a7211922c8c4910b17149c859441d809e10722c1c03900c602422b7cf1517ad03160a181e30096031229acef70f05131e3018b148637000418d8ccd19be0c64627431b9ede0c5c18d8c56897b298c5b990d1175111d68688ab8884b177469c408f97de3ddc04743998c46318a16fc2b10afd080e00e83e3054e0c0c16f8c8504060e647e5803114ae41d2204c01d01ae3d32203cde91b1a07246ea43a9803a2f8401880d103010afe19282be85830b041d48b0509d62c0a1d4c4ef09ce2c1a160c9c71396138c4e4424d803a16f46ab40038c16000c7b941e783ce365c1418e1e83cf0a741428d8a837b44fc3c34173820a470a04ac54f0581017e149824c803b025402f84bd02e6101c0de84c7081200742cf83a9084a079a1d4c09508120ea42c8858301b618141c59078881302541d483c30b22160c20480db0c0a41dc29a44098b1611d42b7805f097a101c0de84c70aba1e1c3e283a9012a05cc204886d17fe44bc429440988ea15bc02f84bd080e06f4263855d0f0e1f14766817308121adc32083d517fe08841118829032203ac8d1891a8d6f11d42b7805f097a101c0de84c70aba1e2438387871d9a025430d88291ebe0eac47086df1191190676684091162200c1ec913f0cda152c455458b88ea15bc02f84bd080e06f4263855d0f0e1f1404a884d10562ffc30d88348adf017c29184bc8a6b02541d485910b06036c34c864123da18146164475812a0ea40b984810ade29e41d48173090211e408480eb081211d42a88535080e079e36281e70d8e34cc22944078aee0ea2139c3db080d00be1bd8f44805714e45ff402587ae479200ec09502e6162c00e83dd054e1c04623401d805e009400e802b04e5167e1ee8efe884b05cc52386c68817036c1614211831e041a04ac0950421101e1bd90a281c7038c74482991b41038e146828f1b5902562cf83c5084a025424486b6812b101c1e28095084a00bc012801d0056038c8f68187070e3f041f883df1fd5101e212871d0a623c3c09884070816167c25c8d0d0d161e6238ec531078a00ac61f46d187b219b2367ccf104fa0a5c7544445888a385a1a1c7b5051a3c5a108c1bd084a120402f84bd03ce14e41a182108d6f05cc0158d5d187d18361eb87448c130f8435b42e982120ba223fd13103d110ee1e2905c884b017c25e843b084a120c47344258876162c2c185ef0b22160c30684250876101c75b8eb50d9e3ae221dc5910b061824368840708c61184875805f097a11fc0b9840908f235642038463085a017c25e802f004a0074015810904e610ec651412d8a72478a071c01d005604b407147138a4e12440ac90b28e030dfc81445d38782174a353c5390d4d11f61e9847c8583041416046fb8786430236ed16523151b462128e5480131b4400446d987864472368c62d19611a6e05181388a9b0f7417283971f0d081e0a580c1040d131e29c853b10d90c9e1e28f870d1a44520b9c611037a16442c58621064e08c434d84c70f9a1c543b6805f097a14e4203840b10c60f64110818d1afa23fc336881902e623ec290854c8d3706f44854699878a0fc20dec05f097a00bc0128095037a15541f686bf0d3513e60ea8dd289a712242304211a3c620ca0dec025012a00bc35f83e105da06f484484d30ffa216c1088df889a71afc78d908907c20bb404a84f909a60f4434c44f9904620340cc8df889a714ec2a8908d0cae1afc1f082ed0da21c4c76687390dba1e1c25186d909d6064426984f90ab51b6646b8d1111851b467af866d11ad1b3e21988e68d630f8435846c7868620d2362c34310551ac635f87328d374564117469987aa228a344c00120f919be3298c1e8cbf191c6ef4641805e00741e580db0f5e061c109462b8c8e384a30bc1131bb517a66318ef72315174e1bd905a8b4f0f042d343e786060f9c36c45c1886a365a2d4c0a303e9169e1818d528b3b0f6c1b1459587be45ea27bcf1309ed13061eb8f50888b367c13e8e2686d312142ae40958b3a0c3c02f8583003a1654203840b0716096404a8885068621240b989110caa191c719828d1c2502562ce838b012a0f8435f873307ea0f0c2c1801d061e09641a18e17105e091c4194095812a0c9a0f3c343109902562c1801d0b3a0c3c12c838b0b2a)) (q (ReplayFast.packedGroup 6 0x4c40978dbd1b8e0adc01f81fb01ee1c947218f37123a1df4736426784ce37848458e6684cf175c03980c50e4a1d6413387231f051ace13c8e670cdf13740ce8af6895b14a40af84ac8cd746a4810465f88963fea00cc019002a0702315c04d202d093e12783aa849b0f8c1ca830906161b1c126460d81d6063467f45b7814607ca2cfc67720250006000859e8b2b0f042ca459780ca40222c9c373216d163600090ae8b0b00048504439800241fa04fc04b013d0fce1e183f2805f0f6c01743e786fa0f9a0f2c1e52171029e21c80a6844b150411243ad873e0eb228ec00121210b6e35e871e85b316dc82942b5857a0ad2130c2db05b108de11b82608a13236469d44a78a7a445a24dc37d0cd512361c4913a890f0e0438543ad875a1cf2211c4931af90bb61f086bf05d9102e67189410cdd002628e800887df0f2c2054347831a0c047cb432f860244e2192c27905223aa2168c48523c90aee30a8cdc83bf05540ef424f8e0e1e243db40e18c7e0382121c2bb057236da120c30121b903860a5916c805b14e4356402989de1dda004c029070e02b400483930052090c11e838706620f7411f8687068603841788872805300b400483dd07c20f7c1e680290482093c44e888f109e222c44d83b9060207e42a085230d3e1ee43e2873f05a21ab2127c3bd048200a4016800907ba0bc444f8873115a0c0412383711e02093a120c00907ba0f6c1208890849f148c87141838a76322a016c00907ba0f7c016884f05e22142016c8950012060c1ee802d05e2227a016c3bd0a7607e400483dd07b60f841e68647049e00b445388d106021832127c3bd11ba22bc18081e905461eea016c00907ba0f6c016824185e22282016c53b03f200241ee83cd005a07a43dc87c50d561d5c32b88a90453124c7da4183805200241ee889b05e222b2016c30107721832004c00907360fdc11480090b2616143468607047e08f465b8f6919260ae44374023870e0fc2004c1830c06002200dc45b097d00261148241004600b41218009070a1b7c1e0880111220ec40ff884f0376093a004c2290482090c00d83b100120fda00dc3ef078a006c016913d030220646f1422983060fc41d983c1078a08a444780e1015a20c411f8243047a1b0c35f8681113622741b2889107a614e429587d50f921e2435686230ab9038611f823d01c108a6301818280131a34004418390fa060c2c98585047e09e43038e20830708f42c985850c0e384206fc4871f4502262a2910c80531b0c014917d0052045428e8ee10b0a006c0168597047a060406f865501122014400881b0c561ffa06fc1150b0a006c296910d0a16107c25d4089805a006c0c085850b2e195406f80890d6504562468fa28113161400d8023085a02240548421094d037e2c285970caa220443a83250cbd00a60168ee10036060c1e281810d8616142cb80290a921fbc88685690846037c40287f71036057c3c740df845222fc42181550f1d00a6770802907020cba014c02d00463b840dd86c30ada147400d802903060f1406f83930b1a0904052849b068e046c08a8473188d126e36180ad005a3b8400d81810b0a08fc2cb823d0a8644248ba87ef0a06108c26d86851ed2220443a87ff064a185a0c1c51d0d863b8411f801b0482008c0168243047a00a4894849b0302037c89a85030a02141c28483b107be0f740dd90e50fae136c0c186851ed21f4c3ec41838c1e060a3ebc241226a1424121850707620f7c1ee90e50a3a006c014849b01be3b8401183470fa7029408d449b8d86126a1a3c6c31dc21f6c3e983470fad14761e1851c8f1f200c6ef44a7847a363c6c08def1b36129c45f46b3803600b40c385850b2e195440788b511d2056432f451d8b261614359449b8a8a14bc88481fd1dc2006c01685972206061c3c7849b0abe0e6c1e58f550a3908a611486168fbb47a46c48e1f04fa383a3eac7071d9e40e487646b38c0a3e5234bcc251f8916762969172865f08fc011802d04860f6c406832e8307060c40443639d9e1c1c1dc903920623a2a1a3c7eb0faa14ac8b383d907a21fcc38f87dc865f08fc121859c863719841a6422982ae056441b4183830608a44028363005a0cbc12080230486326c1d883df037621540c78de88453207c40a8363005a006c0c18181065e0904121831b076208a40aa8dd484530d1c4258301045243744214229a16e21141e68301092608a4768916d0a02211c29c83ed89ae136432b818d22b908a6249867b004600b426e84d7045206ea18dc5150d2e143c62b831b02aa19ec42590b709ae21121a3c23f004600b41f686b3037637a470c83471c69207e71b836386c60dc41b987fe86c7060c402837510e90cbe0fe8183065e00b401181ff0376006c0fe818106c6207c404883911660ddc0aa8c54903f07fc40f880510aa0dd40c78c76903f08fc11e837119ca09e46654363805a006c0fe81810ffe20b443a887902aa0dcc62a432f874207fc1b14183803600b4121823d06620cbc329818286c708fc011802d04860d8a40cc88f10020554418436386c620368928364900722e432388f68c57091c315434d86020d323fec60312d103861a1886e803f007c00a80e083bf077c32647f58cde3ce467147efa21a19521f4c5270e5908ae0c884eb156904161f4810504551fb629791728fd3) (ReplayFast.packedGroup 6 0xec07c809280c302f472d85dd047e000c7218cc102863f5403f8c5d1c6a000416782991c2a399c0ed80611b8e02dc5e18dbc80c3000c72184470076018408f808f012236f437180510de63ffc01840bd806a000c72180bd1b3a399c726819d00ce3f5471a82990cbe024a07cc23305261c6a05ec03508be399c3a6819c815f1a2c73c4035806a010e3468e7c806b02bc6e38043006a367471a8299017a393207bc44b1ccd02f62ee90071ce2000c72184350076053437286e31e6e3dac8e68fe91c2a436473a40af808600d46ce8e350bba000c7218cc100fa41840008e75053238548038e4d1ce210d403385cf239a3db4215404380863932049ce7900db1a1c73e4043806a3674033842d1c6a000c7218e67084e1d643b08f150dda2f246028e792192385201ac23f00f2012c7a482cf006a1d340a1809f085a00c408b80fd1c9a02bc6e3806d1fea109a01ac0791e92177469c83e31982147470a8df7212e0d9c01a842d1c9a01c40018e43084e15bc3ac4035809608fc03c85dd1a720c240188f491982147470a8e670006390c74380fd049a393421884dd15ee2dbc1238b268007000c6ce8035123a39b201ccfad1c9900d607b80430007393400180931cda00e470a90ab1c6a330402c80f91bee161471282870286399c0ed823d198610fc0908dc700f602dc00e8dbd017a00d486d8f710dc6131476b8fd70676071411384b5217d048601c8e15012639b4660800300b203e46fb85851c4a399c21f90ab1c6a0a1c0ed86f7023a437c39440f98006024c7368e67007238548558e3503b602040c681f309ba067414c89c8807304a400180931cda399c02c8e4d00de39e401c8e350b6a107c2168fd51bee067414781d100ce1dec2c140398b5a00e460283170526433a049c00301ee10b40908e251c9a17240378e791cce024c70a829701f21e140ed81d10f3638d46fb8f6b00fe0d5c6818f428243024c039c0731c29024e0498121000509266048e66812703dc2168e35053e000c0498dbd049638942e586410b2e385437590c90491092e07b842d1c9a019c601824b1c29024e07b842d012638d47128641006f38542078036812738d43138e75053e4184049424b853a39342e4823f01ee10b400185c3082238d41258dbd006a048c7b9424b9c9a172407b842d049637dc7338727093a42fa125c29d000602dc049cdc7023a399c72685c901ee10b400181db01261bac03782498f4240fc73c40f781ee0dbc2f280031db61a4207bc0031c6a03dc0908e1481ef38d40398e250492367413280f700060164733824b1bee2efc37e807f06ae15f47a184210a9e12c48fa4265838e03e4726424b88aa07444e14249800608d4094c0731c4903de00180f71c6a048470a829704fe367411a8e248243170c20840f78006016414f82950512367470a8e250c56170c85a817904b101967c28e248007000c6e38065011739b43188e5b0c4e03da001c0651cda022c00180439b3a116c1254003811610b40018e1500ca39b41488de10086053409086e51ce23cdc2dd877d05623c0c0fd412180ca029e3168e6c8117000c70a80651cda022c6ce80610c5a39c41708dbd18061104726408b809e18b47e18e70806f18b4738400380ca39b46f085c3000600f401b8dbd1b3a022c712895d0e521d7c72680a71cb6116c7f7408b8b86016c6608079081e1a2473885e10c4a39d2001c5c300b633040018d9d011601e43448e4d0bc239d479c842d178e36f420780cd8c4a39c2045c0031b3a01947368e2512ba1ca43af8e4d014e396c22d8f388007170c02d80651cda378408e829d011607540e48e351bee000c712895d0e521bac8ea91d080070d5c03f826f1f12393416785c50882000a045ce4d1e7210b414e90e70dc63dac030901080cb39346f080651cb642c422c8dbd123a3ce46ce8e150116399a032c0651b8e01b42da8de1024204a43c08cc1085a11746ce8e67006e03340eb8e25011a1b943718f371ed610a42138571033a01fc7ea858d1c6a3854146909a82530194240847880cb3784032807b00ea01f46fb8d9d1c9a389401b828304c901967338e4d025238541248d9d1982163471282831bc2075c01b8065087e3f42124ccc10b1a389402d845d01520b643058e4d1cb610dc1c48e4d08ba16d471a82810e561e0473a41299bc204a472d90b108b236f47268e6701163674027860a81170adc021828f0246075c0338c13011639e43728f3704921a2c71a41299cce01cc7128267059a04a48368d9c82530a3c094845112ad0b366f08043085a11746ce8e4d051e04a481390611ce9099e0848d4084cb171c733407380e63932125c6311cb507ee3138e7480e701cc0fd8d9d087e399a0fdc07303f6390c121c4311ccd07ee48e85a281ef11cc73a40738b46175c0398279048a0b7c6ce81fb1cb603dc22f82671c861d4c8588e71058e36f4121824b12ce1c6476b82f704c9099e2d182df1b3a07ec72d845f01ee09e43598267059a38d216fc03906f2396c16f8dbd024603321bcc0390252033216fc0390b4609e48588e430b5e410438c83791ece0b7c73845a39cda168c21e8e668b47168c13c8f9c83f707ec3188e6c83f709e47408dc700ea07ec6de8049208204ac38c8f9f20ce390a0fdc2790e5639d45e78e4308ba421401f837917d639c207bc5d704f2))))) (q (q (q (ReplayFast.packedGroup 6 0x37c27284e711e620448c882db116e1cdc465423390c2069448487bd07f611cc14984011c8d069604483ff080a0a1429e81a503ee14a413f8769051e08cc2728275047a12ac254818d0cc2052c0af863f214e21642d38856846714f40ce87710112037c42e90a7031a09d411984e7119644ac408428f850a14f404481a50a5207dc0ce871104fe1c1436180df07b219b41478811184640744659177116d0a3e0d283d9050a14f4044852903ee0674388866d04fe1da43b1820505260ffc202840109ca115c13a823d095602040c681990cae052c147838b03d5069614b82850a7a1b0c04480df11ca20fc272852f01ee0a5443081a5102d0a5e361851f22650a4e3618292852b02241ff8405080240d41e2814b21de12ac3b4876f04fe133c0fc866110b10a4e240856c851f02243fc880b02be09cc403428b8cae08f2142c26511f909fe20284030a7a1d0a044c08911f108f62028401047909d629e823484cb1b0c13242678c9a14ac822426581be0ffc7348e4522ea106c36588f90b7e378c2528e7a849b23e44a78816849721844718816846b1014200823481c33b3c383864d01c23b7a124c5431f8d090e2658782847f19dc114423d833a431a11ac19d0ee213420d2c53f03f2101420184e707d20692119c4050802198426a422783f2101420184ff0e2e08820d2c7710349083e05181348407100472441fb83f2101420185410fd20fa4075871108a507262969148834b1014200819109a1067e2a79142833b100c202872c833713bc5e6858b0f8213ec3b68028832b14e429d8ac8829b1d6c27784f6827b46bc2294129806206040c380d51ee9048e02b905682430f2c10c411f86e245c208ec6bf0c11044e089811d1356057c4fc411d82aa056452e4113949627b40ab8b6c81f717cc7ec40b782563592004c009016d028600480a081f3002439d40f780121ed2074c0090405039e0048408803b002400e40cd80121dd2062c0090ee502fe0048766817b00243ae40b18012192a057c0090ea9029e00481a4813f00243a8409380121d2a048c009069d023e0048748811b00240cf408b80121d1203ec009093501e6004873280e7002438e407180121b1a036c0090b3100c6004803080cf140411740658906478a031c52d0ad501868d380611d4e09f46d84061852e09fc6d3405f831e097c6fd40538d021e62023c6cf19e23a141458e90808b14e401d404387ae0b42020c3d70a460b4201dc48523c500e62919131179900de76687c51f8a457c3c140358926152c8fa403383ce1a346cf82831c4d00168ab91990d69000e03480b1205d00060018e43000239b400284491ccd00160008003000a119c01a4005800239b400285c91c99001601980031c86000473685a1006e00e40018e43000239b42d0879d1e2a104c24e879b1ed600cc7338e4d000a2f6c7d58e791bc237dc0f180c502861c8470a40378006390c0008e6d008236f402380368067000473680331ce207ec0008e6d1982330c14e828505220a6c6ce8e251c2a38d402680e704e900d601a8d9d0076000414e8e6c807739340018e43006a36740008f3d1cd900d67338035000239b472685c90006390c337874d2032378201ac0011cda00d41488e14806b00d471280011cda000c026829b1c6a399c1fc8f57046a067425f811309ba2e9201ac0011cda0a1472680351d02371a01ac001011500ce0538001800238940398e67006a367472690eb047a00ec0008e250006390c0218de1215643240198e79098a13742d584a11f0601dc0a1809f0eb21b1c78a8052808701b401d80031c86010c71a8e790b563c242628044808700d46ce8e4d0076000471280031c860fe402140538f2e36f2022c0011c4a393401d80031c8600cc6f0806d0087175473c40339c6a000471280351b3a39342eb90eb05b20f1c01d80031c86330c8648e7909421c9c6fb803315be40941f2403b8006390c73384311c9900d602180351c9a000471280031c8600ec02287610dda0922022c00100c900d600180f71c8500060228e15006a36740018e43000237841478e4d086a019c02f8195015e38d2022c045006a36746608123023a36f46e3805300fa10e2022c061006a36740018e43000237840228e4d086a019c04686e51e2a2f040494061806a36740008de103aa072471a8fd51bed00d60018e430002378402285dd1982147470a80351b7a01846e380631b8e36f472d80031c860adc60e86f10e9e2fbc2218e6680c7117c8038e711c9a000c721824317f501862ee90611cea18a472d845f200e033201ac0031c86330428e8e150b5e01e47a485dd1a720f8c19d80011bc20124031803520c20b7409584b71d0e0294726842d0342399c6fb807100c1018e22f8cc8806b371c72d80351c9a37dc03480031c86330428e8e150b5e177469c833b000237842178e6700c306740cd40358006390c660851d1c2a00046f08fd51c6a39342178e67051a422a000c5dd047e000c6608cc3006a131405e80011b3a01e469c804b1cce3d241f1819d0286078c04f8adf06ba00c407d8ed3055a142c280850d076202fc10783a9065603a2000c0bd1cb6000c7218cc1010200ec22380611bee018c0478e15215600048648e3500fa39e40e7878d0b56023409e86e4811f01846fb80bd1cb6023c021c0431c69023e0018e43088e) (q (ReplayFast.packedGroup 6 0x17c42d286330cca1eac3ca823904760e42002c99514ce08445ac8005186e055c560400594ce08445db854516b2055c56086c30d82427419c8005171e017c57e41578a921b0c2ca9103030a378c0aa815716f909d60ab8fda83a309d4108828b21e60f143619129228a3ec473481bf1b3e07446fc428b932a2b043f683c50d8644a40df8df9031e2d2c61b8b9a84eb03dc108424b8a562fca11fc4711de108f618089f0842308d4118821081930324596423596b20bdc4ca422d87ae456a10bc53b007508465da82170e8e2b0429d8995042e08445038523090a00ec30d89d88423085c5608995045a40a41c08523046a2e6c2428210846b148c119c4850c3508b629d899500762cb2113cefb0f11085e4ca821716b20d644ca421785ee2a7a10ac3e10d7e45ea0c5c37b0315080e35f90f68293463c137807f2059029e35f913c813f05ec771918502e2140c06a809f00ce0e740a480a68123154404841fb9f523d7a048c6b90cce02420e6c8db0f8106e603481a781e6067e3838007077e14ac326820b027e00f4377419d87b207e476687c5068a1cfa0c5c3c106061dfc0444161870e3f02044c7110f921e0c7e28657031a09ca008c6c32251001e008823301121494202840303ee001c82c8537039a08b2003c22d05da001c0c58867002306741164007811208b40cf81c7046614940fb85790022001c2028575080614dc27182350e821f0476f863f07161afc34a868f239e0c640fd8160833f067c4848203031608cc0ce82ed0429067604482330a4a07dc0dc819d0f12069c2ae41b9837208ca0e6c18b05da219a0dcc53705da23f20d3c2330aee12143f0418b811208cc292828b046614ec044852503ee101420181a7077e13fc3a0819d0e1a1f043c4820b1dbe1574060818b03721204119848509061f9c10b88ea834f08cc29d80890a4a07dc20284030e821f040d3916b0399069e119853b034d073604483bf011207dc20184050466149429d87410f82451c04482330a4a14ec201840503ee12fc3a087c118c6022411985250a76100c20281f709fe1c3410580c1045a07341ea83d1114a233c78585a704b6225c15e86bf1c2d073604482330a4a14ec201840503ee13fc3868209044e06340e68817071607ba116c19f121106e60cf822d0465069e0a58234833f067c1c581c70466022429284050806471c13a870d0f921a940dc8209029608fc125886111fa069c11e423f8112100c20282330a4a06e40cf838b04ea1c34104814b238e1c4434b41b9877e02220cfc817046602242928405080607dc29c905909de09d43868bf3052a0f641e9829710ca067c46088d3037208fa14bc0890466149413a870d071a08240a58297051e22ea14bc3d3119d0a562028403046602248e387c90a721ab429281f70f1215743a087c107310a3e32985a684eb0224119852503ee1014201853909fd099e2a8879f012219ac35c42658ce619a4036424d892621da11fc67704e508d604481f7080a100c1334217814604ea05cc54b23ea13748cf896c8113022448180b9107d067e0cf84ef042d067e40e84eb121905f68dc847a817309940be819f017108b611684ef09d6244c176890c845b209c40e82ed042f138c41040b98172205c27788f88173148c1e2821709e213ac05c822d10d624640fc853b033a1c447af823f11bd08b617686bf10ce3314894853b033a23543888f5e842f0f1441382ed0d7e208466290f7225214dc0ce87fb10161c4461140b9846a23cc05c8918842b1fec275886683f712cc3d48648833f09940be894f033e0bb4484419f8d622464271891282fb09940be88fd09d6138c126417d82fa14e429184050806067c10b8c9507260ecc31f91c10d3e1ee43a181f910c1067e0be88f9033e06a48e083cd0a721014200840309ba195c35587c919420fa20cfc1c70a72148c0cf8171070a07bc0c6824b07b2089a0cfc5390a46067c3c387b90aba2f3424081fb10ad07b60b88dab230a039c0d6809703d905f629c852304ca1014201881709e213bc0be822d10ca07e41ec87430f0e0852116c4ef238a234c1e985390a4608540cf8786842b14e429184050806157424082150e5a1f2435586ad0cae18446bd4215880232820cfc4050802100c650874282fb14e429184050806067c0fc83d90e5a1f240be419f833e0f4c43091c50172232a0cfc28f1406124c29c88570a9608a433b885906e60c041f6417d852a1aaa05cc54f1406124c29881fd02fa3b442af84bb042a193c1c9839b082e12bc11780b900f105f62a7849302fa08b46058079033d08b62a784930a6207f41168ed30f2601e41d1900a84cb09d411985230a7210142018264852b195c114429382f6022a13ac83f04ea0224484829305da245a149c52305da1afc14590f710cd0a3e2a780f88517101420181f90a764162142c499036605a4819427f87be023213ac2330a6e1014201852304cb32ac82c423d92121d5c46742358aaa03e61e283df01f108ce0448902834b0f7c03390348223097c0884089840608cc0d286c30112037c14284e511e61e9441d423384ca23f40d282330a7e08f413a823504fe0644413427f834a08cc11e82750a7e08d40cc88df07b60634044852903ee1b0c1bf90ef072a0a2c1b34235811214a40fb823484eb14fc044852903ee0a2c360423d8112) (ReplayFast.packedGroup 6 0x106a214c7111d9a1c1c767878723ad106e8238cfb1c52364c1438e1a81271214291809305ba12541bc402787e245e41ef8026810f0bb404391a10aae123c05583810d1a33ec72981e70736364c22a8af2880336e474c85650d02415c26e802f004d021e0558557091e46841cd8d931c52076c1cc808705ea278a1ccc523085226fa186c401208e33ec1c588e305da155c24791a11c36370c71481290512394c340824d00022b4472b41298a4604a2126cfa50f01053674a852301260e642ae82dd0f0e2874571814d049a0c32200c0ab0aae10e21f6c3a91d72189c75e43a98c4a18b475d420184023cca1abd0fd058d0c6631a844e83e3152c0f842f382420b2407d860483e31e641d484791ef619cc0c1c5f90c41023e03b84dc80eb023c1c380750159033e1408da881272a240128a7a80eb023c1c386f502c20f0c2ab817b07e2024c1ce839f04a23be42158357091e033c7cd83ed00ea1a0423340cf8aae0d5c247808f02c20f0c8bc82ed070e0fc41ce839f19f610b424082510dea3be40bd80930632148c0f88d6d08be01dc26e8d7d0cae25b430882f3030613bc0678e1d1c923a046e241f182f6024c18c86f50a46119c0f8868109ba3fcc8d1818d0c22106c277840086af023c215838707860fc41ce82510dea0e7c77c817b012645e418c816119e60d5c711846307da46841cd86811c521aa487f43579ada02ac03b835688570f0c1c3817b012645e418c854b02c20bb483c82190016140c28291a3004e13620c1c183169210040c78a9c85e70bcc16e879113d510060c1840119ba2a7220dc2f305ba33744f543ed9f3601ec26e43a98a0635f47da8ee90cee009a179c2f313790e664df82dd136504a620d82dd15b5023e0949145011d048616485bd0585023e09483c3225204a41e1808f038e0e2c003832b19f6103c71b8e27085a028406a8e4f1b7e08648f68f850a061d846be86ed03c6367c14390da811f152c09481fd0676023c2498531045240143358265055617e42fd408f82520cec04782ed07860e6471b81211afa33ec71382871b3e01dc6b643998a4612141f6842b06190d4631b90368677023c67b840f036e124c09041b7885a389c7278f850ebe1e84734854b09b23ed47dd867f0d0a41c41cc8e7b1cde011c3c2408f83fa0f0c2a783df11c603e4117840f238a0d2c0d991ed036e023a094c1fd078604a415383dd205245e434183059f6a145431d83b085e711f45584129825214c424981fd0a9608a4802867b0d0612e411fc3c307e20e7c80082c4825304a433b9047075104a6179848502522d5c29183c308660e2c003832b088e0cec06a82a9047e08648f680eb0a0635f47da818d03c61a041a8830503ce29ea223c39b09da2d3a219c54b05e612140948b570a460f0c21981210a7615743c38ecd086a0fc41e68221031a136221cc48f1c4510d62a5868309ad10ce54a835d13690fb618683ed137d0bce24281290a460b741798a80885710ac214c0251399060e0ca855d0f0e3b340c18025159104a61ef854f045e0d2c8f683c31b46238c0d9812901f247140fe8557085110ae1ae802515d910a602583c3024e06dc2474321860205541904421877e1082213c5030a0247d2210c7c923b21f32204c0291e261d6a202c40509da102220dca9b0827010c5624119830a04646f1441188222672207c557081d104649f90d11309103e8d08f2a881326740128978880b25d401289908807100c20284330b811016725844d1b21100e71c8e3f0882363a200cb97020e2b2208cc119127a24ac0aa898087ff0b7c6be43f980f63c9a1cdc557091e468472843798a762862186cadd06b22a0a0dbc49706f20c341cd408f836e023a1f6c35d15ad0fa67678949179a25121f2c92d09de26721d4c1211f690e8e2819094833724b44ce898502b224b44ce819b13090e6e32883688733415c1c8d00108cd0e3633d868306650b2e310800b05950d2e06a834a86ff022c1bdc4991af90de63bc804b08cd0da62f585ed00d90d9e33984dc86bb05640cd435788c21a0426e434f8a2635621a5c0dd00f10b2e15582ca867325b46be42df835a0ce211ac0d50469032632d80c8830f2f342428f1c82430f2c28184990242157c06e8186852712043f442859d9a1f147e287830cae33b2049c54f050a0a4c04982df073e368c35b434584be3f8219dc03119c21a0c0504339834600c2195c1a302c607ba18cc17b0631028601880a123390c660b88dab230a035401881ad0f4d0c2616182c70b6243ea120c37304810b86142817b012606de04581b700f21adc11f42df847e01e2149c28505250b7629d86e103050a76308896c846b03740184005846a3b840024235932a08d417f82fd15a508d64ca823505fe2c1a11ac005132a0a7411a42d1876e082a166c58120550af65548647158d08de11b834a856f0e2c81442ad80563bdc5e6429d8a460e2c1ee83c307e6430434c86bf21260a7414fcefb0f120da214eca17046629d214bc7071b690a562808c3a811b0f7c003808c851705c40f7400782de03748f64003800e000a11bc007046d074600386d682af001c3b240c9800e15ea02fc0070da500164fe81d1132a299c10880050d86055c560805f1e362eda02fc007077e07dc82583d901921c1438685611d9a1f143e18d090f06462c76f8c630b9a))) (q (q (ReplayFast.packedGroup 6 0xf6c1c086772146026a14bc52307ae1a942bb854b052e26e40158615004a1f2c7a884810e7213bc0458abf0206124c8a182f11f6a063454686570cee0f0c558829d1e4e0d34552800d870e003214bc02b004a1f342408715052d0afe88d8f6885332cf45f98a40852f14ec1ea82230c1a0882145c48919fd0a0e14182d705aa372a143c5390aba1e1c766854b227e1e447e2851310e10a0e75082d31b9909de2418ab6847f120c52d408f8ce6023a10ac62f0751042e1e5810a83e30edc19041e3870a0a2a0dec4e30fa106de273871282fb0f4c0be41af803600120cdc3c10429060e1df87d482fb064c18d40e9878e03a20acc483174505362418b4e824b006c4b4411b8f921c443c1918b1f8a114c32b8611031a03ac0be40fb87b203ea08cc1551fb503ee2a58ecd0f8a088c11080eb031a11e47bd86110d5e138200fd1b71ea203ac00f40bb891211e204dc229019901e603c822e8117060c339879880ef191c1b9830102b213f202dc4891ab1014e4cc861512ed006e00d914500a60adc00d405380a6006c24984352051014e00d816105da006c1ee82a700a6148c0cd853900b601dc2ad855d123e120469587e91f6e0b8c1a740778f0e1e2466b83e880b708c400d404784ee35f2013cecf00b5007e30884788037007c89e801f05da011c045849311c6014c1c58035004e108c7da86570d0219ec4ac8e9903c6006c0c180eb13322fdc03b4027806a007c1c5808b00a6155c01383050fea4684247812505b2046a045c3c319f60f6c08c407785ea250a023c54b003e053424b8523014a0e2c17688e307860fc41e680470d020da45fe8fb519c201dc2f99079017608d4045848101f5011e1e183f1079a0e7c029801f11c62564291854b03ce3da404d90bf08c2120402380fb01d60cac11a82f2829b014c17685230736468420241258aae468424782ca823306bc67d814d19a61372067c0cf1d3a0a0c6d740cf8532033a07dc053003e238c764852305620afc023855d01d61e1c3c48ecd0f8a088407d806912fa1fc40d3893e814b411c67d4077803e238c029851312da35640758481008f0afc16283d907aa25f200fc3c3003e01dc09280531c4e44a4249840f0846256402383f51c6e0f7c143838f1b3d011e7da854b070e1a140db8325008e0f7c6d191531c2d01de00f83c3014a007c02983c305da01dc71381bd02320fd471b83df050e1aec6cf4119803e0f0c8948053070e0cec08c41bd803e014c1768e27198e01dc1fe81bd1c6e0a1c1448d9f1cde02ac22f81f0837b014c1768523003e0e1c0cd840f070e014c17683fd1d92007c66383c32252152c0f881b71cd21204289891f037a1572092ccfb1ff219dc1c0807f2185011e1c8804680ef256c290835680b7451c14b40278a460bfa00fc3c30a96016c249917900ee108c7da868307e2009c1cf83df003e0bca03bc3c322f2152c02d8035066e124c176805303fa280c298842301f208a42919005071e1a0c3408339047e119a02dc54b05da014c1e1852306ae45e467d81250a7201dc1f881bb07420f7c48f8fb70a2644fc3c3855d090207c435d805a80ef1a0c346803309ba01dc7b4435792a2258482a833d8c2a130219cc0ab060a0bfa19bcc5d22850c1674c8f4f0ac90bfe4ab895112c2120c01242c7884200aa092c97d07ca25844c6825f1c3903ee07d818d02490b161bc82bf928600944a64183a0a2060a155cf390f660b120c1c54b08f23ba47bd818281db17cc2ec862080eb0f7c03a407780ee454a02fc0ef01da017a14ec07b1e5106ee70e82811c5505362a584dd09b20ce41af85e30a2e3552092c4dd0672195c30886a68237386c8a68e28821f2804562916f1725042e0b5823481f73edc14e8cdc819b03345d9408b8a9611e423b8ff308de022a066cb7b06ba2802045c5df1f15007e7dd801f021501d62a5822f0366022a029c053228a01d2052d12919f501d602980ad07160e1c02983c3225201d42a580cd07ee0e7c07d82f3014a007c8a18fbb021743840dd40fb9e4236e48a840a58a960bb403a8053070e0e2c08580cd07860fdc0878497073e44a467d82f3003e3594052836920be03ec162410f8aae123a085c38b00a601d417683c3019a0fdc1d081f11b723e448328126819b014c1e19048816f013c7a040a588ce11a485f84810fba0532043cd9f1b7e049472e4053860a014c176811a80b745e467d80330801014e03a808711c6153c02982ed0786043c24b805b016e454c05282c3058e013c02583a505560da4230848106ae15f42dc8f4b066e12fc7b4839905ee0afc30b8b5680b7042c47183c3019a009c26e868106fe119c02d8366819b0f0c341868d1f6a119c0668493217e0d9a165ce531c520a2470d41c39dbe29aa094c1c31b0236340ec8d9480a70bb402988e302370bfc094405380ea0bb41e1917900a63fb41fe82cb067a454c6be84dd003e25b4341800b20f1014e1e1807522f233ec04382ed00a612041fe814d0066079c2b283f102361a1c340839d003e417c26e8f2706650d9e02a841906ad014e02984688253121409442cb86ce007c03b82ca86cf3fb46b281bb059735f41b382cb12d90c362c485ee810f021c182c3dd02c20a9c1e183f122f21a0c2a58c510609024e34186fd09b9021e1768557061a03ac04388e30716353c04991a1091e) (ReplayFast.packedGroup 6 0x3cd459d431d804e1f22182c99d0eae262217fcfbf03e90bce3e2875717190b9e1d682e685af0f1488d42d5834242b20c0c01503010afe244808a8553432412c809d03e90a6603f81f28527028c68a428f9b9e41bc099422d845a1f2209ac48102690a2e1c18fe684cb1504852425f820600c211dc489027108e6244869a8423025c018417586063df204ac489012905960b281750061083e244820e83ff1c3c61141fb855245820f0c23904761cfa0efc52f232d070e15184a683270efc1de89a282a70ee41df89a6827b185436e40798a9e01e2087c5492219021e4ff80870afe1b0c60b89d4810f1b0c087808713720f0c1ef89c5228a27941fa90a70f7a04f450086151cee4184713825f225227ca09ec9c507f61b04830835b1c4e097c4f940878d8624a404387ed228a04f45004087925226b40438a01209604f661b89e4810f086c49483fb228a27940788dc91e4211cc043410f8db2455450089ad021e279409e814d8aee26e209ed18d0f921f3424587070e2a04f41d3410fa2aa26b436c8a01220a412c4dc40e9831a0922022c1e9161d00a6014819b001d00a6014800f040603a2014c10f008a00342ab82110a4609943c4870705fe148c132878b0e0613ac0a68b67032600a4573414d8a4609943c5870309d6093c52a81930052288a087c0e9063a003a074c045001a06fc007810f01d2064c0c88ab0821f2e3c560818f01d31afc6fc407d890a25da022d089001f003403e8bb7029a2e4c0c984eb0a46099408787890f163b3c38181e91662003c07482931331003e29182650f123b3c0f48b310f161c0c38387870e6a064c2758537120e29ac0e184090c9a0e9c63181df02a603042fe86010bfe3c2c5808b5d03c2011432e8663001d0536006807d176e148c13287890e0e3b3c0668a6b038619345f9863f0296169c5bd41079dee07a203ec523001a041c0fd82650f0e1f143ab807d005608c45a3407d819a003408381fb04ca1e1c3e287570f123b3c383807d14aa0e9c7758c630056030458e85fd1e162d1a03ec00d020e07ec13287891d9e1e1c3e281ff005607a41c0814d078213cc519807d1481053676781e90e0e0534814829883f715dc00241078a4607ec083809304ca1e1c3e287891d9e07a454683cb0eae45e45584107801a07ec560800505162e3c0df916f031e041c2778cdd0c462ebc6f987af0afd0a2e1e283811f0e2bf417a8b5883f7148c147828b012609943c387890f8a1c1c767875705e63bac55881fb15190a3e2918539001a299c56083bf08122ebc14b8bf30c9a2ddc0a5828f070e06fc30742978a721c14383870d0f8a1e243e1918b207a1572149c02916010a2e535809314250a1e1e2911484db1b5428c8c6107cd09a6323912083bf0dcc0ef42658a6e1f8a115c3c3225907ee1e384f283c3064c014416b80fe3d22096c00d000904961c0902881d30f7c06d8a7923da140434c8da31e8608ba066c3c522f102ee308901e812b040c16b409387b208aa00fc07d075e03a2006c01f05da280429c800d003624a401d89d480db12148dd400d803e0bb4500800d012a26e40848293003e003404a89b90a460bb450085390c36478c4ea402981060dd40f0401f801a08c400f82ed0052006c4cc8ac5042e2cc200fc029003614e400f8a8d0076251a00fc0290a46007c2428286803f0f6403684812362007c277899280db04b40924029801a0f74176806d158a00a41e28f190d321a341c380cd160207ec049402985da29ac291853b02d600a42ae8bb3090205642498035017604247da86191dd20994058826882d714ec3c387891d9a1c1c7af83ab172613d45bd406d801a0f740368699070e07ec0b58a8105f62a320b5c3dd0d320e1c0fd8f190d0614e416a87870f7200a40f4829681270afc0b5826d012501b600685230212152c1458a1306422ac41e98305090209dc05d86110c32187424b8f5106d201b42778461082a2afa182cab11426148c29c83dd0aba11f43c387890c223b347678f5b1dd60c12190c54b0a7219dc2049023157d0a2e00683dd02120c8419284810906046c767828b0c223d6c05d8b251dd608fa145ccdd031a063c1458b86864b0c8429185390aba186c3c387891d9a3b3c7af83051dd62952190c5230a720e0433b869d0f0e1574240879886373c440f44305951a3d7c58e42ff92762fcc4bf42f394262fcc552414d829a28ca174c9d5125246ec4d642d7813204e216acecd19da3f12080c3cb01b63bbc30283cb054e036c09040fd81fa040401840e986fa03a20fdc2a703f50b4e30880bb821202ea0b5c3c5236605ac07342cb8c220ba2162c18f07a20462131c18d1fb507ee1e280db07de098c8f641118546442a022c3750221003616281fb001a0b144bb801b008a2c3a162c523001a0b1417682f71331073624281cd03d10b160068043053b0bc40924297951a46c4595414d97e62c52043c6bb010d0036291800d029a07ee1768b5c829b00344f28577153607ec5a784f122de05345a341fb87b212248d8801f09de2d5a0a6c577153614ec0a691e3161e026e1e19178801b148c14b8577001a0bb4562400d852e00341768a00801b14ec14b85770a960bb404d84f109de2e8c5d984890926108c04584d70206195c33b8f291e4e2e4c0fd8b7b0782003204dc2ed052e15dc759810f031a)) (q (ReplayFast.packedGroup 6 0x28ea116c37d014e08b2136c2a5000908b647182eb04da15dc11882f7045a2ecc00283df0aa608bc0c68f3505e62c7c18087571f2e40e43e442f3a37e0bcc382422d84620bdc17581f704da15dc4bc8995045a25aa175ca6504db09b411890d105ed09b6471823105ee15dc175826d0db50bae53a82a58ac606f2116cf35133a26241168304853b121423f426d89c600120c5c4e30b2105e629b804482eb1e1c3c487c51d9e07a418e408981120c3c0bc818a81130224187817905ee2a32044c01f01123344187801f011205e401383890d6205d417882a48113148c18781790112062e1788026811305e417580890d7e09b2044c2eb06060c3c00f838902f201a426283c1091a0db404481bd053a062c51a436d87b60f0418187870f12336c2798a3a85d70a947de801e854b0c3c0bc8069004e007c20583d5098a0a94175836c854b1314152829c86db0cf45914369807624ba192c53915890bae6a48199053a2ad2152c4e31a922c7a14ecb3309c62cda102c3690d21064e1df87071d9e349c10440c98a4603220bcd183003d055e29d806c82073f14001845281131b240de8a3480bf017c152401f81120c3c0bc801f01120c3c0bc810307d600a414e81371371040e044830f02f2007c04481af0a6e00a414e82c70a4615743c38ecd1372308c4f940b383f2156c3c38ecd0f120f647a8857308a63f141b685f10b9a1964266815720b202cc37c408983360224501829d06ce064c187817907ba0e1c0148a0102060c0c66d8787037a039a0c9c0291371022614e8029033600344dc83250782064c04489d91346352410289d281130c3c0bc83dd03d2180c3dc8ecf08ca3b343e280891f8a1e0c26582eb13e907be29183bf03dd022e29d81e90116478a09bc029001a040c09b4367801a04da190d00f0f110c764e9875713b90c6e1dd852504110b1e2428928853b0c3c118817882ff16042be867882f30bdc05e80690052066c14e817913720f04500808909e626b20bcc29d02fe148c500817906790a7608189b8847f13e46c341eb83d22a3a0bcc4e313f5040e4f98d491401039e01489fa81af0f842514069817a0bdc0348ac101ae04dc1e081af1de60e741c283e1091a0c84291853b02e22edc1638bae81af02f403482f11659032629d831b0ab5022e2408ecf023501a60068385020602f4064806902f216a43fa4069870a035c1768523022e0f040b880e7011601a418e918c80d3241c5d98ba309da01a2073c38501ae0bb4291817107aa07ac30a918d19ba039c3e441eb8a762cc45d98263008a2e8a0b8ca6b0c2a009466e823f031a16da073c707031a13243d340d79b5605c48c280d101ae039c16f809703d5032608180bd0a46032414e4107820e24fa0f7c2970411040e05e82f7001a0e1417683670a462b14012848104ee040c0f785a9014601bc2314211813a08421b3c2ed0a46104c4a3434d801207ca19cc94d1436306454943218dd206ba17fc3bf08510b762928521142904de01489fc820704dc3fa408b8a960e246d5863d0912022c05181ef08d2040c231806f06d201c485f8ec70ce907be244808b0146118c08180ff217e059419a413d8c060ef409e40c9890a0b72034c52507aa14ec55a91b70ab601a407987891d9e032209bc4930a9612240518463082e0ffc23880ff08ed0326775819e817b009c59e40bb8fba1a34222404589da0d02013c33705ee066c02283c10712148c5ae853915360f6405d86e91482009c38887891f8a114c2ae818d01d612040f781f3026e098c04b80d3017902ee54d8b5d0a4601141e081af01760324102c4f3011103266a4833912e502ee0d78d49078202ec064834d148607b6181848c8193253c21d8b48817735241ec84e3156a15cc0c6865704e6078c51f4045953602ec022853b071203240f68b0f07b214ec1c4820509062d3c131c5a90146052c13181f2840b14ec8f141ed962601947758b550f82137c2d440c98a76108417f918b019201f48dd8052819314ec21082ff23161e0c2e683d9077e0814291888912c6121414b86130aba0de48ee83a70c9a0c84300803d02a20d9c02f80c8808b011405dc40b16ad01161c7852307120e44771817103da2d741ec8045090216a41bf91b71ea203ac05d43918a7628b45248603077a478c0f4846509021ee407d84e314890e3e03e80458a76148c2ae87891d9e01121bfc4e309da2d421b3cb0d183225ca1a6ca491a9228fa1a0c52303d2120c89843218f121e1c1c383c107b60c0c2798cdb14910bfe4be803b16250bde2bb82ff05ee0d044b888e3167e14dc1a683c306ce28f4292838f168612142ae87870f8a1d5c190436785fe02341a6c2f705fe0d044b88b0b069a28f419591be869b0df417f43398a4614dc242855d0f0e1f145ae8757168d0bfe17b834d05ee066c19c42f78aee0bfc17b82f512a50bde17b836706fe0f0c1c7c6bf224d0dfe17f804116f50bde17f82f686fb0e2c1ad436785fe00a44f7435f807628ba17bc2f705e225921aed0e31dbe28ba1a7c34320de3a6217fc19b06820d3a04fc3851dc605c48c2809f0a020bfc7b2434f869e0e1c01489ad06b70f7c34c41079262041c015435783d224c21a7c577001e0c94292804312510d3601489de8677293c2718a4c8673003c4f2433780522792195cefd03d10c960148a008643) (ReplayFast.packedGroup 6 0x2562022c045005606a4358805101420c9401d40a18d620e2c1e28ec9129a2f343dc87c517fe3e1c4a140518352022417e8944808b02840158051008a0324068c2ed04d9032601580a100a20114868802b01420144022853b05d62f3415287b9050a0012022c53b011201b40224051814200ac04480c901a20bb435f800509c6191c301805081a3022401580a101920ed420880ff014b029480e84e301a21c1207fc3570f720a94068c285132903260f487b90f821db40de899505da0a144c240a18a4200ac0d4808901a2032405082ed000a14dc271829c81434344050836881a324bc86889448193283403685390a6e2ab41768aa8814b14840af822c814314e429d833880af3a541a040519d8646947604047a1f241bc0fa404586be24d2016c0a3069a16a2015c1a9008a1ac4015838b00a2028c0f9818d0a4603241da8abf1766180c0f486dd0f7218447668225091203ac23c402b814a138c022838b00a216a40b781630a460f147c386b101fe0ed4015802d008e02840688f0f0a0a180c09a86dc808f0294022852309c60af4015402d83f20ed41c585a902de058c051857f078a3e1c35880890c0607a43dc82bd01420a2c0688f0f0a06140402382d7235a2bc457183d1022100ae02286b1078a0e2c7c380510b52058c0b780a3035207a43dc87c500ae00ac54f80a10516034454b8f0f07a6141401681358c22016a02bc057159903fe1c580a303e606340d48089017a2a9415d8b8300af028407f82be80a306a402286b1011202941e2838b1f0e015c2bf85230192014455f8bb3026a180c09e83c507163e1c16b904715ba2d2412383711d1104d6274813d16bd03260448b7480af13b4028c523156e2e8c09e8b4e808b014402b80c9008a0ed408b838b05da148c09a81a30b52052c195831a83470ed40c48ba9027f180c0f481ef027a04fc19f41898a76019209aca71027a180c52186dd023f3e1c30880e3872e0e22028c0a500ae0324022808907160bb482380e30b5216dc0a5818d0346062402890d10a42047c0f487b91d9a083a08fca59023e28aa071c4ed011612f202bc0c9008a0ed40d4813503ee015c0f587b90f8a0bb48238ac9156600ac18083d3153a1cfc1c8802c80af06a40648045014a13b41c780a3071616a404483990346062402b857f0c06038c54041c585e229ea0d0c31114fd04d60d482dd019201140528a1509da0e2c8238a110b52283c0a5917106e2282a064c0c9008a0ed405281a90112068486885230a7604d40e280651749071627481e90f723b341218c23097a42245c441a18716087c53684e903d229743dc80a3038a16a476681f3031a06840c48051041e4224538421f871613b42718bcd14be1ee405181c50b523b340f9818d03420624028908914ea083e11280eb041d04d6051853b071607142d481f3029606340d0818900a2082438287071d9a1e2410f855d01d604d2064c1a9008a0294301838b0112032456384e9071e028c2d490f9150615fc07140c989c62b02022c0a503520224064825505da0114176838b0a7607a48f180650f823b3c24085610636052c2d4811b097901161de85230a76294c0228603027a1b7416980bc84ab02240d480a501920cec1c580a704aa2df45c081e904f7090c3dc42558a7613b42718b6f17060f6413140c9954e0e2c27684e315462aa42d485b7034606240288292814b032417680a4845b14ec190855a814b03241c582550afe08b40d4808905ae02941d0853b04f60e6c0f487b91602403456d427b8afe131c7568e8d1d4609ec57343a1954a2a041cdc2470c063a3212ac1a90736032482383a10716045c12a83a50196288a1d2c38b0192411c1d242558112095458043a18a462ac45098abf07422a021a0c34114410e960448255848e06ec12a8e0c8743057c08f439b811215fc2638e6087330e2c0f943918c220a841c4c109222508b61e281ab87163e1a064c0c90a4606ac11682bd878a1ac41c58bb71f0e04f45ac422d8a461ac421d83c507163e1c1168b47027a2e4a116c3d1186506ae29181a901122a9455f8ac10c8e12440f4818b0a6e1efc0a580390ed612a4206822c82f30d04301846514c5011652680451495032606480a7035605e41c585230352022484982bd071e16a405181f30342062402881e90f821db42ac848102750af60d48388835706a40d54179835202240e28179071e07a43df876b068213ec29b8a17158e0af4256438f88ea28421c4d093068105e65548aa702f22a8a0e2c38b0b52028c39781f3028607121c2c48f08f10dfe1ec91b709962fda18fc3b5048e0c7a1bec69d0f7108b6240857f04ee180c051846b03ea1a2c75f40fb81f63b343e2822d00090c7e1b8831e83c32a745e680bc80b3016423340cb8a7614942ad833d019504fe01e814f02061ee2065c7871d9a3f143c487070a4a0eec18d909f019604fc081cecd03f20f640f0810286db022458a42f383522a3216acaa309d22aa2121cecd0f8a08b61218fc4838706a450941ab81122a92018c38303560f8c16a80308353029c021405d882e12fc869805c8087010c2bb822d000a06a421140438086253c1164043838614dc11882f3060a14940368043161d0c160368b3085e7070c17e8a328387154c2bb82311dba0bdc49d81f7076e26644b4805312ee070c4c342eb8076)))) (q (q (ReplayFast.packedGroup 6 0x3e9c105815b029e0c4c061803513e5034e063892305ea2482068c0c1018e002c00d80050a6e03444da89230a4612142ae87870d7e3b3461191ab13c1034606380d106b226e2068c00b1251031e8a780c18182080c0608003018e26944e78c190aee248a060c6bf23560bb406080c780060bc44ea40c1800626d44f089e7139e07fc0f44073894238ca02fc371047900e628082188017001c1b3802d0052001c00f89ef0d7e0a944fd800b0aa246ac01c908d13e60dbc7fe402d800e0d9c003801f005227bc0148007140201cc02f83c5014245e4016405f801600a40038117135a017c82589d480e700a40038a01000e00a400589e500e626b4066813680e7002c003802900ae045c4098615231a04f466e87c9032e069c1bf402d86de002c014800714020cbc4f9400b800e00a40a6400780060f0c1c583f1079a029c0d58065000e00b4005853b00e612040ac8483018e30c406087c90e22046c3568453044218445238b44818f000c1e18073000e002c240838b07e20f34063813880e7002c29d80030716001c292855d0f1201cc060c70707860fc41ce8c91074e1dfc83d80c080e7002c29d80070a4a000c2ae87890e0e0f0c1c583f1079a0de407581f5040e04ca005c003005a0f0c05381ab2182001c55b800b01a601ca016c38b047200b4149407380060f0c05381ab2182002c13b8007158a01cc3dc87c10f8a1db45ff8f59153901ce29281e1067a13b455f400b80060f0c1c583f1073e0aac8608277007a0e7405381ab227a0194068800b03e602fc0d690930716000c1e18065227a029c86081ab07e20e7c01e827705560e7406880ef0017025c6188073097e193c15486871fbe0b0c1a1800b026204ac1418a7a81df000c1e190c104ee00f41c580070a4a07cc0fa80bf029606b407787890ab213a456040ef9d9e1c1c1df8c63041a17f4060c0c120f1038e18c830d0ca9034e29b8539032a01148688aac81a30f1c24640cba002309a063c0eb0a76149411183790e2212043838c650275001e00183c3018e1b1406d8213000e04cc0b180c9807a097a063c00307160f0c86080a7018e284c2918170818f290405cc2b70005022e293917080ef0b1c04340698a4e09a2032c3c320b9017629d826480af148c0434051817a2d02018c2b1006101161878068804f0c3c013400f838e003a01ec0d303f500a60e38028806b0f3c11b402b8ce602e2012c3b900ed000e01881a90006253c0128a8d0a7600d4044896914662c5444983bf090a0d648ee855d0bfe1e1c3c487071d9e0b447d38edf018e030c0a5814f0c7e0c4c25f802b0716096c59886bf06c50096022803d0a76000c0128031129e28cc59883d90716098a01ec03105e500960018051022e00c4001894f03522a3429d803501122cc45198b15164a0edc241829703de082c2ae803d029e00943c340358a4a28ca012c025020500c61c5800300720174018853b006a015c8df91bb237a1c1424080fb0609015e018805d000600d402b91b1000a017e0f4827b0195015e4cc803580620eec292838b006a16a40a5832b041100c602e821700060e2c018803987c200e2018c00300ae253c1ab87b90f8a0e2c01a805d020e24fc49987830cae039408680c5006224dc3ab800509260ffa02bc0a70006253c5358003129e00d4051838b03e6148c0c6805d077a180c0f4813d0dba1ee43088ecd044a03ac02b82fb1439015e1ee8f31035500d602e805f02ae00d402b898e80bf00d402e853b0006253c02b803b127100d60018051022e017404480350a4a0eec17d818915ca04fc57d40578312017201ac05d0006253c0d4808900be0ed403282fb1456015c291813d09d2180c50e8a270dba0f740d590470c220e5c01a8c4680cb14ec53181e902f2022c3dc824314bd017e17d8a1e80bb06a402e805f1832251a02fc003129e070a02ec05f000606a40448065014601744a7838b0d7e2a942d48e371c2e091c0a5831718e2282a032c05f035202241c582ed0d7e39a402382d51c2e068412384e9150901761298dcf21f2017202fc003035202241c5804700be028c06285a903e6059c03281c50aca05ac7d7406581fa08ea02fc2fb1d2a019453f404587c20114001405187c201161c580398d7e099a015cecd03f20f64229805f0e7d000e001802b1655000e015800307160f147c3836d00720ab458740398056000c3588b308007011401580030072034429d8521030e014201cc02b008a000c86880c905da00ac0228003071614ec0d48089043e28dc01c818b0906052c2d48a30819300ac0228003071614ec8688a3b179a1ee43e28bff2316047c51640a581c63e1a001c53b011228bc17f83bf111a07e4290800312ca0d6424280bd0aba47743c485ff0e0e3b3c0c983a704120d7406380c302a2127c82c80a50e8e2c6a052c45308da03bc0e840038112223408b8003014e2c6a001c53b08420bfc1df852103de2ffc14b84531f8a05440ae8003074d0146498896f076e0292022c2f3005700ac0d4804500a21ac40ca803a805706a402280510056252429186b1133a0e2c09e897901430f7434c4051808a00ac0d480890142085c02840a1929214ec29181e90f721f043b6855b01420014176828508210286766824318461044844898880a328540368537032a0bb45634045808a14ec015803b05f6) (q (ReplayFast.packedGroup 6 0x58e0018c4c82bb000c4dd415b8006276a0acc0031315055e001897a82a7000c588415180062a820a7c00313d105360018b4c827f000c5ce41378006266a09ac00316c104b60018b34823f000c5d5411b80062ed2088c003177904360018abc820f000c55541038006231207fc003163103f6001898281f7000c5c240f580062822079c003135d03c60018b2081df000c54840e980062cba073c0031105038600189ca81a7000c58340d180062baa065c00315c1031e0018ad4818b000c54340c380062bba060c00314a102fe0018b08817b000c58240b9800628a2059c00312bd02c60018af8813f000c5b1409380062d92048c003167102360018bac8117000c5d0408980062dc203ec00316a501de0018b2880db0f642a080e10f921c443c182210cae03a202fc39320ed015e0018a6880a7000c561404580062b2c5678d1d1541010e0018a6121a22e9a020c00316f100ee001914a806f0f2c35b8235058500b600189831316022c4cd400b80164654016401f8c8e007a01ac00315fd00b600186cc801744dc001800b005a01444bd803180060bba016c003001610ec4a786b1005a027c5b48b7f170a0234293875716321f241de8603191100b600186b1005a0bbc001894b131635244cf402d8006260c5b48aab170a03c430a917e803f35a434f400b801603dc0018b5b00061ac48a5801e8053000c5dc401f8006267c68e894f0f9214cc4cd401b80062e4200bc003132d002e89b800a801f000c5ad400b8006452c005400d80062ec2005c003077225ec4a5894f0a7e1ac44cd899f0c8e149c88c8bfe800f03d4001c003003e460c00640038016000c0078029002e306458a4003801e000c00b800713dd003e0018017003600d40074007835e13ac01d4003802e003400183c3000e4304016904b154900b600b80030786003400390c10a46006c49a82331419001e0038537001a000c1e18523002e006c01a8985053e294a014c01712fd003e00789a6802f002c0168017006200a402b85390036003403b82e90aba476c3c440318052006c4d6402d805a005e00b8525000e14dc001800d0062005c01b8003001a0f0c82590c1128d00de00b8525000e14dc001800d01a200c61e1829e802f005c00385370006006c291804300620f0c86084850aba1e1c1218a128063006c49d402d8052011200bc00b0062005c0208539005a14942ad87870f121f1438383ab007600dc01a8757063a46fc493402d806e00c402085230a72156c3c387c5002e006c3ab89a9012600b45074041802e0104021c017003600d401489b0806300c4021852500a614e42ad87890e0e0eac01d805f237a275202fc707075624a2029c0310086010601d8041025900ee006803b035d010e018804300a6148c29c855b0f123b3c02f8029003607344d1405f80360d5a029c38120520032021c01b006a24fc02181af039a28ea021c381003600d449f800d0a6e40a41754041806a14dc127892d237a277201dc3c3044e1b2201bc00706cd00c600687010005006e01a800f0035009e6a480048037006c08b800d008200c40208037004e14e400b801b022e00d42428523007615744e9878902ea0f4c76780050a362f3432b822913ad010601b801b022e06bc0138017090a14e402b855d0f0e1f143ab89f2806f0e040218041002e009c00d800d006e08c44dc40378afe015c29c811700ee15743c387c5001a0f8c2ab83d906f21e0c8c5803719b603ac32b861104d60c2c157838501620812021c00d054e005c02b80270a72006c08b80770aba1e1c1f1838119ae0d6c4dc4041802e006c08b801f018627ba018c231012100b6118800c804f00d400b8a008037002c494801781720032003c003000e06ba006c035001e005c19b8027002e003429c801b005a1bec01a8043139e01b44d2402d804e15dc1ef8553002e0bdc491802d1e6a2544117897306e20d1a016c01700be248a00dc017004e006c4f24017805a009c2bb80c7004e15dc17b8f3504fe00c40bb8015002e155c1c580bf018a01348d0848f1c1638a418a8dd88063000c0d7802702920bdc1c582a5131231cc4ad402d8082003601a800f0062011401382f7061e00d4016800d000a0a9402985370772148c03e838b011212142ae87890e0e3b3c0c1864d01961a7a044c03514d501f601a802d01a1014e01a8bb2806300c40608045806a2802018c02705ee00d4016800d000a0a945d94027801600d40188027158a010454d4031928e009e018802706b2011402980d11a92022400f83c703da261a029c08905620114013801f0a7603445ff86150f921f3466e87150eda06340cb8453037a03cc3f2819f03c624f2018c53b001a00c41ac80bd00fa148c1dc80050aba1e1c3c48ecf0d3e1a843228053048602ca029c03516b900c64bb853b01a2148c0068995006a031c018897f00a61f7c1528bff19ba264c3e4837f032e253c079819f1275034601a8998818f00a449440c3801a001415280e681833c94001401b811a000a006c00d0036000a01ac74700690246001808913a2249410b89b680bf06bc0014035805203442bb80d10406030400d80050a6e031c06882f7061e15541f0852301a6121435f8511211a195c0a980910b361b9c2ff89e5061e054c29b855d0f0e1e2439a80351342017c4d440359d9e1a7c32187072072) (ReplayFast.packedGroup 6 0x174c361808a807b022c361819b011645d4045852d0782194c1c386950d1e176c33c83070c720cb4198401380ee022c361803d0e0a3b3400980bd00860194034808b0e0a3b340218065070e022c01684c50d86004c53f85d3155e02ba021c04300c6022c361803d002602f4034caa3021e02e40404063811600b455b4043807a1c14766821b00c60bb40218b871a122e8a021c08b0d860e0433b86930d1e16cc0218b17005d010e33b82ed01161b0c01e87051d9a2dcc7e2818d0492010a031c08b0d86004c5b783c1070e44a457b8b8b015d00f63828ecd011600f4361806900ee0194002807d0c8e018c5d2406598461b4403240698026000c034808b021e1b0c05e8a5b02aa0c3c0098081830a378a034c08b0d8600f438687c30e0a1cd43e280bd14b62aec0348ba302fa34747758b8715322a2c1c083f280d3022c384876b007a2aec034859d157101f638687c3017a3b7c52d4065970e0b6c5d1403d81161b0c03e8b870116150c05e8a5b076e0c3c38487310e06004c176800302aa0dcc01e81f1048a023455b83df214e043c884818d030a109c0ee8dd5010239fc032867d23521f72046c7090e6202f452d83b7007a0dcc0aa83010e061c1439a8ecd031e0f44684834903ba09f457d407d81160c3c1c086770d261a3c2d9917501c501de00980028087150c1c0867709b646e41d185170175004e89e80770d8602f452d88e300262e1c021811f1dd61ee43e287570d7e023203bc6bf0d8602f452d80431dd61ee4301833f021a0efc0098b87011a0acc0ce4043814a01da009c6c300260f6c05e8bdf0b3e0c0c02140138d86029403b80bd14b6047c35f808d1dd61ee43e28d1d00fa004c00b82f9016102f689b808a81771a3c1a886928173052c8888112815f174c5c381bf1f65029601d8001002d00660cd8018813b14ac09e8058812f0f440fc873f0542087203cc0130d8627da009c0cd024a027403c8657002602e406380bf077e14ac2bb86030d4214d406240138702025c03c86df239e0d3c1b081050dbe025c1c08079239e004c04e8657015e0292009c04700263822057c6df00f2025c1c091cf069e0d840098e0921f2183a052c0af02b902763388078812f025c0b983dd06de40a434c80790cae1b7c338809d0166029406282fb01dd02ce05f82fb012102963c187c92072015a04ec0c1020e03fc05280fa812f0dbc81483dd0d3201e432b86df0ce2019c2bb809d015e0ddc06080ff01f6180c04b40af81e6056c07a80a58a6a3baa04ec107018a0ddc0ae4079870201e4052409786fa318a03cc0790159020e0778cdd012101ee17d815a80f31b0c1f18f8707860ecc308869902c601e41e48577018a187c36e80be80f33e1c1e1857f02c61b7c1f1839506ca0b8c147807880eb01d4146829b1d1d01e6708828d1c5d01d675782911d11019e06380e101723fdc068406586aa15a2030c03b00c100c60a78031026901862bb801680b318548c68cdd1f2606e43e440519bea398c0e98e30809705ec1e380db042605a40648ee914f1012605d856480230f1400840238782008a01cc2f505e2031a01bc6871fc900b63618594804b34e414c8f88803b007411f81db03b235fa00ecd851bfa075c6e840198d7e001a004c3df0ba2002400c83c507fa30ec281854f11c60f7c6d18d6d0049006600c800911c6000c1ef854f045e03e48e280f7078a0d2c109814b0aee0564059837505c200b200cc00907fa007400c8074806305341208050803b0f14004811707fa007461d8503004b43dc1ad800911c6000c1ef854f045e03e48e280f7078a058c2bf83870d1a446c7f8806101a2030c12080bc803b045c00483df0a9e08bc0d980f91b4603dc1e2834b04260d6c09381e5091e00dc18480588033012c02491ec801315dc002800b0062413446c800901060f142a98509003a084a004c0310aee001400583df078a002400c80dd007208ba004c577000a002c0018231006203dc0048149209a2364012815902ae31f40594025878a00940a1801d00ca00e2012c0f700f247b2004c3df20d20f141ef803100ce03542bb80050016000c11880f70f46002403d903500f208d4085851f02b2055c04b8137079e0a842738025070e03f2041c0310aee001400583df078a00648168295045d019e10c80670a02368a018c3df20d215dc002800b036206d43d68577000a002c0d881b5000603dc01891ed046a3efc1c081630afe38bc6cc81d51bb900c61c080f70aee06d401a80050016130c00b8003010600c46c683770081019e10982191e86019a00ec3df1eca00741174079822e03541ef80dd00f200140059035034a14040578da3038243dc1ad8117000a002c346826f1fda079c01a409787be0f140fe80971eca08bc0a3801d0762141c81a409787be0f14280850f040240d2032c3df1b6608d201ec30102aa4352000c00107860e2c1f8839f007a01940ba81f280cb0b7c04e80d9224607d2000c57700a6019400d83c307160fc41f08001017e352408d400187860e2c1f883e1073a02b47c38065007a025c00082f50126198404f4097a33205fc3408e990686025c04e825902ca0e32044c21507da18a43188ec48087010c0444175807a027416f837b042105c604b8f4a82df14fc0c88274810f0e7c840805e8007000c043416b800628120b3c003221d))) (q (q (ReplayFast.packedGroup 6 0x417400a80348003000400180570076005c03c9047014e0294004809305e20242004c0a50076005c053807900c2002402287c701dd0026295803b002e029403c800f027a03a2000c0210006015c000838b014e02941ee91831f0e0e5c019800901860bec0784009816601843ab853d0f921f3476787151dd603bc01680ff001230d2000c38b0076005c0008027003a029c005834300863a6200ac01d004a09c4137857d0b0e005412b8074804b007401d802b002d008600e803b002e000c1c580a50042009467d802700570d0c74c80a31d4a004c75382811d5d009e06382f101950096176838b1f0e0ecc02b8021014a460c02382cf003a01842bf8075018a02fc02a83c918c6059c2a086dd004a1ee43088ecd005500860528162803b00dc01385dd0076005c02483db00f20e047a58c5d0d32012c01080070bba31748c3801d0005012e2e9868104e50126013910107ba0c9c01180270bba3e24024807f084a00dc01d80170042019c03d801d01a237e200ec68d003901260138c4322020f0c0b087cf209e418a01bc0370706009c2ee803b002e01240b885dd18ba07ca024c037007601e400b4037804e17741c58024805b018407780f1033204b2013c027006e0b640cd8027006e0b6401d801700460f7436f802d014a01340308387009202a47a7836b049a023c001816b009604c465e90788093009c01b82d9070e00ec00b8023073a00b41e380ad0d0e0ccc34083dd073e1b7c052806108be026479384dd000605ac02580ed016e0b24024807100ae05b416082f5013e054404980e30269012e02886291bd90126013803705b200b401d801701b6012c83c8489197900de01b80490d1a001a024c037009200b41e180270076005c8148ef5010e0374098812b01da11e201bc023070e00dc0564049845600b2019c0d305f604b2016c0610076005c01c8049227a00b4312803505f6054c0ad806300f20344041402d809244f401691cf009e0184019848705da04740b581bf0f623812019c03900ae018401d801700aa0bec04880ef02a6056c03c80d10065012601c802d009e015c01390eb0d1a1afc024806b1d1201542d887b10c0e0bec2fb919b02a501ae01c803b002e18bc01a8e0b05f604bc2a68152809300e4013803b002e012415c862f006a054c13c8e97025e1532024c03900aa0bec13c81531d360f742d8804880ab0184062806d019500b6027805700c200e402a86bf00d60a3406380c5019602fc1df852b057200b436e406d817e00b42f4406b804e43ac01a82811c0d01561b780ac809f009c87581630afe013c1b780a100720384065404f8afe058c01390eb0072015434682871d56013c749405581423a2474d804f84f2032a024c5870f620b34173403f877e0dcc1808097049500ce01d801705963372018cfc5005100be030803b018a039c065809d017d00b601d82cb002d009e01a80490076005c01980cf05ea0bec01681bb0d0e028434c802702a60f6c50186e9000642fc0a6813506ea01cc6d2402d8d0e1a0403080570d7e009c0178fc1029a05440a98093196a02942a087111ebe053a013d00121ea048c81480a5013612fc018401fa3ce3a7a008c04f00a9002607583b703ee0c047cb86610eae3c8c3e4825d04c23b3c1728eeb02a50016002897f0012066c4cc4009800a25fc0088987002e1b0c1c38009128e009c49d8d49132a01b44c9806f1cd20ca47224011800a035c4bf40058022000c00f8999002e1b0c1c58005228a02f44bb895900160d144c34005802e0014004894707b20c3c0fc896901ca1ff42bf8dc11d620ad40238e92803f0ee4004894703f2005c2a382db05da1fb44c3899512760c041e881990a7e14ac1f086c12326443432b83c3132625a43fe86470922057c35187b90f7e1f0439a876f02821cfc3a187310ac20d4c26a80b505460c8c18f9107007e01aa008c009128e005c008899905b60bb44c389950a7e0b143f6893a802300244a38017002226540ef893b00da43444c940118012251c2a083d9002e06442c98119130e004449d4009802e15240048003003e25fc0168987238a265488681b7132500b600f897f0012000c00b8549221a09044c9401f805a005a004c017001200b44bf4009802e44ac4c380a71332238c4ca8009127614ac1df8549221a007c4c9405580aa04ea04bc0970e0903ce030805281c70f640b740b7816e12246ff40b7a09e18bc700406f81c6005c079806f066a02dc03b40f381c6005c079806f80de1b0c8c040f399d2038e79c8017039242fa06bc0d7002d009e1e080e3002e00244a381df0d8644a4013898681c7005c3f6899881c30a041468e8281bb0e4c88f4043a0de43ac02190e8816336540588d9081af1b0c2e940d5a18a107409d40d18aee014c0c7801a8193163c0a2865081830e4c37f407d80fa367a005cc31053209ba002c52f0016442400240bd878643ba009c5e7002502ee2208012817310fc00940b1887a004a057c437002502362188012811710bc009408588aa004a010c02103010206221801280fb0214009407783ea04a4001401d880e00740e581d3039e360a034c0691caa18c473540698c5a18bc7294065837e05ac701406381ae001a021c17f190100f62018013807a2dac03b8013017a092c52d403d807a004c05e8a5b00ee1d6c5cf403d807a) (ReplayFast.packedGroup 4 0x54000801b0482003200ac0090081004e07980190012001c158803b0026040c02c80fa802703cc000801904961c143e2801e801703240804009870e00ec00b86df000e008c010805f073a094480180150002071c030800914f2140c280800b09b205aa005c01d1be2189c6fa400982c2000401d80170dbe006400380230042017c005839d04a218142fa9003079a005400e805701a200bc004805b002637c2010c03b002e001c06d80570032008c1ce82510dbe00540b08001003a00840688de91bce37c4144802e804300ec00b80070dbe03640b0801d186209bc04a841f0079007e8c68028802b0e1c003803b002e008c00a805f073e0f1c09086050bea400c36f8001038e018400f813307f201da00fc001038e01847dd81bf0076005c02d836a802b00ec00b800701b6015c0c6801902c20e1c0058cb50e2200c2005c06102a20bd4062400980ba05840038001196a1f24388866d02222ffc04f400782c600241ee80230012007401d80170afe002c044861d07ba001c03c81090002071c030801500421a0c14781391a72007c318879900c9007e2bf801f006900867c38008802b002401d801700f2030469c8138801700ec00b84890afe007473580130069001e25180068013003c178803902a50006000800307160f147c380a502c6)) (q (ReplayFast.packedGroup 3 0x3c00980190012004479d4009801200342694019801a001c03440178032365c72f80b91c95003600b800c802b02ac004c00f0012001c00980d4801b003448e8008801b0024003813b002a00348624009800e002200cc0b1010a02ec7244009801238f4724808b1ca1000606f8000802f045400040159f720002009c5670001003e2a28000801b14b4000400b8d860002004c0091c8e023471d4009815e020471c40078916000601d8017000e00241e1800d07ba01e400081fd01b6002c8f6400180ae0184029803b002e003403c83dd003200240038001209603ec01f813e801b003c003803b002e004c02b80cd0f5e) (ReplayFast.packedGroup 1 0xa00040014005801602b2001c003002e0e2c00a40038716001400a868d00fa000a002c005000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24896 : (runProg 6 (evenMask 217) (s24896,get4 s24896 0) p24896).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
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
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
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
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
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
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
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
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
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
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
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
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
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
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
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
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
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
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h16 h24 h38 h56 h62 h64 h80 h84 h96 h99 h102 h103 h108 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have good : Claims4 f s24896 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4062,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u109 (R u93 Z663 93) 109),(R (R Z5028 u38 38) u102 102),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6042 u16 16) u80 80),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u62 (R u56 Z2745 56) 62),(R Z7378 u108 108),(R u62 (R u56 Z2745 56) 62),(R u62 (R u56 Z2745 56) 62)⟩⟩,⟨⟨Z141,(R Z4286 u84 84),Z141,Z141⟩,⟨(R u24 Z994 24),(R (R (R Z5199 u38 38) u84 84) u102 102),(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z2030,Z6262,Z2030,Z2030⟩,⟨(R u124 Z3083 124),Z7495,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z332,(R (R Z4602 u38 38) u102 102),Z332,Z332⟩,⟨(R u29 Z1255 29),(R (R (R Z5389 u38 38) u84 84) u102 102),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2313 109),Z6436,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3427⟩,⟨⟨Z506,Z4831,Z506,Z506⟩,⟨(R u124 (R u96 Z1446 96) 124),Z5637,(R u124 (R u96 Z1446 96) 124),(R u124 (R u96 Z1446 96) 124)⟩,⟨(R u113 Z2508 113),(R (R Z6749 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4099,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z747 u16 16),(R Z5078 u84 84),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1762,Z6088,Z1762,Z1762⟩,⟨(R Z2835 u120 120),(R (R Z7418 u16 16) u80 80),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z182,Z4374,Z182,Z182⟩,⟨Z1042,Z5230,Z1042,Z1042⟩,⟨Z2150,(R (R (R Z6313 u16 16) u80 80) u99 99),Z2150,Z2150⟩,⟨(R (R u62 (R Z3182 u61 61) 62) u64 64),Z7608,(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u24 Z363 24),(R Z4735 u84 84),(R u24 Z363 24),(R u24 Z363 24)⟩,⟨Z1330,Z5449,Z1330,Z1330⟩,⟨(R u45 Z2330 45),Z6524,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3496⟩,⟨⟨Z541,(R Z4905 u84 84),Z541,Z541⟩,⟨(R u93 Z1491 93),(R (R Z5756 u38 38) u102 102),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2525 49),Z6801,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3799⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4156 u38 38) u102 102),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z5106 u38 38) u102 102),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1828,(R Z6144 u108 108),Z1828,Z1828⟩,⟨(R u62 Z2952 62),(R (R Z7450 u16 16) u80 80),(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨Z247,Z4443,Z247,Z247⟩,⟨Z1140,(R (R Z5279 u38 38) u102 102),Z1140,Z1140⟩,⟨Z2187,(R (R Z6342 u16 16) u80 80),Z2187,Z2187⟩,⟨(R u96 Z3300 96),(R (R Z7826 u64 64) u108 108),(R u96 Z3300 96),(R u96 Z3300 96)⟩⟩,⟨⟨Z429,(R Z4768 u84 84),Z429,Z429⟩,⟨Z1369,Z5516,Z1369,Z1369⟩,⟨(R u45 Z2398 45),(R Z6570 u99 99),(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3591⟩,⟨⟨Z562,(R Z4939 u84 84),Z562,Z562⟩,⟨(R u96 (R u93 Z1527 93) 96),Z5958,(R u96 (R u93 Z1527 93) 96),(R u96 (R u93 Z1527 93) 96)⟩,⟨(R u113 Z2557 113),(R Z7030 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3878⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4219 u38 38) u102 102),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z953,Z5152,Z953,Z953⟩,⟨(R (R Z1865 u99 99) u108 108),Z6202,(R (R Z1865 u99 99) u108 108),(R (R Z1865 u99 99) u108 108)⟩,⟨Z3018,(R (R (R Z7469 u16 16) u80 80) u108 108),Z3018,Z3018⟩⟩,⟨⟨(R Z295 u102 102),Z4512,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1192,(R Z5335 u84 84),Z1192,Z1192⟩,⟨(R Z2241 u99 99),Z6394,(R Z2241 u99 99),(R Z2241 u99 99)⟩,Z3339⟩,⟨⟨Z483,(R Z4798 u84 84),Z483,Z483⟩,⟨Z1406,Z5567,Z1406,Z1406⟩,⟨(R (R Z2461 u16 16) u64 64),(R Z6630 u108 108),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,Z3651⟩,⟨⟨(R Z590 u16 16),Z4967,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u96 (R u93 Z1583 93) 96),(R Z6002 u108 108),(R u96 (R u93 Z1583 93) 96),(R u96 (R u93 Z1583 93) 96)⟩,⟨(R u113 Z2614 113),(R (R Z7200 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩,(R (R Z4015 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z4074,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z694 u16 16),Z5050,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6058,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2783 u102 102) u120 120),(R (R Z7400 u16 16) u80 80),(R (R Z2783 u102 102) u120 120),(R (R Z2783 u102 102) u120 120)⟩⟩,⟨⟨Z161,Z4313,Z161,Z161⟩,⟨Z998,(R Z5207 u84 84),Z998,Z998⟩,⟨(R u103 Z2063 103),Z6278,(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨(R u124 Z3091 124),Z7517,(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨(R u103 Z336 103),(R (R Z4619 u38 38) u102 102),(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R u93 Z1292 93),(R Z5411 u84 84),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2317 109),(R Z6446 u64 64),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3454⟩,⟨⟨Z510,Z4842,Z510,Z510⟩,⟨(R u124 Z1455 124),Z5665,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u113 Z2512 113),(R (R Z6779 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4120,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z769,(R Z5083 u84 84),Z769,Z769⟩,⟨(R Z1788 u39 39),Z6106,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u56 (R u24 Z2850 24) 56),(R (R Z7436 u16 16) u80 80),(R u56 (R u24 Z2850 24) 56),(R u56 (R u24 Z2850 24) 56)⟩⟩,⟨⟨(R Z191 u84 84),Z4398,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u93 Z1076 93),Z5241,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2157,(R (R Z6320 u16 16) u80 80),Z2157,Z2157⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7622 u64 64),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u24 Z372 24),(R (R Z4742 u38 38) u102 102),(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1349,Z5468,Z1349,Z1349⟩,⟨(R u45 Z2336 45),(R Z6536 u99 99),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3505⟩,⟨⟨Z545,Z4909,Z545,Z545⟩,⟨(R u93 Z1495 93),Z5773,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2529 49),(R Z6817 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3848⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4172,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z904,Z5114,Z904,Z904⟩,⟨Z1832,Z6172,Z1832,Z1832⟩,⟨(R Z2970 u60 60),(R (R (R (R Z7454 u16 16) u80 80) u99 99) u108 108),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z261,Z4468,Z261,Z261⟩,⟨(R Z1145 u88 88),Z5297,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2198,Z6350,Z2198,Z2198⟩,Z3319⟩,⟨⟨Z455,Z4777,Z455,Z455⟩,⟨Z1381,Z5525,Z1381,Z1381⟩,⟨(R u109 Z2412 109),(R Z6578 u99 99),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3620⟩,⟨⟨Z567,(R Z4946 u84 84),Z567,Z567⟩,⟨(R u93 Z1532 93),(R (R Z5970 u16 16) u80 80),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2578 49),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3882⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4232,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z979,(R (R Z5160 u38 38) u102 102),Z979,Z979⟩,⟨(R (R Z1869 u99 99) u108 108),Z6218,(R (R Z1869 u99 99) u108 108),(R (R Z1869 u99 99) u108 108)⟩,⟨(R u124 Z3028 124),(R (R (R (R Z7473 u16 16) u64 64) u80 80) u108 108),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R Z299 u102 102),Z4562,(R Z299 u102 102),(R Z299 u102 102)⟩,⟨(R Z1197 u88 88),(R Z5345 u84 84),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2247,Z6410,Z2247,Z2247⟩,Z3355⟩,⟨⟨Z491,(R (R Z4804 u38 38) u102 102),Z491,Z491⟩,⟨Z1410,Z5593,Z1410,Z1410⟩,⟨(R (R Z2484 u80 80) u108 108),(R (R Z6650 u64 64) u108 108),(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,Z3707⟩,⟨⟨Z605,Z4974,Z605,Z605⟩,⟨(R u93 Z1593 93),Z6012,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R Z2652 u60 60),(R (R Z7296 u16 16) u80 80),(R Z2652 u60 60),(R Z2652 u60 60)⟩,Z4024⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4083,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z715,Z5063,Z715,Z715⟩,⟨(R Z1735 u38 38),(R Z6068 u99 99),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2787,(R (R Z7406 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨Z165,Z4322,Z165,Z165⟩,⟨(R u24 Z1002 24),Z5217,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R u45 Z2084 45),(R (R Z6294 u16 16) u80 80),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u124 (R Z3102 u108 108) 124),(R Z7556 u64 64),(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩,⟨⟨(R u103 Z345 103),Z4656,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1309,Z5426,Z1309,Z1309⟩,⟨(R u109 Z2321 109),(R Z6498 u99 99),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3462⟩,⟨⟨Z519,Z4867,Z519,Z519⟩,⟨(R (R u29 Z1483 29) u61 61),(R (R Z5675 u38 38) u102 102),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u113 Z2516 113),(R (R (R Z6784 u16 16) u80 80) u99 99),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4130,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z774 u80 80),Z5092,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1820,Z6114,Z1820,Z1820⟩,⟨(R u56 (R u24 Z2859 24) 56),(R (R Z7440 u16 16) u80 80),(R u56 (R u24 Z2859 24) 56),(R u56 (R u24 Z2859 24) 56)⟩⟩,⟨⟨(R u1 Z195 1),Z4420,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1095,(R (R Z5249 u38 38) u102 102),Z1095,Z1095⟩,⟨Z2171,(R (R Z6326 u16 16) u80 80),Z2171,Z2171⟩,⟨Z3242,(R Z7726 u64 64),Z3242,Z3242⟩⟩,⟨⟨Z392,Z4753,Z392,Z392⟩,⟨Z1355,(R (R Z5480 u38 38) u102 102),Z1355,Z1355⟩,⟨(R u109 Z2362 109),(R Z6544 u108 108),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3566⟩,⟨⟨Z550,Z4920,Z550,Z550⟩,⟨(R u93 Z1499 93),(R (R Z5797 u38 38) u102 102),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2549 113),Z6869,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3856⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4198,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z927,Z5122,Z927,Z927⟩,⟨Z1836,Z6182,Z1836,Z1836⟩,⟨(R u124 Z2987 124),(R (R (R Z7461 u16 16) u80 80) u108 108),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z275,Z4486,Z275,Z275⟩,⟨(R u24 Z1152 24),(R (R (R Z5318 u38 38) u84 84) u102 102),(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨Z2211,(R Z6366 u99 99),Z2211,Z2211⟩,Z3324⟩,⟨⟨Z466,(R Z4785 u84 84),Z466,Z466⟩,⟨Z1385,Z5545,Z1385,Z1385⟩,⟨(R u109 (R u103 Z2422 103) 109),(R Z6588 u99 99),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,Z3637⟩,⟨⟨Z574,Z4953,Z574,Z574⟩,⟨(R u29 Z1565 29),Z5980,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2588 49),Z7177,(R u49 Z2588 49),(R u49 Z2588 49)⟩,(R (R Z3938 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4256 u84 84),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z984 u84 84),Z5177,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6238,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u124 Z3032 124),(R (R Z7481 u16 16) u80 80),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z308,Z4572,Z308,Z308⟩,⟨(R u56 (R u24 Z1205 24) 56),(R Z5362 u84 84),(R u56 (R u24 Z1205 24) 56),(R u56 (R u24 Z1205 24) 56)⟩,⟨Z2260,Z6418,Z2260,Z2260⟩,Z3375⟩,⟨⟨Z497,Z4813,Z497,Z497⟩,⟨Z1415,Z5612,Z1415,Z1415⟩,⟨(R u49 Z2490 49),Z6664,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3718⟩,⟨⟨(R Z615 u108 108),Z4986,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u96 (R (R Z1653 u80 80) u88 88) 96),Z6020,(R u96 (R (R Z1653 u80 80) u88 88) 96),(R u96 (R (R Z1653 u80 80) u88 88) 96)⟩,⟨(R u49 Z2682 49),(R (R Z7301 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z4045⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4088 u38 38) u102 102),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z721 u80 80),Z5068,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1754,Z6078,Z1754,Z1754⟩,⟨(R u103 Z2829 103),(R (R Z7412 u16 16) u80 80),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z174,(R (R Z4336 u38 38) u102 102),Z174,Z174⟩,⟨(R u24 Z1006 24),Z5225,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R u109 Z2122 109),(R (R Z6306 u16 16) u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7582,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z354,Z4691,Z354,Z354⟩,⟨Z1323,Z5438,Z1323,Z1323⟩,⟨(R u109 Z2325 109),Z6510,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3488⟩,⟨⟨Z531,(R (R Z4875 u38 38) u102 102),Z531,Z531⟩,⟨(R u93 Z1487 93),Z5693,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2521 113),(R (R Z6788 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3773⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4142,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z5097,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1824,Z6132,Z1824,Z1824⟩,⟨(R u113 Z2933 113),(R (R (R Z7444 u16 16) u80 80) u99 99),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4434 u38 38) u102 102),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u24 Z1108 24),Z5270,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R Z2183 u108 108),(R (R Z6334 u16 16) u80 80),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3260,Z7803,Z3260,Z3260⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z4758,(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1359,Z5502,Z1359,Z1359⟩,⟨(R u45 Z2385 45),Z6554,(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3575⟩,⟨⟨Z557,(R (R Z4928 u38 38) u102 102),Z557,Z557⟩,⟨(R u62 (R u29 Z1507 29) 62),(R (R Z5810 u38 38) u102 102),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u113 Z2553 113),(R (R Z6938 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4207,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z933 u84 84),Z5137,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1856,Z6194,Z1856,Z1856⟩,⟨Z3011,(R (R Z7465 u16 16) u80 80),Z3011,Z3011⟩⟩,⟨⟨Z285,Z4493,Z285,Z285⟩,⟨Z1160,(R Z5330 u84 84),Z1160,Z1160⟩,⟨(R (R Z2237 u99 99) u108 108),Z6382,(R (R Z2237 u99 99) u108 108),(R (R Z2237 u99 99) u108 108)⟩,Z3328⟩,⟨⟨Z475,(R (R (R Z4790 u38 38) u84 84) u102 102),Z475,Z475⟩,⟨Z1395,(R (R Z5553 u38 38) u102 102),Z1395,Z1395⟩,⟨(R Z2456 u64 64),(R Z6602 u108 108),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3644⟩,⟨⟨Z581,Z4960,Z581,Z581⟩,⟨(R u29 Z1569 29),Z5992,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2602 113),(R (R Z7194 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩,(R Z3986 u84 84)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4266 u84 84),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u24 Z990 24),(R Z5193 u84 84),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R u103 (R Z2026 u99 99) 103),Z6252,(R u103 (R Z2026 u99 99) 103),(R u103 (R Z2026 u99 99) 103)⟩,⟨Z3051,(R (R Z7486 u16 16) u80 80),Z3051,Z3051⟩⟩,⟨⟨(R Z323 u39 39),(R (R Z4595 u38 38) u102 102),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u24 Z1213 24),(R Z5377 u84 84),(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨(R u45 Z2298 45),Z6428,(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3401⟩,⟨⟨Z501,Z4819,Z501,Z501⟩,⟨(R Z1437 u60 60),(R (R Z5620 u38 38) u102 102),(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R u49 Z2502 49),Z6696,(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3729⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5014,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u96 (R (R Z1657 u80 80) u88 88) 96),(R Z6028 u64 64),(R u96 (R (R Z1657 u80 80) u88 88) 96),(R u96 (R (R Z1657 u80 80) u88 88) 96)⟩,⟨(R u113 Z2719 113),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z4051⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4068,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u109 (R u93 Z664 93) 109),Z5036,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6046,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u62 (R u56 Z2749 56) 62),Z7383,(R u62 (R u56 Z2749 56) 62),(R u62 (R u56 Z2749 56) 62)⟩⟩,⟨⟨Z158,(R Z4293 u84 84),Z158,Z158⟩,⟨(R u24 Z995 24),(R Z5201 u84 84),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R u56 Z2047 56),(R Z6268 u108 108),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u124 Z3085 124),Z7496,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R u103 Z333 103),(R (R Z4603 u38 38) u102 102),(R u103 Z333 103),(R u103 Z333 103)⟩,⟨(R u93 Z1281 93),(R Z5397 u84 84),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2314 109),Z6438,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3434⟩,⟨⟨Z507,Z4833,Z507,Z507⟩,⟨(R u124 Z1449 124),Z5642,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u113 Z2509 113),(R Z6757 u108 108),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4100,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z748 u16 16),(R (R (R Z5079 u38 38) u84 84) u102 102),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1763 u102 102),Z6090,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u56 Z2843 56),(R (R Z7419 u16 16) u80 80),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z185,Z4376,Z185,Z185⟩,⟨(R u29 Z1044 29),Z5237,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z2151,(R (R (R Z6314 u16 16) u80 80) u99 99),Z2151,Z2151⟩,⟨(R u62 (R Z3183 u61 61) 62),(R Z7613 u108 108),(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩,⟨⟨(R u24 Z365 24),Z4737,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1332,Z5453,Z1332,Z1332⟩,⟨(R u62 (R u45 Z2332 45) 62),Z6528,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,Z3498⟩,⟨⟨Z542,Z4906,Z542,Z542⟩,⟨(R u93 Z1492 93),(R (R Z5760 u38 38) u102 102),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2526 49),(R Z6805 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4162,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z5108,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1829,Z6146,Z1829,Z1829⟩,⟨(R u62 Z2953 62),(R (R Z7451 u16 16) u80 80),(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨Z249,Z4448,Z249,Z249⟩,⟨(R Z1142 u88 88),(R (R Z5280 u38 38) u102 102),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R Z2188 u108 108),(R (R Z6344 u16 16) u80 80),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u124 (R u96 Z3309 96) 124),(R (R Z7831 u64 64) u108 108),(R u124 (R u96 Z3309 96) 124),(R u124 (R u96 Z3309 96) 124)⟩⟩,⟨⟨(R u65 Z434 65),Z4770,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1370,Z5520,Z1370,Z1370⟩,⟨(R u109 Z2409 109),(R Z6572 u99 99),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3595⟩,⟨⟨Z563,(R Z4942 u84 84),Z563,Z563⟩,⟨(R u96 (R u93 Z1528 93) 96),Z5962,(R u96 (R u93 Z1528 93) 96),(R u96 (R u93 Z1528 93) 96)⟩,⟨(R u113 Z2558 113),(R (R Z7074 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3879⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4220 u38 38) u102 102),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z954,Z5156,Z954,Z954⟩,⟨(R (R Z1866 u99 99) u108 108),(R Z6206 u108 108),(R (R Z1866 u99 99) u108 108),(R (R Z1866 u99 99) u108 108)⟩,⟨Z3019,(R (R (R Z7470 u16 16) u80 80) u108 108),Z3019,Z3019⟩⟩,⟨⟨(R Z296 u102 102),(R (R Z4553 u38 38) u102 102),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1193,(R Z5339 u84 84),Z1193,Z1193⟩,⟨Z2243,(R Z6398 u64 64),Z2243,Z2243⟩,Z3351⟩,⟨⟨Z486,Z4799,Z486,Z486⟩,⟨Z1407,Z5572,Z1407,Z1407⟩,⟨Z2469,(R Z6632 u108 108),Z2469,Z2469⟩,Z3652⟩,⟨⟨Z593,Z4969,Z593,Z593⟩,⟨(R u93 Z1590 93),(R Z6004 u108 108),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2616 113),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩,(R (R Z4016 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4075,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z695 u16 16),(R Z5057 u84 84),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6062,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R (R Z2784 u102 102) u120 120) u126 126),(R (R Z7403 u16 16) u80 80),(R (R (R Z2784 u102 102) u120 120) u126 126),(R (R (R Z2784 u102 102) u120 120) u126 126)⟩⟩,⟨⟨Z162,Z4314,Z162,Z162⟩,⟨Z999,Z5212,Z999,Z999⟩,⟨(R u103 Z2065 103),Z6282,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u124 Z3093 124),(R Z7521 u64 64),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R u103 Z341 103),(R (R Z4620 u38 38) u102 102),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u93 Z1293 93),Z5418,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2318 109),(R Z6448 u64 64),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3456⟩,⟨⟨Z511,Z4844,Z511,Z511⟩,⟨(R u124 (R u96 Z1458 96) 124),Z5666,(R u124 (R u96 Z1458 96) 124),(R u124 (R u96 Z1458 96) 124)⟩,⟨(R u113 Z2513 113),(R (R Z6780 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4124,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z771 u80 80),(R Z5087 u84 84),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1789,Z6108,Z1789,Z1789⟩,⟨(R u56 Z2852 56),(R (R (R Z7437 u16 16) u80 80) u108 108),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R Z192 u84 84),Z4400,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R u93 Z1077 93),Z5242,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2158,(R (R (R Z6321 u16 16) u80 80) u108 108),Z2158,Z2158⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7626 u64 64),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z380,Z4744,Z380,Z380⟩,⟨Z1352,(R (R Z5474 u38 38) u102 102),Z1352,Z1352⟩,⟨(R u62 (R u45 Z2339 45) 62),Z6538,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,Z3506⟩,⟨⟨Z546,Z4911,Z546,Z546⟩,⟨(R u93 Z1496 93),Z5774,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2530 49),Z6829,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3852⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4186,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z906,Z5117,Z906,Z906⟩,⟨Z1833,(R (R Z6174 u16 16) u80 80),Z1833,Z1833⟩,⟨(R u124 Z2975 124),(R (R (R Z7455 u16 16) u80 80) u99 99),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z264,Z4475,Z264,Z264⟩,⟨Z1146,Z5298,Z1146,Z1146⟩,⟨Z2199,Z6358,Z2199,Z2199⟩,Z3320⟩,⟨⟨Z459,Z4779,Z459,Z459⟩,⟨Z1382,Z5526,Z1382,Z1382⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z6580 u99 99),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3632⟩,⟨⟨Z568,(R Z4947 u84 84),Z568,Z568⟩,⟨(R u93 Z1534 93),(R (R Z5972 u16 16) u80 80),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2579 49),Z7099,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3883⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4251,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z980,(R (R Z5164 u38 38) u102 102),Z980,Z980⟩,⟨(R Z1870 u108 108),Z6224,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u124 Z3029 124),(R (R Z7474 u16 16) u80 80),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z300,Z4563,Z300,Z300⟩,⟨(R Z1198 u88 88),(R Z5347 u84 84),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2249,Z6412,Z2249,Z2249⟩,Z3357⟩,⟨⟨Z492,Z4806,Z492,Z492⟩,⟨Z1411,(R (R Z5608 u38 38) u102 102),Z1411,Z1411⟩,⟨(R Z2485 u80 80),Z6656,(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3710⟩,⟨⟨(R Z612 u80 80),Z4978,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1594 93),Z6014,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u124 Z2662 124),(R (R (R Z7298 u16 16) u80 80) u99 99),(R u124 Z2662 124),(R u124 Z2662 124)⟩,Z4026⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4085 u38 38) u102 102),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z718 u80 80),(R (R Z5064 u38 38) u102 102),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1736,Z6070,Z1736,Z1736⟩,⟨(R u56 Z2789 56),(R (R Z7408 u16 16) u80 80),(R u56 Z2789 56),(R u56 Z2789 56)⟩⟩,⟨⟨Z166,(R (R Z4333 u38 38) u102 102),Z166,Z166⟩,⟨Z1003,Z5221,Z1003,Z1003⟩,⟨(R u109 Z2110 109),(R (R Z6296 u16 16) u80 80),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u124 (R Z3103 u108 108) 124),(R Z7560 u64 64),(R u124 (R Z3103 u108 108) 124),(R u124 (R Z3103 u108 108) 124)⟩⟩,⟨⟨(R u103 Z346 103),Z4671,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1317,Z5430,Z1317,Z1317⟩,⟨(R u109 Z2322 109),(R Z6500 u99 99),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3463⟩,⟨⟨Z522,(R (R Z4869 u38 38) u102 102),Z522,Z522⟩,⟨(R u93 Z1484 93),(R (R Z5679 u38 38) u102 102),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2517 113),(R (R Z6785 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3765⟩⟩,⟨⟨⟨Z35,Z4132,Z35,Z35⟩,⟨Z776,(R (R Z5093 u38 38) u102 102),Z776,Z776⟩,⟨Z1821,Z6118,Z1821,Z1821⟩,⟨(R u49 Z2895 49),(R (R Z7441 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u1 Z207 1),Z4422,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u24 Z1098 24),Z5251,(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨Z2179,(R (R Z6328 u16 16) u80 80),Z2179,Z2179⟩,⟨Z3244,(R Z7729 u64 64),Z3244,Z3244⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4754,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1356,Z5493,Z1356,Z1356⟩,⟨(R (R Z2381 u102 102) u126 126),Z6546,(R (R Z2381 u102 102) u126 126),(R (R Z2381 u102 102) u126 126)⟩,Z3569⟩,⟨⟨Z551,(R Z4921 u84 84),Z551,Z551⟩,⟨Z1500,(R (R Z5801 u38 38) u102 102),Z1500,Z1500⟩,⟨(R u113 Z2550 113),(R Z6873 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4200,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z930 u84 84),Z5126,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1837,Z6184,Z1837,Z1837⟩,⟨(R u124 Z2988 124),(R (R Z7462 u16 16) u80 80),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z276,Z4487,Z276,Z276⟩,⟨(R u24 Z1154 24),(R Z5321 u84 84),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z2212,(R Z6368 u99 99),Z2212,Z2212⟩,Z3325⟩,⟨⟨Z470,(R Z4786 u84 84),Z470,Z470⟩,⟨Z1386,Z5546,Z1386,Z1386⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z6590 u99 99),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,Z3639⟩,⟨⟨Z575,Z4954,Z575,Z575⟩,⟨(R u29 Z1566 29),Z5986,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2589 49),(R Z7181 u108 108),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3974⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4258 u84 84),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z985 u84 84),Z5178,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u103 Z2013 103),Z6242,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u124 Z3033 124),(R (R (R Z7482 u16 16) u64 64) u80 80),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z314,Z4587,Z314,Z314⟩,⟨(R u24 Z1207 24),(R (R (R Z5373 u38 38) u84 84) u102 102),(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨(R Z2263 u60 60),(R Z6422 u108 108),(R Z2263 u60 60),(R Z2263 u60 60)⟩,Z3382⟩,⟨⟨Z498,Z4814,Z498,Z498⟩,⟨Z1416,Z5616,Z1416,Z1416⟩,⟨(R u49 Z2492 49),Z6668,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3719⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R (R Z4993 u38 38) u102 102),(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u96 (R Z1654 u88 88) 96),Z6022,(R u96 (R Z1654 u88 88) 96),(R u96 (R Z1654 u88 88) 96)⟩,⟨(R u113 Z2708 113),(R (R Z7302 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z4046⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4094,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z724,Z5072,Z724,Z724⟩,⟨(R Z1759 u102 102),Z6080,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u103 Z2830 103),(R (R Z7415 u16 16) u80 80),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z176,Z4350,Z176,Z176⟩,⟨(R u24 Z1007 24),(R (R Z5226 u38 38) u102 102),(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z2133,(R (R Z6308 u16 16) u80 80),Z2133,Z2133⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7583,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u24 Z356 24),Z4692,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1327,Z5442,Z1327,Z1327⟩,⟨(R u109 Z2326 109),Z6512,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3489⟩,⟨⟨Z536,Z4884,Z536,Z536⟩,⟨(R u93 Z1488 93),Z5697,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2522,(R (R Z6790 u16 16) u80 80),Z2522,Z2522⟩,Z3793⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4151,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z5101,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1825,(R Z6134 u99 99),Z1825,Z1825⟩,⟨(R u113 Z2939 113),(R (R Z7445 u16 16) u80 80),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4435 u38 38) u102 102),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u24 Z1111 24),Z5271,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R Z2184 u108 108),(R (R Z6336 u16 16) u80 80),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3261,Z7804,Z3261,Z3261⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),(R (R Z4759 u38 38) u102 102),(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨Z1360,Z5509,Z1360,Z1360⟩,⟨(R u45 Z2386 45),Z6558,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3581⟩,⟨⟨Z559,Z4932,Z559,Z559⟩,⟨(R u29 Z1508 29),Z5842,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2554 113),(R (R (R Z6939 u16 16) u80 80) u108 108),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4208,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z934,(R (R Z5148 u38 38) u102 102),Z934,Z934⟩,⟨Z1857,Z6196,Z1857,Z1857⟩,⟨Z3012,(R (R Z7466 u16 16) u80 80),Z3012,Z3012⟩⟩,⟨⟨Z287,Z4495,Z287,Z287⟩,⟨Z1167,(R (R (R Z5331 u38 38) u84 84) u102 102),Z1167,Z1167⟩,⟨(R Z2238 u108 108),Z6386,(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3331⟩,⟨⟨Z476,(R Z4792 u84 84),Z476,Z476⟩,⟨Z1396,(R (R Z5554 u38 38) u102 102),Z1396,Z1396⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6604 u108 108),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3645⟩,⟨⟨Z585,Z4961,Z585,Z585⟩,⟨(R u96 (R u93 Z1580 93) 96),(R Z5994 u99 99),(R u96 (R u93 Z1580 93) 96),(R u96 (R u93 Z1580 93) 96)⟩,⟨(R u113 Z2603 113),(R (R (R Z7195 u16 16) u80 80) u108 108),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3998⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4276 u84 84),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z991,(R Z5194 u84 84),Z991,Z991⟩,⟨(R u103 Z2027 103),Z6256,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u124 Z3079 124),(R (R (R Z7487 u16 16) u64 64) u80 80),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z328,(R (R Z4596 u38 38) u102 102),Z328,Z328⟩,⟨(R u56 (R u24 Z1214 24) 56),(R Z5381 u84 84),(R u56 (R u24 Z1214 24) 56),(R u56 (R u24 Z1214 24) 56)⟩,⟨(R u45 Z2302 45),Z6430,(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3417⟩,⟨⟨Z502,Z4821,Z502,Z502⟩,⟨(R u96 Z1440 96),(R (R Z5624 u38 38) u102 102),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u49 Z2505 49),(R (R Z6716 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3730⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z5022 u38 38) u102 102),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u96 (R (R Z1658 u80 80) u88 88) 96),Z6030,(R u96 (R (R Z1658 u80 80) u88 88) 96),(R u96 (R (R Z1658 u80 80) u88 88) 96)⟩,⟨Z2731,(R Z7331 u64 64),Z2731,Z2731⟩,Z4055⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4070,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z671,Z5042,Z671,Z671⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6050,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R (R Z2781 u102 102) u120 120) u126 126),(R Z7391 u64 64),(R (R (R Z2781 u102 102) u120 120) u126 126),(R (R (R Z2781 u102 102) u120 120) u126 126)⟩⟩,⟨⟨Z159,(R Z4296 u84 84),Z159,Z159⟩,⟨(R u24 Z996 24),(R Z5202 u84 84),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R u56 Z2050 56),Z6270,(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R u124 Z3087 124),(R Z7500 u64 64),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z334,(R (R Z4604 u38 38) u102 102),Z334,Z334⟩,⟨(R u93 Z1286 93),(R Z5398 u84 84),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2315 109),Z6440,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3451⟩,⟨⟨Z508,Z4837,Z508,Z508⟩,⟨(R u96 Z1451 96),Z5646,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u113 Z2510 113),Z6768,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4104,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z750,(R Z5081 u84 84),Z750,Z750⟩,⟨(R Z1786 u39 39),Z6094,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u56 (R u24 Z2844 24) 56),(R (R Z7421 u16 16) u80 80),(R u56 (R u24 Z2844 24) 56),(R u56 (R u24 Z2844 24) 56)⟩⟩,⟨⟨(R Z188 u84 84),(R (R Z4387 u38 38) u102 102),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1065,(R (R Z5238 u38 38) u102 102),Z1065,Z1065⟩,⟨Z2152,(R (R (R Z6316 u16 16) u80 80) u99 99),Z2152,Z2152⟩,⟨Z3211,(R Z7614 u108 108),Z3211,Z3211⟩⟩,⟨⟨Z366,Z4738,Z366,Z366⟩,⟨Z1347,(R (R Z5464 u38 38) u102 102),Z1347,Z1347⟩,⟨(R u45 Z2333 45),(R Z6532 u64 64),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3500⟩,⟨⟨Z543,Z4907,Z543,Z543⟩,⟨(R u93 Z1493 93),Z5768,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2527 49),Z6808,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3842⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4166,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z883,Z5109,Z883,Z883⟩,⟨Z1830,Z6154,Z1830,Z1830⟩,⟨(R u62 Z2964 62),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨Z255,Z4449,Z255,Z255⟩,⟨(R Z1143 u88 88),(R (R Z5284 u38 38) u102 102),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2189,(R (R (R Z6345 u16 16) u64 64) u80 80),Z2189,Z2189⟩,⟨Z3317,Z7833,Z3317,Z3317⟩⟩,⟨⟨(R u65 Z440 65),Z4771,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1376,Z5522,Z1376,Z1376⟩,⟨(R u109 (R u103 Z2410 103) 109),(R (R Z6574 u99 99) u108 108),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3596⟩,⟨⟨Z564,(R (R (R Z4943 u38 38) u84 84) u102 102),Z564,Z564⟩,⟨(R u96 (R u93 Z1529 93) 96),Z5964,(R u96 (R u93 Z1529 93) 96),(R u96 (R u93 Z1529 93) 96)⟩,⟨Z2575,(R (R (R Z7075 u16 16) u80 80) u108 108),Z2575,Z2575⟩,Z3880⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4227,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z959,(R (R Z5158 u38 38) u102 102),Z959,Z959⟩,⟨(R Z1867 u99 99),Z6210,(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨(R Z3023 u60 60),(R (R (R Z7471 u16 16) u80 80) u108 108),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R Z297 u102 102),(R (R Z4555 u38 38) u102 102),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R Z1195 u88 88),(R Z5342 u84 84),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2244,Z6406,Z2244,Z2244⟩,Z3352⟩,⟨⟨Z488,Z4800,Z488,Z488⟩,⟨Z1408,Z5580,Z1408,Z1408⟩,⟨Z2475,(R Z6638 u108 108),Z2475,Z2475⟩,Z3665⟩,⟨⟨Z594,(R (R Z4970 u38 38) u102 102),Z594,Z594⟩,⟨(R u93 Z1591 93),Z6006,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2628,(R Z7265 u108 108),Z2628,Z2628⟩,Z4021⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4076,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z696,Z5060,Z696,Z696⟩,⟨Z1712,Z6064,Z1712,Z1712⟩,⟨(R (R Z2785 u102 102) u126 126),(R (R (R Z7404 u16 16) u80 80) u108 108),(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩⟩,⟨⟨Z163,Z4317,Z163,Z163⟩,⟨(R u24 Z1000 24),(R (R Z5213 u38 38) u102 102),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z2074,Z6284,Z2074,Z2074⟩,⟨(R u124 Z3096 124),(R Z7547 u108 108),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨(R u103 Z342 103),Z4651,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1304,Z5419,Z1304,Z1304⟩,⟨(R u109 Z2319 109),Z6494,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3458⟩,⟨⟨Z512,Z4848,Z512,Z512⟩,⟨(R u29 Z1468 29),(R (R Z5673 u38 38) u102 102),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u113 Z2514 113),(R (R Z6782 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4126 u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z772 u80 80),Z5088,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1818,(R (R Z6110 u16 16) u80 80),Z1818,Z1818⟩,⟨(R u56 (R u24 Z2853 24) 56),(R (R Z7438 u16 16) u80 80),(R u56 (R u24 Z2853 24) 56),(R u56 (R u24 Z2853 24) 56)⟩⟩,⟨⟨(R Z193 u84 84),Z4402,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨(R u93 Z1082 93),Z5246,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z2159,(R (R (R Z6322 u16 16) u80 80) u108 108),Z2159,Z2159⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z7713 u108 108),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z383,Z4750,Z383,Z383⟩,⟨Z1353,(R (R Z5475 u38 38) u102 102),Z1353,Z1353⟩,⟨(R u109 Z2356 109),Z6540,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3524⟩,⟨⟨Z547,(R (R Z4912 u38 38) u102 102),Z547,Z547⟩,⟨(R u93 Z1497 93),Z5782,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2531 49),Z6834,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4188,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z907,Z5120,Z907,Z907⟩,⟨Z1834,Z6178,Z1834,Z1834⟩,⟨(R u124 Z2976 124),(R (R (R Z7459 u16 16) u80 80) u99 99),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z268,Z4476,Z268,Z268⟩,⟨(R Z1147 u88 88),Z5302,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2205,Z6360,Z2205,Z2205⟩,Z3321⟩,⟨⟨Z460,Z4783,Z460,Z460⟩,⟨Z1383,Z5527,Z1383,Z1383⟩,⟨(R u109 Z2420 109),(R Z6584 u99 99),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3633⟩,⟨⟨Z569,(R Z4951 u84 84),Z569,Z569⟩,⟨Z1553,Z5974,Z1553,Z1553⟩,⟨(R u49 Z2586 49),Z7148,(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3885⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4252,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z981,Z5172,Z981,Z981⟩,⟨(R (R Z1894 u38 38) u39 39),Z6228,(R (R Z1894 u38 38) u39 39),(R (R Z1894 u38 38) u39 39)⟩,⟨(R u124 Z3030 124),(R (R Z7477 u16 16) u80 80),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z302,Z4564,Z302,Z302⟩,⟨(R Z1199 u88 88),(R Z5351 u84 84),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2253,(R Z6414 u99 99),Z2253,Z2253⟩,Z3359⟩,⟨⟨Z495,Z4808,Z495,Z495⟩,⟨Z1412,Z5610,Z1412,Z1412⟩,⟨(R (R Z2486 u80 80) u108 108),Z6658,(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,Z3713⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z4981,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u93 Z1595 93),Z6016,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u124 Z2668 124),(R (R Z7299 u16 16) u80 80),(R u124 Z2668 124),(R u124 Z2668 124)⟩,Z4028⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4086 u38 38) u102 102),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z719 u80 80),Z5066,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1752,(R Z6074 u108 108),Z1752,Z1752⟩,⟨(R u56 Z2796 56),(R (R Z7409 u16 16) u80 80),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨Z167,(R (R Z4334 u38 38) u102 102),Z167,Z167⟩,⟨Z1004,Z5222,Z1004,Z1004⟩,⟨(R u109 Z2116 109),(R (R Z6298 u16 16) u80 80),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u124 (R Z3104 u108 108) 124),Z7578,(R u124 (R Z3104 u108 108) 124),(R u124 (R Z3104 u108 108) 124)⟩⟩,⟨⟨Z347,Z4672,Z347,Z347⟩,⟨Z1321,(R (R Z5434 u38 38) u102 102),Z1321,Z1321⟩,⟨(R u109 Z2323 109),(R Z6506 u108 108),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3465⟩,⟨⟨Z525,(R (R Z4870 u38 38) u102 102),Z525,Z525⟩,⟨(R u93 Z1485 93),Z5687,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2518 113),(R (R (R Z6786 u16 16) u80 80) u108 108),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3767⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4136,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z5095,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1822,Z6126,Z1822,Z1822⟩,⟨(R u113 Z2921 113),(R (R Z7442 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u1 Z213 1),Z4430,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1101,Z5253,Z1101,Z1101⟩,⟨Z2180,(R (R Z6330 u16 16) u80 80),Z2180,Z2180⟩,⟨Z3258,Z7743,Z3258,Z3258⟩⟩,⟨⟨(R Z401 u80 80),Z4755,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1357,Z5494,Z1357,Z1357⟩,⟨Z2382,Z6548,Z2382,Z2382⟩,Z3572⟩,⟨⟨Z555,Z4923,Z555,Z555⟩,⟨(R u29 Z1505 29),(R (R Z5802 u38 38) u102 102),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2551 113),(R (R Z6886 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4202,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z931 u84 84),(R (R Z5129 u38 38) u102 102),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1838,Z6190,Z1838,Z1838⟩,⟨(R Z2997 u126 126),(R (R Z7463 u16 16) u80 80),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z281,Z4491,Z281,Z281⟩,⟨(R u24 Z1155 24),(R Z5322 u84 84),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z2215,(R Z6374 u108 108),Z2215,Z2215⟩,Z3326⟩,⟨⟨Z471,(R Z4787 u84 84),Z471,Z471⟩,⟨Z1388,Z5550,Z1388,Z1388⟩,⟨(R u109 Z2424 109),(R Z6594 u99 99),(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3641⟩,⟨⟨Z579,(R (R Z4957 u38 38) u102 102),Z579,Z579⟩,⟨(R u29 Z1567 29),Z5988,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2590 49),(R (R Z7191 u16 16) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3978⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4262 u84 84),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z986 u84 84),Z5182,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u103 (R Z2024 u99 99) 103),Z6244,(R u103 (R Z2024 u99 99) 103),(R u103 (R Z2024 u99 99) 103)⟩,⟨(R u124 Z3034 124),(R (R Z7484 u16 16) u80 80),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z317,Z4588,Z317,Z317⟩,⟨(R u56 (R u24 Z1208 24) 56),(R Z5375 u84 84),(R u56 (R u24 Z1208 24) 56),(R u56 (R u24 Z1208 24) 56)⟩,⟨(R Z2266 u60 60),(R Z6424 u108 108),(R Z2266 u60 60),(R Z2266 u60 60)⟩,Z3384⟩,⟨⟨Z499,Z4816,Z499,Z499⟩,⟨Z1421,(R (R Z5618 u38 38) u102 102),Z1421,Z1421⟩,⟨(R u49 Z2493 49),(R Z6672 u64 64),(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3725⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z4996,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u96 (R Z1655 u80 80) 96),Z6024,(R u96 (R Z1655 u80 80) 96),(R u96 (R Z1655 u80 80) 96)⟩,⟨(R u113 Z2713 113),(R (R Z7303 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z4048⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4095,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z745 u16 16),(R Z5074 u84 84),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R Z1760 u102 102),Z6082,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u103 Z2832 103),(R (R (R Z7416 u16 16) u80 80) u108 108),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z178,Z4366,Z178,Z178⟩,⟨(R u24 Z1008 24),Z5228,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z2136,(R (R Z6310 u16 16) u80 80),Z2136,Z2136⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),(R Z7587 u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u24 Z359 24),Z4733,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1328,(R (R Z5445 u38 38) u102 102),Z1328,Z1328⟩,⟨(R u109 Z2328 109),Z6518,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3491⟩,⟨⟨Z538,Z4888,Z538,Z538⟩,⟨(R u93 Z1489 93),Z5701,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2523 49),(R (R Z6791 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3794⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4152,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z5102,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1826,(R Z6136 u99 99),Z1826,Z1826⟩,⟨Z2942,(R (R (R Z7446 u16 16) u80 80) u108 108),Z2942,Z2942⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4436 u38 38) u102 102),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1114,Z5272,Z1114,Z1114⟩,⟨(R Z2185 u108 108),(R (R Z6338 u16 16) u80 80),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u124 Z3296 124),Z7808,(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨Z406,Z4761,Z406,Z406⟩,⟨Z1362,(R (R Z5512 u38 38) u102 102),Z1362,Z1362⟩,⟨(R u45 Z2394 45),Z6560,(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3585⟩,⟨⟨Z560,Z4936,Z560,Z560⟩,⟨(R u62 (R u29 Z1509 29) 62),Z5856,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u113 Z2555 113),(R (R Z6944 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3875⟩⟩,⟨⟨⟨Z87,Z4215,Z87,Z87⟩,⟨Z936,Z5150,Z936,Z936⟩,⟨Z1860,(R Z6198 u99 99),Z1860,Z1860⟩,⟨Z3015,(R (R (R Z7467 u16 16) u64 64) u80 80),Z3015,Z3015⟩⟩,⟨⟨Z290,Z4510,Z290,Z290⟩,⟨Z1186,(R Z5333 u84 84),Z1186,Z1186⟩,⟨(R (R Z2239 u99 99) u108 108),Z6390,(R (R Z2239 u99 99) u108 108),(R (R Z2239 u99 99) u108 108)⟩,Z3333⟩,⟨⟨Z477,(R Z4793 u84 84),Z477,Z477⟩,⟨Z1400,(R (R Z5558 u38 38) u102 102),Z1400,Z1400⟩,⟨(R (R Z2459 u16 16) u64 64),Z6606,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3647⟩,⟨⟨(R Z586 u16 16),Z4965,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u96 (R u93 Z1581 93) 96),(R Z5996 u99 99),(R u96 (R u93 Z1581 93) 96),(R u96 (R u93 Z1581 93) 96)⟩,⟨(R u113 Z2605 113),(R (R Z7197 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z4002⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z4278 u38 38) u84 84) u102 102),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z992,(R Z5196 u84 84),Z992,Z992⟩,⟨(R u103 (R Z2028 u99 99) 103),(R Z6258 u99 99),(R u103 (R Z2028 u99 99) 103),(R u103 (R Z2028 u99 99) 103)⟩,⟨(R u124 Z3080 124),(R (R (R Z7488 u16 16) u64 64) u80 80),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z329,(R (R Z4599 u38 38) u102 102),Z329,Z329⟩,⟨(R u56 (R u24 Z1217 24) 56),(R (R (R Z5384 u38 38) u84 84) u102 102),(R u56 (R u24 Z1217 24) 56),(R u56 (R u24 Z1217 24) 56)⟩,⟨(R u45 Z2308 45),Z6432,(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3418⟩,⟨⟨Z503,Z4825,Z503,Z503⟩,⟨(R u124 Z1443 124),Z5632,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u113 Z2506 113),(R (R Z6733 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3733⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z5023 u38 38) u102 102),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1659,Z6034,Z1659,Z1659⟩,⟨Z2734,(R Z7346 u108 108),Z2734,Z2734⟩,Z4056⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4071,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z693 u16 16),Z5046,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6052,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z2782 u120 120) u126 126),(R (R Z7398 u16 16) u80 80),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨Z160,(R Z4312 u84 84),Z160,Z160⟩,⟨Z997,(R Z5203 u84 84),Z997,Z997⟩,⟨(R u103 Z2061 103),Z6272,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u124 Z3089 124),Z7516,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R u103 Z335 103),(R (R Z4617 u38 38) u102 102),(R u103 Z335 103),(R u103 Z335 103)⟩,⟨(R u93 Z1287 93),(R Z5403 u84 84),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2316 109),Z6444,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3452⟩,⟨⟨Z509,(R (R Z4840 u38 38) u102 102),Z509,Z509⟩,⟨(R u124 (R u96 Z1452 96) 124),(R (R Z5663 u38 38) u102 102),(R u124 (R u96 Z1452 96) 124),(R u124 (R u96 Z1452 96) 124)⟩,⟨(R u113 Z2511 113),(R Z6772 u108 108),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4119,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z768,(R Z5082 u84 84),Z768,Z768⟩,⟨(R Z1787 u39 39),(R Z6098 u64 64),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u56 (R u24 Z2847 24) 56),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u56 (R u24 Z2847 24) 56),(R u56 (R u24 Z2847 24) 56)⟩⟩,⟨⟨(R Z190 u84 84),Z4394,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u93 Z1070 93),Z5240,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z2156,(R (R Z6318 u16 16) u80 80),Z2156,Z2156⟩,⟨(R (R Z3232 u61 61) u64 64),Z7618,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u24 Z369 24),Z4739,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1348,Z5467,Z1348,Z1348⟩,⟨(R u62 (R u45 Z2335 45) 62),(R Z6534 u99 99),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,Z3501⟩,⟨⟨Z544,Z4908,Z544,Z544⟩,⟨(R u93 Z1494 93),Z5769,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2528 49),Z6813,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3845⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4170,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z894,Z5110,Z894,Z894⟩,⟨Z1831,Z6156,Z1831,Z1831⟩,⟨(R u62 Z2965 62),(R (R (R Z7453 u16 16) u80 80) u99 99),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z258,Z4452,Z258,Z258⟩,⟨(R Z1144 u88 88),Z5292,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2197,(R (R (R Z6346 u16 16) u64 64) u80 80),Z2197,Z2197⟩,Z3318⟩,⟨⟨(R u65 Z446 65),(R (R Z4775 u38 38) u102 102),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1380,(R (R Z5523 u38 38) u102 102),Z1380,Z1380⟩,⟨(R u109 Z2411 109),(R (R Z6576 u99 99) u108 108),(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3613⟩,⟨⟨Z565,(R Z4945 u84 84),Z565,Z565⟩,⟨(R u93 Z1531 93),Z5966,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2577 49),(R (R Z7080 u16 16) u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4231,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z960,(R (R Z5159 u38 38) u102 102),Z960,Z960⟩,⟨(R (R Z1868 u99 99) u108 108),Z6212,(R (R Z1868 u99 99) u108 108),(R (R Z1868 u99 99) u108 108)⟩,⟨(R u124 Z3026 124),(R (R (R Z7472 u16 16) u80 80) u108 108),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R Z298 u102 102),(R (R Z4556 u38 38) u102 102),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R Z1196 u88 88),(R (R (R Z5343 u38 38) u84 84) u102 102),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2246,Z6408,Z2246,Z2246⟩,Z3353⟩,⟨⟨Z489,Z4803,Z489,Z489⟩,⟨Z1409,(R (R Z5589 u38 38) u102 102),Z1409,Z1409⟩,⟨(R (R Z2483 u80 80) u108 108),(R Z6640 u108 108),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,Z3670⟩,⟨⟨Z599,Z4973,Z599,Z599⟩,⟨(R u93 Z1592 93),Z6008,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u56 Z2647 56),(R (R Z7294 u16 16) u80 80),(R u56 Z2647 56),(R u56 Z2647 56)⟩,Z4023⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4082,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z714,Z5061,Z714,Z714⟩,⟨(R Z1734 u38 38),(R Z6066 u99 99),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R (R (R Z2786 u102 102) u120 120) u126 126),(R (R Z7405 u16 16) u80 80),(R (R (R Z2786 u102 102) u120 120) u126 126),(R (R (R Z2786 u102 102) u120 120) u126 126)⟩⟩,⟨⟨Z164,Z4318,Z164,Z164⟩,⟨(R u24 Z1001 24),Z5215,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R (R Z2082 u102 102) u120 120),Z6288,(R (R Z2082 u102 102) u120 120),(R (R Z2082 u102 102) u120 120)⟩,⟨(R u124 (R Z3101 u108 108) 124),Z7552,(R u124 (R Z3101 u108 108) 124),(R u124 (R Z3101 u108 108) 124)⟩⟩,⟨⟨(R u103 Z344 103),Z4652,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1307,(R (R Z5422 u38 38) u102 102),Z1307,Z1307⟩,⟨(R u109 Z2320 109),Z6496,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3460⟩,⟨⟨Z518,(R (R Z4859 u38 38) u102 102),Z518,Z518⟩,⟨(R u29 Z1473 29),(R (R Z5674 u38 38) u102 102),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u113 Z2515 113),(R (R Z6783 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4128 u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z773 u80 80),Z5089,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1819,(R (R Z6112 u16 16) u80 80),Z1819,Z1819⟩,⟨(R u56 (R u24 Z2856 24) 56),(R (R Z7439 u16 16) u80 80),(R u56 (R u24 Z2856 24) 56),(R u56 (R u24 Z2856 24) 56)⟩⟩,⟨⟨Z194,Z4418,Z194,Z194⟩,⟨(R u93 Z1083 93),Z5248,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z2170,(R (R (R Z6324 u16 16) u80 80) u108 108),Z2170,Z2170⟩,⟨(R Z3237 u61 61),Z7718,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨Z386,Z4751,Z386,Z386⟩,⟨Z1354,(R (R Z5476 u38 38) u102 102),Z1354,Z1354⟩,⟨(R u109 Z2359 109),(R Z6542 u108 108),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3563⟩,⟨⟨Z548,Z4916,Z548,Z548⟩,⟨(R u93 Z1498 93),(R (R Z5796 u38 38) u102 102),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2532 49),(R Z6838 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3855⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4194,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z926,Z5121,Z926,Z926⟩,⟨Z1835,Z6180,Z1835,Z1835⟩,⟨(R u124 Z2986 124),(R (R (R (R Z7460 u16 16) u64 64) u80 80) u99 99),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R Z270 u38 38),(R (R Z4479 u38 38) u102 102),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1148,Z5306,Z1148,Z1148⟩,⟨Z2210,Z6362,Z2210,Z2210⟩,Z3323⟩,⟨⟨Z465,(R Z4784 u84 84),Z465,Z465⟩,⟨Z1384,(R (R Z5542 u38 38) u102 102),Z1384,Z1384⟩,⟨(R u109 Z2421 109),(R Z6586 u99 99),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3635⟩,⟨⟨Z573,Z4952,Z573,Z573⟩,⟨(R u29 Z1564 29),Z5978,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2587 49),(R (R Z7173 u16 16) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3886⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4254 u84 84),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z983 u84 84),Z5173,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z6234 u16 16) u80 80),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u124 Z3031 124),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z305,Z4568,Z305,Z305⟩,⟨(R u24 Z1204 24),(R Z5358 u84 84),(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨Z2255,(R Z6416 u99 99),Z2255,Z2255⟩,Z3372⟩,⟨⟨Z496,Z4812,Z496,Z496⟩,⟨Z1413,Z5611,Z1413,Z1413⟩,⟨(R (R Z2487 u80 80) u108 108),Z6660,(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,Z3716⟩,⟨⟨(R (R Z614 u80 80) u108 108),(R (R Z4982 u38 38) u102 102),(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u96 Z1645 96),Z6018,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R (R Z2677 u84 84) u120 120),(R (R (R Z7300 u16 16) u80 80) u108 108),(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩,Z4032⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4087 u38 38) u102 102),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z720 u80 80),Z5067,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1753,(R Z6076 u108 108),Z1753,Z1753⟩,⟨(R u103 Z2827 103),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z172,(R (R Z4335 u38 38) u102 102),Z172,Z172⟩,⟨Z1005,Z5223,Z1005,Z1005⟩,⟨(R u109 Z2121 109),(R (R Z6300 u16 16) u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7580,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z353,Z4675,Z353,Z353⟩,⟨Z1322,Z5436,Z1322,Z1322⟩,⟨(R u109 Z2324 109),(R Z6508 u108 108),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3467⟩,⟨⟨Z530,(R (R Z4871 u38 38) u102 102),Z530,Z530⟩,⟨(R u93 Z1486 93),Z5692,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2519 113),(R (R Z6787 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3769⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4138,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z5096,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1823,Z6130,Z1823,Z1823⟩,⟨(R u113 Z2927 113),(R (R (R Z7443 u16 16) u64 64) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u65 Z221 65),Z4431,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u24 Z1107 24),(R (R Z5268 u38 38) u102 102),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z2182,(R (R Z6332 u16 16) u80 80),Z2182,Z2182⟩,⟨Z3259,(R Z7771 u99 99),Z3259,Z3259⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z4756,(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨Z1358,Z5498,Z1358,Z1358⟩,⟨(R u45 Z2383 45),Z6552,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3574⟩,⟨⟨Z556,Z4924,Z556,Z556⟩,⟨(R u29 Z1506 29),(R (R Z5806 u38 38) u102 102),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2552 113),(R (R Z6932 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4203,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z932 u84 84),Z5133,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1840,Z6192,Z1840,Z1840⟩,⟨Z2999,(R (R Z7464 u16 16) u80 80),Z2999,Z2999⟩⟩,⟨⟨Z284,Z4492,Z284,Z284⟩,⟨(R u24 Z1158 24),(R Z5327 u84 84),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R (R Z2236 u99 99) u108 108),Z6378,(R (R Z2236 u99 99) u108 108),(R (R Z2236 u99 99) u108 108)⟩,Z3327⟩,⟨⟨Z472,(R Z4789 u84 84),Z472,Z472⟩,⟨Z1394,(R (R Z5552 u38 38) u102 102),Z1394,Z1394⟩,⟨Z2435,(R (R Z6598 u64 64) u99 99),Z2435,Z2435⟩,Z3642⟩,⟨⟨Z580,Z4959,Z580,Z580⟩,⟨(R u29 Z1568 29),Z5990,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2591 49),(R (R Z7192 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3982⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4265 u84 84),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z988,Z5186,Z988,Z988⟩,⟨(R u103 (R Z2025 u99 99) 103),Z6250,(R u103 (R Z2025 u99 99) 103),(R u103 (R Z2025 u99 99) 103)⟩,⟨(R u124 Z3035 124),(R (R (R Z7485 u16 16) u64 64) u80 80),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z321,(R (R Z4594 u38 38) u102 102),Z321,Z321⟩,⟨(R u56 (R u24 Z1211 24) 56),(R Z5376 u84 84),(R u56 (R u24 Z1211 24) 56),(R u56 (R u24 Z1211 24) 56)⟩,⟨(R u45 Z2297 45),Z6426,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3385⟩,⟨⟨Z500,(R (R Z4817 u38 38) u102 102),Z500,Z500⟩,⟨Z1427,(R (R Z5619 u38 38) u102 102),Z1427,Z1427⟩,⟨(R u49 Z2498 49),Z6676,(R u49 Z2498 49),(R u49 Z2498 49)⟩,Z3726⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4997,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u96 (R (R Z1656 u80 80) u88 88) 96),(R Z6026 u64 64),(R u96 (R (R Z1656 u80 80) u88 88) 96),(R u96 (R (R Z1656 u80 80) u88 88) 96)⟩,⟨(R u113 Z2714 113),(R (R Z7305 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z4050⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4096,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z746 u16 16),(R Z5075 u84 84),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R Z1761 u102 102),Z6086,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u103 Z2833 103),(R (R Z7417 u16 16) u80 80),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z180,Z4370,Z180,Z180⟩,⟨Z1009,Z5229,Z1009,Z1009⟩,⟨Z2146,(R (R Z6312 u16 16) u80 80),Z2146,Z2146⟩,⟨(R (R u62 (R Z3181 u61 61) 62) u64 64),Z7607,(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩⟩,⟨⟨Z360,Z4734,Z360,Z360⟩,⟨Z1329,Z5447,Z1329,Z1329⟩,⟨Z2329,Z6520,Z2329,Z2329⟩,Z3495⟩,⟨⟨Z539,Z4897,Z539,Z539⟩,⟨(R u93 Z1490 93),(R (R Z5754 u38 38) u102 102),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2524 49),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3797⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4155 u38 38) u102 102),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z5103,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1827,Z6138,Z1827,Z1827⟩,⟨Z2946,(R (R Z7447 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨Z244,Z4442,Z244,Z244⟩,⟨Z1139,(R (R Z5278 u38 38) u102 102),Z1139,Z1139⟩,⟨(R Z2186 u108 108),(R (R Z6340 u16 16) u80 80),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u124 (R u96 Z3297 96) 124),(R Z7824 u108 108),(R u124 (R u96 Z3297 96) 124),(R u124 (R u96 Z3297 96) 124)⟩⟩,⟨⟨(R u1 Z408 1),Z4767,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1368,Z5515,Z1368,Z1368⟩,⟨(R u45 Z2395 45),Z6564,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3589⟩,⟨⟨Z561,(R Z4938 u84 84),Z561,Z561⟩,⟨(R u62 (R u29 Z1510 29) 62),Z5954,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u113 Z2556 113),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3876⟩⟩,⟨⟨⟨Z88,Z4216,Z88,Z88⟩,⟨Z941,Z5151,Z941,Z941⟩,⟨Z1863,(R Z6200 u99 99),Z1863,Z1863⟩,⟨Z3016,(R (R (R Z7468 u16 16) u80 80) u108 108),Z3016,Z3016⟩⟩,⟨⟨Z294,Z4511,Z294,Z294⟩,⟨Z1187,(R Z5334 u84 84),Z1187,Z1187⟩,⟨(R (R Z2240 u99 99) u108 108),Z6392,(R (R Z2240 u99 99) u108 108),(R (R Z2240 u99 99) u108 108)⟩,Z3337⟩,⟨⟨Z478,(R Z4794 u84 84),Z478,Z478⟩,⟨Z1401,Z5566,Z1401,Z1401⟩,⟨(R (R Z2460 u16 16) u64 64),Z6618,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3649⟩,⟨⟨(R Z588 u16 16),Z4966,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u96 (R u93 Z1582 93) 96),Z5998,(R u96 (R u93 Z1582 93) 96),(R u96 (R u93 Z1582 93) 96)⟩,⟨(R u113 Z2612 113),(R (R Z7199 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩,(R (R Z4013 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R Z4280 u38 38) u84 84) u102 102),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z993,(R Z5198 u84 84),Z993,Z993⟩,⟨(R u103 (R Z2029 u99 99) 103),(R Z6260 u99 99),(R u103 (R Z2029 u99 99) 103),(R u103 (R Z2029 u99 99) 103)⟩,⟨(R u124 Z3082 124),Z7490,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R u103 Z330 103),(R (R Z4600 u38 38) u102 102),(R u103 Z330 103),(R u103 Z330 103)⟩,⟨(R u56 (R u24 Z1220 24) 56),(R (R (R Z5385 u38 38) u84 84) u102 102),(R u56 (R u24 Z1220 24) 56),(R u56 (R u24 Z1220 24) 56)⟩,⟨(R (R u45 Z2312 45) u61 61),Z6434,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,Z3422⟩,⟨⟨Z504,(R (R Z4829 u38 38) u102 102),Z504,Z504⟩,⟨(R u96 Z1445 96),Z5633,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u113 Z2507 113),Z6748,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3735⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z5024 u38 38) u102 102),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6038,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u62 (R u56 Z2736 56) 62),(R Z7370 u108 108),(R u62 (R u56 Z2736 56) 62),(R u62 (R u56 Z2736 56) 62)⟩,(R Z4058 u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24896 ok24896)
