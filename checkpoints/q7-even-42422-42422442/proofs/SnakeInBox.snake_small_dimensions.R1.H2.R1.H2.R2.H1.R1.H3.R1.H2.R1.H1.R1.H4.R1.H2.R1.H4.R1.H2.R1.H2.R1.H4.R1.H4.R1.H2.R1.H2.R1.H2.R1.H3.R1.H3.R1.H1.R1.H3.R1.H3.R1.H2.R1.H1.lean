import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s28273 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3228003) (lf 57349) (lf 57349)) (node (lf 8117414155484147122316) (lf 105565330604086) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12027736550504451858438) (lf 17180983304) (lf 12027736550504451858438) (lf 12027736550504451858438)) (lf 1621357445551800420)) (node (node (lf 9740205143287027277830) (lf 6641530507245635469328) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 11142112669538808283150) (lf 117659958689846) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 15906611397) (lf 17181212708) (lf 15906611397) (lf 15906611397)) (lf 17248952557)) (node (node (lf 96217938911367) (lf 1245208) (lf 96217938911367) (lf 96217938911367)) (node (lf 9002839869819446395028) (lf 1130512368053829652) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 135804116164759) (lf 1153040265016705092) (lf 135804116164759) (lf 135804116164759)) (lf 210014640652382)) (node (node (lf 100615985504407) (lf 8855247889082935050268) (lf 100615985504407) (lf 100615985504407)) (node (lf 2056363) (lf 1130512370469748792) (lf 2056363) (lf 2056363)) (lf 141302345490649) (lf 3326245))) (node (node (node (lf 2483134469) (lf 3162479) (lf 2483134469) (lf 2483134469)) (node (lf 125906229502117) (lf 123159664394326) (lf 125906229502117) (lf 125906229502117)) (node (lf 48933703852103) (lf 1153049057083326472) (lf 48933703852103) (lf 48933703852103)) (lf 1941613)) (node (node (lf 9597722763) (lf 109960827043856) (lf 9597722763) (lf 9597722763)) (node (lf 11745468561) (lf 138004547862555) (lf 11745468561) (lf 11745468561)) (node (lf 122059750949006) (lf 17181474884) (lf 122059750949006) (lf 122059750949006)) (lf 1675403390463279156)) (node (node (lf 114908697043081) (lf 7084360455804573614104) (lf 114908697043081) (lf 114908697043081)) (node (lf 135802102669479) (lf 1130522263792844822) (lf 135802102669479) (lf 135802102669479)) (lf 119311441666201) (lf 3318163)) (node (node (lf 7896026205551489900678) (lf 100066161770526) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12953559197) (lf 1130517868967493702) (lf 12953559197) (lf 12953559197)) (lf 133056612319460) (lf 3359035))) (node (node (node (lf 7231862348606289805445) (lf 3277175) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 100067236438150) (lf 117659287601196) (lf 100067236438150) (lf 100067236438150)) (node (lf 99135754527527676485877768) (lf 107761669537806) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 7584211051)) (node (node (lf 9731940491) (lf 7379517363785671557136) (lf 9731940491) (lf 9731940491)) (node (lf 3691421747) (lf 1130531058946473992) (lf 3691421747) (lf 3691421747)) (node (lf 15101206673) (lf 135254426697816) (lf 15101206673) (lf 15101206673)) (lf 1112522164304265398)) (node (node (lf 29139004497941) (lf 8855401009271242670104) (lf 29139004497941) (lf 29139004497941)) (node (lf 1405154423445291032) (lf 16846225512) (lf 1405154423445291032) (lf 1405154423445291032)) (lf 1826971) (lf 3326221)) (node (node (lf 119307280507029) (lf 7895990176750040891422) (lf 119307280507029) (lf 119307280507029)) (node (lf 12953575599) (lf 1130537661385048152) (lf 12953575599) (lf 12953575599)) (lf 16443613413) (lf 3260741))) (node (node (node (lf 10134610055) (lf 3506559) (lf 10134610055) (lf 10134610055)) (node (lf 59926403964941) (lf 131953073193006) (lf 59926403964941) (lf 59926403964941)) (node (lf 128106595131529) (lf 114359276273686) (lf 128106595131529) (lf 128106595131529)) (lf 62129856913489)) (node (node (lf 17043571204107) (lf 7895909108658213191704) (lf 17043571204107) (lf 17043571204107)) (node (lf 31339638464533) (lf 10403037198) (lf 31339638464533) (lf 31339638464533)) (node (lf 48934106488855) (lf 1153029267886997542) (lf 48934106488855) (lf 48934106488855)) (lf 17248887001)) (node (node (lf 1237015) (lf 131951865233436) (lf 1237015) (lf 1237015)) (node (lf 516147) (lf 1130522264732368932) (lf 516147) (lf 516147)) (lf 778271) (lf 3375389)) (node (node (lf 221203) (lf 117658348077086) (lf 221203) (lf 221203)) (node (lf 1153027620231151800) (lf 1153002877594271752) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 7986798631) (lf 3277139)))) (node (node (node (node (lf 1138821) (lf 3424615) (lf 1138821) (lf 1138821)) (node (lf 105014031999119) (lf 123157516910646) (lf 105014031999119) (lf 105014031999119)) (node (lf 13490512007) (lf 8560117987306438590472) (lf 13490512007) (lf 13490512007)) (lf 1621357445551784008)) (node (node (lf 84122371432581) (lf 8855139796094808195088) (lf 84122371432581) (lf 84122371432581)) (node (lf 11142328850567594819598) (lf 7896107289032050409536) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 120960239304844) (lf 135251071254566) (lf 120960239304844) (lf 120960239304844)) (lf 17248952529)) (node (node (lf 6420178585566483398790) (lf 6715389545532692463640) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 31339772796967) (lf 1130533258775068692) (lf 31339772796967) (lf 31339772796967)) (node (lf 8191327264458147414166) (lf 8560226107782356140102) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 1720439936224313406)) (node (node (lf 118209782161559) (lf 7896026204447548293148) (lf 118209782161559) (lf 118209782161559)) (node (lf 4362575925) (lf 1130533261190987832) (lf 4362575925) (lf 4362575925)) (lf 1013431976714764496) (lf 3309863))) (node (node (node (lf 4630814725) (lf 3342703) (lf 4630814725) (lf 4630814725)) (node (lf 125356406513796) (lf 6715398563727063498796) (lf 125356406513796) (lf 125356406513796)) (node (lf 48933166964745) (lf 90169349013516) (lf 48933166964745) (lf 48933166964745)) (lf 7584194605)) (node (node (lf 1155085) (lf 6641602564839673528336) (lf 1155085) (lf 1155085)) (node (lf 16174669969) (lf 1130481580922486792) (lf 16174669969) (lf 16174669969)) (node (lf 1712209) (lf 17181491270) (lf 1712209) (lf 1712209)) (lf 2023543)) (node (node (lf 1543675923) (lf 8855247886883911794712) (lf 1543675923) (lf 1543675923)) (node (lf 7010591510958326464662) (lf 11141341222) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 14564270233) (lf 3482023)) (node (node (lf 31337759301653) (lf 117658348077086) (lf 31337759301653) (lf 31337759301653)) (node (lf 1564735) (lf 1130534361642156102) (lf 1564735) (lf 1564735)) (lf 7047258181) (lf 3506491))) (node (node (node (lf 2617319431) (lf 3219847) (lf 2617319431) (lf 2617319431)) (node (lf 1035927981531652230) (lf 7896017207143898185774) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 110514274869385) (lf 127552879132686) (lf 110514274869385) (lf 110514274869385)) (lf 13503521126143666995246)) (node (node (lf 86321394720901) (lf 8855301925681393827856) (lf 86321394720901) (lf 86321394720901)) (node (lf 7717969971) (lf 1130538755527983112) (lf 7717969971) (lf 7717969971)) (node (lf 15101206673) (lf 135255768875116) (lf 15101206673) (lf 15101206673)) (lf 17249001705)) (node (node (lf 99516071190675) (lf 6641539521041959993372) (lf 99516071190675) (lf 99516071190675)) (node (lf 101717107974297) (lf 16846274670) (lf 101717107974297) (lf 101717107974297)) (lf 794717) (lf 3408145)) (node (node (lf 101715094446217) (lf 98966650126366) (lf 101715094446217) (lf 101715094446217)) (node (lf 12819226783) (lf 1130534363923857512) (lf 12819226783) (lf 12819226783)) (lf 16443547813) (lf 3211591))) (node (node (node (lf 13355901063) (lf 6420151563962208682000) (lf 13355901063) (lf 13355901063)) (node (lf 11068532865973856059428) (lf 7379562419573154644020) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 128107668906121) (lf 17181098006) (lf 128107668906121) (lf 128107668906121)) (lf 1657386792662138960)) (node (node (lf 25840603750407) (lf 6420178589958019465240) (lf 25840603750407) (lf 25840603750407)) (node (lf 101716973740197) (lf 1130512367651176462) (lf 101716973740197) (lf 101716973740197)) (node (lf 65426780905495) (lf 8560172056890246201400) (lf 65426780905495) (lf 65426780905495)) (lf 1153056760913527000)) (node (node (lf 47830836387863) (lf 7379472334386467536924) (lf 47830836387863) (lf 47830836387863)) (node (lf 1564861) (lf 1130538757407031332) (lf 1564861) (lf 1564861)) (lf 1827031) (lf 3522845)) (node (node (lf 1269907) (lf 109962706092076) (lf 1269907) (lf 1269907)) (node (lf 1459221259681832964) (lf 8559964864919107715080) (lf 1459221259681832964) (lf 1459221259681832964)) (lf 16577798375) (lf 3359067)))) (node (node (node (node (lf 1204363) (lf 3260777) (lf 1204363) (lf 1204363)) (node (lf 999903581552459918) (lf 117660629778496) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 14430036103) (lf 8560172030501967134728) (lf 14430036103) (lf 14430036103)) (lf 15638241481)) (node (node (lf 7379382255801213173892) (lf 6641539514444890226704) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11745419407) (lf 131954281152576) (lf 11745419407) (lf 11745419407)) (node (lf 14966988999) (lf 118759604551736) (lf 14966988999) (lf 14966988999)) (lf 7986896947)) (node (node (lf 44531361898505) (lf 8855211858086892765208) (lf 44531361898505) (lf 44531361898505)) (node (lf 65424767508503) (lf 10403102742) (lf 65424767508503) (lf 65424767508503)) (node (lf 9076798001593970114710) (lf 1153051260267364422) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3162371)) (node (node (lf 100615985488007) (lf 8855301932278463594524) (lf 100615985488007) (lf 100615985488007)) (node (lf 4094074925) (lf 1130517868833275972) (lf 4094074925) (lf 4094074925)) (lf 942187) (lf 3359023))) (node (node (node (lf 11074084997) (lf 3482023) (lf 11074084997) (lf 11074084997)) (node (lf 56628540203047) (lf 98967589650476) (lf 56628540203047) (lf 56628540203047)) (node (lf 44535120437257) (lf 127552744914956) (lf 44535120437257) (lf 44535120437257)) (lf 132507057873069)) (node (node (lf 24740957921293) (lf 6715398548333900709904) (lf 24740957921293) (lf 24740957921293)) (node (lf 16174817425) (lf 16845438984) (lf 16174817425) (lf 16174817425)) (node (lf 62128917192721) (lf 130855843250256) (lf 62128917192721) (lf 62128917192721)) (lf 7986798647)) (node (node (lf 12013707411) (lf 8855256894083166552088) (lf 12013707411) (lf 12013707411)) (node (lf 9076653869361651826838) (lf 16845930564) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 778267) (lf 3211529)) (node (node (lf 48932092846103) (lf 6715389548831227346974) (lf 48932092846103) (lf 48932092846103)) (node (lf 532543) (lf 1130522267685158992) (lf 532543) (lf 532543)) (lf 7315693605) (lf 3408193))) (node (node (node (lf 4764852231) (lf 3473789) (lf 4764852231) (lf 4764852231)) (node (lf 7181033515) (lf 7896026214343152943150) (lf 7181033515) (lf 7181033515)) (node (lf 128107668906183) (lf 82473304375316) (lf 128107668906183) (lf 128107668906183)) (lf 132507192058031)) (node (node (lf 10537279629) (lf 131951059927056) (lf 10537279629) (lf 10537279629)) (node (lf 16308936883) (lf 1130494775330652172) (lf 16308936883) (lf 16308936883)) (node (lf 14430134419) (lf 135256305746036) (lf 14430134419) (lf 14430134419)) (lf 16577798329)) (node (node (lf 99516071190661) (lf 86871887822876) (lf 99516071190661) (lf 99516071190661)) (node (lf 12416639129) (lf 16846340214) (lf 12416639129) (lf 12416639129)) (lf 15101304989) (lf 3178773)) (node (node (lf 828746454143238280) (lf 7379517371482252951582) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1441187619047702584) (lf 1130537662727225452) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 7449944167) (lf 3342663))) (node (node (node (lf 13745036271623) (lf 7379382255796850196496) (lf 13745036271623) (lf 13745036271623)) (node (lf 12684992677) (lf 109963242962996) (lf 12684992677) (lf 12684992677)) (node (lf 8560262138234951729288) (lf 8560226081394077073430) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 16175194345)) (node (node (lf 9731956875) (lf 86871619387416) (lf 9731956875) (lf 9731956875)) (node (lf 103916265447573) (lf 1130537656418992142) (lf 103916265447573) (lf 103916265447573)) (node (lf 119311441748119) (lf 1153035866164822072) (lf 119311441748119) (lf 119311441748119)) (lf 1153056760108089528)) (node (node (lf 47830836371463) (lf 6641611578635998052380) (lf 47830836371463) (lf 47830836371463)) (node (lf 2056381) (lf 1130517866820010022) (lf 2056381) (lf 2056381)) (lf 53332690018385) (lf 3473695)) (node (node (lf 10478164998020038606868) (lf 105564793733166) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 13490495621) (lf 108860778528776) (lf 13490495621) (lf 13490495621)) (lf 16040911047) (lf 3375457)))) (node (node (node (node (lf 1409359877) (lf 3195245) (lf 1409359877) (lf 1409359877)) (node (lf 1315106069726666756) (lf 131954818023496) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 44535120453701) (lf 1153030365385375752) (lf 44535120453701) (lf 44535120453701)) (lf 7315742763)) (node (node (lf 900803498022609028) (lf 94567664025616) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 16040452239) (lf 8855446071655795523656) (lf 16040452239) (lf 16040452239)) (node (lf 16040730767) (lf 114362363281476) (lf 16040730767) (lf 16040730767)) (lf 9224480056519836713138)) (node (node (lf 9731956877) (lf 7379481339386699038744) (lf 9731956877) (lf 9731956877)) (node (lf 93696104730989123407855638) (lf 1130504671606538262) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 53332287234073) (lf 1153055658985029712) (lf 53332287234073) (lf 53332287234073)) (lf 3227907)) (node (node (lf 6715326495144419672198) (lf 131951865233436) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 499757) (lf 1130534361507938372) (lf 499757) (lf 499757)) (lf 1990885) (lf 3424567))) (node (node (node (lf 13221601413) (lf 3309941) (lf 13221601413) (lf 13221601413)) (node (lf 1324114369164140550) (lf 7896026213243641315372) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 57730333810761) (lf 7969930265536739541004) (lf 57730333810761) (lf 57730333810761)) (lf 16175177901)) (node (node (lf 9887652997286160605194) (lf 8855220860888101011472) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 1080969475363537040) (lf 1130511267736879112) (lf 1080969475363537040) (lf 1080969475363537040)) (node (lf 1974481) (lf 127557845188696) (lf 1974481) (lf 1974481)) (lf 16577880247)) (node (node (lf 1220629) (lf 109961363914776) (lf 1220629) (lf 1220629)) (node (lf 31339772813337) (lf 16846028880) (lf 31339772813337) (lf 31339772813337)) (lf 2056413) (lf 3178765)) (node (node (lf 48932092846089) (lf 6715398556030482104350) (lf 48932092846089) (lf 48932092846089)) (node (lf 4228243487) (lf 1130538760359821392) (lf 4228243487) (lf 4228243487)) (lf 15906709733) (lf 3547567))) (node (node (node (lf 9597689991) (lf 3383707) (lf 9597689991) (lf 9597689991)) (node (lf 11745452171) (lf 109962840309806) (lf 11745452171) (lf 11745452171)) (node (lf 128107132035269) (lf 17181081620) (lf 128107132035269) (lf 128107132035269)) (lf 1080995317913796782)) (node (node (lf 11610988677) (lf 6420169582758764707864) (lf 11610988677) (lf 11610988677)) (node (lf 1482805) (lf 972862741059141644) (lf 1482805) (lf 1482805)) (node (lf 48934106587207) (lf 1153029267752779812) (lf 48934106587207) (lf 48934106587207)) (lf 17248985273)) (node (node (lf 810733705035423890) (lf 105563585773596) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 12953526425) (lf 1130504672546062372) (lf 12953526425) (lf 12953526425)) (lf 794719) (lf 3211543)) (node (node (lf 972878684850667656) (lf 105563719991326) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 175926223011896) (lf 140754334629998) (lf 175926223011896) (lf 175926223011896)) (lf 7986864231) (lf 3293515))) (node (node (node (lf 9739988966106397196292) (lf 5829873768000938803216) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 8707709974640019669132) (lf 8855401024664405458996) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14832771269) (lf 108862657576996) (lf 14832771269) (lf 14832771269)) (lf 141303419347177)) (node (node (lf 11745239183) (lf 98966247473176) (lf 11745239183) (lf 11745239183)) (node (lf 134702322458773) (lf 1130493676355878932) (lf 134702322458773) (lf 134702322458773)) (node (lf 119311441649815) (lf 8560181070686570725444) (lf 119311441649815) (lf 119311441649815)) (lf 208914994790492)) (node (node (lf 87421443301523) (lf 8855220867485170778140) (lf 87421443301523) (lf 87421443301523)) (node (lf 2056383) (lf 1130537658029604902) (lf 2056383) (lf 2056383)) (lf 1585320401457348688) (lf 3195173)) (node (node (lf 846763051944411276) (lf 100067638165556) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1630279) (lf 129751499767816) (lf 1630279) (lf 1630279)) (lf 15503777959) (lf 3514795))))) (node (node (node (node (node (lf 90117) (lf 3260771) (lf 90117) (lf 90117)) (node (lf 10551960965571011592206) (lf 109963377180726) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1468229559387742214) (lf 1153011673687425032) (lf 1468229559387742214) (lf 1468229559387742214)) (lf 13282160193960349040712)) (node (node (lf 9740205143287027277828) (lf 6715317483540607893520) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 11142328850567594852390) (lf 131953610063926) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 14832672909) (lf 108862791794726) (lf 14832672909) (lf 14832672909)) (lf 16175177937)) (node (node (lf 10671480967) (lf 131951596797976) (lf 10671480967) (lf 10671480967)) (node (lf 9002857884217955877012) (lf 1130517865612050452) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 135804653068487) (lf 1153049061109858372) (lf 135804653068487) (lf 135804653068487)) (lf 210014640652350)) (node (node (lf 118208171548823) (lf 7084369465202851627036) (lf 118208171548823) (lf 118208171548823)) (node (lf 2056347) (lf 1130517868027969592) (lf 2056347) (lf 2056347)) (lf 141302345474257) (lf 3162407))) (node (node (node (lf 4630618117) (lf 3211631) (lf 4630618117) (lf 4630618117)) (node (lf 125906229436549) (lf 131955757547606) (lf 125906229436549) (lf 125906229436549)) (node (lf 57729796874311) (lf 1153051256106614792) (lf 57729796874311) (lf 57729796874311)) (lf 7584194667)) (node (node (lf 11476770955) (lf 1179664) (lf 11476770955) (lf 11476770955)) (node (lf 16174669997) (lf 138004682096667) (lf 16174669997) (lf 16174669997)) (node (lf 130855843971214) (lf 114362497499206) (lf 130855843971214) (lf 130855843971214)) (lf 16443662517)) (node (node (lf 14026940557) (lf 7379508360984463310872) (lf 14026940557) (lf 14026940557)) (node (lf 100617327796375) (lf 1130531059885998102) (lf 100617327796375) (lf 100617327796375)) (lf 14564384921) (lf 3326211)) (node (node (lf 7896026205551422750854) (lf 105563719991326) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12685058221) (lf 1130522267014070342) (lf 12685058221) (lf 12685058221)) (lf 1876069) (lf 3391803))) (node (node (node (lf 1105927) (lf 3342711) (lf 1105927) (lf 1105927)) (node (lf 126456052433063) (lf 131952938975276) (lf 126456052433063) (lf 126456052433063)) (node (lf 114912455614661) (lf 108861181181966) (lf 114912455614661) (lf 114912455614661)) (lf 7584210991)) (node (node (lf 95118293049483) (lf 100065222246416) (lf 95118293049483) (lf 95118293049483)) (node (lf 3557187603) (lf 1130533257969762312) (lf 3557187603) (lf 3557187603)) (node (lf 16174948497) (lf 17181638744) (lf 16174948497) (lf 16174948497)) (lf 17249001717)) (node (node (lf 29139004465157) (lf 86871887822876) (lf 29139004465157) (lf 29139004465157)) (node (lf 1405158271937331224) (lf 15838961772) (lf 1405158271937331224) (lf 1405158271937331224)) (lf 2056403) (lf 3162383)) (node (node (lf 101715094462601) (lf 8855220868584682405918) (lf 101715094462601) (lf 101715094462601)) (node (lf 12953575583) (lf 1130538760896692312) (lf 12953575583) (lf 12953575583)) (lf 15906676933) (lf 3293509))) (node (node (node (lf 11208351879) (lf 3539327) (lf 11208351879) (lf 11208351879)) (node (lf 59927477723173) (lf 8855401021365870575662) (lf 59927477723173) (lf 59927477723173)) (node (lf 128107668971721) (lf 118757322850326) (lf 128107668971721) (lf 128107668971721)) (lf 62129722695761)) (node (node (lf 17043571204103) (lf 8855139800492854706200) (lf 17043571204103) (lf 17043571204103)) (node (lf 64325255864357) (lf 16845488142) (lf 64325255864357) (lf 64325255864357)) (node (lf 65426915254295) (lf 1153035864956862502) (lf 65426915254295) (lf 65426915254295)) (lf 17248886969)) (node (node (lf 17044108140563) (lf 6420241642551826022428) (lf 17044108140563) (lf 17044108140563)) (node (lf 516139) (lf 1130533259848810532) (lf 516139) (lf 516139)) (lf 15101321431) (lf 3391773)) (node (node (lf 221195) (lf 131951999451166) (lf 221195) (lf 221195)) (node (lf 1613893) (lf 82472499068936) (lf 1613893) (lf 1613893)) (lf 6912794663) (lf 3490135)))) (node (node (node (node (lf 1204357) (lf 3178857) (lf 1204357) (lf 1204357)) (node (lf 855771350710796430) (lf 131953610063926) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 127008023060679) (lf 1153022668803866632) (lf 127008023060679) (lf 127008023060679)) (lf 16175145191)) (node (node (lf 110511187370117) (lf 86871082516496) (lf 110511187370117) (lf 110511187370117)) (node (lf 11745452199) (lf 8855337980866691924032) (lf 11745452199) (lf 11745452199)) (node (lf 129756332327052) (lf 17181229094) (lf 129756332327052) (lf 129756332327052)) (lf 9445818464107210014928)) (node (node (lf 1187857) (lf 7084324427007554584600) (lf 1187857) (lf 1187857)) (node (lf 34638441930791) (lf 1130537656821645332) (lf 34638441930791) (lf 34638441930791)) (node (lf 9076798002144061571222) (lf 1153035867104346182) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 17248952513)) (node (node (lf 100615985488019) (lf 7379562406379015110684) (lf 100615985488019) (lf 100615985488019)) (node (lf 4362575917) (lf 1130534360702631992) (lf 4362575917) (lf 4362575917)) (lf 1153045214564942032) (lf 3326247))) (node (node (node (lf 78582687194285503361908741) (lf 3375473) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 1026919682631049348) (lf 95669054717996) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 57729259986953) (lf 91268860657676) (lf 57729259986953) (lf 57729259986953)) (lf 7315693613)) (node (node (lf 15944059559947) (lf 7084324422609508073488) (lf 15944059559947) (lf 15944059559947)) (node (lf 12953428113) (lf 1130484879457419272) (lf 12953428113) (lf 12953428113)) (node (lf 62128917192777) (lf 118761215164496) (lf 62128917192777) (lf 62128917192777)) (lf 7986896983)) (node (node (lf 3422724115) (lf 7084369463003828371480) (lf 3422724115) (lf 3422724115)) (node (lf 9076653869361651925158) (lf 16845684774) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 1008925627905540248) (lf 3514795)) (node (node (lf 48929945346069) (lf 131951999451166) (lf 48929945346069) (lf 48929945346069)) (node (lf 4362592311) (lf 1130537660177088582) (lf 4362592311) (lf 4362592311)) (lf 7047258149) (lf 3522875))) (node (node (node (lf 4764803079) (lf 3375485) (lf 4764803079) (lf 4764803079)) (node (lf 3154485291) (lf 8855247898978539700270) (lf 3154485291) (lf 3154485291)) (node (lf 119311039013063) (lf 130851414065166) (lf 119311039013063) (lf 119311039013063)) (lf 16175194347)) (node (node (lf 95117487743109) (lf 109960827043856) (lf 95117487743109) (lf 95117487743109)) (node (lf 11289920813158069854226) (lf 140754333794312) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 16174948497) (lf 17181802604) (lf 16174948497) (lf 16174948497)) (lf 17249001689)) (node (node (lf 99516339626131) (lf 6715326497336932417564) (lf 99516339626131) (lf 99516339626131)) (node (lf 12416639157) (lf 16846323828) (lf 12416639157) (lf 12416639157)) (lf 6510321693) (lf 3457297)) (node (node (lf 119307280490633) (lf 7896017198347805163550) (lf 119307280490633) (lf 119307280490633)) (node (lf 864796144030826654) (lf 1130537662458789992) (lf 864796144030826654) (lf 864796144030826654)) (lf 15369543845) (lf 3227975))) (node (node (node (lf 13356032135) (lf 6641512492847125954576) (lf 13356032135) (lf 13356032135)) (node (lf 11068532865973856059404) (lf 105565196386356) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 8560262142083443769540) (lf 7674728322658879438870) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 16175194349)) (node (node (lf 9961448974183116652550) (lf 6641539518842936737816) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 101716973740181) (lf 1130522263255973902) (lf 101716973740181) (lf 101716973740181)) (node (lf 103367511432038939215151126) (lf 1153029269094957112) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 1153056760913526968)) (node (node (lf 47832447000599) (lf 94568469331996) (lf 47832447000599) (lf 47832447000599)) (node (lf 1548467) (lf 1130504672680280102) (lf 1548467) (lf 1548467)) (lf 14967038111) (lf 3359007)) (node (node (lf 1269899) (lf 1409068) (lf 1269899) (lf 1269899)) (node (lf 1459221259681832964) (lf 1153003977105915912) (lf 1459221259681832964) (lf 1459221259681832964)) (lf 15638257863) (lf 3391835)))) (node (node (node (node (lf 80273610948740) (lf 3309929) (lf 80273610948740) (lf 80273610948740)) (node (lf 8191210140077751713934) (lf 1638472) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 15503777927) (lf 1153029265873731592) (lf 15503777927) (lf 15503777927)) (lf 16175145161)) (node (node (lf 900799099506311300) (lf 7084261372214724771856) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 16040452263) (lf 123158724870216) (lf 16040452263) (lf 16040452263)) (node (lf 16040730823) (lf 135252279214136) (lf 16040730823) (lf 16040730823)) (lf 16577896691)) (node (node (lf 44531361882121) (lf 6641611576436974796824) (lf 44531361882121) (lf 44531361882121)) (node (lf 65424633258023) (lf 16845553686) (lf 65424633258023) (lf 65424633258023)) (node (lf 1777753) (lf 8707836094666878156880) (lf 1777753) (lf 1777753)) (lf 3187075)) (node (node (lf 118208171532423) (lf 109961632350236) (lf 118208171532423) (lf 118208171532423)) (node (lf 4094074909) (lf 1130522266879852612) (lf 4094074909) (lf 4094074909)) (lf 1594336947366314084) (lf 3457327))) (node (node (node (lf 13221568645) (lf 3195253) (lf 13221568645) (lf 13221568645)) (node (lf 56628003266567) (lf 8855247897879028072492) (lf 56628003266567) (lf 56628003266567)) (node (lf 57730333745221) (lf 129751768203276) (lf 57730333745221) (lf 57730333745221)) (lf 15906726061)) (node (node (lf 24740957888517) (lf 7084333429808762830864) (lf 24740957888517) (lf 24740957888517)) (node (lf 105564794618000) (lf 1130493675550572552) (lf 105564794618000) (lf 105564794618000)) (node (lf 1513271052884049936) (lf 134154378182736) (lf 1513271052884049936) (lf 1513271052884049936)) (lf 7986667575)) (node (node (lf 14161191059) (lf 105563317338136) (lf 14161191059) (lf 14161191059)) (node (lf 9076653868811560468630) (lf 13288824902) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 12765570287955020955674) (lf 3260681)) (node (node (lf 31337759285257) (lf 94568603549726) (lf 31337759285257) (lf 31337759285257)) (node (lf 4228309039) (lf 1130531063778312272) (lf 4228309039) (lf 4228309039)) (lf 7852564549) (lf 3473729))) (node (node (node (lf 2617434119) (lf 3506557) (lf 2617434119) (lf 2617434119)) (node (lf 11745468587) (lf 8855256906177794457646) (lf 11745468587) (lf 11745468587)) (node (lf 119310502125705) (lf 101165002326036) (lf 119310502125705) (lf 119310502125705)) (lf 16175194287)) (node (node (lf 11611021453) (lf 5829873772398985314328) (lf 11611021453) (lf 11611021453)) (node (lf 12282388627) (lf 1130504670935449612) (lf 12282388627) (lf 12282388627)) (node (lf 16309182611) (lf 17181868148) (lf 16309182611) (lf 16309182611)) (lf 16577667257)) (node (node (lf 99516339626117) (lf 7895918118056491204636) (lf 99516339626117) (lf 99516339626117)) (node (lf 106115288703129) (lf 2097307) (lf 106115288703129) (lf 106115288703129)) (lf 1810589) (lf 3277077)) (node (node (lf 972861642219094152) (lf 100066161770526) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1441187619047702584) (lf 140754334613612) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 7986815079) (lf 3457353))) (node (node (node (lf 40133315338247) (lf 83572547584016) (lf 40133315338247) (lf 40133315338247)) (node (lf 11611185293) (lf 7896107282434980642868) (lf 11611185293) (lf 11611185293)) (node (lf 8560262142083443769480) (lf 1153035863883120662) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 141303419363537)) (node (node (lf 9731956871) (lf 7895918115857467949080) (lf 9731956871) (lf 9731956871)) (node (lf 101716973625493) (lf 1130538755930636302) (lf 101716973625493) (lf 101716973625493)) (node (lf 122610110881991) (lf 1153040264211398712) (lf 122610110881991) (lf 122610110881991)) (lf 1153055660596461752)) (node (node (lf 47832447049751) (lf 6715398554930970476572) (lf 47832447049751) (lf 47832447049751)) (node (lf 1564851) (lf 1130522264866586662) (lf 1564851) (lf 1564851)) (lf 12986944728738600517712) (lf 3490079)) (node (node (lf 10478164998020038606860) (lf 109962840309806) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 125907571875973) (lf 114358336749576) (lf 125907571875973) (lf 125907571875973)) (lf 16040911015) (lf 3408225)))) (node (node (node (node (lf 2483101701) (lf 3244397) (lf 2483101701) (lf 2483101701)) (node (lf 1315106070263537668) (lf 1753174) (lf 1315106070263537668) (lf 1315106070263537668)) (node (lf 48933166964805) (lf 8560226073697495678984) (lf 48933166964805) (lf 48933166964805)) (lf 7449960523)) (node (node (lf 1138699) (lf 95667175669776) (lf 1138699) (lf 1138699)) (node (lf 131403384938639) (lf 123159664394326) (lf 131403384938639) (lf 131403384938639)) (node (lf 14966907023) (lf 118760409858116) (lf 14966907023) (lf 14966907023)) (lf 2007157)) (node (node (lf 9731956873) (lf 95667712540696) (lf 9731956873) (lf 9731956873)) (node (lf 101717107957927) (lf 1130511268676403222) (lf 101717107957927) (lf 101717107957927)) (node (lf 1549287205854838808) (lf 1153056758496673872) (lf 1549287205854838808) (lf 1549287205854838808)) (lf 3260675)) (node (node (lf 7895918115861830975622) (lf 8855401011470265925660) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 499741) (lf 1130537660042870852) (lf 499741) (lf 499741)) (lf 1925351) (lf 3178809))) (node (node (node (lf 11074183301) (lf 3162487) (lf 11074183301) (lf 11074183301)) (node (lf 10847144912193109417990) (lf 105564659515436) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 48933703852041) (lf 82472901722126) (lf 48933703852041) (lf 48933703852041)) (lf 15906676909)) (node (node (lf 9887652997286160605188) (lf 7084360451406527102992) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 131954281660560) (lf 1130512367248523272) (lf 131954281660560) (lf 131954281660560)) (node (lf 1712273) (lf 129756868477016) (lf 1712273) (lf 1712273)) (lf 16577781975)) (node (node (lf 15944596496403) (lf 8855337958876459368472) (lf 15944596496403) (lf 15944596496403)) (node (lf 35737953558553) (lf 14496784472) (lf 35737953558553) (lf 35737953558553)) (lf 1810587) (lf 3195149)) (node (node (lf 10330573028832560988180) (lf 7084333437505344225310) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 516143) (lf 1130531064315183192) (lf 516143) (lf 516143)) (lf 16443580645) (lf 3178821))) (node (node (node (lf 10134560903) (lf 3408255) (lf 10134560903) (lf 10134560903)) (node (lf 15772016811) (lf 7896107279136445759534) (lf 15772016811) (lf 15772016811)) (node (lf 114912455598217) (lf 1153040261795479572) (lf 114912455598217) (lf 114912455598217)) (lf 1974385)) (node (node (lf 11611119757) (lf 6641530511643681980440) (lf 11611119757) (lf 11611119757)) (node (lf 29140480991253) (lf 1130522263121756172) (lf 29140480991253) (lf 29140480991253)) (node (lf 65426915254355) (lf 1153030367264423972) (lf 65426915254355) (lf 65426915254355)) (lf 16443580633)) (node (node (lf 810731505810817156) (lf 109961632350236) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 864792845495992472) (lf 1130511269615927332) (lf 864792845495992472) (lf 864792845495992472)) (lf 6510338079) (lf 3277079)) (node (node (lf 972878684850651272) (lf 8855301933377975222302) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 12953575609) (lf 140754334679156) (lf 12953575609) (lf 12953575609)) (lf 7449927751) (lf 3342667))) (node (node (node (lf 79791760533807327459983364) (lf 85771570872336) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1433647) (lf 105565330604086) (lf 1433647) (lf 1433647)) (node (lf 15906513093) (lf 114360215797796) (lf 15906513093) (lf 15906513093)) (lf 132507057856721)) (node (node (lf 96217938911371) (lf 100065759117336) (lf 96217938911371) (lf 96217938911371)) (node (lf 6936804533563976614036) (lf 1130494775867523092) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 135804250415255) (lf 1153030369411907652) (lf 135804250415255) (lf 135804250415255)) (lf 208914994659388)) (node (node (lf 100615582834835) (lf 7379508363183486566428) (lf 100615582834835) (lf 100615582834835)) (node (lf 1466539) (lf 1130538757541249062) (lf 1466539) (lf 1466539)) (lf 1585320401457315920) (lf 3227941)) (node (node (lf 990878240020267148) (lf 105565196386356) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1468229559387750471) (lf 130851011411976) (lf 1468229559387750471) (lf 1468229559387750471)) (lf 9076870068535266164902) (lf 3539297))))) (node (node (node (node (node (lf 1161938600137375748) (lf 3309923) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 10551960982613777399830) (lf 1490998) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 14430052551) (lf 7231952413996934955016) (lf 14430052551) (lf 14430052551)) (lf 1621353597059760200)) (node (node (lf 84122371432583) (lf 7084252365015470014480) (lf 84122371432583) (lf 84122371432583)) (node (lf 11142328842320922066958) (lf 8855401025763917086774) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 15906414733) (lf 114360350015526) (lf 15906414733) (lf 15906414733)) (lf 17248952553)) (node (node (lf 11745222791) (lf 6420241640352802766872) (lf 11745222791) (lf 11745222791)) (node (lf 9002857885867424645268) (lf 1130522263658627092) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 135804116066455) (lf 1153051260133146692) (lf 135804116066455) (lf 135804116066455)) (lf 210014640521278)) (node (node (lf 100615582834823) (lf 7379517370382741323804) (lf 100615582834823) (lf 100615582834823)) (node (lf 9224227824150015983770) (lf 1130522266074546232) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 141302345441489) (lf 3211559))) (node (node (node (lf 2483200005) (lf 3260783) (lf 2483200005) (lf 2483200005)) (node (lf 98967590576260) (lf 131956428636256) (lf 98967590576260) (lf 98967590576260)) (node (lf 44535120453641) (lf 1153055654153191432) (lf 44535120453641) (lf 44535120453641)) (lf 7315742765)) (node (node (lf 11476787339) (lf 117657408552976) (lf 11476787339) (lf 11476787339)) (node (lf 12953444497) (lf 138005219033115) (lf 12953444497) (lf 12953444497)) (node (lf 130856783577230) (lf 127556637229126) (lf 130856783577230) (lf 130856783577230)) (lf 16443547829)) (node (node (lf 14026940553) (lf 98966247473176) (lf 14026940553) (lf 14026940553)) (node (lf 105015642742935) (lf 1130533258909286422) (lf 105015642742935) (lf 105015642742935)) (lf 15101272265) (lf 3350935)) (node (node (lf 1253401) (lf 109961766567966) (lf 1253401) (lf 1253401)) (node (lf 12685058205) (lf 1130531063107223622) (lf 12685058205) (lf 12685058205)) (lf 7315726437) (lf 3440955))) (node (node (node (lf 1006706695) (lf 3449251) (lf 1006706695) (lf 1006706695)) (node (lf 126455515504774) (lf 8855401020266358947884) (lf 126455515504774) (lf 126455515504774)) (node (lf 119310502125765) (lf 114358739402766) (lf 119310502125765) (lf 119310502125765)) (lf 7449960495)) (node (node (lf 10537246859) (lf 7379562399781945344016) (lf 10537246859) (lf 10537246859)) (node (lf 7717953587) (lf 1130534357481406472) (lf 7717953587) (lf 7717953587)) (node (lf 16174948553) (lf 135255500439656) (lf 16174948553) (lf 16174948553)) (lf 16577896681)) (node (node (lf 10182836929063844724740) (lf 6346391615862070296604) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1405158271937314840) (lf 16846258284) (lf 1405158271937314840) (lf 1405158271937314840)) (lf 1126021967398977690) (lf 3244303)) (node (node (lf 119307280507017) (lf 7084360459103108497438) (lf 119307280507017) (lf 119307280507017)) (node (lf 12819292335) (lf 140754334449752) (lf 12819292335) (lf 12819292335)) (lf 15906676901) (lf 3342661))) (node (node (node (lf 13355835527) (lf 5829855753602429288464) (lf 13355835527) (lf 13355835527)) (node (lf 59926403915789) (lf 7084369478396991160372) (lf 59926403915789) (lf 59926403915789)) (node (lf 119311039013001) (lf 127553416003606) (lf 119311039013001) (lf 119311039013001)) (lf 1657386792662171752)) (node (node (lf 25840603766799) (lf 86871619387416) (lf 25840603766799) (lf 25840603766799)) (node (lf 64325255864341) (lf 1130504671069667342) (lf 64325255864341) (lf 64325255864341)) (node (lf 65426781003847) (lf 1153040263003439142) (lf 65426781003847) (lf 65426781003847)) (lf 17248755897)) (node (node (lf 30238247673875) (lf 6641602571436743295004) (lf 30238247673875) (lf 30238247673875)) (node (lf 417835) (lf 1130534359360454692) (lf 417835) (lf 417835)) (lf 1843423) (lf 3473693)) (node (node (lf 1286299) (lf 8855401012569777553438) (lf 1286299) (lf 1286299)) (node (lf 178127595176005) (lf 7231799291609604079624) (lf 178127595176005) (lf 178127595176005)) (lf 108203214782563847118569510) (lf 3211609)))) (node (node (node (node (lf 1138823) (lf 3211625) (lf 1138823) (lf 1138823)) (node (lf 999886538786652302) (lf 109964048269376) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 118210990497927) (lf 7305793433487435923464) (lf 118210990497927) (lf 118210990497927)) (lf 15638257865)) (node (node (lf 110511187435657) (lf 6346391609265000529936) (lf 110511187435657) (lf 110511187435657)) (node (lf 11745452175) (lf 117660629778496) (lf 11745452175) (lf 11745452175)) (node (lf 129757137731724) (lf 108863999754296) (lf 129757137731724) (lf 129757137731724)) (lf 1990771)) (node (node (lf 9346855575561) (lf 94568200896536) (lf 9346855575561) (lf 9346855575561)) (node (lf 31339772698647) (lf 1130538756333289492) (lf 31339772698647) (lf 31339772698647)) (node (lf 9076770979996205891734) (lf 1153040265150922822) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 17248821441)) (node (node (lf 118208171532435) (lf 105563585773596) (lf 118208171532435) (lf 118208171532435)) (node (lf 4362575901) (lf 1130537659237564472) (lf 4362575901) (lf 4362575901)) (lf 843877) (lf 3391789))) (node (node (node (lf 9463472261) (lf 3408241) (lf 9463472261) (lf 9463472261)) (node (lf 1368103) (lf 7895990184446622285868) (lf 1368103) (lf 1368103)) (node (lf 48933703852101) (lf 114358605185036) (lf 48933703852101) (lf 48933703852101)) (lf 13429734148749317144620)) (node (node (lf 24740957888523) (lf 94567664025616) (lf 24740957888523) (lf 24740957888523)) (node (lf 16174817453) (lf 1130485978969063432) (lf 16174817453) (lf 16174817453)) (node (lf 53331750363153) (lf 127557308317776) (lf 53331750363153) (lf 53331750363153)) (lf 7986896951)) (node (node (lf 82814444134824463330082835) (lf 100065759117336) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 9076653869361651925142) (lf 12349300792) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 778333) (lf 3547567)) (node (node (lf 31337759301641) (lf 6420241643651337650206) (lf 31337759301641) (lf 31337759301641)) (node (lf 4362592303) (lf 1130538759688732742) (lf 4362592303) (lf 4362592303)) (lf 7852630117) (lf 3350935))) (node (node (node (lf 1543626759) (lf 3391869) (lf 1543626759) (lf 1543626759)) (node (lf 3020251147) (lf 7084369475098456277038) (lf 3020251147) (lf 3020251147)) (node (lf 128107132035271) (lf 135249460641806) (lf 128107132035271) (lf 128107132035271)) (lf 132507192090799)) (node (node (lf 9731940485) (lf 7896107262643771342864) (lf 9731940485) (lf 9731940485)) (node (lf 12282405043) (lf 1130484879725854732) (lf 12282405043) (lf 12282405043)) (node (lf 1522279351986053138) (lf 135255903092846) (lf 1522279351986053138) (lf 1522279351986053138)) (lf 17249001657)) (node (node (lf 86321931657349) (lf 7084261378811794538524) (lf 86321931657349) (lf 86321931657349)) (node (lf 106115288719513) (lf 16509747227) (lf 106115288719513) (lf 106115288719513)) (lf 761885) (lf 3522833)) (node (node (lf 119309428007061) (lf 8855247890182446678046) (lf 119309428007061) (lf 119309428007061)) (node (lf 1581121) (lf 1130538761970434152) (lf 1581121) (lf 1581121)) (lf 9003074085041038983332) (lf 3260743))) (node (node (node (lf 7305658333200028598407) (lf 6715299469142098378768) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11611234469) (lf 7896071253637961613364) (lf 11611234469) (lf 11611234469)) (node (lf 7969930299079227113608) (lf 8560172038198548529174) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 141303419363561)) (node (node (lf 87420906365067) (lf 7084261376612771282968) (lf 87420906365067) (lf 87420906365067)) (node (lf 99517816152213) (lf 1130531059349127182) (lf 99517816152213) (lf 99517816152213)) (node (lf 119311441748167) (lf 1153030368606601272) (lf 119311441748167) (lf 119311441748167)) (lf 1153056760913395896)) (node (node (lf 30238650327059) (lf 7895981168451274506268) (lf 30238650327059) (lf 30238650327059)) (node (lf 1548459) (lf 1130511269750145062) (lf 1548459) (lf 1548459)) (lf 1826975) (lf 3408159)) (node (node (lf 1286173) (lf 117659287601196) (lf 1286173) (lf 1286173)) (node (lf 178127595151364) (lf 91268592222216) (lf 178127595151364) (lf 178127595151364)) (lf 15638257831) (lf 3490139)))) (node (node (node (node (lf 1089541) (lf 3342697) (lf 1089541) (lf 1089541)) (node (lf 1351717) (lf 117661166649416) (lf 1351717) (lf 1351717)) (node (lf 1035945575462789254) (lf 7674737322161552801800) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 1080992019110461640)) (node (node (lf 900803497552822404) (lf 86871082516496) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 12819226767) (lf 131954818023496) (lf 12819226767) (lf 12819226767)) (node (lf 14027382927) (lf 17181376568) (lf 14027382927) (lf 14027382927)) (lf 16577880275)) (node (node (lf 1224988445433233416) (lf 6715398552731947221016) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 65424633258007) (lf 1130493676490096662) (lf 65424633258007) (lf 65424633258007)) (node (lf 53332287348809) (lf 1153040265822011472) (lf 53332287348809) (lf 53332287348809)) (lf 3195139)) (node (node (lf 118209782210711) (lf 8855337961075482624028) (lf 118209782210711) (lf 118209782210711)) (node (lf 499765) (lf 1130531062973005892) (lf 499765) (lf 499765)) (lf 1892581) (lf 3277107))) (node (node (node (lf 10000375941) (lf 3228021) (lf 10000375941) (lf 10000375941)) (node (lf 1324087980348203014) (lf 7084369473998944649260) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 48933166948361) (lf 135249326424076) (lf 48933166948361) (lf 48933166948361)) (lf 16175177957)) (node (node (lf 9887580933094851559428) (lf 95667175669776) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 131954281660588) (lf 1130494775062216712) (lf 131954281660588) (lf 131954281660588)) (node (lf 1712329) (lf 135253889826896) (lf 1712329) (lf 1712329)) (lf 13798700558169410289718)) (node (node (lf 14161207443) (lf 7896071238244798824472) (lf 14161207443) (lf 14161207443)) (node (lf 1515577) (lf 16845946950) (lf 1515577) (lf 1515577)) (lf 1827037) (lf 3293449)) (node (node (lf 48929945329673) (lf 7895981169550786134046) (lf 48929945329673) (lf 48929945329673)) (node (lf 4228309023) (lf 1130534362313244752) (lf 4228309023) (lf 4228309023)) (lf 7852564517) (lf 3506497))) (node (node (node (lf 4764917767) (lf 3539325) (lf 4764917767) (lf 4764917767)) (node (lf 11611234443) (lf 105564793733166) (lf 11611234443) (lf 11611234443)) (node (lf 128106595147913) (lf 118757188632596) (lf 128106595147913) (lf 128106595147913)) (lf 16040943791)) (node (node (lf 95118293049477) (lf 85772107743256) (lf 95118293049477) (lf 95118293049477)) (node (lf 16308953267) (lf 1130511268005314572) (lf 16308953267) (lf 16308953267)) (node (lf 133055269986450) (lf 17181884534) (lf 133055269986450) (lf 133055269986450)) (lf 17248985321)) (node (node (lf 6641530511650192507012) (lf 8855148809891132719132) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12953526453) (lf 2097403) (lf 12953526453) (lf 12953526453)) (lf 1826911) (lf 3293461)) (node (node (lf 972878684850667668) (lf 8855256897381701435422) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 175926223028284) (lf 1130537662861443182) (lf 175926223028284) (lf 175926223028284)) (lf 7047274567) (lf 3195211))) (node (node (node (lf 13745036271621) (lf 7895891089861657165840) (lf 13745036271621) (lf 13745036271621)) (node (lf 15906218149) (lf 117659824472116) (lf 15906218149) (lf 15906218149)) (node (lf 8560262142083443753096) (lf 1153040261929697302) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 17248952559)) (node (node (lf 96217938927759) (lf 8855148807692109463576) (lf 96217938927759) (lf 96217938927759)) (node (lf 134702591025317) (lf 1130485979774369812) (lf 134702591025317) (lf 134702591025317)) (node (lf 122610110881943) (lf 1153051259327840312) (lf 122610110881943) (lf 122610110881943)) (lf 2056435)) (node (node (lf 84023517546404981246148614) (lf 95667980976156) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1564843) (lf 1130531060959739942) (lf 1564843) (lf 1564843)) (lf 12986944728738600517712) (lf 3522847)) (node (node (lf 103914386137229) (lf 1425454) (lf 103914386137229) (lf 103914386137229)) (node (lf 15369543813) (lf 118756383326216) (lf 15369543813) (lf 15369543813)) (lf 16577781959) (lf 3473761)))) (node (node (node (node (lf 4630585349) (lf 3260781) (lf 4630585349) (lf 4630585349)) (node (lf 10773348927599370608644) (lf 1835104) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 57729259987013) (lf 1153035862943596552) (lf 57729259987013) (lf 57729259987013)) (lf 16040960235)) (node (node (lf 1006739467) (lf 100065222246416) (lf 1006739467) (lf 1006739467)) (node (lf 8781505959233624260750) (lf 131955757547606) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16040648847) (lf 127556503011396) (lf 16040648847) (lf 16040648847)) (lf 7852679221)) (node (node (lf 114908697059465) (lf 7895990173451506008088) (lf 114908697059465) (lf 114908697059465)) (node (lf 105015777091751) (lf 1130512368188047382) (lf 105015777091751) (lf 105015777091751)) (node (lf 15101272279) (lf 1153055659521900632) (lf 15101272279) (lf 15101272279)) (lf 3285391)) (node (node (lf 7896026205551489900690) (lf 94568603549726) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 12953559221) (lf 1130538759554515012) (lf 12953559221) (lf 12953559221)) (lf 1990887) (lf 3211577))) (node (node (node (lf 13221666949) (lf 3211639) (lf 13221666949) (lf 13221666949)) (node (lf 100617059360903) (lf 7896071249239915102252) (lf 100617059360903) (lf 100617059360903)) (node (lf 57729796874249) (lf 91268994875406) (lf 57729796874249) (lf 57729796874249)) (lf 1080994218402152620)) (node (node (lf 86321394720907) (lf 98965710602256) (lf 86321394720907) (lf 86321394720907)) (node (lf 131954281644176) (lf 1130517864806744072) (lf 131954281644176) (lf 131954281644176)) (node (lf 16174948553) (lf 130856380121176) (lf 16174948553) (lf 16174948553)) (lf 16577781943)) (node (node (lf 29139004465171) (lf 117657945423896) (lf 29139004465171) (lf 29139004465171)) (node (lf 35737953542169) (lf 16846094424) (lf 35737953542169) (lf 35737953542169)) (lf 1827027) (lf 3244301)) (node (node (lf 84122774184073) (lf 7379481342685233922078) (lf 84122774184073) (lf 84122774184073)) (node (lf 516127) (lf 1130533263338471512) (lf 516127) (lf 516127)) (lf 15638241477) (lf 3195205))) (node (node (node (lf 11208302727) (lf 3441023) (lf 11208302727) (lf 11208302727)) (node (lf 1417261) (lf 8855337970971087274030) (lf 1417261) (lf 1417261)) (node (lf 128107668906181) (lf 101165136543766) (lf 128107668906181) (lf 128107668906181)) (lf 62129856946281)) (node (node (lf 6346382602072256233604) (lf 7084252369413516525592) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 64324987412517) (lf 140754333827084) (lf 64324987412517) (lf 64324987412517)) (node (lf 48934106587159) (lf 1153040262869221412) (lf 48934106587159) (lf 48934106587159)) (lf 16443580601)) (node (node (lf 810733704834072708) (lf 1277980) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 516157) (lf 891802896575283236) (lf 516157) (lf 516157)) (lf 778327) (lf 3326231)) (node (node (lf 237595) (lf 109961766567966) (lf 237595) (lf 237595)) (node (lf 17248559295) (lf 76974940848136) (lf 17248559295) (lf 17248559295)) (lf 7449927719) (lf 3211601))) (node (node (node (lf 9740205138888510980100) (lf 6346382602065745772560) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 25841409253391) (lf 109963377180726) (lf 25841409253391) (lf 25841409253391)) (node (lf 14027366541) (lf 118758262374436) (lf 14027366541) (lf 14027366541)) (lf 16175177961)) (node (node (lf 10671480971) (lf 105563317338136) (lf 10671480971) (lf 10671480971)) (node (lf 9002857885867424759972) (lf 1130504671472320532) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 135804116164807) (lf 8560226106682844512324) (lf 135804116164807) (lf 135804116164807)) (lf 208914457788476)) (node (node (lf 118207768879251) (lf 98966515908636) (lf 118207768879251) (lf 118207768879251)) (node (lf 1466523) (lf 140754334040102) (lf 1466523) (lf 1466523)) (lf 1585320401323098192) (lf 3260709)) (node (node (lf 990895282651873428) (lf 109963242962996) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1468220762355195910) (lf 134149546344456) (lf 1468220762355195910) (lf 1468220762355195910)) (lf 1908841) (lf 3162467))))) (node (node (node (node (node (lf 1106053) (lf 3342691) (lf 1106053) (lf 1106053)) (node (lf 10551960982613777399822) (lf 117659958689846) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 15503794375) (lf 7674674271766769500168) (lf 15503794375) (lf 15503794375)) (lf 1621357445551800392)) (node (node (lf 110511187370119) (lf 85771570872336) (lf 110511187370119) (lf 110511187370119)) (node (lf 11142328850567594852366) (lf 109964048269376) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 129757137731780) (lf 118758396592166) (lf 129757137731780) (lf 129757137731780)) (lf 16175145169)) (node (node (lf 11745353871) (lf 6641602569237720039448) (lf 11745353871) (lf 11745353871)) (node (lf 1499191) (lf 1130531059751780372) (lf 1499191) (lf 1499191)) (node (lf 9076798002144061571270) (lf 1153055658179723332) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 210014103650366)) (node (node (lf 118207768879239) (lf 100066027552796) (lf 118207768879239) (lf 118207768879239)) (node (lf 1548349) (lf 1130531062167699512) (lf 1548349) (lf 1548349)) (lf 9445746397716005191888) (lf 3260711))) (node (node (node (lf 4630683653) (lf 3285391) (lf 4630683653) (lf 4630683653)) (node (lf 125355869642884) (lf 6641611587432091074604) (lf 125355869642884) (lf 125355869642884)) (node (lf 57730333745223) (lf 78074720927756) (lf 57730333745223) (lf 57730333745223)) (lf 7584194661)) (node (node (lf 765696608578928779) (lf 131951059927056) (lf 765696608578928779) (lf 765696608578928779)) (node (lf 16174817455) (lf 1130480481410842632) (lf 16174817455) (lf 16174817455)) (node (lf 130856783495310) (lf 135253218738246) (lf 130856783495310) (lf 130856783495310)) (lf 134706416615604)) (node (node (lf 936828446616682632) (lf 7896017195049270280216) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 135801968320663) (lf 16845668388) (lf 135801968320663) (lf 135801968320663)) (lf 15101272217) (lf 3375365)) (node (node (lf 13745439023113) (lf 1294366) (lf 13745439023113) (lf 13745439023113)) (node (lf 12684992669) (lf 1130533262130511942) (lf 12684992669) (lf 12684992669)) (lf 7852597349) (lf 3473723))) (node (node (node (lf 1543577607) (lf 3187075) (lf 1543577607) (lf 1543577607)) (node (lf 126456052375686) (lf 98967723868206) (lf 126456052375686) (lf 126456052375686)) (node (lf 128106595147973) (lf 118756785979406) (lf 128106595147973) (lf 128106595147973)) (lf 7449927727)) (node (node (lf 11610988683) (lf 105562780467216) (lf 11610988683) (lf 11610988683)) (node (lf 3691405331) (lf 1130537656016338952) (lf 3691405331) (lf 3691405331)) (node (lf 14027399313) (lf 17181769832) (lf 14027399313) (lf 14027399313)) (lf 16577896665)) (node (node (lf 86321931657363) (lf 6420178592157042720796) (lf 86321931657363) (lf 86321931657363)) (node (lf 106115288719541) (lf 15973179502) (lf 106115288719541) (lf 106115288719541)) (lf 1810525) (lf 3326223)) (node (node (lf 119309428007063) (lf 7379508364282998194206) (lf 119309428007063) (lf 119309428007063)) (node (lf 12819292319) (lf 1130533264412213352) (lf 12819292319) (lf 12819292319)) (lf 16443547845) (lf 3162439))) (node (node (node (lf 11208417415) (lf 83572547584016) (lf 11208417415) (lf 11208417415)) (node (lf 11068316684945203691532) (lf 8855256909476329340980) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 128107132035209) (lf 135249997512726) (lf 128107132035209) (lf 128107132035209)) (lf 1657386792662171728)) (node (node (lf 25840603750411) (lf 6346391613663047041048) (lf 25840603750411) (lf 25840603750411)) (node (lf 64324987297813) (lf 1130511268139532302) (lf 64324987297813) (lf 64324987297813)) (node (lf 65426781003799) (lf 7674728341350577111096) (lf 65426781003799) (lf 65426781003799)) (lf 15638143161)) (node (node (lf 30238650343447) (lf 7084324429206577840156) (lf 30238650343447) (lf 30238650343447)) (node (lf 11584834534455200006170) (lf 1130537657895387172) (lf 11584834534455200006170) (lf 11584834534455200006170)) (lf 15101321375) (lf 3490077)) (node (node (lf 1302683) (lf 100067101294636) (lf 1302683) (lf 1302683)) (node (lf 178125716103172) (lf 7674521149379438624776) (lf 178125716103172) (lf 178125716103172)) (lf 16040927463) (lf 3277145)))) (node (node (node (node (lf 1204359) (lf 3228009) (lf 1204359) (lf 1204359)) (node (lf 999903581552459926) (lf 1572928) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 15503909063) (lf 7674728314962298044424) (lf 15503909063) (lf 15503909063)) (lf 16175145189)) (node (node (lf 684626317392527492) (lf 6420178585559972954128) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 12819226791) (lf 123158187999296) (lf 12819226791) (lf 12819226791)) (node (lf 129757137633420) (lf 114361557975096) (lf 129757137633420) (lf 129757137633420)) (lf 7986913395)) (node (node (lf 44531361898509) (lf 7895981166252251250712) (lf 44531361898509) (lf 44531361898509)) (node (lf 65424767508519) (lf 140754333892628) (lf 65424767508519) (lf 65424767508519)) (node (lf 9076798002144061472918) (lf 1153049061244076102) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 141303352131776)) (node (node (lf 118209782145171) (lf 7896071240443822080028) (lf 118209782145171) (lf 118209782145171)) (node (lf 532541) (lf 1130512371275055172) (lf 532541) (lf 532541)) (lf 942181) (lf 3457325))) (node (node (node (lf 10000343173) (lf 3457393) (lf 10000343173) (lf 10000343173)) (node (lf 30239724199943) (lf 7084360466799689891884) (lf 30239724199943) (lf 30239724199943)) (node (lf 57729796874309) (lf 118756651761676) (lf 57729796874309) (lf 57729796874309)) (lf 16175177963)) (node (node (lf 15944059559941) (lf 8855211853688846254096) (lf 15944059559941) (lf 15944059559941)) (node (lf 16174653585) (lf 10402988040) (lf 16174653585) (lf 16174653585)) (node (lf 62127843385361) (lf 129756331606096) (lf 62127843385361) (lf 62127843385361)) (lf 7986798679)) (node (node (lf 10134659219) (lf 7896026202248525037592) (lf 10134659219) (lf 10134659219)) (node (lf 9076626847213796245654) (lf 16845832248) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 761939) (lf 3178761)) (node (node (lf 48929945346057) (lf 6641602572536254922782) (lf 48929945346057) (lf 48929945346057)) (node (lf 4362592287) (lf 140754334302278) (lf 4362592287) (lf 4362592287)) (lf 7315693637) (lf 3375425))) (node (node (node (lf 2617368583) (lf 3416479) (lf 2617368583) (lf 2617368583)) (node (lf 7181017131) (lf 100067235512366) (lf 7181017131) (lf 7181017131)) (node (lf 114912455614601) (lf 17181032462) (lf 114912455614601) (lf 114912455614601)) (lf 16175194343)) (node (node (lf 95118293082253) (lf 117657408552976) (lf 95118293082253) (lf 95118293082253)) (node (lf 12148170899) (lf 10403020812) (lf 12148170899) (lf 12148170899)) (node (lf 16309215443) (lf 17181818990) (lf 16309215443) (lf 16309215443)) (lf 16577798361)) (node (node (lf 99516339658901) (lf 7379409283991684235292) (lf 99516339658901) (lf 99516339658901)) (node (lf 12953526455) (lf 16510050422) (lf 12953526455) (lf 12953526455)) (lf 1843421) (lf 3490067)) (node (node (lf 119309428007049) (lf 7084369466302363254814) (lf 119309428007049) (lf 119309428007049)) (node (lf 1441187619047702584) (lf 140754334580840) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 1892455) (lf 3293511))) (node (node (node (lf 1122313) (lf 7084234350616960499728) (lf 1122313) (lf 1122313)) (node (lf 11611234445) (lf 8855301945472603127860) (lf 11611234445) (lf 11611234445)) (node (lf 8560226109437932765320) (lf 1153029266813255702) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 132507192074449)) (node (node (lf 96216999387275) (lf 7379409281792660979736) (lf 96216999387275) (lf 96216999387275)) (node (lf 103916265447589) (lf 1130533258372415502) (lf 103916265447589) (lf 103916265447589)) (node (lf 135804250415315) (lf 8560226100085774745656) (lf 135804250415315) (lf 135804250415315)) (lf 1108019664322756792)) (node (node (lf 47830836371475) (lf 8855211860285916020764) (lf 47830836371475) (lf 47830836371475)) (node (lf 1548443) (lf 1130512369261789222) (lf 1548443) (lf 1548443)) (lf 1843297) (lf 3440927)) (node (node (lf 10478164980977407000588) (lf 100067235512366) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 15369576645) (lf 107761266884616) (lf 15369576645) (lf 15369576645)) (lf 16577847527) (lf 3318163)))) (node (node (node (node (lf 872488965) (lf 3178861) (lf 872488965) (lf 872488965)) (node (lf 1315106070263595045) (lf 123158724870216) (lf 1315106070263595045) (lf 1315106070263595045)) (node (lf 1646665) (lf 8560181037701221892104) (lf 1646665) (lf 1646665)) (lf 7449976939)) (node (node (lf 900803498022609030) (lf 8855148803294062952464) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 16040583343) (lf 8855401035659521736776) (lf 16040583343) (lf 16040583343)) (node (lf 14966988943) (lf 108864805060676) (lf 14966988943) (lf 14966988943)) (lf 16309182643)) (node (node (lf 1225023080250851336) (lf 7084333434206809341976) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 65424633159703) (lf 1130494776001740822) (lf 65424633159703) (lf 65424633159703)) (node (lf 53332287348761) (lf 1153049061915164752) (lf 53332287348761) (lf 53332287348761)) (lf 3219847)) (node (node (lf 118209782145159) (lf 117658213859356) (lf 118209782145159) (lf 118209782145159)) (node (lf 4094009373) (lf 1130533261996294212) (lf 4094009373) (lf 4094009373)) (lf 1925349) (lf 3408183))) (node (node (node (lf 11074117765) (lf 3277173) (lf 11074117765) (lf 11074117765)) (node (lf 1324114368627269638) (lf 100067101294636) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 57729259970569) (lf 17181016076) (lf 57729259970569) (lf 57729259970569)) (lf 132507057823917)) (node (node (lf 9887652990688889487364) (lf 7895990169053459496976) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 131953073684624) (lf 1130504670667014152) (lf 131953073684624) (lf 131953073684624)) (node (lf 1843409) (lf 17181573200) (lf 1843409) (lf 1843409)) (lf 16577880279)) (node (node (lf 7748434236364146507923) (lf 8855301930079440338968) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35737953558581) (lf 13959913552) (lf 35737953558581) (lf 35737953558581)) (lf 1810643) (lf 3326217)) (node (node (lf 48932092846101) (lf 8855211861385427648542) (lf 48932092846101) (lf 48932092846101)) (node (lf 516151) (lf 1130537660848177232) (lf 516151) (lf 516151)) (lf 6778560549) (lf 3522881))) (node (node (node (lf 4765048839) (lf 3359103) (lf 4765048839) (lf 4765048839)) (node (lf 15772000427) (lf 7896071250339426730030) (lf 15772000427) (lf 15772000427)) (node (lf 119311039013061) (lf 135249863294996) (lf 119311039013061) (lf 119311039013061)) (lf 16040911023)) (node (node (lf 10537246853) (lf 6346382606463792283672) (lf 10537246853) (lf 10537246853)) (node (lf 1089971177462849682) (lf 1130512367516958732) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 1761367) (lf 1153022670682914852) (lf 1761367) (lf 1761367)) (lf 17248985305)) (node (node (lf 702645114753925252) (lf 95667980976156) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 12416622745) (lf 1130494776941264932) (lf 12416622745) (lf 12416622745)) (lf 6510338135) (lf 3162391)) (node (node (lf 7969822186296669536392) (lf 7379562407478526738462) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 175926223028280) (lf 1130538762373087342) (lf 175926223028280) (lf 175926223028280)) (lf 7047274535) (lf 3244363))) (node (node (node (lf 40133852274697) (lf 8855121781696298680336) (lf 40133852274697) (lf 40133852274697)) (node (lf 130303739076749) (lf 131953475846196) (lf 130303739076749) (lf 130303739076749)) (node (lf 181426532737034) (lf 1153051257046138902) (lf 181426532737034) (lf 181426532737034)) (lf 16175194321)) (node (node (lf 10671497359) (lf 95667712540696) (lf 10671497359) (lf 10671497359)) (node (lf 103915996881045) (lf 16845537300) (lf 103915996881045) (lf 103915996881045)) (node (lf 135804250415303) (lf 7674737355146901635140) (lf 135804250415303) (lf 135804250415303)) (lf 2056427)) (node (node (lf 84023517546408279781031942) (lf 7895990175650529263644) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1564827) (lf 1130534359494672422) (lf 1564827) (lf 1564827)) (lf 1585320401457348696) (lf 3178789)) (node (node (lf 121506572181645) (lf 117659421818926) (lf 121506572181645) (lf 121506572181645)) (node (lf 125357748953220) (lf 127552476479496) (lf 125357748953220) (lf 125357748953220)) (lf 16577781927) (lf 3490145)))) (node (node (node (node (lf 1409392645) (lf 3309933) (lf 1409392645) (lf 1409392645)) (node (lf 99517413499013) (lf 1966192) (lf 99517413499013) (lf 99517413499013)) (node (lf 40136939708425) (lf 1153040260990173192) (lf 40136939708425) (lf 40136939708425)) (lf 1126030764565946538)) (node (node (lf 5033287691) (lf 105562780467216) (lf 5033287691) (lf 5033287691)) (node (lf 12953444525) (lf 131956428636256) (lf 12953444525) (lf 12953444525)) (node (lf 130856783577286) (lf 135253084520516) (lf 130856783577286) (lf 130856783577286)) (lf 7852564533)) (node (node (lf 9731940489) (lf 8855220865286147522584) (lf 9731940489) (lf 9731940489)) (node (lf 101717107859607) (lf 1130517865746268182) (lf 101717107859607) (lf 101717107859607)) (node (lf 14564384969) (lf 1153055660864077932) (lf 14564384969) (lf 14564384969)) (lf 3293443)) (node (node (lf 7896026202252887867526) (lf 95668115193886) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12953559213) (lf 140754334285892) (lf 12953559213) (lf 12953559213)) (lf 1990891) (lf 3277113))) (node (node (node (lf 13221798021) (lf 3252619) (lf 13221798021) (lf 13221798021)) (node (lf 127005875364007) (lf 109962706092076) (lf 127005875364007) (lf 127005875364007)) (node (lf 57730333745161) (lf 101164599672846) (lf 57730333745161) (lf 57730333745161)) (lf 1957999)) (node (node (lf 95117487743115) (lf 8855247882485865283600) (lf 95117487743115) (lf 95117487743115)) (node (lf 1466419) (lf 1130522262853320712) (lf 1466419) (lf 1466419)) (node (lf 14027399313) (lf 134154915053656) (lf 14027399313) (lf 14027399313)) (lf 16577650871)) (node (node (lf 15944596496389) (lf 131951596797976) (lf 15944596496389) (lf 15944596496389)) (node (lf 1405158271937331252) (lf 15570526312) (lf 1405158271937331252) (lf 1405158271937331252)) (lf 2056415) (lf 3293453)) (node (node (lf 101715094462613) (lf 95668115193886) (lf 101715094462613) (lf 101715094462613)) (node (lf 12953575607) (lf 1130534362850115672) (lf 12953575607) (lf 12953575607)) (lf 15638241445) (lf 3227973))) (node (node (node (lf 13355786375) (lf 3473791) (lf 13355786375) (lf 13355786375)) (node (lf 59926403964965) (lf 117659421818926) (lf 59926403964965) (lf 59926403964965)) (node (lf 119310502109321) (lf 108861718052886) (lf 119310502109321) (lf 119310502109321)) (lf 62129856946257)) (node (node (lf 1171471) (lf 85772107743256) (lf 1171471) (lf 1171471)) (node (lf 64324987412501) (lf 1130485979371716622) (lf 64324987412501) (lf 64324987412501)) (node (lf 65426915254343) (lf 1153051257985663012) (lf 65426915254343) (lf 65426915254343)) (lf 16443449529)) (node (node (lf 810733705035423876) (lf 117658213859356) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 499755) (lf 1130512369127571492) (lf 499755) (lf 499755)) (lf 6376054815) (lf 3424537)) (node (node (lf 253979) (lf 8855337962174994251806) (lf 253979) (lf 253979)) (node (lf 17248559289) (lf 78074452492296) (lf 17248559289) (lf 17248559289)) (lf 7986798663) (lf 3244369))) (node (node (node (lf 9740205143286557491204) (lf 6420169578360718196752) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 61026049777679) (lf 7896107283534492270646) (lf 61026049777679) (lf 61026049777679)) (node (lf 14832771213) (lf 135250937036836) (lf 14832771213) (lf 14832771213)) (lf 141303419347153)) (node (node (lf 11745222795) (lf 109961363914776) (lf 11745222795) (lf 11745222795)) (node (lf 9002857885867424759956) (lf 1130511268542185492) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 118211661586583) (lf 1153035866970128452) (lf 118211661586583) (lf 118211661586583)) (lf 7986864223)) (node (node (lf 87421443301511) (lf 7896017197248293535772) (lf 87421443301511) (lf 87421443301511)) (node (lf 2056371) (lf 1130511270958104632) (lf 2056371) (lf 2056371)) (lf 123710025179345) (lf 3309861)) (node (node (lf 990895282651873420) (lf 1474612) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1468229558448218118) (lf 135249057988616) (lf 1468229558448218118) (lf 1468229558448218118)) (lf 13282160193960349040712) (lf 3195235))))))
set_option maxRecDepth 524288 in
private def p28273 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x167e2cf865889eb169430244f189ea13c42a24e318c0a38be6dd880a9b8316cc1f5450f88923702286c50d0a7a143a6e1c5c71b8538b618b8e129c57177c27484009c5338140258e279026389603f87358fde1cd2711c1c51c43016c04a43318bea017c20a432f865e0dcc1984e1f833e067400580f70121387618782391b92181a3a2c83f0e89386e2ce8e1989f2105270bc00b000e066270ac0070335375611b8dd500fd384e2eb80530471384609481a9061a08e40ba875b8f0e0c16413875a86030c141b583009c1f077c2ac83bd0e0a34c41024e0d8ad210142834d7980d635e2705c1830ad6142a0d0c38f073228ba0cec1a1001e0672704c037044931761d7855b187931466288c55192206a46314c5198ba314c0d88c5098bb06dc0d58c5c82ab04bc0aa4e07802203146a5478f90621e3a702c5d50c09380e2e5822a9c0309945184dff814203726fec0fd002537ee1e283289bf304bc0cd45978b2a165c32c4d3b9a760a1a6fbc1e71896083a6fac7ad102937ce2e18d648e271c4c4054df18042099410c4def825e056a6f6c0a10211356e0f38d5b0a8937ae29a849e9bd3159424f420f8ada083a3d5c3670f721eaa6f3c31910ba1e66422879884230f2410841ff83ca07fa6f2c5670b1120ce424883284ab09540094dc78096371a6f1c30f0471378639787138e261f1c1ff4ddf8bc60ffa6eec057080120de41388369bb70b341c24dd9838a2b826ebc5f30b4137566a0872e9ba704d427884d49ba315942504dcf8be601741224dcd80fa1de63bc8dcb90921cc26e4cd411015371e1ff807d1b8b1f1c423872e96172e341708b0a9b87117c6e0c03307ed1a562d086f50d2a15126dfc0050eee211c3884dbd9ae2087237cc5490df136ee42387c69b730c3c5014db780b602426d7c05f094121b643a886d02e621926d2c5650b11367e17085ab004a086a6a3c5a908661812646c053061a08dc641c3410f371e0c423879a98f3094c0528108989704bc0ab4c49878e351a61ecc3d0aed310e0ef83b502ce0812620c3ad1b5d30fe2bc8c3d87aa30ee3fb87f90f69057e0f3820e82b30564005815e966700c404cc5c905ea08a204bc099000e025a570c05b012d1c5e3988715800a1c5c38a483b8af21d7e38387559a5e1fc238ec8450ebd01ce2df861480e3011c024804b008a042c03881131b3e01cc6518c4318be320c02182910f3e3294120831f064a0c8c646871d0d1232a238ecb351666000415d82b7079a09741cf8343070a1e74136871718f21de42c1c5ab043101ce0898047008a01cc6308495187501ce089804b008a01cc2c18c451b0a32c22c1c073008a12542498c4a80e7044c0248045008601cc6228c85052213fe2fc824480e701c40398049008a010c27f8c3d0b061e7c24a8c488b0717e41488c49089a20ec6db44ff9b3e01c40398049008a310461e85d10bfa010c2fc8d81063e0c9c24a8ae315c230fc6268755082a124426b84f909fe151438e83430de20f343448582988301c40398049008a310461e4d7f863e091a620c2910bf2010c3aa84151077369412345838b061c3a3aac4431afe3102390c7210ea91e7e2f682448e3b1e6c3cf87130e3a20ec408858f8d6a163c3024db7889a36d62f584149b670b341954db1807a056a6d7c38f07a936b66c7879c9b57211c40547e78e3a1f9c28d4da984ba0ae26d3c12f033d36960c488fe9b47209c3cf4d9f9b3e0c1c024804b008a010c6218c83052209026cfc113009201146cf8c85187b125461e4da188f215126cfc043060e35e26cec03f0025366e25a83f69b33364c3024821908e20826cbc7211071365624884ff0a89364e6c7880c9b231a1c15d4d8f90921de26c6c33711f104c609883848f0300ec17c815a8e4b1c943c040a783d6029a145c28f05160e126c3c8270fcd1dd62a784b709111cb63ba85790e5a1fea3b5cd870ed5362e2fb82469b1304bc0cc4d8790b21fc26c2c499093a328a6c1cd750af108462b681e7020e08426b9c1e51ae536062fc82488e7b20fc39e4d7f8ba235aa6bec1450f821d4e4138752903720fc40d4d7b90921ef26bcc5f9048d35de3b187f28f1b213c3c64d75909a1fca3f1c7f90fc535ce2a983a103fd35c63e187ef0efd35be28d8d6d8f7a21243f24d258aa634926b5c0010b5235a61f486051acf1ef4424880c9a57164c69588169acb187431e485790ae199a4e8c72b10a5215e42b8859105520be1de89d08e531ca44174d57872e355a6b1cd2f1095358606b81fe9abf1ec43b1c84f0ec535766a783d09ab704d41074d5981b2087c13c426b8c5209aa6abc54d0c521bf26aac2cd1aa7094c1d183849aa307742a681f09a9f21343d84d4d874a053c0fe4d4b83fe07ec1d2815a9a93153437d4d4783ce06041074d458b8e0fda6a1c7771a83211c3c14d3f90c634f61e887b78e5a1eda3fec7130ffa164a69dc70710be1e4e41887928f2321643c84d39825e004a69bc1e704212136427884c9a6b1ebc699c8590ed534c643087738ff21dca697c85910ad34b62c9880b1a57211c3fe4d2987aa349e42b88590f5d34960f280db074e07fa3a4c38d03ba0f5405887b503e61cae395876687b31d8c427874883fb07940fe43d787b20d741eb4d2383ba152c1c681f08afb077c2ad83af040915ee2be852d0af5348619d83ab07ad) (q (ReplayFast.packedGroup 6 0x3c5616682fa9e2717dc1224f118d6a1f7c4084f0f84b61682786c53d09493c2e27186b49e1320342ff4f078a821282782c5ff0b523c0e4068f019af60f92407cd670bfd1f6e40787db09653bfe270851a9dfb0b641ad4efb87be19d415d4ef98ec6348a77bc5a70bfd3bd62d286630bfd3a9669387068eb7014c7524317862e138c3ad4ef38ade1c3a757c3ff0cc23aba778c80b1ddf36ec6ef4eed8baa0ffc2d48e309dd716a43024d6d9ada0f92774c54f090d3b9e2d48ece9dcb169c3024ee380460fa2770c16b0801269647f8a1502d2269238cc71901d53b7e1d081fc9dbb0f1c10548cd918205cc4664edb859e04da6e7c02d01251d1602e80928e331d1438c46098526373a303c351065d1636304858d0c0d213e02e884e9d93170c2464ec58066017c73d4eb380be36d2751c7ed09452d765ae8b5f0a8939ee20a8e6d8b2a0fda735c56d0419391e2d486029c6717c420a46938de61a4c3784e299c8e377a70fc53d0941387605e80129bab21346ab4d618ace34da6a5c55103f521663c58236909f128c424c293108f17cc12248458ea60012420c19b033e0f1c2b68d36907f17e420a4831835639b2413c0611c3d20262eb8e1c900f01246ea4805885638a2401c1e51a9520062eb8eb28ff3176c75147f780ae38ca135c39904d51fbe02c8ec88fdb179c33845e1861e17823f5c0531cd51fa602b8e7a83e307740f8420783be081a3f0c5531ac107ce0ee81f283df07740f7420583be0812101c1df04051ee62198ec48ed31ee43b4474d8f721d323d4c7f90f5104b63fc812c8f5b1fe43fb47238f5a1c8a3a3c7ad0e8d1d063d687408e6f1eb439b47958fde1e5238fc7ef0e3d1f3e3f787ce8e7f1fbc39f47d390621f4a3a5c8310e95179642285e48f4f213c3d3471b909e1c6a299c8590a65133641384cc8597209c16547df904e21023d2c83f0f491f6e41f87de8f4721243d1473b90921cea388c8470e21179640485e48b27201c2c947d9900a164a3ebc8030b251f5640085928a671fa429947a98fda14ca3d3c7eb0a6513363f084cc88ef1f6c23b47a58fae11da3d1c7d508ed1e563ec847686cf1ea41b3474f8f4a0d9a393c7a706cd1c6e3d1836685971e54165412d8e9e04b2015c7270055001638d80048e331c6400247118e22001238fc71f00091c8e39180049cbf014472f4ed98aa2379270dc0691c35393602b8e4c9be316c46f84ddf80ae377a6bfc0671afd01ce2f68072826f07a409b46998dea1a620fcc1e503f107ee0f281fa84030794100461f8dee187a106c1e70419084e0f382128417079c1054d49873635226c5c0671b153a462fa8e909c97019c7254e6380c6398a6c0c06b1b013b5e1bd837506552b8608d8ae09dab05e400940ed81da004a75bc4331d6d3b4e02d81c301293b460e18ae09d9f175c75882389d9b017414882449d971afc3774ec98236023a709c65d0bfd1d6e0298e950eb6384a763c11b1c7d3b1601383ea9d8700cc2354dab8a6a12823c1c5d50f0636ac7024d55878a35523b3c76706ce1fe43d447c785b2056a190c05d06411e2e3d6878a8f071e0c3e3823908020c1c26b819e9d83072c0178eb486370c6c1c24ebf82120acc6f682bb014a3af634082789d7737243014eb98066117c71147138baa1c4a75bc0271a8e396e6b383ea8ebb1ad472d875c9d6b017404a4eb381023ac66e486049b170c9c6c54eaf9c5e180a756c7150f913aae2b6849e9d53091c122831b0515381e2a98e0687d716a41f54e998092181474c8ea08b1f138c18b858e9d4f357c1e74ea58bae39a2751ce5f04fe391a6f0c5d51bc1210e086807c902b17541ff458f8bae08e43c587ad102a210c2c74ea1803206d403f4e9f81fe004a74ec4e108013a6e18f8d78864317dc1904df58e6e37d43014e999bea1cda74bcdcb00fd3a5609481ab02e939c60e48e7088a301a42284e9389361512748c0690a0a1052747c6170fff19242c9882310921ffa708c0531c21178602485e0904b210441388249077156441d4e8d8d7e35e2745c3071af120f630b86b51b2e20f2338c6710c29206642488189d1316cc3504743908e1d0a743c1cb1ce1393e2de8e4e9d0b026c07547a190b21e841b34e8381b6055a740c7cb1cbd39fe73e807a9c6713847194e7d8e6e1eb43e883fc9c67178c7198e7b861a393273cc1cb005e0242721c0571c86393273bc52303a917862f080810d1e1ad472d878a9ceb1afc1974e73837a0252721ce430f1539c601780949cdf1afc2864e339c66100272bc3ff0f9703ac3a287ca8f7b1ef442480571cad39b6013812907d605d43dd8757908e1d5a735c58d1cd30c3411c4e6784f61922722c04b1c8a01fa732c6170c59083e1078dec9c3304a40ba44518bd6114470c4e6385221e7a719ce330f9d398624185449cbf176c1ff4e5d888e185272dc7ad1085365e42487ff0b251f0e6cb87c29cb3372c03d4e578f92377a6f1ce4500f5020e02480818bc2378a000c0810002020a190c321048d369e0df8da69cab1d8c3b64e5384b60e126e5cdcb0f79394600e8dc09c9f00f47244e4d8bc608e2725c5ed1afd392622e83f69c8f1f3c71982369c8b1cdc721c7ad0fa2377a720c2930f3d38fe0e780969c7b204c3024e3b861a0b9471ccc831c2538de2eb830d1c26372427a4e359af61f22719c7ef0f11) (ReplayFast.packedGroup 6 0x3db233dc67b20e1426e3bb875702e9360e6c186fca13335d437e5097896a128284ac34b06ae067213bc03704ed424e01d8ffca12300fc7fe5063906e1a8272cce591ca13a2601e90628f871f0c744508f8cfa17b4838508d8522129a13bc5c504ee089a845c0311ff93e0e33e85b91f0542260f481eb00253ff613a8ffca10f16fc7a250858fda129a841c7791b3d350e6a1821887ff107c1ff4dcf8242373a6e6cdcd043115062a081eb03ce042414c849ea103079429d81eb01ba00e4243507f835a000283ec561040d41ee2d28602a0f315341cd86fca0ef34d41e944ff80d613fa83ac7b1079d41ce21e85ab1f353e162128f84908b21140a250718b721852837c4290fed41b60d784e11f8941a61a8818920d141ae01781d487cf35ec1f350698d7e0cb280dc03b2035419e26b90649caf014472b50658096100217cc2f902b9418e0f481e502ad066e0f481e709f2066a830c5d30c09417e025905d837201fa82dc30f13f1071e0f4837706fa079c0cd81a3038e0caa82cc65d0c01415682a8df0a0af36f41f450558efe1cd403850538ab640aa70cc4d7060e011c0d38e18a0a313dc196504f89321232826c3af07a5412e6c7880d0c013d2e2fc806b1e9518be31786350b410f462a483d0a0931bdc2a250478a963f52822c4c507e211d2821c18d0326004a820c55903ba152c3d3501b85f2406a81fc3c70ad606540af503d878e0604105503b8ad6060c10650398ad6060c0af5037878e064410550358a9633f2817d02f090d40ce2a58cfd1aee15da818c54b19fa35dc2bc474d8e9a1fea817c5c71f220fdc816c0d7040140ae10390298ed615da813cd2f1a660ef480082070c7e037c25350258ad2129a811c6a9204305847074d098972129267ec397016207ca60dccfd1836107c684501f807a3f9a80ec14f0601406e2e4822aa03315a420884a6a02f15a40be85230a153ffe1d28ffea02b019420a5013830e0762808cd270e09403e06881faa01b1e44140500b89a204da804c41109413fd61ac8ff4a00f0e741a983e0a00b018c12050038c8640061de85610e0d3ffe0a781f89ffb17141134fdf82723f7a2cfc59d0b3d3fee18f80671b113fe61aa83e09fef1c2c7ed4ff587420f827f9c0d11ae53fc61fc84a69bf708f46fd471f8e3e1f62318c6370c6216827f7c69b1a911f8e1d8870489d71f8c27540cb8992153c2c440bf819602fa7f6c6430e0d02fe05f80129fd703c40534fe989123f9e2e183f69fcb1aa40b0832e87a30f447f1cd4f0df93f862f982429fbf1a6c17f4fdd82720c0242bc64310ae1c1a7edc3bf069e0f827ecc3bd0e0a3f5e69882069fab05040f84fd39ac635227e8c6b30e093f3e16087a08fc71f8c4304fcd8d521c12067c0cf03fd3f2e01d82249f9305847e3c6a906590d361df834d07c13f1602484290bc601fc6e284009f8706f46fc4d6f836e009c6b783e89f8316fc01882269f7f3acc22a818901293ace22a8eb29f7b3e2c1718dac9f7700a47c58d711b8107de01a815d03ca07dc2a2428786160a1a69cc0611a713ee62f182369f6f16ac00d87310e5e363c6a0858304363c7c1c8824b0e4d01c603f807100011c9e2eb80491e3e08e416083b3050f0a1c3c987269d2f00740dc8e971b813ed60858dc68537018c14d4fb38bae18127d8c2d904353ebe01a8e1d02b919be33786149f5b00dc1134fab8f5e0f5272ec5bd1cb93e762e58f9c9f531de410d4f8f80763e3a3e3c5b70f8d3e9e2b58d369e97172c01f8f4a82ab00ec17b8225074e05527d2c03b0b920be41144fa3803206cc4024843802e01144214fa1825e0bcc0ad4f9f89f2111441f4f9d807e0fda7cdc0170ba2044c7ccc6611beb37d403e4f9788f213ce27984ed0a8938f639a8e3c9f2b09fc78f4eaf8ba23aba7c9c03f1e993e4601e8d449f1f16fc7c6c2f304513e2e17185b504353e262db83e89f0b176c7c24f878d0e116430a4f85802e044c6e34f838bd618527c0c2cd065936b66d683409eff177411b4f7d9dde1cba7bdc32f061a280a754c0671e990a2e7bc8ea90b2a08a411382e904da0a2c1c2831d04813de613882ef04493dde13683849b230a541ed8d909eeb005c0868f73808a397c6e2807a8e731c4439c80b69b6f07146db4f71861a23ea7b7ce3507d13db601382e104353dae23480311c4539a60298e689ed3107402a8eec9ecf17241144f5b805210747ad821a9e673ccc4064f65859a0f141964f638a6a142a7b0c17d026d3d7e018805d1e993d762df82269eb7363c7acc80d1c093d5e01485b707d20b843e2872504353d5677787769de33bc43014f53837a023a7a8c05b01253d3e1708d9f1b5a0d127a6c5ed0b7e3d2e1238245045235541134f498b9608a27a3c4671e8b1a1c30a4f438066116c0494f418b96089a79fc273044d1f9e74e84e10fce1f32756c129013a007c7564f3d80b6070c0474ead9d5a3a7279dcd9f0b56366279cc03301253cde39187d108053cd62b484a49e67363c10d4f3180be11540494f2f806611840494f2d829e3cae1d2855303f93ca63018f27901a35ec1f44f258b561812791c7cf10263c862eb8eea8f8f00a43e3821a9e3f175c11b4ea180923a8278ec02707cd211e2fc80f9048903b609780ed1bf10a6e14d88469e370f1c1964e9d80aa3a7278cc5770f4e1fca78bc12f1b61))) (q (q (ReplayFast.packedGroup 6 0x8c61d883d4845f08c4117871e833301840cc51d3877214c28e8c5290c261bca6a7cd4f07a9473e6f680071bfd47361e18d36a3971a6c898452d8a5a1c1a8e4c6a50d46192a8e3c4ff094547162b68d08989315b462451c38e56218238bc71700fd44c689890f487b302c41ec516b897a45aa8e0c761077634cc29851bf9af2129a8cbc17f1cd5085610a9196a37b0f0c1f051bb8be619621afc35f0df546e66fe8e6aa36f0e6c6a851b5880e128a8d9c4cf0d6e46c6351911aa35f18c48d6c61f0b4146ae0b0915d877a15848ae9000a353322c1878c94a34f0a8c38751a58a46143260ac41d1829468e2b6815f00c234da8d0cdfd0415467e15f871aa33b10148cc519b805a02428ccc569093d45462fb9150a32b01648ca808ea32f04e417d5195801204221ecd0c107b204528c9c55f077a3f440b9915c9a630ee4698519185da0e12257c4af022d463e09c81d6a2d315b40af91691a6d46363828fdf10b545de8bb8dfc8e131aa4384518b80ce2122123c05d048d34c632185311a6240028c4c55d1fd9461e35f8195065946167f09178a307158462151819fc236048029024a2ff036c8bec553091945ee70f8508a2f3360480284a2a2c7458c800516f859a452c6aa86f522dd45de167812f05f545d61c786faa2e7025c60051719bfa34da8b1c63f22c545be1668d55078a1bdc11f516d8ad220fa877c3a321de0bea8b5c61308e545a60bc8dfca2cf123c87e8f9c86bf0d7c1405165880a11b28b1c0df1a11458602c806103a5457e20284a2a2bb34c41024fc9a1ae3f2410251598ada194c8ac515b8a6e123a8acc1071a11451e1d89146a2af060c867515596a62d546aa515393a243028a8c0630489453e291832f09fe39ba8a6c6f704ae0e128a5c3a304421a9417e510b8ad23422298c56122150a0e2988282a293042c1595147909621548a2d0d11a79450e0a783a32279445e30991169dab05fc76a514180b2024a89fc629049609a289ec0db03f144ee8968d509bfb040c6fe51399a6a08127a8cf5103a93a7e1dc82069aa7041474f410183d20b3c6a940fb820203ea89bc21f02a20c0289acce318e60c34678502d82a640b2899c0e5077243fa898c9d11a9118de1d18637044209e2806c3ad1882092c80687ae83d707ac24f84a508120422897c14b02a6004a896cd5f07a944ae0c090cea25334d41ea51279a6a081a892d04302bd194628f86509d0700d4741512380ce0912890cccf198e1974665511f86f60db417e40fb81f6004a88ec1490025446e16886988f871f0c86f511985fa0bfc01d8226a22f14a43775115859e004a85ec3990a9a42f487a50818296004a29dc53b21021232889c0371eb9444601b8dfea21f357c1eb510d85a20e12885c0e5040d41de87783028ef7206c3bd4f77a0ee310a174c3a305d23dda884c1131801441e02e8240a20b0ba41c248378d4220dc3eb510385d209e2880c3ab1ab943fe2af8206a1fb12d424650fb878e0e1287cc2570c3d3cfe01b8f3ea1ef05cc2af8204a1eb153467e50f387de1732878cd570a9a274467e423f8b421af411f832aa1df0dec13c50ed85da09e2875c27904a60aea35ec6b90d7a1682325c64b0c9e168278dc2cd1e3543a61d281fc84b7096c30f4651880a1432326c64d0ca2168242bc3bb10ad3e6e21e8f9a9e4f107479350b1804a42c2407c43f101d42a623390a8a143108c850507b8bae41ea1e8c38f07a14176024905ca0bf10a482f505580424152740c0511d013abe2118eae9eb716dc7ad4ee788663b9a776c41d1dd9381e0048e069fdb0eec7f64e138ba2384a873c5a720c1428e2da90a287ff012c1ff501789a2405a7ecc5611fb13f561c98fd480e3005c0384ea1887e3a827c3c5bd1f0d211e03588469f2b01247ca4f8980423e22872c02707d104b60f0812c9c7706a471d50d78ac2435a7e8c3b71fa1434e2b290d28b0f15942c350c18736430285fc54f217d42be02f90aea1c700a47c44fb980ae3ee20cdc069033539762f58e5ca1c310d472850df804e37027fdc1bf1ff53f0e02d8fc2819f0e9c0674f9f80d23e7a715c0551c551f860f287e0a19f15b48674f41807e3d0241fc06b107d380e01f8e02a1bb0f0c81c50db90aa43663db8c40a1af0ef43824fdf873615343b1884d03e23f7c6a44fd18aba3f4286ac6b90d7a18ba869c4b7094943462b08d331a5e08141888704a19f0f2408382129dbb15642bb4ec99d92122256dc5570a9615da56ccadb15b21512381c1951db9161e2a784b70b0d14c669787070e0614c418987a0908b027400f8844a19b157c0b48204a197037c103482f876e20ba864c56d218f03dc69b50c58aee430e3aa8704a18315340f950bf896e123285ec76910aa1bf285ad0b5094942ee2a981fea1730e6c0f950b78972123285acded00ca127a240c4810a893c9e2d48e05003a3c9a859c01b0b562012858c2e702893c7e0248f1e901f16a44078e50a15f113c6e747c79b1e1f1a709c5a51c2542b62de850ea157111c1fb50a98bda1d14853c4cb0c29429602d812f037a067a0e3c0691d22071a851c2e70435428602b8eaea13f01a40e3c4f9038d3aee75d8236a13b0c3476750718b6e41c2714c0571c5141c601490708ff3015c3fc4219805216dc10c507187d235c410c4e259eda06cc712877e9c53178c7144f6d8b6e) (ReplayFast.packedGroup 6 0x491c741455f8abe30ce2ac83b10b1f0e3c61e44d3807e41da0f5c153097a184c237916b0dae1b943858deb1e820c0401e86810566041407f8c2d1bfe43f20a9c4bd09360194203868102a641142c782a303d614a422286e50d961b5c26990b50915134e1d180fd222a452c17f815709a637da0f5c58f05460e8c82281530e161a14340840700ca126c25e8475218a45dc63190b518f207ac11091670c3e46bc29b86a31866446c35e83caa2ef0e8c0f380fd222a452c8bb82fd05f61a8c9348df79bee0dd48d75177a2960e8c1368d9d235e1a8c61984d307521aa44ae85592319431615183a30e1612f41ab834b0d9a1b648628c6318f207ac1e5822124b143161d181e701fa445486283031bee055c099837506f215142418ebca18b08841368d9d09a646ba2c7d04502a61a0425e8dff0b1e1114245458f80ca411438582b301fe44540a981070d02096c1488dff0a921a142028407097a196c16c84751e8230a48bb92651aa6163c1c383ef0b421a8c26983010d7a04e44ae81f10ec2431469980b124c62252862c9e713da464c4ce458f85660a446ff865b05b230a407f91150b1e484486251778d9a1b6424683ef0a6e4412862cb1316922d045588b39164e011c83950458d0212f482284450dca1b5c618848aa08b1a148224f9b893645dc0af4acf8ab243122c7c0ff052a0a8c14682911bfe2b3c92f41538d0a019425e81530b1e3e6a882d11b0b413e6e38583a50d023e6c07f82a3222a44bc8f8458f897a1a14032840502a61c2c340841706961b343728d791f36041c07f8295051a42549308b3d16822c4c5588b2b16a2011c2c74f9ba2fe0aca0a9c3a502a63e6c0fc8475006e1b9436b83009f370e940a9803903f13d8636c8302985b0e9488a912f05fd2f7e2a98486814b0e940f2806503f207fc1758539070a02948974b4782c240a25a1c55b0e5a080a59fc0cd002522de1678f60913f22c487b88b68213222c44f887b071a3172004c009000e04220d1c1db03b205240d14b37806a4472567cb43168e2cdc59f8b29155e3e6c5674bdd97be2f74616810d17e52f76087811117b9311602f80310125309e3b5820497bf3114613811317bd40a62ad902904090bbe1779104a4cb49940ed4c639d7e0e8c159480998c6321c02988089937315465f87c3193549b6029909ca4d73d049248474a4d305440a48dfca0ef0e8c01c803d20ed30be6178cb9195632f46438cbb17ea3e6e2d280491f35499e20a859d09a949960a481511aa5498e44e90f7114920266558c9b190e324465c8cc1085e2022930c3a503ca497e88a8384a4bb18e425c917ea4b7018402c81d69a9f0e3c6a79174a4b330cc8d750bb81a242ea92bc55b075e49562bc876b040d40ae1dc90529c231774708455f940228444d1855f076a40aa929c55b075e40aa928c33b1139493e07b903aa1930f1c86450c78ada0f0c863524d9ac61bf27e5c2c1246938967048fcb03f1380e00e8e248457380c11585c5090d06669238198a49703540a681f8a49300c404752478022003c0845245893a126423552438b8e1a9a0fdc553029a07ea892c56b22493eb61b98faca27b0e9c89e524184220aea91fc5e70de148f63d7876e83f7035c0fd419383261044036523b871e1bf291cc4cf0a8948de35b84cf0a0d465e34d86e88d2b37f48cb80128beb17d434a523584960e4438d51d58eda1dc438d8793057e4754140510f8ada154c3f08d5b22e11c7619e910f1fa90d961b282bf0e3a0a02919c33906313f3e1d98fce8d2f1a5c26882d6a40b0ef4902523185aa0caa69fc53509491a661d88d3e89a7134c34c522f8d961b5c34c522da44e1c1a407c5d1101d48ae2028472a44f0e6c9135229867a3a9c7ea522790b6218c69ed2151a7948960b58de6a4470b4c196522190961d841c98d5105be352290fc2610f41201e21485e3100d48762f585a0a42b0e6c90a4de7876e1acc6f38fd0a4370ebc1ea52198b7e08a2144c03104510a1614483630509453e35f8189229d485e32f86fca42b1d8c4268d5105ca352287bc3b521ed484e3b181f09e9300fc7a44c4799562fd40888c4684d30e2c1345211989647c2907c2ff00760bf2906c561077a0812868c3bd21a1482e0168744a0fb0ef483e5209a3e200c417d52079f921eba902c3d31a6a460a901c4b5233946fe8df829ca403194c68451ff896a15ac2028107094147f612c80c5014d47ee1d583cea3f31aa488b51f78b7e16ec180517b8ad245ea8fac15304460c0269fcd3f0e0d47ce12c80a6a3e30bec8ee82268c7b171431e51ef859a1a94351823e9ca71bdc72951ed9f92212a32bc6550cae16828f5cc311bfd443631f9000832306440c58012862b0edc2b090d7062a0812619c6f5221930c601a8037060130ae5ef8bed04fe2fea614cc2b18622f746148c2d1866006c2d5821b087a363c406907aa05b154c1d2902ca3d313442a251718ada45c23b7c38b07a91c76116832883771dbc38e81baa3cf0e940f285531e5a42063f08e07210243a28f2c0690941461e1e391869f5b47747d682faa3c70c4c14051e181be18fc8854fc98ac20ef46998d2f1f91477e33a90b4a3bb0bec2e482fea3b701a40cf50fb859a43ea298c5310ee60d9a8ecc2610e35475e0728fd8a3ab08b4195452d8a5a1bf2141c3bb0f220a0a38fc7630f62)) (q (ReplayFast.packedGroup 6 0x34fc251868100220a8c36b86e50a52148c29e90b7090e318c6188e7a8a7b34fc6a644d381ca40aa204c3af21990bae0338df884df260c4c791931299068e0728e9e80231c2c0d18011021219d43408689094634fc13781db03b201a424680c7166d09be00882a30cea042434484a309fe1a1434081a30cb60b641378bfd05b2128c27f826f082e101420488a517ba09cc16c81eb0d36031c269426f985e09cc40441a386ae177400882ad0546042433a86891a7e03740d184a309fe1a1434083350cb60d2c1e5826f17fa0ab433a868909460a8c27f840505d6231c44a88c10f5e34cc44f857d17f230aa175c4a3080a0ab45ee80a90a9237dc4ae838f07ae357c0f9426f85b22cec174880883470e8c0f281ff21d209bc175834b07960e1206ec53f0949028e2b48508802312e433a810918f2004429e85dd0cb6028c33c910b17c5028e0ec84a300d23c3469f81db029e05448da8475080a068c34083ef091a0374051861f0b421af48d84c79821219b425185eb002214f40ec80690c2631e264dc0690829318e006800701b9309e61385788fb717e42d040118cea12e4084865b00221a145fe867997ea32ac65c843d0fb5004633c8109094634fc29e91b50c2611d420483f107de1a0485b80dd0022028c0ab861f0b421a8c9358300914b2294623c51710cd1f6e6238cab19721f6c2c6467982123c3429e83a5191e19e479a8be3188e318a33cc6c90daa446c33c4c8f9a7e0e940f284a30812420263ccf350829318e65c8bf51956314621e88a085a30dec16891ac8a7b12e429e4c29a3e2232a29ec6750e160d5c37186cd06961b64084865b094635e434082b304b614f45fd8bfd9e6a2f8a5fdc2d9101232ac65c8bf5197e33041798f41087a1a3c64d453d894646d4204926b1a1243cc29e910497f306bc43645dd8cea17725f6ce2f07fd2f8e5098bdf8a2a286a2e6c6a50442173212bc5a104ae46ba4f4c559187d26961c68c3e933b430c2bc48c1846237da438c37306d20bf2407cfe1206e0912381cd810e0620fa2eec109238915c62ac8ea48abf30ec1eb41098cea042229dc53f093d14d620385fa82a7079c87d410981be054c08483a30e161a0434482a30bba14ec29a880f0a26148c36b85490ae20bf4166855e901f0764030857118c514d6004880f0d4a0fdc243848b0a6a42d2407c009248e45fc2b88157060114ee2ee8109074603f4081880f0a764112407c689020603f42ee81090d02054c40786d70ae2134a407c6890ada040c07e85dd02120a8c34286810e160e8c0a9865b05b215c424f854909fe2024269869b0d461a94407826f01b246bc7cd840f0752353c6fb480f89163e4487744d38746134c88a82fc8bbb042415186890d0a1a0438583a302a6037c32d82d9066a0d5c1a586d90dca40142ee9247001245fc2b8815718c62024181806506f6466475e8df701520f5c3d787b11a661d8c86091668bbb0424151834b200a1b9436c86cd06ae0cd434486850d021c2c1d181530cb60b642b680fd020645fc2a484d3222a15c418181391896055c099850b101237dc1eb838f0f621d8c0f8895c8ae33e74139848a89a70364269848a8a771b5c89b911524d20bfa24dd12f03f90f662ac8578851b0e340f9410982a604241ab86810d0a1a2429d828d07b2148c36b830123d6054424590b707ee37ac2ca901487b30d5c0ed81d902a237fc24590b71f2237ac14ace910ddd0a361d28553205e4072118c38f04610426385815301be196c16c84b90d021a14146849b056609ec08280ff052a0a4412d853b0212144c2b885dd101e1a947c891ef07ee00e48168e17185231441ec8866901f144c06f82d90dde0c04354803d225e3f646ff895d111626740588c288bbb144c5ef8487091614d48f591ef0d862302084c53b01be0b642b785dd101214ac36586d709ae0c0401e8c2d0a9247ac0848c2907b232145f98cb3196a178464743d9895a044c4f483d912b520266558bf5197210f463c45dd97be122c8f58dff23de1b5c3618e17101114ee7ce8bdf2222122a24dc10705650bbe7ce848a851b14ec36686d90dca0acc13d8107020a03fc14a828d0522096c177880f0ae2126c6f5849f090e123429f803924c237fa2b8ccaf195a32146588bf30b4a174421f85ff1b923c7a24dc3350696126c06f88c10ae246cc20785a110e2168c5fd8bed17ee2fe45fe8bff0c2e177421c88cd8bfe1a3c696457186960cd416c90950ae22fdc5f18439134923065ef84870916257429b80a91bfe0e6c8608e170ec6142c3d882311bed21c621d82d90b420fd488a801309a2142c6c48303070e0e946ff8c290226225443888c5240a23022b8c43b0ae210546fb859507ae0fdc3d780391a6630a40898895119a080a177c2d919562fd465c8b3d087a0bbc63c51f18a3221ca407cf9d05de2d245a08ab11662203c5a546798c16183c36a867922320dec8d648b789a222da8c6c38b046145de2ac85770fe21fcc699876322ce41f40f883971339459e83e8942a18b16ec2df82fca0ef15242c74cbb8ab20ec461e41eb83d637dc2a48c8683d732e45fa8cbb18fa16342d281eaa08b49a40ed4df79266145c5464c878762353a63cccb917ea32ec6438c7d0b4a41ec0f5c01b1e65054e25e81531bd645ac29486e50dae07ac34082a3091a127c139856d0602) (ReplayFast.packedGroup 6 0x30ac50485b9024a0aec15e8bdf04f609745018cfb1a0e0b8c10b87770efa35046d18fb9068230bc6704a09885a108467d45b999fe106c68544918432308c2c38c770b7a16e42df86110da21b142f486c91d223acc24886bf048e28242168c7b005230e489a8c731a3206c47de4c398b0e086436486d10b7216f463b86111d2212446118eb30d7e17a41238a09085a33c2504cc6f19c228241868cea941333fc2558ee9141130be18382468923308c481860f024a0aec24882bc843316e42de8c23195e308c10c89030b7a16e430782bb057a3cc4248802d0915086610c86c90d9e343210cc6c90d9e1b4467986c90d9e1b142de85871846340420c8c2f04323472617c1251955086636486cf0b7e183c4818c230b0e17a430885bd1a02106410c87771a82337401480970576069413d8fbd1f720c1c6594219984616e42df86cf0432049408f8c7b1a2637c461c42198d921b3c2df860f0b7a240c68082bd04ba086466e4c238b7a1b3c3648c231a021b243678c23183e1b2436786d10c22161c6118cf30b7e1b1400e841f19ba31e468e8fbd060e31d2611c58718ee16f42dc85bf0c22168c36886c50d9230bc61184351a0930be6178429086a33ac0dc8cfb1a0e3364748801b18de3ef4183830d1af23382617c6291806304c501c219005230ba248c2530b7216fc8578493092209e210ec0290439161e63b89030b7a16e42df86110da21b1436786c90b0e27f466d86c90da218442df85b90b7a240c63b8a8714060cdc6758cf519ae18a48384cdb8c221afc4818a870d5234422c3ca8705b2168c2c38cdb19ca347a696c84d20f1347e3548a030d7e34462ae8a1499cb0cec47f4cdb99d633d466b86290052415a2c3c301027240742c383ab13260e3c89d4985a25a348a2c3c5871526336c3148ce512d22614166914a99cb348c3b18cdf8f6208c266dc549071e1bf442989930e56348a2aec3b10aba40441184cb98ec646da659c24719c931d66868e911af231d41868ce4996312ec04947558ab615e43aa90d6995f049408f848a991f35b428d499d8ab226721f6cdbd07d930c663d8d1905c633c2605ce8d107d2fae835874492071b3c36485871205229e4538a1897bf069404b8bdf037210d46754bdf9826302c20d81b118323a445f549038d921b3c36286d10c2216fc2dc85bd0b4631dc61883cd120618a450e89eb05560a7c5098bdf114a228c4fa90dd1a62269a618cc311a0131e620f81ad1a1a3a4463a4c778c1e287a618ccdd1a3a33cc0148f8b185f35c41f649039a3e33d466f8d0505c600a47dd841b1f1634443be8e911b4631dc0d88344914f240c03b88a69857336c20d8cd889230db41b48611092a12448df829d0d7e20fa5fec3c322492fee0b383b520512fe61d1837b22052f8e1ac870b23a12cee8db8e5504092cde1609224879715641c783b10af21fc43f987fb1a5e21343db87e30df60f4c354869b066a1bba0f5c38f0c523f8c3b740cd872607c2052c3bb159d0046066801103d6130c1ef82a90cea0d2c06883a5024e07fc07b8deb07960292526c01b20bd28460f28e0693e3047c90549a3874246f24abc025214522de1c990468cab03fc8f9425b8caa096a3c1c0570f0514d62b0902687af014475640ed80c203b2168c5491b05033606682af002103360f5834b00220aa434286810cea1c2c0f58335019a130c36c86cd0dca45e445b80f701e603c408c8c2f216e122c29b8f41114a48ac29a90f307e206746fb82d1071e0f5c3d88763002604dc09c8d51108d22de00884c30cea0aa48bc81eb0e16033437286cd0db21a1434083350cb6049c05488b717f63cd42a48957076214f44234943950e146449948c1876e293229ec38d0a79211e46a851712bd07ae00882af0cea07aa404c3bb13e11d7e2ac875f0aed151e27c8c9a83d700444a1811905621a1434080cd05b2151c20b84c30cb642dc245919d1bd611147a088470ab230bc6fb81eb11820ec434d87af0dde34bc7e645478022250c08c80f101e6151c1d2912f03f1151e0088943023203dc06f82a90d0a1a0406684c30cb60b6485b848b0a8e37ac7a084ff114a20248bb86d71fb9250e00884c30946250c202812701520aa427f8d3f05621a1434080cd0cb60b644d18549090e11147a0880912ba37dc1c681f31abe23024d1c011098603346474957942228048c989a29287004426182a90d0a1a04066865b094613fc69f856f05b2121c79a8f41114a14ac40448b78ada03dc68448a592021464509455587321bea137c39703e507be3b1828c8293470c69140cd8cea00441ab80cd01e603c40a481db02a244720a4c011019a04647ff80f701be0abc34083570986144c36b854909163d04180813922ed0336008868106ae130c2518d3f03de42dc06680c103b607640a48069002507be00884c31a7e353415484a309fe0abc34083570e16144c36b86cb0a46152468490b7090e15542b680a91e820c0443881391b6615dc3f9876303de09bc4a1889f871e317233cc5290a46105229ecea703e504260a488b6802315bc08480110cea1a0434484a31a7e14f42438f35088a14aa2eec5490aed14f638581090cea1a2469f86810022144c29e86d70dca14a468490b7090e15540548f9d203a0c042a481390aee1fcc3fd87630f6e07bc4ac8c4112ad14f608486750d12)))) (q (q (q (ReplayFast.packedGroup 6 0x15242b984e50d561fc43fe86170c362a842994a978cba2d12466c89d1681171637b86f50b8a1682360c5f51689171646686a9113a0f8c2d185c50b922a5c5a2865d172a2f3c3728b870d8200ec5768ac1003a3dbc2ef906715d12bb623281cb17052a5e44e88cd0b9217142d185df07c60dc429c8a97178e2e5c5e885ff101a202c6bd8dbb1a0a38ac72f8b09164a2bbc01d81c1025e018400980a103fe312a54bc8cd07c62a5c28f8a94952f185c2e485a3119a177c354889d07c62a5c5e5868f179e1b945c386c100762ba46cb87c895d31aa41bc837f1c56397c5918aed00c207040978df9033e03ec122832a952f185c2ef85ff101636ec3fe868f0d562a5c8328465158d23362ef889d07c62eec5c985a915d217142e48bbd1782197430b88cc95d31bdc37a85a095cf2e7c7288bda93e7286432189f287c70f8c209c4171f390f8e20983e3166a2ac420f8b308cdf179c337489d84ee14e42fa8903091d09de29c848904ee121a281cb3508562ac2209c3e3082e00c4209850324323d247b38ae7174a2eac66b8cb317060174641805b163a2dbc02c8ae90a7e0de41bf81a5010a073c0e58b81113a2c02573c3e30a063d240189219160e3d9c209805900b601740928ae7083a2d02573c417012e069429f837906fe2e545b68ae716362e6c6418cb31c7e072c5bf8aff113b0b9444e45038826016429f83e30a061282583ccd7160d140e20b85031707049404b45038826016429f83e30dee1bd42818b91174a16fc5c185a09723104c02d83e3163a01745b7805915d202140d282d90a7e0de41bf8c83113a2e040e78cec913b084c19a830d065222744d080e51919140e20981a505b2016c02e8b91084e107468883351a26140c1b8837f1642343458d4d1386e20dfc5b98b6d1a1b072c6864503861a140a688c37106fe33b40e781cb16fe34366e182fe99db0f8c20b8f9d19652e465c88b4098eb14fc2534b91882601641f184170a7e16fc8424b838bce129a58fcba5160f2e5420c8bb2882700c420b841301252af621c8421174928265d18bbb084631d2209c53914110f8e20b853907c6104c6228a09a116049440ec11f09190f8e1f1863d082e20747ce8b9490b314e48488a09091920761f18417087a10fc27b478b903a1a3c83144f79f3a2e445c9878b17362af45b68d79107e0c1c24984d709ee2e645ce85d110b21a3c7884abd8bae124c5cc8859101635047ca849515cd216667585f5172d1e2e36b8b9e88270f8c20b8f9d15710f8e37b86f507c6168420986f50dee0f8c2d085f10b9e13ec583842f086610dc20b878b157a2ad45628495155209fc0278ced0bea2b0c30b864910b220a23c5c38106fe150c0188c45044e1e2c7118e87026e004c05f8fea8f1704945d843e3960e10bc21b83e3082e0de41bf85c91a1a2af466e8bb70062017c04a8e231d0e073c58f8b030fb62e0c71d8b7084771e2c11d4d0d95622f360928c44960f2d0431ec5bf0c791f6e6bc9051107d1f0e2498bd48d832f2c5ca8bcd160e1a3c3e144fb8dee1bd43ed43fb89be0fea1e5c54907950c9e27d83268bef39f403f43278dea17dc19386c09a0f00ec7d04d05883a437a680c47b158533fe55e8439157d1a0e2498b9882cb059438a463d8dee1bd490e45f58d0618f21c1c6f7070614fc29c8b9d0bea2e3a67ac5a510090be601f82f899e7005c089807c8e2710ac02487128c7b1bdc31e4ced8dee196c32e8ac30c7b09d431e4ceb8b4a4162672cbbb08562afa66eccdd172610bc5d84ce1970a109c5c04cdd886610e45c84cdb967a10e459c4cd9966a109c59e4cd799ae108c2178b8e99af2e8420e8b90996732cc20e8427172532ce5d18433171d32be23d8bd0904f114c27c81c5104d320e2ea85d716dd31e65d3847b174131de5c4847b170531d65de847b176131ce2d485a7173531be2d4841d1c09316e1d081f89873015427484028f870b943e14c318cbe185c132862c85e70bcc7044c2b8bae3aea612c6431075300e25880e51805307e1d7855b187d0b461cc862905a1300e2ad854924a91de62ad82d08b0f161c2f4861487db16dc1f64037806e09cc113859522451b1602d802f1ce519f66c78f8a8b731de47c545039906393215ec6c90d9e0af46158503007a00cc36286d1007e001c2f48f870b720c0420b867d07f23a4420a81d70d7e23e447d8c3118ea10ec61282e3180519f633e8c1f1a1a109468a4c1f885210ec685467d983e30742108c188b7316e460f81b717c116e60dc81b318b5140e61582190bd2105c30a86cf0d9230e463785b91d661adc281864b04ae12942d0811b0cfa025c12d800921ba0aca2dcc5b91a1633ec2168d0c987308642f484171e8930ae10c85e9082e185436486cf187230ac3438c6f98de304c60f842d183931be637843b086a33fa637cd010862345261cc6cf0d9230ac61c8cc3083632822dcc5b91a02106468a45b987f210842dc4c39985608642f486cf0d9230e467d8d0d085a3d1c2dc4c399e6208642f484170c2a130c61586cf0d92330c650842d196d30ae10c841707ed308e02c809097bf006c03e4a0984e63d02501c1af1dfd240e13991128923178c6ee42bd8d921b4464a42198da21b242de85870432124415e8ced083633aa15ec4910432308c2c389030b7a183c2df86110b461b4436285e90d92) (ReplayFast.packedGroup 6 0x30325ccc0d309112e462938a7e970f1aa48cb4b7d876e20ea592cc13164a3062554c0f515512de6926900096eb0ebc3b74b25883a3082591c3ad07a92c761de875e962f15245fd4b0f8a960e3460f4b0d8a920e3c60f4b098856303a3b5cc3b07a515d63b58574960f154c068820095df0e745774af58aa6403a579c41f17ed076e04681da95e3357c0f84aef859a0d1c17f4aed87863fe2574c3bb0ebd2b9e65f8c9105c631f256fc7b704612b762ac87e294ff153c53f482987863e9a3a3c8290e8e03aa3cdc081061e1e6c19f4ad18ba233aa2efc5df18710fb601483ec9597156c1da8c2695530f2469b4a998a4a29fe25b8da4944b15942a24a17886e3052466c3b91805227609c91b690670ec41e9431da2a641e218dc31d063516464068819106618b42c886a090b305044ae482180ba39c2400c045022210f403e4673808e19ca3decd411b763b8411c47018cc62862363c04b00363732360c5ab0c0519ce00d81ad00fd18f604e810d1d0117d686f82e51af917261cc86290a921bf2299c5af1dc5137e26f8c5f09c6329a26fc4e109be319a27bc1291b7d112e3de90e287d711842de87ec85e700a41f4403785e62ce401b803f0b96366a1f1c39b1aba41e21c1c5890e1d0bce01b84a910b109de32f8e64806f00dc254827681bb0a4406e4083839e025201bc083167200dc1798ba507061b8c5d74383806e12d41f1908717020de41bf85e90bda2eb45508b6e85e718f45a0808381060bcc59c42f580b63d4a179c037166a124c5a44203809230aa041cb39040614cc33985d10d8219741f182f305ea35ec2fa80830a26112c1f584f681071b042d2803707c61b1c301880b1a821c045cd85c909f60e0c0418b6c8e030f8c1f5c01d07d51b1e5bf8b85171a1ee47d28afc8beb2ce4360865d0ba219cc17982f507c61a6c6bd8ae70d12287a17ac5d10cba16941f18f0885e71b042d283e31e122ae436085a507c63c02101c5330ce61744360865d0c2e16941f185f5101a202c6bd8d4110420bd4363820315722b1c77190df154e0bcc55546c79cce13fa101c2f51af61b042d283e304063e545b68b791dc6437c5688afb05e709cc17942038d820bd41f182030d8d0bd637a82f48d8f125457842039af6174430b869b04061b3457342038b4a080c24a8af28beb1b042d285f48ce71b042d2803707c60fec5c78f031c2514ce01b8b3487ff37046b38d4687f7113c5e6412180a2205201bc27707c600dc46685d502423e945988d471d6e202c6dd8e9d15ea0fec5868d8b1bbe2bea1fdc5d507f5048646685d5006e22741fc83e318e619cc302880b1b763a7458d8b9b0a260f8c1b8837f142611c4018812115fe14cc1ff8b7e8ce723341f185d51ad63bb21ffc2ff05ca27fa17ac5c905ea1a9a090c05b00620dc429c81bd2492312c09081fe86bb06c43f3403787c600dc33986c7119a0d745c98b851786169c2ea8ee5101a202c6bd8d411b7634141ff8b05157e1c045b98d8b1ed22c82380c0570eb63b3c2488b210da70c1c26b90a486bb1b1c46685a70baa0f8c302880b1b760d742b9c04b10290d761ae857308ca2b2a2b9c35d08ca233401b86cb173a3c9c564435d919a00dc25483e316aa161450b85490ab215cc3f887f31a5e21343f187050e0228341ae86fd0cba1c2c50c46778cee1bfa363c0370da61b1c5a543ff8baa0ffa363c0370d8d1c4e0258019036601fa363c6c716a11b4e5e18bc10d862f12339c03716a21b4c01b8673178519fe3de90de8ce71b345e245f587c617fa01bcb3d119a200401b8b550bbe196c1f18e47101636ec71586730bea19fc51287128beb17d4589471387c6391c40685a915861c4c36b8ac6944b177c32d8bed1c8d19ce51286731691289633b8bd890032e7c34480368e27185c101c68f1b2d00de1f1803704062aa43898b9317321b5c3728c730dfe2a62389c2030e261b9459e4713955212d401b83e3144a2d2437f880116d62adc3898c6e900316a44008b2a944b2d242d486a906f20dfc51285f5065a2cbc1f185f5100229fc1888b1294ff1aa429f854307f2144453f84e90c122c5a554c4b5040600dc44e83e317762f243728b870d520de41bf86ff16ea2a861958db895332db44008b7e944b16a41f18b8518de202c6dd880116e60a6c512480180ae2002512c3e31c562054025805115d62aa42fa8ade8dff1bdc14991ba8beb00c42328e22840700dc44e8bcf17b22e7c1f186f70406165432c827b052638a45be45c5839e2e0a101c5a907c6080c1f58d7b1eb114ce0928f3c84070054011822704e62b7201bc8cd006e080c32e85f517a5080e44e85c50b2a233401b85df0d520f8c1018c730dd617fc4068d7b09ca2f6c5cf8d05161d139601d8f8c8407233401b85df07c63e945cf8b0f0b52009c7944037919a1aa431f889d07f217142fd85df07c614fc2a180371726141c2d482030bea2ef432e85ff101a202c6bd8dbb1c562c84033831f1b4e2c1486f86d91781080e2fa80370d522274377803707c623345de8e13101a35ec5c985a91f4a43945824037919a1aa431f889d07f217142fd85df09520f8c29f83790a72161436b870f18e617d454b85ff101636ec7158e5f09ca2a642a486ff0ae61fc4699820313be47340af8291006e123a272c5df18e617fc40584a90a3e177c5128a230dfe)) (q (ReplayFast.packedGroup 6 0x6c56a8f8b15821ddc7488d410eb62c821a0c5591096214c69787ad0e0e19842bc43319ac6435a14acac9062e00dc0298b55165e0cc45b08b73154a2a8414a4331806e2ac45958b27037242cc55085ab166a2d44748833080a7014c5aa86891592336c5aa83171592014c34486810a720d0c3628341090d0d0e5898b2b165e38dc5a24341806614e4246811f1ea2025a13fc33723f5014e564831716aa09fc68285ab00a61b1459e86c306822dec5b58afb0ba6367c0db8d8f1e9e20341e686050e1e12dc5b84341965e014c3628d05167a2bdc2eb85ab1b3e06dc1708eb70efa363c6d1880d06823ecc1878439084e1b0c5d68bb9173a11ec2498cc919d62f5a14ac6c31785014e59e8b2b1a0a2cbc58985ab03620c34029875b1dce42743c287870872363c6d18d9f06860f343878b311f2212dc581427f95920c5c01b853f0a72150c67f827f16b22d845ab85d7052a1b643628b15061a014c3ad8ee7213a35045ad8439084e202c63d8b5d0c02124c23d8b650cba2d8a14ac03716b22d5c5b08295162a06c41868e38852b00dc5b0837f06e20bf42fe853f0a72150c53884270dde3a445ae427f862e2b245aa827f15460dfc36286d9006e0dc417e85fd14e20a5401b837f06e20bf41c08cb30872109c5d0847b174e11f456b8ad384f23802551c5fd170a2b543778e9117463d6c5c980331c4206940de8b051e9e0f3453f870e84ff0c5c5648aeb165e09fc67f8331965649b4589427f80be14fc1bc833109520494249815f167a10cc5518b6b17162dfc58c8c770bae014c675880d1016363c6a08df1046e2b4c13d827f1bda2b92551cb2b1626175c0d8830d1cd21e1c6a08da310160d0455182e308f62f546758bd08663017c37b853919ba00cc19885f10cb20e0c6f9848d023e024a1c1c2a101250cc666e80330bfa1bbc19883831e692bae18b8ac919b22cd45978b3d16561fdc5894ac9862e2d545a086d515921e5c6824ad5970a0b8c5e047978f2e2cba564c37f16822d5418b86d5006e0dc417e89fe95830dfc1bc832b170a2dcc82d8bc2957b2b2455b837906fe2ad4195905a954b00dc1bf837105fa2e146468bc0900f06e44034aa396fe0b8c5cd481d867648123cbc2e316951b6601b86d916b22d9c1728af88db32c2c17182e715f914ee7c48dcb19e5037630480dc8707046c8a04317862e2af2190c04917bd0c6629f85390a862b642198ad4862f2d5418c8d0507060f7c37286890d9a0c8429d87970db22e0c0e181c916a22cf4589831715ed1e5e2eb843f085610dc5d18b9309262efc3cb8f95092a2baa3cbcd41101633ac23d8bbc8db3175c55f842708662aec55c8493158a1b646c7880d19d6340236cc47b158616266f8847d154d14ee2eb8605101a202c4098d8f1a821cd429d8b51156238b45c181c3162514ee024801b1e3e2f7c2c1827b021636a2190cb5506321a2436686d90dca0e0c676832116562d445a586ff0d1e2d242e990611432207440643218a7e150c29d8b73064233946868ba28a7714fc2a18427086610fc29d83211a1a2aea190c05d170604940e18f43064232ca29dcb6f16da2ad402f803319610c665aa8abd06320e0e36c8cfe86332b045aa853b0b122af45bb8b2b00920cd401b83831f66203440588131b1e350439a8f1f07661b345b48aa50036086c2c1807f058248d43cb8319035e1b945e14383957a14ec2c48b2b18e62a8c55e853b1656175c6c783831b2d2a8e3568b7687072d5429d83830b122af45608b2b0bae00dc302880b1026350439a8f1f0c8a09445da8b651546006c10d8583100234425bbcac1157a16245aa853b070600dc5ca8b6516ee16ac0248ece972b2b0455e858916aa00dc5dd804917662e543668b68977714ec5954bb38ba200dc02482391a82202c8738b950db22d9a5cac5ab1d9d2b065588abd0b122d5429d83830a7e129401b83710a7e0de402c8ac102360f7c589815f16562ce45a48b2700a63afc33085ab04f630aa560c11b1da12af66768b40903b19046cb458996aa33b468986e507be2ecc29f8539177610b421d8abd172a2b0402f80330b122072689cd1316a9345608f8e3e9a271b9466d481d8e1e024c340881c9a230e6439343838a7e14e41ef8675070533fe01b85ab0b4e2d9a66bccff087a10fc5d8453b96aa14ec33a86fe963f335c58f453b8a76037606e84fe9a1b3a6c68643838dca0e0a5b8cb7108722dca190c53f0a860c84686c50b107d341601b8b2699db1b8c5aa4cbf8b8e13ea646c2e313f931ce4068fb295430de41bf86a9154115462a8856501fa31cc1bc837102be1f84641cd3903f931ce25b855103ca15942a28c7301ae37f463ec1331ab60da40fe4c738aa21234244901f1a9530fe1d7838d0a9630ee89681f29873123480f84889867310469a91d2984f12c461f4c1586f60db417d4b3f813a3a02060c0c1167d304e0648e1c90b321644ff4a8f9bee2a3a3d1c00b1c290d261a48f648c37186c32487a31045303e1668fc8981b1a2424f4c038a9230ca5f6cef90fe52f6e1c4833d07a52f661a58fc8955315ac5544833871a20ca5e4c3bf17912f4e1a38db2979f15647f64bcd877630925e5cc89199a09fc6264bc9868e3e025e3c3bd21992f1638586130de12ebe3708cd48a63077c1de853090af156442b4ba5a1323b725cfc423087a) (ReplayFast.packedGroup 6 0x1d363a681168efb145c2bb458b8aca12dc2c547478a2e2b6a37fc38f1fc60f5236cc40501451a261ab81d48d071d1c3244677871a2bc4419465d827232e2320cd330af918761d883890a9a48a20ddc3af037608122e9c3b1159d173e218853a8b37006c0248d4304710a1e72682871f71162604580870025161670f8e0c8ae71afc0c491a48aa3028401a8d388a7f34dc1b481fe847f166c1a582cd0b3a165411f45038c3a17c42d044fb996a31340888bfe870346dc42290c086ff1584195434387e2035c2444135896e3b640f285650a9e149428e8527009e15442a28d61094239ac09a83c723b50cfe86090790152188485f432b877a34cc697907d0e0e037c31f90d2863717cc149831b04850c9e2eb80490b56006c1938239065601fc19c8f331f650cae2d58e3c864f175c2d58eb0862f01247db8320823b04748a0430f8222371a029c12f038213e48ed80691bf20f1c7cf805304d70d2c6d940dd80763d32040c06704120c946c4405383823c5a027c05316aa1b2c5aa8053062e03745648327009e0dfc1bc832b006e0dc436b82fd19fe02042c286890e1e2cac5938b2f16a22d2c24c83cd0bae1e5c187868f1692299c19f86411b2e1e72040cb2b0dae0dfc1bc832b165e2d2c27d8b3900ca10f4558811b104e39e45898e3b15ed013e18b8ac901ba014c5aa86d70d9600dc04083cd16562c9c5978ae316a21e5c027879a81031b5c67f803706fe0dc417e83790d960cac5958b27165e2b8c5a88b4b0bae1e5c027830f0d1e020453287851a8208c46c78d9710161ec47c58217049e18043c6802104d50c9e18b80dd00a62d545958b2f15421b2c5a842f38a922e92124c0551d5d03761c0831700a603741bc837f0492017430482f318ea07145704249862e09242818b551592014c06e86d70db214fc19383428a7f00dc1bf837105f6074458989231562069c57b4343806e14fc5c08b5f17562eb4580834321cd14fe67f80371c0a20344058d8f1b7615cc5598ab71b3e2aaa124cb55062e014c01b837106fe3b0412486d705f909265aa83171592014c1c082490dae037401b8b35164e2cc43cb8f5a849303741bc837f007a0fdc2ca853f1b62003c09782490d960cb229fc037034a2cd459390b31561140e1c083171592014c06e85fd0a060de41bf805d05e6071475c8b83163d13ee59a842316710e0618b805301ba14fc149908c81bb0dfc1bc85f90a8e1f6a029c0dd00a62b242fe831707021bbc605853f09f60a6c33b84a089f714fc253829122a10e0601b86f506e20dfc2e38f9105f61a9a179cf13065a090214ac01b008e01fa06ec0dd00a62b2418b803705e62d845c28b93070213ec398880d0b123a4459086730529162601b8b610b5641845e144fb806e150c5b04381806e2d842d5858917450bce06e805315920c5c5aa82f31a0a16ac1c08b7f171e1754702880d1016204c6c78dbb0e6a367c74e8a4d15fe2c6c3628ab887032cbc2d58fbb0702173c7938bab0a8613ea2e7c5ab15761626702880d0a8735ec871438187022cd227dc80d20c21b0c5d643819eae16ac2ea8e05101a202c6bd8dbb1d3a13ec4f8838089f70c6458943819dc62b3218cc12f037a00bc3e342f39a0a014c27d80dd15920c5c5aa831905e6196c37f8b3100523eec2d183810b822f542e88d6887032a5c5a442f389f6168c2c6880d1af60bcc59843198b462dfc01483190a8619d41c0454380520c642d186ff07032e2c2e88f288633196c37f8b8b0ba219741ff8b890b822e3206ec05315920c5c06e8cb3063210fc219838115710c666598b93086e0a561c08abe81bb0c5c564805306320a5406e854309f6170c5de8381006e2d8466b8abf0926006c5df8f8b0ba2364c67545438bfa2e8c2ea842314122ec42a18d8f101a33ac33b8bbe8a872e8c2fe8ce5006e2d8429f85390a8637c44f88ad881bb00dc21f8427087203745af8abb174211ec5d3867717521744675880d1b1e37c44f88ad681bb10fc2c485cf01ba335a2e7c49307022b122c4c4fb0b8610fc2c48381158516262e8843f006e0e0466b8ab319d620346c78588863333841c0877c852b0a545c28ce1171a10cc27d85c716fd0a5618c8427087210cc2e782950ba61a0c27d8c7919651a0e2e385c1172d174e5db8caf1735173e2198439084e173c27d85d30b8e1f0c5db45d38d0633722e7c6f70dea32cc5d58ba90b8e375a14ac319084e00dc2e8829519662eac5af8f91160233ac1a1cd931b3d0a561a18295070320fc06e8d79170604940c48bea86330d0c14a803716c22f041c08cdd196617e427d84930b822efc5de85d10cba185c2e788231b1e37c44f883188b9f0174324827b04890e0601b8b610b5617f437b86f50b8e3e4427d8dd70b422c145048bbf0b9e367c32e904a868710fc215843717822e8c65f8b92852b2afc563842708662aec65f8ab880a72b2418b803707020dc41bf8053052a335c2e9877d06862a8c5598abf158e10cc55c8f9108f611f417d8aab15862a9c13c8786954700dc1c083710a7e14e41bf8543087e10dc5b08bc117263e4423d847d05f62c145de827915b21e1e1708e008efb2e1421f8ab68ba72ad421f8b72868700dc1bf83710d360bf41bc834315662afc1718427157a2aec7488329155a0c344fc4343806e0dfc1b8869b05fa10fc2158b611746))) (q (q (ReplayFast.packedGroup 6 0x324c17089fd0dde1a94287434580be024c08f8c350236313404e80950b5600947698c67025201341a887151af220347d98c88850f00cc0348cc5082e109c21c8ca7196a017c658411d998201a4662811d084e10e465383fb19690476660811d194e11247ce411da11633242e5803304520b64113825d00d233142d28c570baa047465a8663050e324c5998cd10b223bda143c6630baa16945a681b70bfe20344058811103235046dd8da30c5a39940908619199a313414d8c891c9a0d14184838f050d04760348cc50baa172c79f8c350066315c22d8125023a024c626805b07ae319a2cdcddf1911125e23d8cc888bb169459c444788fa30d221dc81b10690c3e7b98ccc80d32ebc0344239884a0c3a034c239189a16f462b8cc100d22ffc856803308c21fb46538ccd00a2176c1e7847d024a30d4049801f013a016c63384df02523cda1e7d0ad0b7a11847514069998208e462b8019036a01a462685bd079e1a1c23e84590cde397461a8ccd194e10a47ba43cf989a01bc65a84fb087601b46538e5d0d0a3352036c04500f61cbc6dd8ddf1ee632247208ccc80d3315c66081b5003208e4626804500de01b4633806900ce329c6448429079e13ec6f143cf8b7a11f422c866f186a3dd4666406d98ae33040da8019047201bc0b081d300de33041e7806d0bd6111c47f8f87087632d21e7cc4d008a01bc2f6806b1f0e329c26f84fb085239fa131c06f198231344818c35021a0ecc036850d09be17b443a8f87024d08e662b8239000e018402c806500c6319c5ff8ca71912069c00c826318fe3d7490c8baf19822c7c21483cf1b8a124211cc23907b72ebc6604239969e08e463f83b3194e2bf4644803f18ae083c5ff8019036a10a47ae92191efa0f3e4818c3500922d3c82e807b1926042c08982e91b2232d21d9c4471f3908e662b82391cc6322211cc3b3194e111c24e8495199a32d411c8119186a1dec7c18cc88767083c5ff8025169e2d442f18317196a11f461a8499199a0ecc722842919821b9c649847b199216c41328df10c2e166c3bb87fd061a1a3463384971ba636821d9c1b3036a2cdc64943178bc6083c5ff8239084a3ed2131c20f17fe006c2de800700c201946338ca720da3924660425f9dde329a11cc203198a083c5ff801b04be117466082390092098c3978cf300fe2c6c61a4263840633141078bff04be111c65382391ddd097e1018cc5041e2ffc11c85bd1142044c61a803907ed08e620b84250876329c660849d1b6a114472786e7199a135c6338c571c22324a107c05902363cba101c317186a00e408c84851992198c1018bff00b2083c20b8092841f016408c80390bae16ac301880b1dde2c9c6534203862e30d408c84851992198c2eb85ab01be2d345a78b510092006c21e832720f6080c649880d1016204c13d8d8f1a821cd42c1821b047201fc131825f05820ecc3a7871b0e4e120c3cc87b1214228241e78ca702c206bc0b58065041e33041ed844509e62a2218bc0df169a1fbc5ff8049087a044c83983168fdf16ac02c811b00662d1465380571d5e333414c8f3908be1fbc6608ca700ae16ac7578ccd08462d046498efb19a92d062eb87f71e762d025a2c033023601645934b4198ae06f46334b3d892a329a59ccc35090a332259bc6e719812cd62498cb49663124c6664b2f9f161b4e36d8cd08633178c02b83190f0a1f2411c86d309212cae28684df14292c9e2248092964317546378eb71016315c6dd82f51d3a319a29dc53b1c0630d42a88c56963f018403284de963706d40d78c570aa2319a16ac6b905aa0cb215ec6ed057a1bca2bfc54509e615fc29548f9886a3a5a172c2e5036623e258cc00b000e067a188c129062206a40ba46718bce16fc338477b8b6237c43bd8c3095872b0c45b4b15876215649164b13880a39ba587c38d18792c2e1c79128960b0e343d787b11a661d8c2be81ab03e12c0e31f8ae0901f0d2c40743438aa60d0a580c0371e95037601b80dc95db0e745764a17885e285a57fc339166d17ce14d85f295fb00dc7c94afb806e3aa217ac02f05e92be61df8bd295ef11a476041bf837e341a090c423024108762db821c95e300dc7af42898b7e0a22575c63321f10d960248fb686c30d841b243e7804e0f9a407c3c523dd126e1d2849a8be717cc40742578c96095a174c03705d12b961cc913e95c70d2c8b7428b806e0a2a0c9c10303252b8625d8f3495b312b42588a1895af15a4900429d863e0a723b5c76b0aed2b561c683af0ab62c3c1ea810f224d2b361c6898495930e2461349e9876227a22c2c4050b092b1e2588c24958b0d448a745938d3e1a742c94ac38ec61fcc3a34ac189c6435a55fc51515b519762a6838d07aa19746a74abd875e07aa55dc0770881197634d87b10cba0c02195c3af071e15841958faa95732b7c3fd4ab7871e440437d4ab58ab6310a559c54922e92ac619f87b0955b15643834aab8a92353a553c5490aa92a962ad81a28b171c1c32f85788ac7153c2c540cb8ac6032a19fc763109a0cfa551c71b20e92a861c99228952f21543db8bda94cb0b846cf81b71b5928261609232924715a42029096908b0ebc89481a2904f12ec2464823895a15ea3e1c1690a2e40a23cec0f71cd51e6e69282b8894745ec25181610c7e45723cbc5490f0f145c0b483bd2051) (ReplayFast.packedGroup 6 0x204c39a8801189a0a4427f40538aa230d2010c019007a3e4466885a70042014c5ff8f9d18fe006c7c58d8f101a3f9c6648ad1199a02642c68e050cc601a204cc42b087a01a659a8ca680a7026400c8053007a3f9c66480691be227c461a4069803200f47f38cc900a6363c4068ad100cb1824666405380323e4466880210b4e32247ce8c7f00a649b41938c6717fe06f40324053803201a47ce8c7f191200847c88cd1023a2ffc215801b194e3e2c029877718ce35043ad411d991200640348f9d18fe00f47f38cc90042072c0328c670eb61e146c78df1186a047c04b4065807a04bc02d8065002501a601083350bfa00647c886ee804300646498021004a31fa010c0211925019601e8a11189500860328c8900422ffc034811d0dca335208ec019007a33040918c671cda35fa034c1a521660d446bc8ca680cb00845ff801b00323e4466885a7009201940d281cd198210fc7138fb280cb00845ff8049003600647c88cd10b4e17f40328cc1087e3ecc767880d060e1ba46c783df1dfa086a032c06500422ffc00c803d169e2d441fb859500d210ac21e8ca7196a3e5c20a4069803200f47f38cc900422ffc02485d7169e2d4447f8069023a11f423c8133186a15fc6f88ca70eee1ef40978c6680d32ffc02485d7003600647c88cd10b4e32d4101866309f637d2032c02117fe006401e800f00d2329c0328db1023a055c1788cb509f642ec6284123887e06bc47f411d807a36c40ab82f108fa11e40ff4069801e01242eb801b00323e4466885a7085623fc0348cb5023a31340308c670f7a1ddc7d88db0823b0474450810d088d047608581230d8e30d4132849680d3175c00d84128043006401e88211da639c40e48c8918ce010c02c805f012e31346538b83023e32d461a84230242027401088ff0f92059472140258b96139200cc025194e08dc0e78c6700aa082400c8c9300d2331462b811d19a23e8c71d8bff191200cc3048745199a04947578cb4823b08dc0128ca70032324c08e8069198a315c6e18bff1f3a10ac389908318fd08de0128ca70032324c08e8069198a315c20b845f17fe012c1a241cf839e08260348cc50b5602620e7c025194e0064649811d00d2331462b8fa31d722ffa012c11d088a009404ccf9d18fd009608e8445013200646498069198a315c01285ab1b3e363c40681cf17fe00cc6e18cd10c0208246338e3b035232247de85f9185d08266db8547024a17c465a86611999073e04c8019192601a466281cf191209d419341cf8032324c62b81b300d233146cf87770eae04742228f9f107e319c26b804702523a2c0ba40998032324c08e8069198a315c5a785d50bae17446538c89199a11145808f9f107e18241498c7f18ce135c5ff8d811b3e011c0d38129060e426a00cc069198a006401fc5d507ae329a00cc11d00d2331462b8b4f16a2026464481cf17fe082400c8c7f007e172c7bc8b0105163cfc1138ca700c6019c61a826d08563134633831b021a069c18741cf8066117c0e78eb48413047410486df19a1082604c8c89023a01a46628c5712ae1ddc3ab82370412105c2158ca71d3635e441f8e1918cd08de62b89571b1e20340348f251989026662b809918fe0a1c1748bff009208dc01c8c3506ca33444ab87770efe1cd46798843196a31347778b3c86cb1b7c08e4237813231fc0348cc5050e0ba45ff804918ae009408e8b4d087230d411b8cd10b8e0fdc2228457194e32d47c2823906ca33ca11bc04918ae255c3bb877f0e6a33cc65a823704bd10e604c8c7f00d2331414382e917fe16ac62b843919a236644ab443980d2331462b8025023a171c1fb847d088a32d46538413840608e462642e998ae009408e803308be370c76381cf1d72025468a8cd1189a319c0218c3512ae027427b4287813231fc08e8069198a09d4104cbff0066082213ac069198a0124215843d194e32d411bc47b199208dc1328446846f01a46628c57004a08b42c187771a8208dc24984951795026620980988413105c0e780951706017c65a8423194d026601f85cb044e2d3c11482e91ffa332479f8c350132334408e8069198a315c1048bff08be38fc0e78b83055e1c0465a42098b4e012400f86051d9e202c40983071a821cd411b807f00fa210c13d81a5034e042c6268c670412066208ec069198a315c5a78cc1023a2ffc21f8287194e09d464983d7087231fc01f80991602334464485a71d3110e60348cc5050e329c1eb8cc1023a2ffc21f8c570b5610e474c8c88887301a4662811d17fe16ac1438ca704ea324c1eb8c57198206d421f80191d3601ac63381d3109223fc27f8047199a110c1488cb509f63e621ebc5d70ba23224666806b109109d61438ca700d23314660811d17fe10fc62b827518fe0c9c79d8a65191217441838ccd0526360213ac069198a330408e8bff050e329c21f8c57169e2c0464485d71d421cd440984f50b1a332432d827508f632d43308df319990a1e62b8cc1023a2ffc0348cc5087e012c1438c93068b3784389428780d2331462b8cc1023a2ffc0da8019050e31fc01f809919a2169c4024287836a42ca08eccc1023a31fc1a28ca700d233142ea82870b56315c79d8c931c6201a466285d500663a746338ed31e7a116c08d8cb5024231321a2ccc1023a31fc62b8069198a00cc1438449068a)) (q (ReplayFast.packedGroup 6 0x324c2f69123025e005c64f8051196a10c400e806f07f2012c2e7853b186a313427d8035003601f4236873103821f1a028c019002e327c0388bff00a2118c2268cc1194e137c0258e4b192623e401240538b7219ca028c3db00e22ffc00b8c9f0032135c41f8ca7083e17b433d8cc9169e137c72580672246324c06e8051037231fc626905500a501c600c84d715ee119c7598cc10d8a137a036c017193e1b9c36e8cc121c2334200cc01900d31b8c66a401b996a044400b8c9f086201c200cc5ed002e327c649801917fe006c7318c4d00d232d427d843100da01c645082a9211e0a4c50c8cc90cbe3332036c017193e10c4022801d09fe448c6538c67035a39fa034ce63189a006c00c8bff192617b402884ff2246090c6538c67035a005c64f841f142a2b1447f40518bda19ec6648c93002e327c5a78b5100a2329c035916d107e35e406e83c518fe01a421a8cc108a21f6c36d84ed1eca0dac1bd82d319a207dc1718ad3186901a600b8c9f0d0e18542dd8fbb19a101462f68017193e007420f82930d0e421c666861518fe397c2dd87c90cfa334200dcc93169e105c00d8ca700d6037463f8017193e3eec012ccd100431b5466a401b80322ffc0258417002e327c5a7802100c60a6c06e8ccd18fe176c00d84008043006420b802100322ffc02584171926005c64f846319820ff43e487d11af61cdc8708a4d19a23e9463f402197fe012c00b8c9f003a13ec73e807c80330174017879f04f60064362812f05ea105c22a8013021603bc653809b189a01443e583fc803301743cf85ed048e0f145a78af118fe319c7b2832d0032105c22a8ca700aa005c64f83fd0037150c3e44019805e01742f6824705a6004c1bd87451f5e3faa00bcb4f003200f400b8bff0036329c0108cc50b7a393c2308cc11f2233440128c890bda2bc4854882100ba09141238c7f196a324c04a86c5069215cc171842109be29ca012c019004233147278cc1002e2ffc230801b194e08b402b85e30d8a319c26f820f07d60f3c5e58b830392100c64987d1061a08ea010c01717fe008422d801b00da00944278c88804b008403487cf1026009463f85ab082e3eca036c02518fe006c653801717fe008422d8cb50b560064101811b19120bd43048c6704923332034c01717fe008422d8cb508be330420b801b194e175400c8e9d0242319c626811b05e9009601084170036329c2ea801717fe117c660802518ce3a743e7881308b632d477a9091199100962e5801717fe008420b801b194e175400c803d169e2d44097805b037a367404d80251912023c113822902aa042c12a82ed070a0c940409107189a09ec72b4025802e2ffc0108019025e06f43c08cd10b4e016c20b801b0f06329a00dc01717fe42b422480211989005e0128cc5003631fc00b83b3194d005e00c8025198a006c63f8f8f19262d3c01e806918ce2bec64480491c9e33040dc8139169a10a40368c4d0aa234e461a809b002e01c438b88071f8a1cc439784d90e763504726830b061204b47ce8459196a044c05a80b7072e092c1b3406d803631fc0128cc5169e006401e806918ce2bec64485e31c9e330421487f9199a179c4818f87186a32d400b823880d300640128cc51c9e330400d8c7f1f1e324c0dc806f169e05840ec8069194e41bc64480dd00c6098a034c025198a006c1d98c7e803700640128cc50b7a00f400d90ab194d006e00c8025198a393c660842900960fe400d806918ce137c0d785f680d302646448019004a33147278cc10852006c0378e4b00ce324c0dc806919a23e4422c8e63189a13ec03640998032009466285bd007a026465a845907ed026600d8019004a33147278cc120da178c6338239189a018418b40698b6a006c52682e31f5100960128c8900d2329c010841700de00641f780fb196a047463f809909ca018c0338c93189a13ec63381211b8a41fa08ec025191201a465385d5003608e46268063013103ee01084170032115c23e847b198230d466480fb18fe41540d2812281f711e423e802108ae0fbc0128c8900de006401e809909ca003c03381d91006055a012c021082e00642eb80fb004a1cc43978d8f1b76047422b844308fa11ec6608ca7186a332474e8df118ce06fc63f411d80420fbc07d8019023a139463f411d996a00943978d411e3e09ec39a88130e62363c07d85d70042105c037801b0b061b04101825d0cb6198c66a8cc907be121409382b8804b0124010841700de00640128c7f00360c8403f81a5023a115c6608123835e319c097803d08fa11e44018c4a823b32d410184fa804b03ec012801881f7175c01084170032324c1938c7f023a03ec61a8273203633442d38ee524da202c6338dbb0aa211f420b806f09f6377c0008ca703721114660411d8bae008420b80190e5e1cd46a088130eb63b946338cd1025e406c69282f881f7005c024841719e6417407d406980d601a207dccb508ae330204cc0991092333204cc069194e17540378021082e17f400c803d169e047466084730132324c1458c7f08fa30d407d8c67035e3a746e2829481f7006401e812f1ff60c7c120827b01f618f4626411d8096008422b8cb51d5e3e1422e4099803206e48598c7f0b963cfc8498c351992005c67a40698042105c5a78443196a212466685d10cc22c0463f801b0d82) (ReplayFast.packedGroup 6 0x315c0128ca70032331400b8c9f18de20346bd90df19a21b5c66a4027998200646628025194e175400b8c9f16561b1475b8c56804b0084644883f09ae17e48b6805d002e327c00c8cc50b5227c47668d7909fe31341838655004633040128c570f721f143928027006231fc6cf8c931d36319c0268830804f017475a801303120b4c8054025805e1b1400981330a15008e4f884ff0caa0a3c13d8d79060e17e47668c4d107e135c02e8019198a3b0427c8c5718ce04a4026802319261f6c0d482d302ea004c3ac80311b1e367c63f402393e230d404e8017193e008c71f810b0e3100860108c7f004a422c6644025804231fc00c8cc50bae005c64f85a9004a180c4068d7b0a6630d40138ca7023e3112013c017193e006466285d70b523bc4012c02118fe00c400c8cc5002e327c3318cb507f604945c18ca7012600946bd8533186a09cc6318f2d0449009602b87c91029008600c8cc5008e203400b8f21193d006e00b8c9f00323c8c6624019802e327c00c8c8900362ffc012802118fe009c62b803503920114738809700be047c6538c351bbe38d47c44045803232240108c7f00362ffc0128017193e11542258ca6806b009c62b802118fe009400d8bff0032322400b8c9f19260114660803508aa329c3fb831918cd00d600c8c891926009c62b802500362ffc3628034808b00646448c9300362ffc0138c57005e00942348e23006b3dec6334027804231fc0128017193e01a47ab8c928043008466086e700362ffc0108cc11ed6319c01a8c570252005c64f8027004a324c0d485f50da500d600d8bff004233047b58c6708d2009400c8c891f1e3dec649402180362ffc01a8ca71f82009400c8c89002e327c289802118ae3e3c7d2804519a2135c28685b30922016c09782f50f9202fc6bd8052804300840128017193e01246498cd10b6635bc26b804a8093006c5ff8035194e009400c8c89002e327c599804880a73b8c61a404b80362ffc00c8c89006a329c0128017193e011462b8021009319fc668404599260064644801b17fe00d465385e31f820a241d1802516a20d7463390a51f863b5c0a9403585123f042df8eb30bd6115430a91b304ad009600d8bff002e327c20b8baf198210b420d8cb5194e17ac0128c7f0b7e429c622402580362ffc00b8c9f175e330420d8ca7085a32d48578c35082e17ac33d8cc904ca04947a38f310b7600bc6688c5705ce0fb200dc035003232240248017193e0074012801b0f121cd43e7905d00fe33040d68c6708a20142012c02518fe005c64f8417083e10c46538cb50bd6421a00dc0191912012400b8c9f003a006c3dd87c50e6e417403f8cc1035a319c228825e803700646448017193e007400d8c670fd60fa200dc017193e006c653802518fe114466090e119a23e9478e8c568037009463f80191912012400b8c9f003a1fa47dc8e4d18ce09ec18380450fa21cdc82e801b00fe01f46608c57034a042c01d812f009637f40cc404b804a31fc00c8c89009201bc27d804b08c619c2022c0190b35009601280450e62011e6bd804680a3377c653404b991233345e58f7e808f005c8718c9e808b00646448017193e009400e905d0ce633046338451194e00646448f55165d009600c8c890092005c64f801d083e10d42188ca7198232d4228849518ce1b6c1868cd11f161ddc6a0823509262f2a00dc41f0e2500662f68017193e006462b801b17fe011c0258c7f1cc61a1c6268045004a324c7018417083e10d430a8ca7198216ec8fb806b19a219e41724025809631fc012801b17fe006462b8e4b00da1b7463387c119a204a43a990b08097012c00d8bff1cc6240c626810d1869012e023802500362ffc00b8c9f0032315c01385ed1cc6313402280790e621ccc6bd8d8f1b0e01b46498f6d18fe421c20b8463089a33046538a031ee6319c8c58ccc808f006462b8017193e006c5ff8cb50862011c01280271cc63134022807b07ce1cc2023ce6309f5009600d8bff0032315c0d981a71926392c633401b802e327c00c8c57004e17b45a78af100ba091c63f879f04f6006c61a8e63189a02740128cb5021e18246668047016e0994664908f082e115459f8ca6808f16dc39f873d103e1efc6188f891992105c847402588ce19ec664826508ce005c64f8b8306a2324c17083ec803701740128e63003500962338dce80373134016805d0bda091c00c8cb5003600946538eb308aa02541a88e76804b319c0268017193e2d3c5788c7f0b6e17b4123830700ba006462b83f90832011c66084690106009404a404789be20c2012c01918ae075401286d2803700b400b8c9f169e2bc463f85b70bda091c02e801918ae3efc653841900364392012c017193e106486f801b8f7636ec72f8064803317b45a78b510032135c00d8bff15ee0174123802f1d6633043cf83c509be04bc0de82f50646004c0768259070a029c0fa8c4a8037014465a8017193e2d3c037801d0862006c6338047004a31fc7c780dd1f4a324c0318cd1035a13ec72c40258036319c0288cb5004a00d60348c92804b005c64f8431003a014c012401b80a232d42f68b4f025e392c03391231926037413d8c7f0036329c2288cc1037200d47318c4c806b005c64f8431003a011408885cf00fe30d439780350e863a14009401b969e019c06e8c7f1c96))))) (q (q (q (ReplayFast.packedGroup 6 0xa3c4bb8a2d14b61564898861320661a6c28986f2851f265c2ac83bb148243d489890330ec21a6c2898d2f1f9a1bb2123c3c3048e0a2e8d191e6848f257c12382ad05161fc46978a23179e27da145c54907b10a1e5168bcd1489091e2ac903113d9018e0318a1c848b0cec7bb40638a920914467824704f615644f08287075e0e3c61380630e1e25045a98b55103a0a2c5428a451aaa072453c4063850e15241228559119e091c4f083af071e309c13d806305160a8c487428b8a920ebc8c686ff1a9e1ebc2d686251a5e2b74800868f0bb21ffa031c8cf048a091c4f082870ab20a8c03142899cca10ec35040638a920ebc1c78c2704f6207455c85dd1482463437f8d4f0f5e18946998d2f241a2b7480085d90c9220940314287848a2a32131c399077a15242bc883b0fe21fcc697884d21ae155437e868f0bb216b431287fe848f233c4f08263048d00a61c7802884c734941318a5712ee099656a8c3e84c70ef42a480e51866098a123c8cf0ab227841238a5f077a0e642a4884501ca098e6fb9052848f28b46198a3c848b287412289e1054e0a7c2ad88cf04be27b2122c8cf048a091a124c2cd1fbd091e1248d25048d09262ac8265050e15241448a6312ee12c43aa85790d521fc43f98d330ec648341318fd502c20922144cd31153909964a9854d04c909164678245074226a4144891d0776474c0728fd90ee21e4c692890f0732092c29882810e163f6c189892e8513233c4d4824507421c2c7ed819d18d2059c5034245855a278412288e1123a243c8e090f4848b0ab44f08549048907d61a381f4848b1c2c122819d04c631a43b681670ec6262481a8a38848b1c2c1df834f1fb627b41b58387073a3f24122876112ee3f545244287923a34c44a0427589622a72132c9c1006a2792131d1d323062942124cbc91491091e2ac82470492097e0138a9c849328b46988a44848f26d401389e4848b0ef40ef91d301ca092c7ec86a923a9090e8fe801284832f241758af88477002c26a42398e1a158a11bc3b11a523fb211ac33f19bd08a60628ed480df01bc620406b80d60d04332422587422d54887421b873627a210cc6131b69083e02680e704071d8c1014209a44248d2101c39b0a9a46dc0f98129003e1ce20fbc3bd03be34cc69783150f4107d61ce82cd1fbe06fa0e7c6a9039b1a6c37741cb90c2037c3b9907c839315841de838907aa1ebc69787070e0a1764555802100de1a7434f8e8e838b01bc11841c186d23f220dfc76d10b6435c90686a902c22f220abc157028906f635d86b70b4106e60548621104d06ce2b680f7097612920d7c553098e07942b489230686151407880f309a2004a0d3c56b03ca12d44918545068613446fe4123878615ac091882883332a5c91d41658822035e06280d70025055e39088390d4105561d083c30fc215b403d8d368143101c317402d8142074c8b0802d0025054e0a781091ffe304c0c3808503a50096012870682670fbc325407b81fa01ea096c579200241f425481258c7e037c79a41238aa2057a090c4d1031a052c76d411f81f22b8208ec529178904461e1916881f71c2c57640ef89923792076cab107a903763db8832817f051c34a40b7859a461a05ac405014646648bd84cf09a219b4922864b07e637f204ec4e30ab9026e046812681331014251409386fe1eba048c2cd0696477435e8f8081070ec4125838b154502060408d03083e343a040c437085633ea03fc4b71ba101f61b18261187501ee2b685531bfa01ec1bc83711906057a03dc1e518fa151203cc38b13d101c6053911480df1ed43d687af1a5e0ec42ac85490b160082036c549071e27a2035c82b105a34bc426852c80d3159425b849e80cf29c449c8141132501962f482191e8d018e3478f0a80af0eec69d405389560b42028c3a52175012e6218d351a41012606885530ada03dc29f4047897603448be40458ab2009a01fc56d094900d61dd8ac680630eec2a48ac68053156c422401b9a5e34cc2b0801b0409009e25882d0804b18fc8ce40239ba61512010c5490dfd00766998d2f241a006e7f290d68033013404e8718802f00646628017193e006c21b8bff085e32d420e8ca7003a0fec63f401d803a324c00d8417002e327c00c8cc5085e32d420e8ca7004e10cc660843717fe00840e281cb18ce315c6cf87771a8239a40118c8880430074649801b082e005c64f8019198a10bc65a841d194e009c21b8bff00be10cc6608023024a322473c809118ae002c6cf87771a8239a463384f9092a210200ec019198a005c64f801b086e2ffc2178cb50866330420b85c48037006400b801b193e2ffc00e8cc51cb6006400b8025193e3bac662401b802e327c00c8cc50b52006c6648021196a198c7828019198a175c2e88065191100860108019198a005c0188c9e8037422c63f8035199a1824644801b003233142eb8017193e00a4010803f19a20ffc660845300a100fe3358017193e17046b2825d20e100d600b8c9f211631fc0148019198a16a42e88f290032331400b8c9f0042198465a803188ca04942278cc11642329a010c017193e006466285a90062329c01083d70c09008600b8c9f00422ffc00e80191cb63312018c017193e00845ff80191e4e3312013c019198a17445984025803200fc6624021804e0084644805d1d0e) (q (ReplayFast.packedGroup 6 0x56462a8cab007b12b4033402d821a1014692817d00aa148c2b4923700ca225490189230c7e46ac1a486d906e214dc268803d21fa0574016410d80ca34942a488cb118e221c46884ab0435019602a852300c9028e051810d083a2bca086cca5086e2fc2051cc97193a10ac5f7406581463bcc02a81a50ad234941a48065246e1434284837109a2330c6348ca9007a05740ea86d1198e109c2ea87e6807b036401e915a80cb028c1a48ef300aa06942b48d2509ae1014208804f00ca05f46618187202e0c1435b83711996043423f8483196e328425685af191d043661b810d189e12549238cb702260e0c600410d821a30041c182ba830f057412a914103a505f60be805481ff37f412a40658692036407f86b706e205dc661803d186e313c650848b021a124c6008ccf00ca00bc6638c590ba23ada0bed157057505de1b880d9092a12742458aeb07ea168207fc0d90ad20e1c2858177099e0fd41b885a1091a124c57540a380aa061c0be80a301aa095407f82ba81470154779832d014612d41f8808b08d9028e692805503063bcc06c8c37065a32a45aa8b53198606242b481c30d5214042a283071942106c2ac80a3105e1c144a789c7244e275a0e1cd2500aa060c77980d9186e0cb46548569246e330c0c48161068a037c1ff8c0103860c441a382f087ff1524214811316861564417894f134a275a1a2c4a7189e043460081c3247e0c42196c183030e05f42828405081e0cb406a825501fe125465b84ad096229744ef8c3315150cb606c8c37062230040868113189e125465b431183860d12183c4790066442465b430583d247a20bbc3870a16123c2678370807b00cc01e81d280ab34942b78159065a01542b78d250e1e480c25a863f196e12c453b8a91162a266202acd2502b215bc1968311060e34940ac856f0ad2135c1ff85130d7e005c3878c5900ce12b465b857b08021fc46348129082632a402a85df0f9a0c1429a817687ff3494188903f02b215bc3878cc318b2250c03384ad0a322c3447843119a4a05642b78311065b0fb43878c588623013c69281590ade15a426b83ff0e1e2b6465b8c5916a6019c2008c69082632a41888cd50d9e13bc6638545083a11e4650431180aa177c3e6830506220cb2209cb53009e13cc24a847f189e30dc086917288032d4c02784f909e232a423c8ca1083e45ca1ffcd2502b215bc2a4870f15b2330c62c894300ce146410d88de87f705641fd43fd9bda413a1fdcc2907da315212ac255018e004a1f6c88710e6050445e41a78aa6069a1f5c55b24a90fa601089d887cf27d44d388cd143d0f6e19e869887af0ec43f891450ff50f3e6148edd0ff61edc1d8838f079d02de1a580b687a71bb488b870e879f0f4c928886687672b7c43143878a6e3d8a1c2c37b21d90de6110911f0c6d0cce166833286e318ec31985a084ab0954009436b87622f6a1b4c74d0af50d9e01b919086cb306c50b8b0919ed0d8e1dd88c086bb1c3c75e837b1ec230521adc60d0c2216821a4c40f0d761432040c08116490d1e2ca86a684ab095405343458dda1bc42dd86148683133c917850a864b06241a4427f871209fa06ac1870649030e06180d4814715a405190230a0d072e0e58024867f18c412b860f0b990cb61ad8c94864f1044286432582fa004a191c5210026162480943218a461a2218fc4bd00490c6e291831b0c261a4c37886bb097a101412b83ef08d502d625e80b4863707640ea802f22810c662ad872d15490c5e007800702b50c560078414861f086434540d581aa004a002c30500090c361a58f6486170e3c90a904c861316b417340dd8fe61fec90a80dc85f31c2c7fa42f5872607ca178c6ed057a161c37942838c86092c141884a85db1ebc69785ad15ba1c1c34785d91d1d0bae1d3924a85d31914173cd2b1cc90b968b484b507e2022c23a429581ae35ca09bc0c30a6e1a5476a8136851f1e543ec42298ada07ec2a9807b1cd608a429f40918746079c1668181078e40f48a6926901210a1e0d182719caa40d2136c26d04e20e1213ac14f03a9091e2d68836847734ac316422f84760fda112c077095d078e85f8fe70ee907860278e92822b1bd432b40b1951a08e403140758a9a3f52031ca9b127a02c40318225048e456446782750ada08c43d787b10f661e34426874b14be154c2a4923b0c4242dc054862b0c4a2acc697838f075a156438387050c7e191c347828f1a121f5c0f081e301be1f7c80681150d6a01d41174275a4ba2902123c8cf04ea091a12fc54900f1091e0368225844a2a32058c93d044a233c03180b1132e097454685490e3a0e6c2ac83b1190e300c4f48231130a00843d781b70b5a34bc34c82770f162b72058c9970422290487a87630f621d943c790bd0c4a44c42d6876101620e6c0ee855904620a3c52b4225944208941088062844b018c49e88cf048e08941438d2504ea15242ac85790fe61d8c14a8bcd04bd0a5653c88b713350a1e156822484bf25dc45b8a48844b233c2a4822504be0a1c2588a44844b0f0c385822505290b861dd8fca852b233c2ac899703ba0e6c52090f5226242f405887610eca16b4312878f14be0a3e69783bb04961e84383870504ce1a4432382dd106d091e12384b1051e0ab454e428f848e12c41478a4504bf156412f428f848e12b41aa870b1346) (ReplayFast.packedGroup 6 0x40c01683c30ad6079c017851f009e1b8429185130e16025c81f815f17fa401427884f9031a2b6450f857b0fea1ca40398eab08f2028c50940738c7e12646c286690cce321409985a50f0500be016829f005a1c2c01790dd07cd00be10b825700b200b41ee83df03a60e7c924808f001200cc01781e7207e01cc139d245240501ce36a86c90c22183418080731c19095e01683dd042e074c2028569246e480c25a916508e60fc4364860d1c1a19441b8853709a201848b883fc84ab20a401642179246074e016829f005a1c2c0e980df042e4374110cad90a92010c1de83ea842f074c016870b15b2085c24c8ad9012e15244528bf5197a229c4f9807703d108762568a94842f229465541e9979a23da0e9c02d10521c2c1f341bda0861432098c1e90261065e4fa89a70ab615d45524183a0921962021c043133d05de47b831911c9040611e81971ce9031e8ce804e80e7133c34b914d0b41010e5e689e2805b074c1518043118e060c0e9802d2366010c1d184d704222d5406385130a46147c0bb857b196e1fc404b8a91180206f437386cf0db6325400b8cd30bc2322c03985ed10e20bf4180837102020c420dec569236606f432b8aeb2242168423d840f014614d44eb41bd8746088431d85cd08fa43aa063c02d03a6060c1088b5516a6355402185590ad246cc6618549018e250c1ab81770af21fc417886a50cae2bac0de85a1002e1bc420785ed235214d44e740c7a406031c32b41d383a60aec0c180430972044c65b84ad1419074e02188c683073bcc151802d1de6074c008810923660d5c291830b00660c6c12b81830b2a09520e9cef302263bcc183802c82ef12c42568a8a818f094c1d1825d0b46088431d834104f2031c640841716aa2d4c16c84d7052e0a4c92f8c8b081a32a424887c91b1e085a021c33f02ee00b48d981d30a9215a4021863b06e2195c20784a7093e037c25492571129010e19a8b5516a605dc01691b31aaa074c021822104e6195c32a9203068a0872021c02d02ee094c1a0833516aa2d4c6aa81d30a920e8c12e8c8104f2031c021834524060f3a1a2c253068204240098d53203108762a483ce808715a45aa8b5305b2135c14c82970526497c6458043082232a425085e3080611f43e4821d19410d061d18d58867f08440bb433582ee0a8c779432d860a354a17fc2cd0d7e0f141a583251f020bfc9078c4a86233a0c1c2421d9b1e08720bbc1770a26300a12bc56904ae192c207803c82ef00b419a8357057605dc17791b3065a0c42177c6a50c1e1bca0bbc56f005a0cd415d817705de0c6e1ab8569022612e418583f71a8a477c1bc417786ae46cc0c19039207605dc1b9831b0d76452c2d0867515d50cd601681d3067e0d0400883348683044c04b433f83a615bc3878335998630a42ac83b1096a0ecc012432d8d76095a188c6ed0de21a943058256861746cc2b4833f0c9e103c606410d897a3b0c0864307812e004212ad1b304aa0cfc11086a507ea21c48d04177830605dc28642ef8746087c06c815106b905de208817684ab0d2412b41d384aa0a8c17781d304ca0c0e0e289e284ab095415d42efa48209561d8802d03a60e3431c8113097244b42a583a30ade0a3469180a9027212342458f9d06ba43bc5fc8303060e3512106c4b110ad074e55c81d283ab43643fd41d38a92074c69281d507b212a425881131246255406f855b075e3f5c01241d583a634941ec84a90962044c491810712f20ec42ac80251a4e31020e9c5491a4a15642bc84ad1325070e1a883d282fb152c4c6415da42a1fca02ac59d0b2a1aec35386e8807b12e424f402d80aa00b42b48d25007a12e40898cb703a612b40be8a86807b01540168d25007a05740ea863f118e15641d88707110e489c45e403d805a015408984b91a4a1524151803d03aa18fc0e18a87095a202441d41c39a4a00f40d2854904ba135c1d8883b03861d7a0eac4b90c7215a42528aeb0d16040c30781bd02ed00f60ac8cb7007a3162089c51f022505760ac83ed18b102d63f987fb0f6e0c2a02ac02d0ad2349402a80b502ba074e4638895077a221c45e922700ca1db469987af0615057629181130a9215a40ae8559150e12b42bc87f100ce2762089c4b90ad21014089415d82ba12b40bec99304ca27720aec5230d0a0f2a05ac055005a34940be841102ee1aa405a8559118e221c45e83b1244e1f8a05ac02d00aa148c0c1817d082205dc35f86a9016a0a8c2a4855902ba2a1c256857906c6430a0bbc6390306148c80b838701fe036485b415d805a01542ac83b102fa12e431c815d071e05dc0e986a91a521f8a0e9c1830a46382c1c386ef099e490c24341778822148c0c18349066a1b3434c8e0b202e18fc2678f0d02ee03fa0e1c4ad0762152453889930a361f946a78b150d3e1bfc40c827682fb12e40be418981520bba0aec52303060d24364860f1c16133c12b4055805a15242b480550a2605742ac85770fe234cc6978065030f300c4ec415d80aa34940ac802d097205740bec6751d550576365856909f2103c208815f041a0dcc07e8341201605dc0094133994632b420e842b193200cc5f94055805a15a402a8405097a044e309923708d604cc901410d897a10142b480b5208603f425040559a4a00b402a83fa80cf34cc6978065a2c641f202ac4b9114a))) (q (q (ReplayFast.packedGroup 6 0xd54385830b22620bbc15f869b2231105e2b685590226092c1cb83bb0a960774452875f014a15dc31f87f11a121e443d080df23c506de256903082f3105c04d81b702f20ec421c8a4b122610fc4b88d25031e289a21fc3b1082e0e340a4843b8c7e06ca21cc417013606dc0bc8417087201244b84439871a105c0db81791226132c1d881490c7e00fe07b803e885b14642bb4179882e026c20b81b702f210b221ac5c912c510b6028897482f306dc20b8179085910ce4e885c8885b05fc07b856d0976129431f83b10a961d7a0bfc91b0a2e297a0bcc1b7082e15ac07b84bb094a248c31f83b10a960a4c3af40c1979e2a0c7e8899a813703dc2b6924f0f3a05e40bf84bb09420304252809b1c6506de20b838f0ada03dc1d684bb094a18fc21641498a9615643af8699155a06dc0a4442d8ae20f52214c549081630f41c5887c884f290c4cc84218a96108220bc1c5082d107e2a5838d184d0a261d885490511105e20b841e88430ec43a4441f87620bb62ac85491a9e0084176823085130e3c2ab828907a9105e20b82210aae09741d6854918820a266a780210f5e34bc2d6855d0e0e1aac144441d9fa2230a20dc1131435105e1e682b28827480c149440b8a962c3a201c0df2389059625c8dfd02ca342425086350a050ae611082b8880315641d5838f0a920f448fd8ab70d3216b43d786171a5e2b7434786b10ffd0ffe28c882282cb154c2b58dfd216e059425043fd8a32044c53843e38a9a48f41f1921f0a7905ee0bd9222841f0ebc62087af0f6234cc103820f04090fee1d783f58a9a07aa1efc4bb1fd60f7c09343f3878a3f220d7c553035d0d8606f8360826703dc09942e1a4120742032cd331a5e15a4032426781f215a4133426985c2216a0d7c1af160d099e5708545099e195a0dcc2690372099a1f3c0df160506be06884bb035e30e21efc0f300250f7669c81d8813712fc04d43d982c2463a1e7c39b0732235a1e5c63f16f10ece3218b788753363447d4337a1922422041c3370582020a1cfc5a31b2d0e060948380870f152491d416b8a2e15641db86b302d614bc56743859ac617221b3c5590ec21d8c3b48d2f0fe6215480092170af105ae7e8816b06cd0e0e35686b1106d0de61dd80a50f561aac35782ca86eb155c3be437180ee3002165c2cb0fad056e6f7922302b504c6098815a84930d2c12443678d6613aa0c8c0fd03210d8e31f8d3e847f0ee43e1407d876248f41c7914703ee01f483c418f8a9207aa080c6bf078a07941d2834b04260b348d9830d0202394c2d0818f101e47748fa801305fa096411f425586c61ec20d4c38d0a96156c1d782550aee1dac0d4902886c721342e4435d896240c21adc55b004d0d161a29030869312a409243479aea17221a2c4a906831d8c092433f878a376a12ac38d067e095482687610362190219fcd23071a09540db904c866b2dd44b241838c7e03e40c1431b860a004a017d0cb005d0c460b08b3a861707743b38cfc860f184c5c342f790c200920cbc1970ec10bc6177864a85af0d3c5e24297880a095a149c91b0a32296213ac93f0a322a52139c7f104af15a429a41a983522fb2086c4050219010e2568042817f053405f42558a962c1211fc2f706cd08961a98274844300b450d421788923b12109c3c5047d07a61c6823683a7037c02b41979a5e0092051c5490145064e19e83890ed5005600a8722824b216c3b69001024a41f20c6c3bd080a15a46998d2f040e081406f816122be387c31f87090a21060e25f915e82ef01dc1b44133897e00be01786bb0b09029e69b8375014d045e1ca81a0821b147c309810d22d5028e1c7876a811f465460040558816183402a40818c862ba2039c4ab179900b601688a2805f1014783802e80ab1aec2fd402f880a15a48af802f1c3e060a021c5191575010686b88e8805f10146d5402d805a0a7c016802f073e01047ed9180808300b402a80410a46147c02185130bfa0ab42b484a90a92287c2bd81e90fea1d2c3e987290cd218fc4f98077044a110406f8ff080870154291851f005a00bc02086e7012e0ab436786db09ae2b646788c1d19c6346c2f08d18808300b4156802f005a0e7c7ed80550a3e028c016802f0a46349404b918115b2023c2a485130af6287c3f987f50ec61d2c021804101be045c0f480771425010e02a85230a3e00b4017839f00e6152428983e10752010a020c04f0ad2079c1e18193042613e40c684f101fe11fc23c821f0082020409c91b712b5028e01780550a3e2b6465b408f80aa148c28f802f1a4a025c0ac89011426216403b8be080e70154291802d06aa00bc692815918b221644804055805a015415683e680ab00b41e1802f073e0f84016834f00e615ac1e1815f031a20a41aa81e7073e015479e8033080a48dc16b914d06b609ca02ac02d06aa0d3c039856b0786057c0c68829005e0e7c2b581e7080a37f491b82d7229a0d6c02a847107e61682039c02d005e43744528cc2805f00b414f802e80872b640218b47026500be016870b005e147c37286e100e6148c04b8ad9011e028c06f8220814715a42a4851f0a2615ec3f88177094e165c1fb80a30a6a27720bbc5230a2613e427f8132811f00bc28f80730a46025c2a4800901b22f74254808e826739d40bb804306322fec4f7408f8a26065a039c25501fa) (ReplayFast.packedGroup 6 0x14c2e4888f137a214c796852903b61cac44e8946841b12e41ab852323660bc479a417f873a0d5c0a782f91f5a316a0bcc02f02f229540bf820d055e0714530420da28625d413288b482f305fc0bc8a55075e196c176417994aa0ebc2a481788323156c2a482f30aee1fc43f981f70ec60984860417f801e26fa0bcca2b03d629820a9c3f100250546291815281b302341a980d9124614840a880f107b905b66a68539029e07941a9839d077e0b341368f148267022410340d98a42076a044c04d070207c2038c353073a0814103816101be0744170808501120dec03840638ab634cc868857d040e14f433b816d02f101062a58974805f291c017800f00c60104474870b073a036448e91931fb6245206cc2b10ab6196c434802d120a098c08984ad1231018e007802f137e018c0bf85490ab615dc5fd87f101b234cc5e38a5080c726fc020854902ca156c2bb80650fe1010648d89bf0266010428b8a5f00c604cc1558355073a064452782cd037e21347ef843512f1018e28b8133073a15bc11080630322293c0df8249010e21fa0c8c16722ba18fc20940418a92156c2bb80d9008208340c840d98fe20d5406c420d85560102099c55b1fe604cc28b822114c222d40138a2a826715247f98bfb026606463c382208267156c2a485770fe234cc1de8acf241a1aa40b08bc91162294c0138a2881b30efc60740418a92156c5fd857701b228a45298dd50fe500be007802f122e04cc46c820d032223a41328869075e0abc482923d1a6634bc2be907d0082400406f84e30c7e442c48e420d805e247c0e2891682f3007c00c4133801e00bc099891702f206461c7854918ba23a2099c02f001e23a448f855b122e0ebc2a4838f184e0144434402f801e00bc099817982fe05960898292826726fc2a4889f14a903fe3af91e120a500be007802f01fe29540d48974822309243f9402f801e1e6c07f855b0222144c149817f098e29541d78b0b005d04462ad85490aee1fcc4268111070e0486310804682230ef43c380c114ad03fe4dd81c5138503ee44784b1138503664a38b1712e5030658e83e720a502862588a608123152444f408b9e5a25d2007c00f13e9021e4bc804512c501de1198284801f003c4ff40438ada13fc2f9803c807f2434878893e801f003c04d8179001e00fc03b80fb06ae021c0218111226e1a6c4688fd3179d021e1e1900721ba286c07d83570a9600d40218091022244dc36180170d66282a03bc00f02f201dc01f88c70a96064203dc025143501de0bc800f007e0acc0168a1b118e024432d835700ee00441848515074629ec5438fd1010e022c42d80ff059e3f7a03bc65b06ae0c2428a8a870142474201fc03f1e5a010c07d90dd0122030442d884d06a604440a89137043e036434d90ef0c421be2021c0fb056d00fe796898c801f05e401f800f218e01444c6400f807e05e4021807711ba21bc03d800f126d01ee0c58d251215003e81691e7001e15b425c91b900f6479203bc04300ee40b409981211436145c1dd85490ebe18fc816807b238904ce02180770ade0594031802d0a92064446481331155064601a8a9082cb059428b902d02d615241dd8035014a1d7c54186a90c7e0f1c1a5826b1e360644220416591922f3c42d884d1a4a17244554077877622142a4803513220594089898b128601dc256875f06d218fc2014165910a00d44c8856d0776263c28b816b014a1d7c4c186a90c7e0f1c13584ff007904868d981210ad60592021c043070a237a0c5c6290419010e1e1828b031621ec8d982190e16044c452856b0776156408984b90a921d7c2bb863f0fea00f43e983f9081e18bc34585fd0086256a10cc549006a26620c5ca1b0a2e0eec1aa818b0e1615bc2b685490ebe2b3c31f86a9238a00f408182190de21bac050852a8317286c28b83bb0ab20d541ce83c30bba1fc43f98d2f0f2221343828aad01821aa431f82cd04d62f240c58549045a110406f8dfd241e1a6c1af44418ada129425384b50e050e161e1828a82670e145e741239112172443e40b78aa63b7c09181fe807f02dc2a58179077604cc07d84cb0ade00fc31f875f087f2a3c21cc113128504ce1dd854b218e15bc25d803f0c7e1d7c2898a8f0266250a050c61309721a8c8e48eab01421a2a184c3bb0a961d7c05286450c8e1aac2ac90330611105e3eb87d5099a1e9478c43098ab2152c2bb87f3109a1d7c1cd82f306121bea05bc179016e074c1dd85590a96286c20b875f014a15dc32186b30fe62a441ce82491505105e28b8873047700d449f41d3805a152c0e98a43006a22b20e9c3bb0ab2152c0e990330ebe190c46841d383a6156481884a90475074e125855918522344491864303a508ee1dd85590a9600d481a819704e902de0bc80b7082e0eec32d854b14360e6c21c8adb0ebe029417987f30c8a191c355823a887315bc28b890d055a2a3a20bca1b04960eec20b83798776092c1cb854b03ba2b6c3af80a505e61fc43f987fb0c8a1acc31587a10ec60de409581f0882f09742b78513151e145c21c83550e1621cc30991cb0de502de0bc802d016e044c20b8a3707360eec2ac865b0a9622943af80a50aee0bcc32286470d5a1fcc11dc84d0df616b411d4417822602dc1dd8559005a092c20b84392066230a21cc3970a96144c4a18c29073a)) (q (ReplayFast.packedGroup 6 0x431488c4055a36601542d041098a2a24e2052c3970a9607c2018c2d90422006e052801b0012003c018870b073a3f6c06a4031801e01c4004801b014a00c406a8ff311e20e740df824911bd00c608488f500622192084c93f1a6221ca06ac0d511e1029600480710212006c007807100120e740528ff7059a0d541ce84d70a920dd43f887f31fbe34bc0a981cb231225520e5c2cd06aa452c1df839d03ca44f48a686bd0481054e1ba87f3109a0852052c01b001e01c4004835502a61c2c156854906ea1fcc42684d70a2e15bc0b589b10aaa029434d86a90395054e0a985170a92020210ac9e30b9226ca0a9c16b13a9006e00d800900e2054c048855703b70eb4620809d2271054e0a9818f801e23c200dc07102a6003c476818f0012135c2b78a8f003507568e1808880370ee42a485570aee40a482984d30fe205cc06f886f1256130c1a58ae9003618fc8e341d1a32624aa0a9c00900e2003c0a941cb8dd61bb4309852a831f0024038800f02a6063c0e588f1075a155c2a4838f18822c2c3d890ff040a1d8c04488de8397063c47883ad005200840908872831f24dc2a484d70ade076a0a9c1530a9207541ba41538a9208fc4ec414f927e063c48641238ade24dc48585490b92214c3d68a8f0aed04262a4823e81b3462454840d5a32624b2064c16b139d00260048a1a817b0e5c12583b903be355c425885110a61e843c7872b057e2b9410a81f0812f0d1c2bb4085895201be4268124801301bc04282b1010a048c037800f1e5a00b41a98523001102160378123012e01c40a98353010a0ee40ef839d09760aac05e8999024a290c1cd8fdf0496467a05ec4bb01b20d4c0428549017a190c092915d0ec6058444e8320817b2f3409284ab109a17244b440858212053c7ff80bd0192304c06a808503a1054e038809702463cb4016855b039615240a98887115a190c1cd862916f1072e4688999050e290a091c097024601bc15880711fe60e7425d8549056e072c13a8643024a2f348ae82c9095624e2164c519132609240b38a7c83970ee425d855b0396248a15bc5491fe60adc06f8ae10c7e2ba215bc3b90ab6081c82987730a962184801899883130d9c0f8412380de01c40c48122840312e42b4803d216a103c0e9c62f216d062603883b90ab615a40e98549041a06220e9c1d30a92134a0e9c1131149048e2a481d30ad200b41dc855b04020834829857701be1fc43f98923109a013c09185531ae60c1406b84110a69080610084d2841b156c6148923096a072a100c3b90ab6068c18c815303171dcc25482f704e9025e0378071001e025c0c582b1056d062e016852306a63cb40c580098e160bbc8d985690972044c106864b0012473c01e83f7081e18bc245418b9e5a08cc44a803513c5025e0378071001e062c158870b0a920d541ce855904020f841b982c70aee330c3f9851f1fbe253c04b88d306e221e2100c201058f044c14542018aa615241ce8ae90c7e15a425c8113216a30e4100418b83160ade4f18bcf10b621342e482ab13650a162ac8081112e26dc8198954831700b44f189b303162252136c38d0ab60eb4620923d0f6234cc3b181330af906be1dc855b0851055e1cd855b20a640a42bb80f19aee0222037c06f143501e62a9804701a23fa2037c06f00e201e4078838f0ad20ee40338faa81e301bc03880790772077c07885490ad212e40898285035e06945628a3b131a29ec092824b07321d8c426871b03e207cc6a4907905920b1c00f85ad02ad06be2ad8943031315dc03387f081e301c41dc81e5074a154c2a485690972044c0278545060a06241ab8523029e03c410084fd04d906262b485531286414c508849b01be402203cc00f13c201bc00780710a9227641d684b9022601e40d78c410f621d8c145835712a20fa432e828d0c420622145c9dd0a3223c20d7c1af18810a161578220835f15243da87ad1db901e6089804f0a9249740d78079112909b606b925b094101e64ee89b3095a01e2119c54b12a101be0378a9d00de0714546422d83d625b20edca8f010101ce090802080df003c038806f152201cc4f141518ab61ebc3da8d330f5a081c2ee80df124609d2039c549071e156c1d68c41183e1ebc2548d331a5e081c06f910d1e6901be038806f00e503c608483a50aa640b40a78201018a035c06a832680e7003c03889d903b608b408481510a4605f40788073150d03c625d80f0845b0ee42ad85490102250c49180df040e1dcc4308bce835f0e940d741e99096214c699872b040a0f648db41db801e01c44ec802d0a92054c45581798c520e641d9415389620c62078c405011a248c23680f301e2054a07dc54b1331022e4a8855903d101c6523802f805e003c0bc8071055a01c4155808b00e20e7411080fb03b6086612481be83b7464c52740fb8442464c4ba816d149d022e03882ab0ab215241ce822101f615e43f887f31a5e3f444dc816d0492251a038c0710cb60ac40bf808b0ab6076c45a8a2b04c644c4256869b17c629620edc17f12e9022e15889ad0ab2223c4a39031226212b434d8be3137901c610c808b03b629840388a2a83b728ac2ad8a61004e22d2054c1db011a04e418881d880e30ef41cd855b0a9218a46ab8367063a212c8db80a91a6604e4038421f8ab60d1487a421986ae26b44e18559004e) (ReplayFast.packedGroup 6 0x174326850d044e015434586c30d9a447c30f4153829e0b6400d80130296144c0b581230a920a9c0a9843882d746cc1a58213056e1afc17f862f0dda1bbc1b6860f0cda46b20a9c90d11be01f4496414f8296004c01882c682970b6400d803100260a9c0a58559024615240a785770fe621343f88d3305b2006c1de8acf241a1aa40b0830d03a20e3c1c38ab307ae16b4497809f83be15dc3f88d33077a1d7c567907d241a185c2ec86ab09ce1f5478c809f0f49052e09180130a920b6400d82a70062052c080814f05e203fa0a7cc0311d9052e2a4814b012224ca0a5c3cf197623b2091c01305b2006c09185170a32052c0a781530ab60ebc1c78245143604040898a7c82a7145c01882d9003615240b5838f02a5053e0a581230a32145c289801305b2006c1c781830ab606a41d782451326261c0a78996830700c428b854905b2006c0a9816b8a260a2c4e9814f13c1054e1d885590676348455b83d10d321ebc2d686171a5e0e0c3f1414b8246052c009856f087d053e309834b056e3b2a091c14f0ab6048c1d785490bba2fec3e187f3109a0e1c55985ad0ba61d7c0a8c5d90d1e20f2091c14f0ab615242bb87f30fe234cc5fd81df02960b6400d83bd0ebe2b3c906907d0d5205840b180df02463cac8fe912f02a229ea091c6a905b20c344268763146a260c09190c104c241e20a8c3c5047a0cca0a7c14b0062061a0a5c01305b20a9c00d41238bb221346a4868f012f21341cd90791a921e842d686170595012e32992028027025c2ad816b0026012c09183af029d012e009804b02d6025c16c801b02020bc40a58937122205445ba414b85b2006c04b804b002640b402881528027012c0b58f2b029604e404b902d074a079416c801b030615240c581bb00262a0a0ddc09702d6012c7958139030615240c5814b205a0e940f282d9003606ec009c3c5059a0d2c729880f05920964009823d1bf6408c13541bb8a9206ec1ba8a8083771fc43f98d33109a172451c84091469062e2b781bb151e2fea0c1c04b02d6025c16c801b0202060c5418ab51a661ebc6908a9083070b6400d804b012e0404028818282d7012c04b818b02d6286c816803101aa0b6400d83c106aa0e940f28031059a394c4078aef0592090412c86a9185a40846fd416b8316012c7f980970ab640b42a982d9003609ec8d9815310ee24442a48263073212a425681251276213490189230dfa1bec32b82e10c421a6c308803721e5054e1de85490ab6054c0b585790fe621342e4890c82a715242ad855302a617720c5c18b14361e5c04b418b80963fcc04b855b05b2006c08081830a922a0c1da8167156a2fec0c58aca830715240c18085146d054e2b490530fe214d406f84050822054a0c1c3b502ce2fec565816b896208320a9d1fd009e0c6a04bc03113c6025c01889b30b922154088c7b7231a276204bc11100963fcc018809711ce01144324097809600c42a4809702a6286a04bc5491fe640b42a9803105b2006c080816b111a26c4258809682d715640138894812f2df431f85692406013c170830523fa4064009404b80620b6400d8097009605ac2a488f51222238c49b83af247a01f40c1893082d7012c04b811112c206a454841118062278a025c0970062012c2a4811111e20f3c10c82d90ab205ac48583af161615f41038367011105ae31483fb05e607c449a41118096025c01882d9003605ac088421991ba2af446b416b810a0714485404b812e012c10c816a84470ebc5858408843315241de8787043208b44c742198a921e1c0d48a8c82d700c40258549046626ca025c16b012e012c04281c512cd012e16c801b0352012c51d83c5059a0d2c8f685c883070f141668bd882d700c404b816b10a608520b5c55900620b6400d87ad0305025e04b893f012e2664521803113c607d42a482d900362a0c55a876d0ec633f415288d0812f00c404b816b11e215641ce8223121e235c8c982191211088e16c801b00621724013884b109a34cc0df920d054a21b20b5c097121a0b6400d8031010a044646988e721e21564432805305de23ba04bc111012e0ef42a487c31435044604b811105b2006c1aa839d02d60b3411181bf2232213434d854912d60e6c37d41898a920e6c0c4416b8a9225ac51b8167156a2b2c8ae876d0cbe34b2088c097010b156c2e4808505a1025e1ce80310a9205ac04b82cf136a25140888374859f1524119409782d600c416c801b0ab2088c04b89b284470e7435282fe82d700c42a48223046626d40b589b08467172442987ad0465088e01889b30ab2025c0188549044604e421991b712a1088e2b486a50ab20b6400d83c106aa0e7401891dd06020dec16782231aa6248c8df828b0c7e1d7c029882e812f46cc01882d90036152432b92030516025a0e8c1d1126906ee1d7855b02ce091419d81bb0716145c520417da326261a025c55b02fa06a4025898682fb29ec0be816722ba2fec31f9203128508ce1ba89e0830708cc4ec89b312a215dc1c5842102920a2c0c1889485e30ebc1da892a85df03e449142ed8aa6284424d429992460a649014291835a3dc2121c291047a090a170c56906590b26166833f006e0bf215bc2130d4a1a8c4078f0f0c5e193430f414987620522143d2130fe5042628b810883e315bc54785170762053a0e5c37b06da)))) (q (q (q (ReplayFast.packedGroup 6 0x12c42a5821a80d708a44ae806b21ba084400783930152156405e8a3b14aa40d481883bb0ec212a42568d2f004a2a1a05ec5590a960ec4210841f1456109c59184b90f5e269469784ad004a28fa054c95d0422003c1c9806b21ba077404d88b5115a231c1dd8c410496020c3d8871b11860afc1e3906880d725740358211001e02a40998a1b078615b40af8161189202f451b82c11fa2379c90a885a817b156481a903120660d743b084ad0a2634bc7e88a7d017a2a0a099c00f0726152c52a8a3b0ab20eec125903506161d8415f82c11a5e29ec3828181078e0d447e340a98422003c4ae81dd013622d446780a9115901ae4ae854b071a286c2ab8133001e01ac1d8842101e228ac51b8b2303020f1c1a887af159a269461e820b1a5e04e4256851301fa2b740eb8a3f0d5205ec2c4406b8266003c4ae838d03ba026c45a83b1115a3104125806b0f5e1e840c083c7207a0d443c88360826725740088133084228c4078912b146d04ce04d8011117a03c489588c281e33f44693827e817b184c17240a9989201ae461826908390116108800e8023152405e80a900220b640098357008a0024007802f00d6155c16c80130aee1fec3db8c4106f23cb44a6406b8a2a144c03589d913ba0eb42ae8d4f0c26073a05ec0a900220b64022800f005e02f4158806b93c60854314864307760e6403540bd85b2011400480bd0a2a02a4008800f005e004c44a89dd006a278c0bf8be32396254205ec0131e5a0b6402280090aae15dc3f88d2f073a02a40088013001e00bc1428fd10e160de41a6894a8153004416c8045001e26ca008c0131e5a1524008408d91962f8c468401181e20b64022802f0012155c054813302a600440ed898c80230b6402280090a2a00bc1dc8557002606941cd814b1a92172434d80bd00260d5c5488a8723a2023400841538aae0e640a2c2f30c56027a099c0a901e20b64022802f001204cc1dc8557028a44cc0a98d33247a26320a2c1db118d04ce26981af06f2221205ecc411abe04ca054c0a903ea2572054c0f105b20114004802f01520ac40be81532326230a054c2d9008a00240a285150a2603c40098357005e0e741dc8557002605f40a980bd152a02a4468414581e20b64022802f07720024269902902e6051415883791105051616c80450012155c2bb87f3005e0ee48148173028a03c607882d9008a00bc1dc801306ae00242ab816b030e14540c5838f0a2606942b78a3f02d225ac0c180fa831703c40b58a3a830f03c40b582d9008a00bc1dc801306ae00242ab85770b1e1fcc3f882cd12ce0704124416b83ea25aa078c2d9008a03c40044169947622b4132896a82a709c4899414b9096214c699872b029504ce2a483af0ab648f4099864082970814099cd330265051642685c9150504468c98a7a808b0114796801282030e2c62e40f1a32628da075c40504e5018e2a58265075e018a03ec2650a960ebc2ad876f159a1ebc3d88d330ec615f4103826f009a04a405980ad028a03ac3a18750808b084403e89b300fa25ac0b5855b00fa01142a482d9002606942b7839b02220f341d780f10a2605a407d86a906ae052c51f8515148204048d98a37228e1bec37e869b0c42054c377411182220a9c455416b80fa05ac0e28a4283071aa40a5416b80fa04440b4c04500fa22b2088c2a5147503c61d7839b0ab615dc92980f12051022615388c680fb022403e804504220aa444a408980fa01141088215112a2154152811080fb022403e80450552221a0a9c60f0c16072c32691ac811301f40228549110e0a944c683af03d6266203ec04501120a9c00983570a920aa403e414b811a0f4c0f48fee81f7383c7ec81d521ad01f646383af247a01f407d88c2811315240a582d900260d5c1cb81a502a6355c42588531a661cac044415395220ebc91e807d01f62a0a0a5c045054a156c46883bd03ea355c02982d11186212c46584a9232634bc01288ce8247194c25c80df1e6a286a022c0450a92048c4b5814b05b2004c0d2855b0736290c25885790fe21fcc699876301134834044907c829709941538a3a82470114091814b054e156c0a7414b8ab6052c0a7c0271331052e009835704f6196c4c6805b16ea261c07d87ae80cb2dd403287ae8247011409182a70a9233f43b187611a66156c81884b10296286c87b81bf1505052e10f80448247152467e87610ec6156c818826500260d5c09183491435048e69990f714f603ee16683f2808b08444d9821101f60a9c091804512a9048e2a48cfd0ed2215407d82a70422085207dc21101f62542080c6bf064903ee21089d881ab483400c907c819315ec2bb84b101f501766a48555128900462b780110e1d004e00982d900360a84018c01305b2006c2b7829f00622b8c8d38b52806300c4009822101aa015600982d900360a8c00982d900360a7c2b7870f22aa15bc16c801b00260a7c387803100ba015426b8169033a31a202ec01305b2006c14f803100aa155c28b80c9076241da02ac01304420b6400d82a10027052c02a8031024623c400982d900360a9c2b78a8f1436243406a83c5059a0d2c903918c80ab004c16c801b054e052c289815300aa250c080814f0246196c13d890d125a016e8c6840121a21eba02ad02d0aa60e948d98613098a07fc176840d08d611cc1f7848500b6) (ReplayFast.packedGroup 6 0x40d489887630d361fcc5f185590af212b44ee40858a920d6444a808511a21c2c0598523022e155434d82bd0119045e2ad884b10a634cc69787ad025902ce04288bd0722152450d88d10ab60d6405988cb011a025e08e869b0d52025a042c55b0a92014c2e488cb1096214c3d6857701d20212048c35d043a40c2041c9510106278a042c2971435020e2ac835c803f001415880051fe6020c0428005021615240488a1f0c5217240c48179003e0c72048c99902f20a944ba408580d600444e48091010a29da048c01100d602444e48a7514ee1724056c0e91095024600282b1012102762ad82870aed025e19886fa812300147f9809d0ab6025c0488523000a0d642a4895d0aee0574648409d812e0e44048800500d60a94562821513562684141899e812f024400285490022025c1cc82a5158a01c40bc89810322299a04bc00500d6004410a884b1a5e0a940af4091800a0ac404180910722156c2a485770fe621342e486fb0dfa2a7434f809e8123020c2ad8549002215dc3f9884d0b9229da041c00500d6156410a884b1a5e278c7f682a5137d01ee1de905309c63f6203cc55b004e0c6413140638ab2018a02dc38b1882317402bc0e90f5d0016002805b14750016002806b00ae016c2ac8079118e01ec2a48579095a01f60898a86800b286c002805b00f200440358057118e01ec2ac89d90aa615bc2a481110af215dc1a884b9095a144c5438343045603a44258aa70d360f4c03e86a923ae295203ec61306a20f4c86a825b21e61af203dc8c70cb615643f887f31a6634bc4ec81df034641f490690d72002037c070863f0bb2186c2a487a709ce442c50d407980f2016c2ac8027152101e6035805b0ab2015c449801111760e4446482d100a6172431484a9118a212c179818d1a6634bc0564065838a28ca02dc06b00b601944d9855b071e21140e4808280cb016c02b88ac80b7019403c807b075e0084315838b16ea1ebc555855b004e34bc4228add155a016c0a8407b80ca2dd43d78d330afa0274048407980ae152403283af071607ac03e88d080cb019403580790ab2009c03689e3095a044c4ee407980f20194035856f1436097c256854913ba14a4078855d190e274c354869b038501e6035813880cb015c03d406387621daa02bc00521760db457a814703f6034425d8feb07be162403c400580d6001402b806313b2037c00881170a96077400883bd20fa1db46998763109a42e45358a3b2442476437e4063931a015e04b806300ca099402b8898812f01942ad800501be0ebc1038d332479019603589b300d6015c03183b10a961d24445405780c6001402b855b01be0ebc103838d075e44a202bc05700d626ca02bc00500d6037c031806500ae017602e87b1188226fa02bc3b1071a077403885590496310456680570f5e1ec43238d2f0f221e8456e828106261a44095809680bb1d8c691884d071a152c0ee9215076205cc02e415f939a2f3c038406581f20012031c00501be00440bd855b075e081c69987af066a0e241ea4005800a28ec035800502be156425c80650a9627640318cfd20661d843b18d331a5e0494056c0ad1435018e0318005118d057e0028a3b00ca0014031815f0ab6231c1ae8a9082bf0194002806b00c6276c878889280cb2564002c065000a01ac2108265136500160ba806500c600141c6854b00fb0ebc62e83d50f5e34cc69780670afa2b742b484e3119d0016031806502ea004400288a9115e156c1c68237075e152c56683d5028604f43d787b101aa07ba002c1a5002201f41d7855b071a152c62e8acd07aa00140af407d8ab60e3403e88be82eb018c03dc06b111501960bd855b02ea00440328965071221140e440658a9205ec03d855b07160ebc61e8b750f5e34cc2be8d2f15ba01940be407b82f605d4008807b12de259469881c880f705d40bd854916ea1ebc699857d1a5e0e2c1d7855b183e30f461384a9095a265403d8adc82fb138c50d417b80d625420bac063110d01ee271807a82e70b7c1f140b38a2a0512052c55b0a9615dc04080a4803f007c09e80d5109502963f88d33241a1fcc3b1854b014a09bc059812901ab34cc06a416b871208da0b4c27b0391057e3d787b1028604f469987630afa081c00c828c82a729a40c68a6c80c7018c50740e99a6634bc056cac12419018e0a9815f00c627aa041c0111461018e4ae817302d6020c002c063071a152c1d7855b18821c7c3d78acd03e634cc6978143027a02b42be82070e0a138c07480051d29020e0b58169075e48f426583af0ab634cc697857d0e0e1c14271863f1e6a297a031c1df0106018a0b4c27b071a196c1d7855b02160694913923d0e0a34cc2be820709c605a2031c27f00c61eba0b9c95d0a960694154826d00e105ae1d7855b081505a6697804d03be1c1c38285d902d61e840b481f7058a1d720b5c24d049e1a0a0b4c1df03ee1e84161817482bf27ac50f815302be05a41c6854b075e156c0858b750f5e1ec45668d330ec6050c09e857d040e07cc11b801882d30044518838d0ab606940088a7700fb08dc03e415f92d6054c4cc825516e9054e035801102a6132c4a881dd071a27242ac83b113660aa44df8c4104961ebc3d88acd0f4234bc3c682db0e0e0d8c0dc408b93c6022c4df415380d60c0a09cc011139104ce8ac800e8153)) (q (ReplayFast.packedGroup 6 0x188402d81a10dfa436c535405b8a921e1c1ca81990dfa01bc546402180120004001801b004225f42a487871fe6023c1c78a6a80430e542a48787011e26644cb8643179a02048ae84ab0a2605840b389931626261a000c0030036000400c80210006006c46d8ff300b62482010c003072a026a000c0010006236c0108ff31241000600183950002026e46f808f897615247f980470c421bf442690db024a2a32000c0030216000449f405794ea22dc3b08d2f20062a72017c8f115862722014c3bb0aae31042ae840b05121ec435586af09b62c5482086450051002600489a6805703ec4424029909a1d8c8608d49015a41e2004c00900ae00ac0148071005e25d41328a55055a00140ac891b02821c2c62c40298056015c2a4855b00120ee455280e509a60c643b984ad10c21c1c31f809b0036056406c8a1b01fe00a4073870b18b2313c0da808e81b32a943b687630a9208fc46f8029206a24cc156890c813715242698319095a144c0028221055a026a056c0ab0b5a0a3a04dc029232603947ec86a9154a1db4426898d14f62a1c6a4861306a20732015c8b500ae152400488870056006c43988bd09722b0c45b8341119d00ae44381a5000a08848c988c306a20ab4463802b0136436c55980ad11961a6c8fc40578012196c02b83bd01b21524061891b0f86497450d8a2b022602342568a5881b3002402b83bd0aa607942ad8aa50ee62184383863f0186036450d8549063212a42b480c72472080207fd2031271039e18f8a8681b303947ec86a9154a1dcc4308fd10a9200a4269823f1266144c08482d71259015e00480c3077a497402b88cf077a152407f8099822630a202bc0050a921f0c43940098012278c02b80090a9200d44df408587622b2203dc3891645015e44a800980ae00bc004807b010a004c552877310c21db48c9801107462a0c014824901b205b44cc408591a201ee02b802f119a004412e8009005e004c2ad8fed0c86216c430915d0ee605840b8907d01ce152404081c50406144c4638225110d015e03d8a6100f6015c0428221143612c42ad85490af21fcc3b18099010e156c03883bd0a922b2452a83a10aa612c42bc87f1107618fc1f580df0ad20a5c80c804f060a04b204cc00500e222dc1ae8904810b015c258807b00e2156c2a483950ef215e431387f101d2027a03dc54900ae0c6425484d3154a1dcc43090010c8a191c0728fd91a621db442683b90ab601ec13a8085004a2a72042c517127d01ee048800504421aac53b83950299015e45a88bd00ae1524468855b07723fb44308773040e2f3404084a90a26037c1108005119e0264614405780022342015c3950a92015a000c5490f0e0e541dc855b03be3fb43218179179a020442d885d10c234bc8ae8b790956138c27084dd109a05c40b7807b0c4e188c33187a90df6039c23b87a50d3a080c39b87410e461efc3ea808507ca179413e871b00020b7c16e802a829b1bec37e869f1a5609da010c55b0006042c1d689290a9207ac010820f0c42011c46d414792aa252c1d58c26828b155c4868027127d04e62a4833d0abe0dd209bc0271475003600680048187349400240bf82420662053c221000900c6018886a801b04dc0a380bf014e0034061413785d645a41b983a703f204dc0fe40a78ada05340a380bf1bfa029a096c0d703fd04ae0ca834f008639d2094cd251155047607c8ad681f70cf41d680a28177000c05c800f017603ec863892081f7000c05c800f01760064062c1c5125102ee15080108173012400190c7016f24cc0d9863f00062c5446f4019803202dc05c854900aa1e1c4e440b9826602de1ca80190a92145c2ab85770fe6213437e8621008e152400c8ac3016e1e1c4a840b7a18e152400c85170aae15dc3fd87b7158602d61b5898c80330ac400c404d83ba216c69782088033000c009804d1242016c15480030026013446d854b1242063c1578018809b000c499805b009901ce2a485570289016e1d88072809b013402d816900bb000c478405b8006152402682af00ba246c02d890c80bb000c469805d11cd029658a88d8809b0aa4157804d0006022c47e83bb0722155c1ea87af1a5e10ec383408b8006246a026c003121603c419b4019802601c402d8906800700141558a0f01160ebc052838d0ab6152c048810b161615f4103804d159a0f5409487b10ec6083c101828d0006006204dc3af0a96145455f80b502ad015e62e80570461022e04d89d9014a026c00282a1055e07b404540b387261fcc69e87fa815b0e6c07d40a5800a0abc00282ab000a34944c681c51331010e8ac8042812f0e8405b409184ba001202ac1a500a9006e16c801a80130b64004402f85b200ba046c56104c5021605d80030171020e2e480ad0149001600289ea803f009c53b4005800a00441ac80830742021400f870b1fb632547128c810a920e644ff82e30df62814868884a803f007c0428005010615641d083590a92009c03c855303f635cc06284ad03fa2a540a385290646162406b8a1b03b2464c0c28a82810b01ac4d3401f803e228a041c01f000a01ac00880850106156c0468091206a40c43b084ad1a662a94898869b17c60a9c52c4091811a15241cc870b06b201e42568993012e4742046c55b029e40d41ae903301221d8407482971539020e2a489510106) (ReplayFast.packedGroup 6 0x96006800900020094085822100d900960068009000200ac012402f804201bc00282ad001a155c01080010012003c4ba8a55076203c49138a4f0fc606041a886a900860cba006c001005e0554010800d0012003c2a48a5507120cf4031851708360a4a017c001001a01ba010c0010ab200840178049218e016c0048001001e010401a822100ce1fcc3b188b7010d019e00480a10af1016e0008067009300bc004804900b62982024c02f0012010401085590002003c02481b30c7e0e541ed8a54809322cc38e887e806b0024000800f158625d2017c00102aa012415c8001004205542ac8009001e145c2a48a550762064a014c517014500862ac80010012008401790c7005201c401a822080e301ac482891f06ba236201ac0210012010401780290ab2000401a84b10af21fc46978fd100de3124527406f8012246a033d0c70012226a017c02100ce00ba036c06b120a2364210891680cf00d402dc009008200040078a55007b1564042403580122982017c0210012000401588b9038a22ca015c00f000606cc48b863f0149009600480a710d100860048001001a247c0aa8009000200340248869096201b448b40098056002401784b900020554010810b0776156400780350a2e14641108a1b007a077445b83930ec234bc0128a3f0256092c7e78a7c807b146402d403580560024017800102aa152425c856d00420eec2ac800f0aee1d7c3f9863f0ec62134684803d116e037c08180351436480c4c984ad02ed00d62a484d7072a1bf4310870b061d00be000800900560554010800f005e15242ac80c90a2e0ffc1dd80350af2266454a8a9d0952065c45b402f800200240158155001e1fc43f98d2f0ec62f3c45b899880570024010810b00560004007802f0a920e5402683ff06ea286c110807d017a016e0898992809b1fcc02687fa805f0024010810b00561564000800f005e032428b82b8805f1fc43f987fb1a5e1d8c3db8bcf116e0dac4c8402b801200ac01083ff07760004007802f0a920dd450d805b0c7e2ab443187b706d601f202dc4b90ada079c755841100ad00be00481a50002003c01785130a2e286c02d84b5034e46744918343080a1bdc32c85ef01fa06f202dc559128605ac13a402f8ab21774015c02b24ba00ba02bc03d0972154c0638305081e151406b84cf03a500be8a4802080571fc46978001001e00243fd87b706d600ba010c009034a0eec2ac8001001e008425c802b02aa431c2a48057119e221c45b87610ec634bc3f987070aee18fc8ce8c2880af0004004802b02aa431c0078ac3110d00ae00483bb0002003c02b802b036618fc556885b10c601363b187b7116e02d2015c057004200240d283bb0ab2000400782d90056286c0ac83ed009a31640868c2880572b0c28b802a80af008400481a507761564000800f0092015c50d80990099015e0008009001e15641dd80490a2e01364638549032500860048001001e00840aa90c7110e22dc3b08d2f179e2342010c0090776000400780210a9622dc55087611a5e00be5e78a9080430084000800907761564007802f036618fc55688630f6e02d2017c88502d62222010c5590002003c02488d102d6231a004c05b00ae00bc08580210ab200040078009009a088450d8113121a06dc49c404d8e160eec2ac82ad121a40cc02691310a26042418387048013015c00488de80b7015c017800911be152c11d40578042001401782ad0a9200d450f402f804200a600090c71145008600483bb0ab200040078021005e015c1c4823700f61ebc69787070c7e01b425685490776237c07f87490052286a02bc933005f008408583bb0ab200040078091000a08842a48035005e01ec64386ff0aba1ebc34e869f0d5e34bc1748706805f00240108549006a0004007810b000a08841ca809107761564548898d03ba015c2bc802f10b6217c6978763109a1e4c91090c1236e1bec37e871b015e02ac087813d0d3a1a7c128862d102e1ff4388864700ed00be2b687070e0a3f4431f86a914f600f427f802e80af0e541dd87f10fe634bc42687070e0a1bec37e86470c8a1aac34f82e6805f06043034021801200040078021016e002443980218036000c00282210002003c0788559072a08dc2a4856d0776234444388c3162a489c05983c703020d4431f86470c8a1c142bc8abf05aa00f457586ab0966232c20387dd073e168200dc003118d00260008155000200242a48035001a042c49f925d05650026000800d009221ca000c001137e008400080090006006c02b89c90a9215644a88075005e1d843b189e11a5e1fcc5e78577058e278a02bc9c91fe615241dd80bf13b10086000805d001100060048001097615241de808b0f8601c41ca8a5f024a1d8c4268fd50dfa04844ba40018012000c00d8001004212ec2ad85490f0e015c02d8a750ad2019c3f883fd0aed016e0f6800302b212ec2ad85490f0e06a41cd83b90ade22dc0a0876316760274092816703622a3c540834f18a5015e2a4878700ae04943b18fd5236e29dc321808103564572010c00300360084492801909760ee40ef8003127a04942b48067244248d4157890c80431524001893f02f2071448682ab12650006004800300360004010805b0a921e1c2ad89970ad2044c03389930fe210b202dc4cb0a920ee47f9804724ba))) (q (q (ReplayFast.packedGroup 6 0x6c0028003000224fc2ac801d127a12ec07c82ef1e6a24e431f8053162a00a200ec0050006006c085800f000200dc4788083038a00a200dc00f000a006c28c8003001a000400e884680370014001802c800b003c002801b004a008450d8027004208842ac8001007a1874153803a807b24340db865301fd009e0078005003600940108a1b0442152c2ac8001007e22dc3b187f30af212a4258812504ea47fc4f1402189ae145c013803d000215bc01082a7151d00f61518000804f1564021851709ae00042b7893f01520a7c54740258036003c0028001188e088401288730c3a0222012c873116e1da442a9079115a18a4468401b8ab20014007800d003600941108a1b004e044c0168519132500b600688de804f00340a7896a804b0034020401b801a221a002c005002a003c0128001000a0a8c00d80090002009c078826501522a0c89589e2804f152c004855700022a4401684b10af21fc4074802680370014000829f000a000400d81c505462342012c005001a00042a48887004a0034000803d05462662021c517121a24fc1ae88728083145c46f40378a2e02ea016c00914f6006c548802b876e1acc258899c804321cc210890c803b0bbc4c9400f801e042c000827b0ab200742a585770fe21fcc3b188b705ea03340a1813d01aa0084863805c8043000413d810b0a961fc43f9876305ea03340a1813d01aa22dc00180b901ba23b200ec001001e0a942ac800f0006152400e802b0aed005614f8000801f00042a4800f0ab215dc3f887f30ff634bc3b187b7002a008445b8fd1125a001490a8833053e29ea015c00d009a2372007c00d0a9200042ac85770fe61fec3b187b7002a22dc066800f07da485487a88330053243414f8932801f15242ac8577002a003c06e85490ab215dc3f9801500420e4c426800105e635242d6809f004f44ac4ec4025853e2632010c221001200342a585770fe61d8c45b80cd07da40cc486401d87120034031833d11a90056006895c801f000414f8004801b0034007802100aa000400a85170a3229d41778a70802b00347f9802100aa003c69281a10a9232ec0068ff3001e008402a8a6a801b0094010800f00aa27240008021002a15243c3800c802b003c0108055003a349400a80650ab2007a00ec015003a008402a800f002a15644e680271a4a26ba00ec549001e008402a87870442286c00e8a770ab21524258857900821fc200eca6f06b628ba00ac02100aa22f4007c001003a456400a8021001e15240d2833d0712018c14585170836007600a838900420cf4000801d0ab21a6431f811f002a1564010833d07121a6431f801d079a01540d280010ade1c3c01483c901ea082c85d8af5192a04bc1b68317053a067a014c021002a003c09c89e0803b003c00a838900420cf42a981e5000215641b586990f6218fc426801d005a08542b590cf020e480c2529025009e365200ec0210ab200541d8833d0052286a006c00d1435003e0078015805600041538014801b0794329800c802b00ac7f98559004200dc00a85171436088404b801d13c6009c4d9401d80563fcc01080150a2e088450d8037000214640d2801d053209d200ec5490ab212c4013857901d628fa00ac3950042152401b802b0ab200042bb82f30fe6213414f86fb0d3e1a7400a8a1b012e08542ac85770fe234bc69981df20fa483480090d701c2058c2ec8617082d005600a8001004200ac14f8559006e2bfc541802713cd00562a485590aee1fcc426800100560a7c021802b004200dc000839505e60d3c2a485590aee1fcc42686fb0fe234bc69983c120fa483480090d7003a3f2407180e102c6176430b82d3048600542c94043869e0e542a486fb0d3600841d080010782154c02a81a5042a3b7c4d187e11c4a2b9c365815a808315a42a9829704ae013c2088305052900de0158ff3004200dc28b8a1b0442025c2a488d1115a225408b85c8806f00ac7f98001072a23441798629053e22b2015c021005600dc01dc5171436069421c4037805600041518395000228ec01b915913b100de2a48001077a01cc0919052805700842ac802b021600dc28b8221026e2a4201bc559072a0bcc310802b0216008402a81a500022a440138a3b04420e9c12980db227a09e457f8a7b007600dc1e281308057008402088c7034a00042b7802b151d01061ca82f30c42011c1ca82f3119218a409440218186004c492802101860004020800f22b223c2020c02100020a9c06189328043030c01081c5127d00d600980c4804300840618d25000200d425884ad1276051414c8a1a806b008406185591a4a00d402089110a9201e447a8097028a286a020c021018615646928027121900d649b8027121500be10888ea804b08440004021800200840018025005e154c06881e5042212ec07c8ec911e62b8408a8266805f00bc01280210006004c0008549038a011c07c8621055224a44a0838907962b82017c0211fe6000c499402b85de250a012c021000602ec47880210aa6000c7f985491266033c1de890d020203a491e4021818621ca007c169000100362b4910b020a015a004c00500060882000c0090002003c010800d004a06940158a1b0082156401788b70ec61fcc0b28576805f00340048974805700940068034804b0024000802f004a431c110806b1235) (ReplayFast.packedGroup 6 0x1c1be837703360ca40024007806e004400480071fce013c0264009806e004400c84151c6616742ca8041045e0782002c0111f3a006c744836f06fa0bec01880051659000e01b8003005a002475c800b0dca0092005c04f000600b4004800b003200f402280610029002e00480010016000c00d804f005a010c01f80450026011c030854105361e8c24083c7001e374a00ac03907ee42242cc8022800700240018f9f1c36071c0208dd300320782005c0370016002400d8b191fce004a005c00900720fdc2cc8dd3009e00dc0058e61006a0052005c1e7002900260008dd9001213e47488e1b107e427c6e9804f0015005600d819c801b012400a800d003e31aa012c027009601440128c20804f345c685802718390146010804a809b004c005803907ee16642ca831509a9012e687801f183101265f38be500522fa2001cde90005002e0058002808f078c001404580fe000a021c563000501068698002807f1604001403d8aca000a01ac567000500be25b80028033153c0014013a17e000a008c525000500160028012801f1ae49184005803200d2000c011007a00c4546800f134e00140288001075e00f40088a7517b61ebc1bf8002800b003c4d3802f007a004454e803f075e01040028011007a0fd45204041802200f44cb403f802200f40188a8c807b000c01b80ca80772fbc0148bf6805700f401d802b0052302201ecce7180e0034677403b980a007c67440378a3a000a00acc71005631b2008c0010022088c0188a0e8023003c4d34001800600742938001006224ca000c0110552000c0008037001e001401d801511bd00ee00e80030a4a13242a78af501a230e2008c031005e004201bc00f11c900be00185650992158c3408675217e0464252401587f600ba007c00f000500060008015126e00dc19588f4806f005449b8001026a08d44714015806e0f3400a40378ac6000201ac01314020ce44fd40318472000a017c38d11ce024c90d402d8be2326a006c437001900ae218800c805310bc006402788560032012c42500190086211800c802b00540004019867a0cec4fc4013875223f2008c2b5000a0aea004c46f0012003600980110e1a0032009ca8700320ec400880130041006600c89dc8043264c1c680ec80330cac0084013826a0042006c5630021002e2a78a24801300641b28a17173d001600184c10012002c001801d0042001415080130b860032009c5250a3a0fdc2b180070f461b94365832f09fe2124034400b8006008400280d3003a0abc15085650eea153c0128a990976049c07990bf0eea170c2b186e50a9e15948c2804f03c6002c70b80130a8a009c24f851d0b3e08ba013c4f324cd009625d811b08be00cc6d780948043007401080030a3a0072010c0f70ada12ec06984a1094a049c02f84531c65007e21e8a12803b29fc001401b8a4e000a00cc365003210c420c8c16803330442128cf8802b1c3449b400f8ace130407b879d0a9e003c0d984a1153217c42a34013965a2abc5948291162100060008a9e80230004549400f8a9e03ba006c0d3217d00262a78b98800b2e44001ca1d0003000410880050022000415180050026000c00a800d0012225405489e28013005400280110026000414f8003001e15240048893139e00ac4ed400d802a0014008801300020a7c0068003001e15240048557129a21e41c78146802b0014008801300020a7c007800923262a0c0e28110801f0004002801104a60a7c1d1856f0e1e2d4c5aa833e800b005400282a700010016007800100362aa400780150032001453a401b8002005400780050006006c00c811d1396249c0d48a6c802b003c00a90c700360e6c00e8015001e00140d9863f029229aa00ac0051392007c00a800500020a7c53b801b0736152c007810b000a000413d818906ce04fc09d90c101aa212c2e48a30803f156400a801b0a96003c0018005000224a447583bd07360a7c0a585c9120d0056002801d002a27340e289c4803b001400780030039005600d854b001e000c002800103520ef43c38a6d05de250c060400f8002003c8ac8021004a156400a81b7003e0f3401380290162003c0028001005a012c4e3402d804215640128015206212a481a8763003e0f340138029024a02c200ac015000a28c2014c0250ab200a4010854b002a003c00287870a2e40cc0164029804e00144924025802a003c000865b000a003413d8965005202340124029800a0034014897f1102003c00084ad0ca6480c4bd4029800a0034007802711b615240008787004b45644a44015802a007e013800f000a156400d8025003e00a40188005000228bc8199035036e456425c85170ec2054c4e2401f8036009c00f402580360e6c2a58027000a08840108025005e145c3a381490ba60bcc3f986170d5e1aac42682471a9100be1328005005e0002018c265084200b609989ae805324842108906804f003c00082a7001e196c0048091000a0a24012c00514d5008600288bc803f001401888bb03520114448400f800a00042ac801b117a003c00f829f1461007601a892080370014006897c801f22f453580a914ed001600280010552006c00e88b70ec61fcc007854b000a000c00080210ab215e425482ef024a2aa41454021916e145c1c9854b000615bc54e861d06ce2a3c86389e0803b)) (q (ReplayFast.packedGroup 2 0x4370804280030014008800100060034003801b12010006000805f00b20112000c01b00220024000919a801300640028488800f00ac0d6803b17e50016017801b000200dc50d8011000a010c37086cb0006005c00384e91946329400f8bf10066308c022400798be31940108c60800b004401b801b107e) (ReplayFast.packedGroup 1 0xe802f00021b943738011006e000c65b8cc70052007c65082171801000e01780010dca1b9c0088cb7198e00846544001805e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28273 : (runProg 6 (evenMask 217) (s28273,get4 s28273 0) p28273).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1.H1 := by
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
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
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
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
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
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
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4285 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4287 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5934 := (m.poolC false [53] [12, 60] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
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
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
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
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h20 h24 h42 h62 h63 h64 h80 h84 h88 h102 h103 h106 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u127 := (R u63 Z3211 63)
  have u17 := (R (R (R (R Z4285 u20 20) u42 42) u84 84) u106 106)
  have u81 := (R (R (R (R Z4286 u20 20) u42 42) u84 84) u106 106)
  have u33 := (R (R (R (R Z4287 u20 20) u42 42) u84 84) u106 106)
  have u97 := (R (R (R (R Z4288 u20 20) u42 42) u84 84) u106 106)
  have u101 := (R u109 (R u103 (R u102 Z1899 102) 103) 109)
  have good : Claims4 f s28273 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3769,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z722,(R (R Z5352 u20 20) u84 84),Z722,Z722⟩,⟨(R Z1789 u33 33),(R (R (R Z6792 u16 16) u64 64) u80 80),(R Z1789 u33 33),(R Z1789 u33 33)⟩,(R (R Z2650 u20 20) u60 60)⟩,⟨⟨(R Z166 u20 20),Z4755,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R Z1169 u24 24),(R (R Z5687 u42 42) u106 106),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u102 Z1967 102),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u102 Z1967 102),(R u102 Z1967 102)⟩,(R u88 Z2881 88)⟩,⟨⟨Z343,(R (R (R (R Z4945 u20 20) u42 42) u84 84) u106 106),Z343,Z343⟩,⟨Z1357,Z6200,Z1357,Z1357⟩,⟨Z2231,(R Z7753 u64 64),Z2231,Z2231⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨Z544,Z5123,Z544,Z544⟩,⟨(R u93 Z1497 93),Z6500,(R u93 Z1497 93),(R u93 Z1497 93)⟩,Z2467,Z3496⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3818,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z927,(R (R Z5403 u20 20) u84 84),Z927,Z927⟩,⟨Z1823,(R Z6873 u64 64),Z1823,Z1823⟩,Z2734⟩,⟨⟨(R u65 Z221 65),(R (R Z4789 u20 20) u84 84),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u88 Z1230 88),Z5934,(R u88 Z1230 88),(R u88 Z1230 88)⟩,⟨(R u103 (R Z2025 u101 101) 103),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u103 (R Z2025 u101 101) 103),(R u103 (R Z2025 u101 101) 103)⟩,(R (R Z2970 u42 42) u60 60)⟩,⟨⟨Z392,Z4980,Z392,Z392⟩,⟨Z1395,Z6268,Z1395,Z1395⟩,Z2277,Z3326⟩,⟨⟨Z563,(R (R Z5196 u20 20) u84 84),Z563,Z563⟩,⟨(R u93 Z1529 93),Z6572,(R u93 Z1529 93),(R u93 Z1529 93)⟩,(R u113 (R (R Z2521 u81 81) u97 97) 113),Z3589⟩⟩,⟨⟨⟨Z87,Z3855,Z87,Z87⟩,⟨(R (R Z983 u81 81) u84 84),(R (R Z5488 u42 42) u106 106),(R (R Z983 u81 81) u84 84),(R (R Z983 u81 81) u84 84)⟩,⟨Z1843,(R (R Z7072 u16 16) u80 80),Z1843,Z1843⟩,(R u63 Z2789 63)⟩,⟨⟨(R u102 Z277 102),Z4839,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨(R u29 Z1255 29),Z6008,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u103 Z2065 103),(R (R Z7472 u16 16) u80 80),(R u103 Z2065 103),(R u103 Z2065 103)⟩,(R Z3051 u127 127)⟩,⟨⟨Z471,Z5043,Z471,Z471⟩,⟨(R (R Z1437 u20 20) u60 60),(R (R Z6328 u16 16) u80 80),(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,(R u109 Z2321 109),Z3380⟩,⟨⟨Z595,Z5229,Z595,Z595⟩,⟨(R u93 Z1581 93),Z6644,(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u113 Z2553 113),Z3637⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3885,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1105,(R (R Z5568 u42 42) u106 106),Z1105,Z1105⟩,⟨Z1860,(R (R Z7299 u16 16) u80 80),Z1860,Z1860⟩,Z2846⟩,⟨⟨Z302,Z4915,Z302,Z302⟩,⟨Z1321,(R (R Z6110 u16 16) u80 80),Z1321,Z1321⟩,⟨Z2198,(R Z7596 u64 64),Z2198,Z2198⟩,(R u124 Z3095 124)⟩,⟨⟨Z512,(R (R Z5084 u20 20) u84 84),Z512,Z512⟩,⟨(R u29 Z1473 29),Z6376,(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u63 (R u45 Z2398 45) 63),Z3451⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z5292 u42 42) u106 106),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R Z1655 u80 80),(R Z6763 u64 64),(R Z1655 u80 80),(R Z1655 u80 80)⟩,(R u49 Z2590 49),Z3703⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3787,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z767,(R (R Z5358 u20 20) u84 84),Z767,Z767⟩,⟨(R u103 Z1798 103),Z6833,(R u103 Z1798 103),(R u103 Z1798 103)⟩,(R (R Z2654 u20 20) u60 60)⟩,⟨⟨Z178,Z4764,Z178,Z178⟩,⟨(R Z1173 u24 24),Z5711,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u102 (R Z1972 u101 101) 102),(R (R Z7421 u16 16) u80 80),(R u102 (R Z1972 u101 101) 102),(R u102 (R Z1972 u101 101) 102)⟩,(R u88 Z2886 88)⟩,⟨⟨Z347,Z4954,Z347,Z347⟩,⟨Z1362,Z6216,Z1362,Z1362⟩,⟨Z2237,Z7770,Z2237,Z2237⟩,(R u63 (R Z3237 u61 61) 63)⟩,⟨⟨Z548,Z5132,Z548,Z548⟩,⟨(R u29 Z1501 29),Z6516,(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R Z2483 u80 80),Z3505⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3825,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z933 u81 81) u84 84),Z5419,(R (R Z933 u81 81) u84 84),(R (R Z933 u81 81) u84 84)⟩,⟨Z1827,(R (R Z6932 u16 16) u80 80),Z1827,Z1827⟩,(R u62 Z2749 62)⟩,⟨⟨Z247,Z4800,Z247,Z247⟩,⟨(R u88 Z1237 88),Z5960,(R u88 Z1237 88),(R u88 Z1237 88)⟩,⟨Z2030,(R (R (R Z7460 u16 16) u64 64) u80 80),Z2030,Z2030⟩,Z2999⟩,⟨⟨(R u1 Z408 1),Z4987,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1407,(R (R Z6298 u16 16) u80 80),Z1407,Z1407⟩,(R u124 Z2288 124),Z3335⟩,⟨⟨Z568,(R (R Z5202 u20 20) u84 84),Z568,Z568⟩,⟨Z1553,Z6588,Z1553,Z1553⟩,(R u49 Z2525 49),Z3595⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3868,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z988 u81 81),Z5515,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1848,(R (R Z7076 u16 16) u80 80),Z1848,Z1848⟩,(R Z2810 u39 39)⟩,⟨⟨Z284,Z4855,Z284,Z284⟩,⟨(R u29 Z1267 29),Z6024,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u102 Z2071 102),(R (R Z7481 u16 16) u80 80),(R u102 Z2071 102),(R u102 Z2071 102)⟩,(R u124 Z3083 124)⟩,⟨⟨Z488,Z5060,Z488,Z488⟩,⟨Z1442,(R (R Z6336 u16 16) u80 80),Z1442,Z1442⟩,(R u62 (R u45 Z2332 45) 62),Z3393⟩,⟨⟨Z605,(R (R Z5240 u42 42) u106 106),Z605,Z605⟩,⟨(R u93 Z1593 93),Z6660,(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u113 Z2557 113),Z3644⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4737,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1117 u24 24),Z5598,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1864,(R (R (R Z7306 u16 16) u64 64) u80 80),Z1864,Z1864⟩,(R (R Z2865 u24 24) u64 64)⟩,⟨⟨Z317,Z4923,Z317,Z317⟩,⟨Z1335,Z6136,Z1335,Z1335⟩,⟨Z2209,Z7691,Z2209,Z2209⟩,(R u124 Z3099 124)⟩,⟨⟨Z519,Z5092,Z519,Z519⟩,⟨(R u93 Z1484 93),Z6396,(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u109 (R u103 Z2419 103) 109),Z3458⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5317 u20 20) u84 84),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R (R Z1735 u33 33) u38 38),Z6773,(R (R Z1735 u33 33) u38 38),(R (R Z1735 u33 33) u38 38)⟩,(R u113 Z2603 113),Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3797,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z774 u80 80),(R (R Z5367 u20 20) u84 84),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u103 Z1809 103),Z6842,(R u103 Z1809 103),(R u103 Z1809 103)⟩,(R u124 Z2668 124)⟩,⟨⟨Z189,Z4771,Z189,Z189⟩,⟨(R u88 Z1180 88),(R (R Z5734 u42 42) u106 106),(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨(R u103 Z2008 103),(R (R Z7437 u16 16) u80 80),(R u103 Z2008 103),(R u103 Z2008 103)⟩,(R u49 Z2908 49)⟩,⟨⟨Z360,Z4962,Z360,Z360⟩,⟨Z1370,(R (R Z6234 u16 16) u80 80),Z1370,Z1370⟩,⟨Z2241,(R Z7790 u64 64),Z2241,Z2241⟩,Z3317⟩,⟨⟨Z555,Z5144,Z555,Z555⟩,⟨(R u29 Z1505 29),Z6540,(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u49 Z2499 49),Z3536⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3830,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z954,(R (R Z5436 u42 42) u106 106),Z954,Z954⟩,⟨Z1831,(R (R Z6940 u16 16) u80 80),Z1831,Z1831⟩,Z2764⟩,⟨⟨Z261,Z4814,Z261,Z261⟩,⟨(R u88 Z1247 88),(R (R Z5972 u16 16) u80 80),(R u88 Z1247 88),(R u88 Z1247 88)⟩,⟨Z2050,(R (R Z7464 u16 16) u80 80),Z2050,Z2050⟩,(R u63 Z3017 63)⟩,⟨⟨(R u65 Z440 65),Z4998,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1411,(R (R Z6312 u16 16) u80 80),Z1411,Z1411⟩,(R u45 Z2305 45),Z3352⟩,⟨⟨Z575,Z5210,Z575,Z575⟩,⟨(R u63 (R u29 Z1557 29) 63),Z6604,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,(R u49 Z2529 49),Z3615⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3877,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u29 Z1057 29),Z5526,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1852,(R (R Z7173 u16 16) u80 80),Z1852,Z1852⟩,Z2820⟩,⟨⟨(R u102 Z288 102),(R (R Z4885 u42 42) u106 106),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R u93 Z1287 93),Z6052,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2122 109),(R (R Z7486 u16 16) u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u124 Z3087 124)⟩,⟨⟨Z499,(R (R Z5066 u42 42) u106 106),Z499,Z499⟩,⟨(R u124 Z1449 124),(R (R Z6344 u16 16) u80 80),(R u124 Z1449 124),(R u124 Z1449 124)⟩,(R u109 Z2359 109),Z3412⟩,⟨⟨(R Z612 u80 80),Z5248,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R (R Z1628 u24 24) u64 64),Z6680,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,(R u49 Z2576 49),Z3651⟩⟩,⟨⟨⟨Z146,Z4741,Z146,Z146⟩,⟨(R u88 Z1132 88),(R (R Z5610 u42 42) u106 106),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1868,Z7371,Z1868,Z1868⟩,(R u88 Z2873 88)⟩,⟨⟨(R u103 Z330 103),(R (R Z4930 u42 42) u106 106),(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1345,Z6160,Z1345,Z1345⟩,⟨Z2219,(R Z7711 u64 64),Z2219,Z2219⟩,(R u124 Z3103 124)⟩,⟨⟨Z530,Z5102,Z530,Z530⟩,⟨(R u93 Z1488 93),Z6420,(R u93 Z1488 93),(R u93 Z1488 93)⟩,Z2440,Z3464⟩,⟨⟨(R Z694 u16 16),(R (R Z5329 u20 20) u84 84),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u102 Z1751 102),(R (R Z6784 u16 16) u80 80),(R u102 Z1751 102),(R u102 Z1751 102)⟩,(R u113 Z2613 113),Z3758⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3811,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z906 u17 17) u20 20),(R (R Z5378 u20 20) u84 84),(R (R Z906 u17 17) u20 20),(R (R Z906 u17 17) u20 20)⟩,⟨Z1819,(R Z6855 u64 64),Z1819,Z1819⟩,(R u49 Z2688 49)⟩,⟨⟨(R Z193 u84 84),(R (R Z4784 u20 20) u84 84),(R Z193 u84 84),(R Z193 u84 84)⟩,⟨(R u88 Z1184 88),Z5779,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨(R u103 Z2013 103),(R (R Z7445 u16 16) u80 80),(R u103 Z2013 103),(R u103 Z2013 103)⟩,Z2942⟩,⟨⟨(R u88 Z382 88),Z4969,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1383,Z6252,Z1383,Z1383⟩,⟨Z2260,(R Z7816 u64 64),Z2260,Z2260⟩,Z3321⟩,⟨⟨Z559,(R (R Z5174 u42 42) u106 106),Z559,Z559⟩,⟨(R u62 (R u29 Z1509 29) 62),Z6556,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,(R u113 Z2508 113),Z3575⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3848,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z960 u17 17) u20 20),Z5448,(R (R Z960 u17 17) u20 20),(R (R Z960 u17 17) u20 20)⟩,⟨Z1835,Z7009,Z1835,Z1835⟩,(R u102 Z2776 102)⟩,⟨⟨(R Z271 u38 38),Z4822,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R u88 Z1251 88),Z5992,(R u88 Z1251 88),(R u88 Z1251 88)⟩,⟨(R u103 (R u102 Z2059 102) 103),(R (R Z7468 u16 16) u80 80),(R u103 (R u102 Z2059 102) 103),(R u103 (R u102 Z2059 102) 103)⟩,(R u124 Z3029 124)⟩,⟨⟨Z459,(R (R Z5014 u42 42) u106 106),Z459,Z459⟩,⟨Z1416,(R (R Z6320 u16 16) u80 80),Z1416,Z1416⟩,(R u109 Z2316 109),Z3372⟩,⟨⟨Z585,Z5223,Z585,Z585⟩,⟨(R u29 Z1567 29),Z6624,(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u113 Z2549 113),Z3620⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3881,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u93 Z1082 93),(R (R Z5544 u42 42) u106 106),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1856,(R (R (R Z7201 u16 16) u64 64) u80 80),Z1856,Z1856⟩,(R Z2835 u127 127)⟩,⟨⟨(R u102 Z292 102),Z4907,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1307,Z6074,Z1307,Z1307⟩,⟨Z2191,(R Z7530 u64 64),Z2191,Z2191⟩,(R u124 Z3091 124)⟩,⟨⟨(R Z508 u106 106),(R (R Z5077 u20 20) u84 84),(R Z508 u106 106),(R Z508 u106 106)⟩,⟨(R u124 Z1458 124),Z6360,(R u124 Z1458 124),(R u124 Z1458 124)⟩,(R u63 (R u45 Z2385 45) 63),Z3424⟩,⟨⟨(R Z616 u80 80),(R (R Z5261 u42 42) u106 106),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R Z6700 u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,(R u49 Z2586 49),Z3668⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4751,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1146,Z5639,Z1146,Z1146⟩,⟨(R u102 Z1961 102),(R (R Z7402 u16 16) u80 80),(R u102 Z1961 102),(R u102 Z1961 102)⟩,Z2877⟩,⟨⟨(R u103 Z336 103),(R (R Z4939 u20 20) u84 84),(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1353,Z6180,Z1353,Z1353⟩,⟨Z2224,Z7735,Z2224,Z2224⟩,(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩,⟨⟨Z539,Z5111,Z539,Z539⟩,⟨(R u93 Z1492 93),Z6440,(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R (R Z2459 u16 16) u64 64),Z3489⟩,⟨⟨(R Z718 u80 80),(R (R Z5340 u20 20) u84 84),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1765,(R (R Z6788 u16 16) u80 80),Z1765,Z1765⟩,(R u113 Z2617 113),Z3763⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3771,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z746 u16 16),(R (R Z5353 u20 20) u84 84),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R (R Z1791 u33 33) u39 39),(R Z6805 u64 64),(R (R Z1791 u33 33) u39 39),(R (R Z1791 u33 33) u39 39)⟩,(R Z2651 u20 20)⟩,⟨⟨(R Z167 u20 20),Z4756,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R Z1170 u24 24),(R (R Z5689 u42 42) u106 106),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u102 Z1968 102),(R (R Z7414 u16 16) u80 80),(R u102 Z1968 102),(R u102 Z1968 102)⟩,(R u88 Z2882 88)⟩,⟨⟨(R u103 Z344 103),(R (R Z4948 u20 20) u84 84),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1358,Z6204,Z1358,Z1358⟩,⟨Z2232,(R Z7758 u64 64),Z2232,Z2232⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨Z545,Z5127,Z545,Z545⟩,⟨(R u93 Z1498 93),Z6504,(R u93 Z1498 93),(R u93 Z1498 93)⟩,Z2475,Z3498⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3820,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z929,(R (R Z5404 u20 20) u84 84),Z929,Z929⟩,⟨Z1824,(R Z6877 u64 64),Z1824,Z1824⟩,(R u62 Z2736 62)⟩,⟨⟨(R u65 Z226 65),(R (R (R (R Z4792 u20 20) u42 42) u84 84) u106 106),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u88 Z1231 88),Z5938,(R u88 Z1231 88),(R u88 Z1231 88)⟩,⟨(R u103 (R Z2026 u101 101) 103),(R (R Z7453 u16 16) u80 80),(R u103 (R Z2026 u101 101) 103),(R u103 (R Z2026 u101 101) 103)⟩,(R u124 Z2976 124)⟩,⟨⟨(R u88 Z395 88),Z4981,(R u88 Z395 88),(R u88 Z395 88)⟩,⟨Z1400,Z6272,Z1400,Z1400⟩,(R u124 Z2278 124),Z3327⟩,⟨⟨Z564,(R (R Z5197 u20 20) u84 84),Z564,Z564⟩,⟨(R u93 Z1531 93),Z6576,(R u93 Z1531 93),(R u93 Z1531 93)⟩,Z2522,Z3591⟩⟩,⟨⟨⟨Z88,Z3857,Z88,Z88⟩,⟨(R (R Z984 u81 81) u84 84),(R (R Z5490 u42 42) u106 106),(R (R Z984 u81 81) u84 84),(R (R Z984 u81 81) u84 84)⟩,⟨Z1845,(R (R Z7073 u16 16) u80 80),Z1845,Z1845⟩,(R u63 Z2796 63)⟩,⟨⟨Z281,(R (R Z4842 u42 42) u106 106),Z281,Z281⟩,⟨(R u29 Z1260 29),Z6012,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u103 Z2066 103),(R (R (R Z7473 u16 16) u64 64) u80 80),(R u103 Z2066 103),(R u103 Z2066 103)⟩,(R u124 Z3079 124)⟩,⟨⟨Z476,(R (R Z5057 u20 20) u84 84),Z476,Z476⟩,⟨(R (R Z1438 u20 20) u60 60),(R (R Z6330 u16 16) u80 80),(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,(R u109 Z2323 109),Z3382⟩,⟨⟨Z599,Z5231,Z599,Z599⟩,⟨(R u93 Z1582 93),Z6648,(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u113 Z2554 113),Z3639⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3886,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1113,Z5573,Z1113,Z1113⟩,⟨Z1861,(R (R Z7300 u16 16) u80 80),Z1861,Z1861⟩,Z2852⟩,⟨⟨Z305,Z4917,Z305,Z305⟩,⟨Z1322,(R (R Z6112 u16 16) u80 80),Z1322,Z1322⟩,⟨Z2199,(R Z7611 u64 64),Z2199,Z2199⟩,(R u124 Z3096 124)⟩,⟨⟨Z513,Z5088,Z513,Z513⟩,⟨(R u29 Z1474 29),Z6384,(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R u109 Z2409 109),Z3452⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R (R Z5294 u42 42) u106 106),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨Z1712,(R (R Z6764 u16 16) u80 80),Z1712,Z1712⟩,(R u49 Z2591 49),Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3793,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z771 u80 80),(R (R Z5359 u20 20) u84 84),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1799,(R Z6838 u64 64),Z1799,Z1799⟩,(R u124 Z2659 124)⟩,⟨⟨Z182,(R (R Z4768 u20 20) u84 84),Z182,Z182⟩,⟨(R u88 Z1175 88),Z5713,(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨(R u102 (R Z1973 u101 101) 102),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u102 (R Z1973 u101 101) 102),(R u102 (R Z1973 u101 101) 102)⟩,Z2887⟩,⟨⟨Z353,Z4955,Z353,Z353⟩,⟨Z1365,Z6224,Z1365,Z1365⟩,⟨Z2238,(R Z7775 u64 64),Z2238,Z2238⟩,(R u124 Z3308 124)⟩,⟨⟨Z550,Z5138,Z550,Z550⟩,⟨(R u29 Z1502 29),Z6520,(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R Z2485 u80 80),Z3506⟩⟩,⟨⟨⟨Z61,Z3826,Z61,Z61⟩,⟨(R Z934 u81 81),(R (R Z5424 u42 42) u106 106),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1828,(R (R Z6933 u16 16) u80 80),Z1828,Z1828⟩,(R u62 Z2752 62)⟩,⟨⟨Z249,Z4802,Z249,Z249⟩,⟨(R u88 Z1241 88),Z5964,(R u88 Z1241 88),(R u88 Z1241 88)⟩,⟨Z2047,(R (R Z7461 u16 16) u80 80),Z2047,Z2047⟩,(R u63 Z3011 63)⟩,⟨⟨(R u1 Z414 1),Z4991,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1408,(R (R Z6300 u16 16) u80 80),Z1408,Z1408⟩,(R Z2290 u106 106),Z3337⟩,⟨⟨Z569,(R (R Z5204 u20 20) u84 84),Z569,Z569⟩,⟨(R u29 Z1554 29),Z6592,(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u49 Z2526 49),Z3596⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3873,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u29 Z1044 29),Z5517,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1849,(R (R Z7078 u16 16) u80 80),Z1849,Z1849⟩,(R u103 Z2816 103)⟩,⟨⟨Z285,(R (R Z4861 u42 42) u106 106),Z285,Z285⟩,⟨(R Z1278 u17 17),(R Z6028 u64 64),(R Z1278 u17 17),(R Z1278 u17 17)⟩,⟨(R u102 Z2072 102),(R (R (R Z7482 u16 16) u64 64) u80 80),(R u102 Z2072 102),(R u102 Z2072 102)⟩,(R u124 Z3084 124)⟩,⟨⟨Z491,Z5061,Z491,Z491⟩,⟨(R u124 Z1443 124),(R (R Z6340 u16 16) u80 80),(R u124 Z1443 124),(R u124 Z1443 124)⟩,(R u45 Z2333 45),Z3395⟩,⟨⟨Z606,Z5241,Z606,Z606⟩,⟨(R Z1604 u127 127),Z6664,(R Z1604 u127 127),(R Z1604 u127 127)⟩,(R u113 Z2558 113),Z3645⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4738,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1119 u24 24),(R (R Z5601 u42 42) u106 106),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1865,Z7354,Z1865,Z1865⟩,(R u88 Z2870 88)⟩,⟨⟨(R Z323 u39 39),Z4924,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1336,Z6144,Z1336,Z1336⟩,⟨Z2212,(R Z7696 u64 64),Z2212,Z2212⟩,(R u124 Z3100 124)⟩,⟨⟨Z522,(R (R Z5095 u42 42) u106 106),Z522,Z522⟩,⟨(R u93 Z1485 93),Z6408,(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u109 Z2421 109),Z3460⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R (R (R Z5320 u20 20) u42 42) u84 84) u106 106),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R Z1736 u33 33) u42 42),(R Z6778 u64 64),(R (R Z1736 u33 33) u42 42),(R (R Z1736 u33 33) u42 42)⟩,(R u113 Z2604 113),Z3735⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3799,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z776,(R (R (R (R Z5375 u20 20) u42 42) u84 84) u106 106),Z776,Z776⟩,⟨(R u103 Z1810 103),(R Z6847 u64 64),(R u103 Z1810 103),(R u103 Z1810 103)⟩,(R u124 Z2671 124)⟩,⟨⟨(R Z190 u84 84),Z4773,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u88 Z1181 88),(R (R Z5769 u42 42) u106 106),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R u103 Z2009 103),(R (R Z7442 u16 16) u80 80),(R u103 Z2009 103),(R u103 Z2009 103)⟩,(R u113 Z2921 113)⟩,⟨⟨Z366,Z4966,Z366,Z366⟩,⟨Z1375,(R (R Z6236 u16 16) u80 80),Z1375,Z1375⟩,⟨Z2242,Z7798,Z2242,Z2242⟩,Z3318⟩,⟨⟨Z556,(R (R Z5150 u42 42) u106 106),Z556,Z556⟩,⟨(R u29 Z1506 29),Z6544,(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u49 (R (R Z2505 u17 17) u33 33) 49),Z3540⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3843,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z955,Z5439,Z955,Z955⟩,⟨Z1832,(R (R Z6941 u16 16) u80 80),Z1832,Z1832⟩,(R u102 Z2770 102)⟩,⟨⟨Z264,Z4815,Z264,Z264⟩,⟨(R u88 (R Z1248 u84 84) 88),Z5976,(R u88 (R Z1248 u84 84) 88),(R u88 (R Z1248 u84 84) 88)⟩,⟨(R (R Z2053 u38 38) u39 39),(R (R Z7465 u16 16) u80 80),(R (R Z2053 u38 38) u39 39),(R (R Z2053 u38 38) u39 39)⟩,(R u63 Z3018 63)⟩,⟨⟨(R u65 Z441 65),(R (R Z5005 u42 42) u106 106),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1412,(R (R Z6314 u16 16) u80 80),Z1412,Z1412⟩,(R (R u45 Z2312 45) u61 61),Z3355⟩,⟨⟨Z579,(R (R Z5215 u42 42) u106 106),Z579,Z579⟩,⟨(R u29 Z1564 29),Z6608,(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u49 Z2530 49),Z3617⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3878,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u93 Z1070 93),Z5528,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1853,(R (R Z7191 u16 16) u80 80),Z1853,Z1853⟩,(R u103 Z2823 103)⟩,⟨⟨(R u102 Z289 102),Z4904,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u93 Z1292 93),Z6060,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2128 109),(R (R (R Z7487 u16 16) u64 64) u80 80),(R u109 Z2128 109),(R u109 Z2128 109)⟩,(R u124 Z3088 124)⟩,⟨⟨Z502,Z5067,Z502,Z502⟩,⟨Z1451,(R (R (R Z6346 u16 16) u64 64) u80 80),Z1451,Z1451⟩,(R u109 (R u102 Z2364 102) 109),Z3417⟩,⟨⟨(R Z613 u80 80),(R (R Z5251 u42 42) u106 106),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z6688 u64 64),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,(R u49 Z2577 49),Z3656⟩⟩,⟨⟨⟨Z148,(R (R Z4744 u42 42) u106 106),Z148,Z148⟩,⟨(R u88 Z1133 88),Z5611,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1869,(R Z7376 u64 64),Z1869,Z1869⟩,Z2874⟩,⟨⟨(R u103 Z333 103),Z4931,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1347,Z6164,Z1347,Z1347⟩,⟨Z2220,(R Z7717 u64 64),Z2220,Z2220⟩,(R u124 Z3104 124)⟩,⟨⟨Z531,Z5103,Z531,Z531⟩,⟨(R u93 Z1489 93),Z6424,(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R Z2456 u64 64),Z3465⟩,⟨⟨(R Z695 u16 16),(R (R Z5330 u20 20) u84 84),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1754,(R (R Z6785 u16 16) u80 80),Z1754,Z1754⟩,(R u113 Z2614 113),Z3759⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3813,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z907 u17 17) u20 20),(R (R (R (R Z5397 u20 20) u42 42) u84 84) u106 106),(R (R Z907 u17 17) u20 20),(R (R Z907 u17 17) u20 20)⟩,⟨Z1820,Z6857,Z1820,Z1820⟩,(R u49 Z2693 49)⟩,⟨⟨Z194,(R (R Z4785 u20 20) u84 84),Z194,Z194⟩,⟨Z1193,(R (R Z5838 u42 42) u106 106),Z1193,Z1193⟩,⟨(R u103 Z2021 103),(R (R Z7446 u16 16) u80 80),(R u103 Z2021 103),(R u103 Z2021 103)⟩,Z2946⟩,⟨⟨(R u88 Z385 88),(R (R Z4972 u42 42) u106 106),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1388,Z6256,Z1388,Z1388⟩,⟨(R (R Z2266 u42 42) u60 60),(R Z7817 u64 64),(R (R Z2266 u42 42) u60 60),(R (R Z2266 u42 42) u60 60)⟩,Z3323⟩,⟨⟨Z560,Z5179,Z560,Z560⟩,⟨(R u62 (R u29 Z1510 29) 62),Z6560,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,(R u113 Z2511 113),Z3581⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3850,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z962 u17 17),(R (R Z5457 u42 42) u106 106),(R Z962 u17 17),(R Z962 u17 17)⟩,⟨Z1836,(R (R Z7053 u16 16) u80 80),Z1836,Z1836⟩,(R u102 Z2779 102)⟩,⟨⟨(R Z273 u38 38),Z4827,(R Z273 u38 38),(R Z273 u38 38)⟩,⟨(R u88 (R Z1252 u84 84) 88),Z5996,(R u88 (R Z1252 u84 84) 88),(R u88 (R Z1252 u84 84) 88)⟩,⟨(R u103 (R u102 Z2060 102) 103),(R (R Z7469 u16 16) u80 80),(R u103 (R u102 Z2060 102) 103),(R u103 (R u102 Z2060 102) 103)⟩,(R u124 Z3033 124)⟩,⟨⟨Z460,Z5017,Z460,Z460⟩,⟨Z1419,(R (R Z6322 u16 16) u80 80),Z1419,Z1419⟩,(R u109 Z2317 109),Z3373⟩,⟨⟨(R Z588 u16 16),Z5224,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u63 (R u29 Z1568 29) 63),Z6632,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,(R u113 Z2550 113),Z3632⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3882,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u93 Z1083 93),Z5545,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1857,(R Z7277 u64 64),Z1857,Z1857⟩,Z2840⟩,⟨⟨(R u102 Z293 102),Z4908,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1315,Z6076,Z1315,Z1315⟩,⟨Z2192,(R Z7538 u64 64),Z2192,Z2192⟩,(R u124 Z3092 124)⟩,⟨⟨(R Z509 u106 106),(R (R Z5078 u20 20) u84 84),(R Z509 u106 106),(R Z509 u106 106)⟩,⟨(R Z1460 u84 84),Z6364,(R Z1460 u84 84),(R Z1460 u84 84)⟩,(R u45 Z2386 45),Z3427⟩,⟨⟨(R Z617 u80 80),Z5264,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u88 Z1637 88),(R Z6708 u64 64),(R u88 Z1637 88),(R u88 Z1637 88)⟩,(R u49 Z2587 49),Z3670⟩⟩,⟨⟨⟨Z163,(R (R Z4752 u20 20) u84 84),Z163,Z163⟩,⟨Z1148,(R (R Z5656 u42 42) u106 106),Z1148,Z1148⟩,⟨(R u102 Z1962 102),(R (R Z7403 u16 16) u80 80),(R u102 Z1962 102),(R u102 Z1962 102)⟩,Z2878⟩,⟨⟨Z340,(R (R Z4940 u20 20) u84 84),Z340,Z340⟩,⟨Z1354,Z6184,Z1354,Z1354⟩,⟨Z2225,(R Z7740 u64 64),Z2225,Z2225⟩,(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩,⟨⟨Z541,Z5117,Z541,Z541⟩,⟨(R u93 Z1493 93),Z6444,(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R (R Z2460 u16 16) u64 64),Z3491⟩,⟨⟨(R Z719 u80 80),(R (R Z5341 u20 20) u84 84),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R (R Z1786 u33 33) u39 39),(R (R Z6789 u16 16) u80 80),(R (R Z1786 u33 33) u39 39),(R (R Z1786 u33 33) u39 39)⟩,Z2626,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3773,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R Z747 u16 16),(R (R (R (R Z5356 u20 20) u42 42) u84 84) u106 106),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u103 Z1796 103),Z6829,(R u103 Z1796 103),(R u103 Z1796 103)⟩,(R (R Z2652 u20 20) u60 60)⟩,⟨⟨Z172,Z4757,Z172,Z172⟩,⟨(R Z1171 u24 24),Z5694,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R u102 Z1969 102),(R (R Z7415 u16 16) u80 80),(R u102 Z1969 102),(R u102 Z1969 102)⟩,(R u88 Z2884 88)⟩,⟨⟨(R u103 Z345 103),Z4952,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1359,Z6208,Z1359,Z1359⟩,⟨Z2235,(R Z7762 u64 64),Z2235,Z2235⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨Z546,Z5128,Z546,Z546⟩,⟨(R u93 Z1499 93),Z6508,(R u93 Z1499 93),(R u93 Z1499 93)⟩,Z2478,Z3500⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3822,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z930 u81 81) u84 84),(R (R Z5408 u20 20) u84 84),(R (R Z930 u81 81) u84 84),(R (R Z930 u81 81) u84 84)⟩,⟨Z1825,(R Z6882 u64 64),Z1825,Z1825⟩,(R u62 Z2743 62)⟩,⟨⟨(R u65 Z232 65),(R (R Z4793 u20 20) u84 84),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u88 Z1235 88),Z5946,(R u88 Z1235 88),(R u88 Z1235 88)⟩,⟨(R u103 (R Z2027 u101 101) 103),(R (R Z7455 u16 16) u80 80),(R u103 (R Z2027 u101 101) 103),(R u103 (R Z2027 u101 101) 103)⟩,(R u124 Z2987 124)⟩,⟨⟨(R u88 Z398 88),(R (R Z4984 u42 42) u106 106),(R u88 Z398 88),(R u88 Z398 88)⟩,⟨Z1403,Z6276,Z1403,Z1403⟩,(R u124 Z2285 124),Z3328⟩,⟨⟨Z565,(R (R Z5198 u20 20) u84 84),Z565,Z565⟩,⟨(R u93 Z1532 93),Z6580,(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u49 Z2523 49),Z3593⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3861,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R Z985 u81 81) u84 84),Z5495,(R (R Z985 u81 81) u84 84),(R (R Z985 u81 81) u84 84)⟩,⟨Z1846,(R (R Z7074 u16 16) u80 80),Z1846,Z1846⟩,(R u63 Z2802 63)⟩,⟨⟨(R u102 Z282 102),Z4849,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R u29 Z1261 29),Z6016,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u102 Z2068 102),(R (R Z7477 u16 16) u80 80),(R u102 Z2068 102),(R u102 Z2068 102)⟩,(R u124 Z3080 124)⟩,⟨⟨(R Z483 u42 42),Z5058,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨(R (R Z1439 u20 20) u60 60),(R (R Z6332 u16 16) u80 80),(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,(R u109 (R Z2328 u101 101) 109),Z3385⟩,⟨⟨Z600,Z5236,Z600,Z600⟩,⟨(R u93 Z1590 93),(R Z6652 u64 64),(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u113 Z2555 113),Z3641⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4734,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1114,Z5587,Z1114,Z1114⟩,⟨Z1862,(R (R Z7301 u16 16) u80 80),Z1862,Z1862⟩,(R (R Z2862 u24 24) u64 64)⟩,⟨⟨Z308,(R (R Z4921 u20 20) u84 84),Z308,Z308⟩,⟨Z1323,Z6128,Z1323,Z1323⟩,⟨Z2203,(R Z7617 u64 64),Z2203,Z2203⟩,(R u124 Z3097 124)⟩,⟨⟨Z515,Z5089,Z515,Z515⟩,⟨(R u29 Z1477 29),Z6388,(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u109 (R u103 Z2410 103) 109),Z3455⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5299,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R (R (R Z1733 u33 33) u38 38) u42 42),Z6769,(R (R (R Z1733 u33 33) u38 38) u42 42),(R (R (R Z1733 u33 33) u38 38) u42 42)⟩,Z2600,Z3726⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3794,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z772 u80 80),(R (R Z5363 u20 20) u84 84),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1800,Z6839,Z1800,Z1800⟩,(R u124 Z2662 124)⟩,⟨⟨Z185,Z4769,Z185,Z185⟩,⟨(R u88 Z1177 88),(R (R Z5732 u42 42) u106 106),(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨(R u102 (R Z1974 u101 101) 102),(R (R Z7435 u16 16) u80 80),(R u102 (R Z1974 u101 101) 102),(R u102 (R Z1974 u101 101) 102)⟩,Z2893⟩,⟨⟨Z354,(R (R Z4959 u42 42) u106 106),Z354,Z354⟩,⟨Z1368,Z6228,Z1368,Z1368⟩,⟨Z2239,(R Z7781 u64 64),Z2239,Z2239⟩,(R u124 Z3309 124)⟩,⟨⟨Z551,(R (R Z5141 u42 42) u106 106),Z551,Z551⟩,⟨(R u29 Z1503 29),Z6524,(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u49 Z2490 49),Z3528⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3827,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z936,Z5425,Z936,Z936⟩,⟨Z1829,(R (R Z6938 u16 16) u80 80),Z1829,Z1829⟩,(R Z2757 u38 38)⟩,⟨⟨Z255,(R (R Z4806 u42 42) u106 106),Z255,Z255⟩,⟨(R u88 Z1242 88),Z5968,(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨Z2048,(R (R Z7462 u16 16) u80 80),Z2048,Z2048⟩,(R u63 Z3012 63)⟩,⟨⟨Z429,(R (R Z4995 u42 42) u106 106),Z429,Z429⟩,⟨Z1409,(R (R Z6306 u16 16) u80 80),Z1409,Z1409⟩,(R u45 Z2297 45),Z3339⟩,⟨⟨Z573,Z5208,Z573,Z573⟩,⟨(R u29 Z1555 29),Z6596,(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u49 Z2527 49),Z3613⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3874,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u29 Z1050 29),Z5521,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1850,(R (R Z7080 u16 16) u80 80),Z1850,Z1850⟩,Z2817⟩,⟨⟨(R u102 Z286 102),Z4862,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R u93 Z1281 93),Z6036,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R (R Z2107 u33 33) u42 42),(R (R Z7484 u16 16) u80 80),(R (R Z2107 u33 33) u42 42),(R (R Z2107 u33 33) u42 42)⟩,(R u124 Z3085 124)⟩,⟨⟨Z496,Z5062,Z496,Z496⟩,⟨Z1445,(R (R Z6341 u16 16) u80 80),Z1445,Z1445⟩,(R u62 (R u45 Z2339 45) 62),Z3399⟩,⟨⟨Z607,Z5243,Z607,Z607⟩,⟨Z1606,Z6668,Z1606,Z1606⟩,Z2574,Z3647⟩⟩,⟨⟨⟨Z139,Z4739,Z139,Z139⟩,⟨(R u88 Z1122 88),Z5602,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1866,Z7356,Z1866,Z1866⟩,Z2871⟩,⟨⟨Z328,Z4926,Z328,Z328⟩,⟨Z1341,Z6148,Z1341,Z1341⟩,⟨Z2217,(R Z7704 u64 64),Z2217,Z2217⟩,(R u124 Z3101 124)⟩,⟨⟨Z524,Z5096,Z524,Z524⟩,⟨(R u93 Z1486 93),Z6412,(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u109 (R u103 Z2423 103) 109),Z3462⟩,⟨⟨Z671,(R (R Z5321 u20 20) u84 84),Z671,Z671⟩,⟨(R (R (R Z1737 u33 33) u38 38) u42 42),(R (R Z6780 u16 16) u80 80),(R (R (R Z1737 u33 33) u38 38) u42 42),(R (R (R Z1737 u33 33) u38 38) u42 42)⟩,(R u113 Z2605 113),Z3739⟩⟩⟩,⟨⟨⟨⟨Z35,Z3800,Z35,Z35⟩,⟨Z883,(R (R Z5376 u20 20) u84 84),Z883,Z883⟩,⟨(R Z1815 u97 97),Z6848,(R Z1815 u97 97),(R Z1815 u97 97)⟩,(R Z2677 u84 84)⟩,⟨⟨(R Z191 u84 84),(R (R Z4777 u42 42) u106 106),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u88 Z1182 88),(R (R Z5770 u42 42) u106 106),(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨(R u103 Z2010 103),(R (R (R Z7443 u16 16) u64 64) u80 80),(R u103 Z2010 103),(R u103 Z2010 103)⟩,(R u113 Z2933 113)⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z4967,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1376,Z6240,Z1376,Z1376⟩,⟨Z2247,(R Z7802 u64 64),Z2247,Z2247⟩,Z3319⟩,⟨⟨Z557,Z5153,Z557,Z557⟩,⟨(R u62 (R u29 Z1507 29) 62),Z6548,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,(R u113 Z2506 113),Z3559⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3845,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z957 u17 17) u20 20),Z5443,(R (R Z957 u17 17) u20 20),(R (R Z957 u17 17) u20 20)⟩,⟨Z1833,(R (R Z6944 u16 16) u80 80),Z1833,Z1833⟩,(R u102 Z2772 102)⟩,⟨⟨(R Z269 u38 38),(R (R Z4819 u42 42) u106 106),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u88 (R Z1249 u84 84) 88),Z5980,(R u88 (R Z1249 u84 84) 88),(R u88 (R Z1249 u84 84) 88)⟩,⟨(R u103 (R u102 Z2057 102) 103),(R (R Z7466 u16 16) u80 80),(R u103 (R u102 Z2057 102) 103),(R u103 (R u102 Z2057 102) 103)⟩,(R Z3023 u60 60)⟩,⟨⟨(R u65 Z447 65),Z5006,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1413,(R (R Z6316 u16 16) u80 80),Z1413,Z1413⟩,(R u109 Z2313 109),Z3357⟩,⟨⟨Z580,Z5216,Z580,Z580⟩,⟨(R u29 Z1565 29),Z6616,(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u49 Z2531 49),Z3618⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3879,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u93 Z1076 93),(R (R Z5535 u42 42) u106 106),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1854,(R (R Z7195 u16 16) u80 80),Z1854,Z1854⟩,(R u103 Z2829 103)⟩,⟨⟨Z290,(R (R Z4905 u20 20) u84 84),Z290,Z290⟩,⟨(R u93 Z1293 93),Z6064,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R (R Z2133 u97 97) u106 106),(R (R (R Z7488 u16 16) u64 64) u80 80),(R (R Z2133 u97 97) u106 106),(R (R Z2133 u97 97) u106 106)⟩,(R u124 Z3089 124)⟩,⟨⟨Z506,Z5069,Z506,Z506⟩,⟨(R u124 Z1452 124),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u124 Z1452 124),(R u124 Z1452 124)⟩,Z2382,Z3418⟩,⟨⟨(R Z614 u80 80),Z5254,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z6692,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,(R u49 Z2578 49),Z3663⟩⟩,⟨⟨⟨Z152,Z4745,Z152,Z152⟩,⟨(R u88 Z1134 88),(R (R Z5632 u42 42) u106 106),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1870,(R Z7382 u64 64),Z1870,Z1870⟩,(R u88 Z2875 88)⟩,⟨⟨Z334,Z4933,Z334,Z334⟩,⟨Z1348,Z6172,Z1348,Z1348⟩,⟨Z2222,(R Z7726 u64 64),Z2222,Z2222⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z536,(R (R Z5108 u42 42) u106 106),Z536,Z536⟩,⟨(R u93 Z1490 93),Z6428,(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R Z2457 u16 16),Z3467⟩,⟨⟨Z714,(R (R (R (R Z5333 u20 20) u42 42) u84 84) u106 106),Z714,Z714⟩,⟨(R u102 Z1757 102),(R (R Z6786 u16 16) u80 80),(R u102 Z1757 102),(R u102 Z1757 102)⟩,(R u113 Z2615 113),Z3761⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3814,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z908 u17 17),(R (R (R (R Z5398 u20 20) u42 42) u84 84) u106 106),(R Z908 u17 17),(R Z908 u17 17)⟩,⟨Z1821,(R Z6862 u64 64),Z1821,Z1821⟩,(R u113 Z2708 113)⟩,⟨⟨(R u1 Z195 1),(R (R Z4787 u20 20) u84 84),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1200,(R (R Z5839 u42 42) u106 106),Z1200,Z1200⟩,⟨(R u103 Z2022 103),(R (R Z7447 u16 16) u80 80),(R u103 Z2022 103),(R u103 Z2022 103)⟩,(R u62 Z2953 62)⟩,⟨⟨Z386,Z4973,Z386,Z386⟩,⟨Z1391,Z6260,Z1391,Z1391⟩,⟨(R u124 Z2274 124),(R Z7831 u64 64),(R u124 Z2274 124),(R u124 Z2274 124)⟩,Z3324⟩,⟨⟨Z561,(R (R Z5193 u20 20) u84 84),Z561,Z561⟩,⟨(R u93 Z1527 93),Z6564,(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u113 Z2512 113),Z3582⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3852,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z979,Z5458,Z979,Z979⟩,⟨Z1837,(R (R Z7069 u16 16) u80 80),Z1837,Z1837⟩,(R Z2782 u126 126)⟩,⟨⟨Z275,(R (R Z4831 u42 42) u106 106),Z275,Z275⟩,⟨(R u88 (R Z1253 u84 84) 88),Z6000,(R u88 (R Z1253 u84 84) 88),(R u88 (R Z1253 u84 84) 88)⟩,⟨(R u103 Z2062 103),(R (R Z7470 u16 16) u80 80),(R u103 Z2062 103),(R u103 Z2062 103)⟩,(R u124 Z3034 124)⟩,⟨⟨Z465,(R (R Z5036 u42 42) u106 106),Z465,Z465⟩,⟨Z1425,(R (R Z6324 u16 16) u80 80),Z1425,Z1425⟩,(R u109 Z2318 109),Z3375⟩,⟨⟨Z593,Z5225,Z593,Z593⟩,⟨(R u63 (R u29 Z1569 29) 63),Z6636,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,(R u113 Z2551 113),Z3633⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3883,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1095,Z5547,Z1095,Z1095⟩,⟨Z1858,(R (R Z7296 u16 16) u80 80),Z1858,Z1858⟩,Z2841⟩,⟨⟨Z294,Z4910,Z294,Z294⟩,⟨Z1316,(R Z6100 u64 64),Z1316,Z1316⟩,⟨Z2193,(R Z7551 u64 64),Z2193,Z2193⟩,(R u124 Z3093 124)⟩,⟨⟨(R Z510 u106 106),(R (R (R (R Z5081 u20 20) u42 42) u84 84) u106 106),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R u29 Z1468 29),Z6366,(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u63 (R u45 Z2394 45) 63),Z3430⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z5270 u42 42) u106 106),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u88 Z1641 88),(R (R Z6716 u16 16) u80 80),(R u88 Z1641 88),(R u88 Z1641 88)⟩,(R u49 Z2588 49),Z3690⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4753,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1160,(R (R Z5665 u42 42) u106 106),Z1160,Z1160⟩,⟨(R u102 Z1963 102),(R (R Z7404 u16 16) u80 80),(R u102 Z1963 102),(R u102 Z1963 102)⟩,(R u88 Z2879 88)⟩,⟨⟨(R u103 Z341 103),(R (R Z4941 u20 20) u84 84),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1355,Z6192,Z1355,Z1355⟩,⟨Z2229,Z7742,Z2229,Z2229⟩,(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩,⟨⟨Z542,(R (R Z5120 u42 42) u106 106),Z542,Z542⟩,⟨(R u93 Z1494 93),(R Z6448 u64 64),(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R (R Z2461 u16 16) u64 64),Z3493⟩,⟨⟨(R Z720 u80 80),(R (R Z5342 u20 20) u84 84),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R (R Z1787 u33 33) u39 39),(R (R Z6790 u16 16) u80 80),(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,Z2628,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3774,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z748 u16 16),(R (R Z5357 u20 20) u84 84),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u103 Z1797 103),Z6831,(R u103 Z1797 103),(R u103 Z1797 103)⟩,(R (R Z2653 u20 20) u60 60)⟩,⟨⟨Z176,(R (R Z4761 u42 42) u106 106),Z176,Z176⟩,⟨(R Z1172 u24 24),(R (R Z5710 u42 42) u106 106),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u102 (R Z1971 u101 101) 102),(R (R Z7416 u16 16) u80 80),(R u102 (R Z1971 u101 101) 102),(R u102 (R Z1971 u101 101) 102)⟩,(R u88 Z2885 88)⟩,⟨⟨(R u103 Z346 103),Z4953,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1360,Z6212,Z1360,Z1360⟩,⟨Z2236,(R Z7767 u64 64),Z2236,Z2236⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨Z547,(R (R Z5131 u42 42) u106 106),Z547,Z547⟩,⟨Z1500,Z6512,Z1500,Z1500⟩,Z2482,Z3503⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3823,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z932 u81 81) u84 84),Z5418,(R (R Z932 u81 81) u84 84),(R (R Z932 u81 81) u84 84)⟩,⟨Z1826,(R (R Z6886 u16 16) u80 80),Z1826,Z1826⟩,(R u62 Z2745 62)⟩,⟨⟨(R Z244 u101 101),(R (R Z4795 u20 20) u84 84),(R Z244 u101 101),(R Z244 u101 101)⟩,⟨(R u88 Z1236 88),Z5956,(R u88 Z1236 88),(R u88 Z1236 88)⟩,⟨(R u103 (R Z2029 u101 101) 103),(R (R Z7459 u16 16) u80 80),(R u103 (R Z2029 u101 101) 103),(R u103 (R Z2029 u101 101) 103)⟩,(R (R Z2997 u106 106) u126 126)⟩,⟨⟨(R Z401 u80 80),Z4985,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1406,(R (R Z6296 u16 16) u80 80),Z1406,Z1406⟩,(R u124 Z2287 124),Z3329⟩,⟨⟨Z567,(R (R (R (R Z5201 u20 20) u42 42) u84 84) u106 106),Z567,Z567⟩,⟨(R u93 Z1534 93),Z6584,(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R u49 Z2524 49),Z3594⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3866,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R (R Z986 u81 81) u84 84),(R (R Z5514 u42 42) u106 106),(R (R Z986 u81 81) u84 84),(R (R Z986 u81 81) u84 84)⟩,⟨Z1847,(R (R Z7075 u16 16) u80 80),Z1847,Z1847⟩,(R u63 Z2805 63)⟩,⟨⟨(R u102 Z283 102),(R (R Z4852 u42 42) u106 106),(R u102 Z283 102),(R u102 Z283 102)⟩,⟨(R u29 Z1266 29),Z6020,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u102 Z2069 102),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u102 Z2069 102),(R u102 Z2069 102)⟩,(R u124 Z3081 124)⟩,⟨⟨Z486,Z5059,Z486,Z486⟩,⟨Z1440,(R (R Z6334 u16 16) u80 80),Z1440,Z1440⟩,Z2329,Z3390⟩,⟨⟨Z601,Z5237,Z601,Z601⟩,⟨(R u93 Z1591 93),Z6656,(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u113 Z2556 113),Z3642⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4735 u20 20) u84 84),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1116 u24 24),Z5594,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1863,(R (R Z7305 u16 16) u80 80),Z1863,Z1863⟩,(R (R Z2864 u24 24) u64 64)⟩,⟨⟨Z314,Z4922,Z314,Z314⟩,⟨Z1327,Z6132,Z1327,Z1327⟩,⟨Z2205,Z7689,Z2205,Z2205⟩,(R u124 Z3098 124)⟩,⟨⟨Z518,Z5091,Z518,Z518⟩,⟨(R (R u29 Z1483 29) u61 61),Z6392,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,(R u109 Z2412 109),Z3456⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z5315 u20 20) u84 84),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R (R (R Z1734 u33 33) u38 38) u42 42),Z6771,(R (R (R Z1734 u33 33) u38 38) u42 42),(R (R (R Z1734 u33 33) u38 38) u42 42)⟩,(R u113 Z2602 113),Z3729⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3795,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z773 u80 80),(R (R (R (R Z5366 u20 20) u42 42) u84 84) u106 106),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u103 Z1808 103),Z6840,(R u103 Z1808 103),(R u103 Z1808 103)⟩,(R u124 Z2665 124)⟩,⟨⟨(R Z188 u84 84),Z4770,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u88 Z1179 88),(R (R Z5733 u42 42) u106 106),(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨(R u102 (R Z1975 u101 101) 102),(R (R Z7436 u16 16) u80 80),(R u102 (R Z1975 u101 101) 102),(R u102 (R Z1975 u101 101) 102)⟩,(R u49 Z2895 49)⟩,⟨⟨Z357,Z4960,Z357,Z357⟩,⟨Z1369,(R Z6232 u64 64),Z1369,Z1369⟩,⟨Z2240,(R Z7786 u64 64),Z2240,Z2240⟩,(R (R Z3314 u126 126) u127 127)⟩,⟨⟨Z554,Z5142,Z554,Z554⟩,⟨(R u62 (R u29 Z1504 29) 62),Z6536,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,(R u49 Z2492 49),Z3531⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3829,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z953,Z5432,Z953,Z953⟩,⟨Z1830,(R (R Z6939 u16 16) u80 80),Z1830,Z1830⟩,(R u102 Z2763 102)⟩,⟨⟨Z258,Z4809,Z258,Z258⟩,⟨(R u88 Z1243 88),(R (R Z5970 u16 16) u80 80),(R u88 Z1243 88),(R u88 Z1243 88)⟩,⟨Z2049,(R (R Z7463 u16 16) u80 80),Z2049,Z2049⟩,(R u63 Z3016 63)⟩,⟨⟨(R u65 Z434 65),Z4996,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1410,(R (R Z6308 u16 16) u80 80),Z1410,Z1410⟩,(R u45 Z2298 45),Z3351⟩,⟨⟨Z574,Z5209,Z574,Z574⟩,⟨(R u29 Z1556 29),(R Z6600 u64 64),(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u49 Z2528 49),Z3614⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3875,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u29 Z1051 29),(R (R Z5525 u42 42) u106 106),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1851,(R (R (R Z7081 u16 16) u64 64) u80 80),Z1851,Z1851⟩,(R u103 Z2819 103)⟩,⟨⟨Z287,(R (R Z4883 u42 42) u106 106),Z287,Z287⟩,⟨(R u93 Z1286 93),(R (R Z6042 u16 16) u80 80),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2121 109),(R (R (R Z7485 u16 16) u64 64) u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u124 Z3086 124)⟩,⟨⟨Z497,Z5063,Z497,Z497⟩,⟨(R u124 Z1446 124),(R (R Z6342 u16 16) u80 80),(R u124 Z1446 124),(R u124 Z1446 124)⟩,(R u109 (R u102 Z2357 102) 109),Z3408⟩,⟨⟨Z611,Z5247,Z611,Z611⟩,⟨(R (R Z1627 u16 16) u24 24),(R Z6672 u64 64),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,Z2575,Z3649⟩⟩,⟨⟨⟨Z141,Z4740,Z141,Z141⟩,⟨(R u88 Z1124 88),Z5604,(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1867,(R Z7361 u64 64),Z1867,Z1867⟩,Z2872⟩,⟨⟨Z329,Z4927,Z329,Z329⟩,⟨Z1344,Z6152,Z1344,Z1344⟩,⟨Z2218,Z7706,Z2218,Z2218⟩,(R u124 Z3102 124)⟩,⟨⟨Z525,Z5098,Z525,Z525⟩,⟨(R u93 Z1487 93),Z6416,(R u93 Z1487 93),(R u93 Z1487 93)⟩,Z2435,Z3463⟩,⟨⟨(R Z693 u16 16),(R (R Z5328 u20 20) u84 84),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u102 Z1750 102),(R (R Z6783 u16 16) u80 80),(R u102 Z1750 102),(R u102 Z1750 102)⟩,(R u113 Z2612 113),Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3810,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z905 u17 17) u20 20),(R (R Z5377 u20 20) u84 84),(R (R Z905 u17 17) u20 20),(R (R Z905 u17 17) u20 20)⟩,⟨Z1818,Z6850,Z1818,Z1818⟩,(R u49 Z2682 49)⟩,⟨⟨(R Z192 u84 84),Z4780,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R u88 Z1183 88),Z5775,(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨(R u103 Z2012 103),(R (R Z7444 u16 16) u80 80),(R u103 Z2012 103),(R u103 Z2012 103)⟩,(R u113 Z2939 113)⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z4968,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1380,Z6244,Z1380,Z1380⟩,⟨Z2249,(R Z7807 u64 64),Z2249,Z2249⟩,Z3320⟩,⟨⟨Z558,(R (R Z5172 u42 42) u106 106),Z558,Z558⟩,⟨(R u29 Z1508 29),Z6552,(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u113 Z2507 113),Z3574⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3847,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z959 u17 17) u20 20),(R (R Z5447 u42 42) u106 106),(R (R Z959 u17 17) u20 20),(R (R Z959 u17 17) u20 20)⟩,⟨Z1834,(R (R (R Z6945 u16 16) u64 64) u80 80),Z1834,Z1834⟩,Z2773⟩,⟨⟨(R Z270 u38 38),Z4820,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u88 (R Z1250 u84 84) 88),Z5988,(R u88 (R Z1250 u84 84) 88),(R u88 (R Z1250 u84 84) 88)⟩,⟨(R u103 (R u102 Z2058 102) 103),(R (R (R Z7467 u16 16) u64 64) u80 80),(R u103 (R u102 Z2058 102) 103),(R u103 (R u102 Z2058 102) 103)⟩,(R u124 Z3028 124)⟩,⟨⟨Z455,Z5008,Z455,Z455⟩,⟨Z1414,(R (R Z6318 u16 16) u80 80),Z1414,Z1414⟩,(R u109 Z2314 109),Z3359⟩,⟨⟨Z581,Z5218,Z581,Z581⟩,⟨(R u63 (R u29 Z1566 29) 63),Z6620,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,(R u49 Z2532 49),Z3619⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3880,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u93 Z1077 93),Z5536,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1855,(R (R Z7200 u16 16) u80 80),Z1855,Z1855⟩,(R u103 Z2832 103)⟩,⟨⟨(R u102 Z291 102),Z4906,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R Z1304 u81 81),Z6068,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z2189,(R Z7521 u64 64),Z2189,Z2189⟩,(R u124 Z3090 124)⟩,⟨⟨(R Z507 u106 106),(R (R Z5074 u20 20) u84 84),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨(R u124 Z1455 124),Z6352,(R u124 Z1455 124),(R u124 Z1455 124)⟩,(R u45 Z2383 45),Z3422⟩,⟨⟨Z615,Z5258,Z615,Z615⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z6696,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,(R u49 Z2579 49),Z3665⟩⟩,⟨⟨⟨Z159,Z4747,Z159,Z159⟩,⟨Z1140,(R (R Z5634 u42 42) u106 106),Z1140,Z1140⟩,⟨(R (R (R Z1894 u33 33) u38 38) u39 39),(R Z7391 u64 64),(R (R (R Z1894 u33 33) u38 38) u39 39),(R (R (R Z1894 u33 33) u38 38) u39 39)⟩,(R u88 Z2876 88)⟩,⟨⟨(R u103 Z335 103),(R (R Z4938 u20 20) u84 84),(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1350,(R (R Z6176 u16 16) u80 80),Z1350,Z1350⟩,⟨Z2223,Z7733,Z2223,Z2223⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z538,Z5109,Z538,Z538⟩,⟨(R u93 Z1491 93),Z6436,(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R (R Z2458 u16 16) u64 64),Z3488⟩,⟨⟨Z715,(R (R Z5334 u20 20) u84 84),Z715,Z715⟩,⟨(R (R Z1762 u97 97) u106 106),(R (R Z6787 u16 16) u80 80),(R (R Z1762 u97 97) u106 106),(R (R Z1762 u97 97) u106 106)⟩,(R u113 Z2616 113),Z3762⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3816,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z926,(R (R (R (R Z5399 u20 20) u42 42) u84 84) u106 106),Z926,Z926⟩,⟨Z1822,(R Z6868 u64 64),Z1822,Z1822⟩,(R Z2731 u101 101)⟩,⟨⟨(R u1 Z207 1),(R (R Z4788 u20 20) u84 84),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u88 Z1229 88),(R (R Z5843 u42 42) u106 106),(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨(R u103 (R Z2024 u101 101) 103),(R (R Z7451 u16 16) u80 80),(R u103 (R Z2024 u101 101) 103),(R u103 (R Z2024 u101 101) 103)⟩,(R u62 Z2964 62)⟩,⟨⟨(R u88 Z391 88),Z4975,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1394,Z6264,Z1394,Z1394⟩,⟨(R u124 Z2276 124),(R Z7847 u64 64),(R u124 Z2276 124),(R u124 Z2276 124)⟩,Z3325⟩,⟨⟨Z562,(R (R Z5194 u20 20) u84 84),Z562,Z562⟩,⟨(R u93 Z1528 93),(R Z6568 u64 64),(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u113 Z2515 113),Z3585⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3854,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z980,(R (R Z5466 u42 42) u106 106),Z980,Z980⟩,⟨Z1838,(R (R Z7071 u16 16) u80 80),Z1838,Z1838⟩,Z2787⟩,⟨⟨Z276,Z4834,Z276,Z276⟩,⟨Z1254,Z6004,Z1254,Z1254⟩,⟨(R u103 Z2063 103),(R (R Z7471 u16 16) u80 80),(R u103 Z2063 103),(R u103 Z2063 103)⟩,(R u124 Z3035 124)⟩,⟨⟨Z470,(R (R Z5038 u42 42) u106 106),Z470,Z470⟩,⟨(R (R Z1435 u20 20) u60 60),(R (R Z6326 u16 16) u80 80),(R (R Z1435 u20 20) u60 60),(R (R Z1435 u20 20) u60 60)⟩,(R u109 Z2320 109),Z3378⟩,⟨⟨Z594,(R (R Z5228 u42 42) u106 106),Z594,Z594⟩,⟨(R u93 Z1580 93),Z6640,(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u113 Z2552 113),Z3635⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3884,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1102,(R (R Z5566 u42 42) u106 106),Z1102,Z1102⟩,⟨Z1859,(R (R Z7298 u16 16) u80 80),Z1859,Z1859⟩,Z2843⟩,⟨⟨Z300,(R (R Z4914 u42 42) u106 106),Z300,Z300⟩,⟨Z1317,Z6108,Z1317,Z1317⟩,⟨Z2197,(R Z7560 u64 64),Z2197,Z2197⟩,(R u124 Z3094 124)⟩,⟨⟨(R Z511 u106 106),(R (R Z5082 u20 20) u84 84),(R Z511 u106 106),(R Z511 u106 106)⟩,⟨(R u29 Z1470 29),Z6368,(R u29 Z1470 29),(R u29 Z1470 29)⟩,(R u45 Z2395 45),Z3434⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5273,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u88 Z1650 88),(R (R Z6733 u16 16) u80 80),(R u88 Z1650 88),(R u88 Z1650 88)⟩,(R u49 Z2589 49),Z3691⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4754,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1167,Z5666,Z1167,Z1167⟩,⟨(R u102 Z1965 102),(R (R Z7409 u16 16) u80 80),(R u102 Z1965 102),(R u102 Z1965 102)⟩,Z2880⟩,⟨⟨(R u103 Z342 103),(R (R Z4942 u20 20) u84 84),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1356,Z6196,Z1356,Z1356⟩,⟨Z2230,(R Z7747 u64 64),Z2230,Z2230⟩,(R u63 Z3228 63)⟩,⟨⟨Z543,Z5121,Z543,Z543⟩,⟨(R u93 Z1495 93),Z6496,(R u93 Z1495 93),(R u93 Z1495 93)⟩,Z2466,Z3495⟩,⟨⟨(R Z721 u80 80),(R (R (R (R Z5345 u20 20) u42 42) u84 84) u106 106),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R (R Z1788 u33 33) u39 39),(R (R Z6791 u16 16) u80 80),(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,(R Z2649 u60 60),Z3767⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28273 ok28273)
