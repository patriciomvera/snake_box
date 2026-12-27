import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1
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
private def s42196 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162439) (lf 9076843009546522525732) (lf 57349)) (node (lf 2342934) (lf 1080981571400237142) (lf 2342934) (lf 2342934)) (node (lf 12953559197) (lf 8265105214304626065460) (lf 12953559197) (lf 12953559197)) (node (lf 7986798663) (lf 8707836055084459556872) (lf 7986798663) (lf 7986798663))) (node (node (lf 1122313) (lf 3539313) (lf 140753461706862) (lf 1122313)) (node (lf 7181017131) (lf 8265042144118633463824) (lf 7181017131) (lf 7181017131)) (node (lf 48933166948361) (lf 16845553686) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040911023) (lf 1153029266276384782) (lf 16040911023) (lf 16040911023))) (node (node (lf 9961448974183116652550) (lf 963859940656201752) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 97318524526737) (lf 900805692213231644) (lf 97318524526737) (lf 97318524526737)) (node (lf 1531287650886631444) (lf 138001863180344) (lf 1531287650886631444) (lf 1531287650886631444)) (node (lf 16443580633) (lf 1107982275423682582) (lf 16443580633) (lf 16443580633))) (node (node (lf 5838675991) (lf 810743601377476654) (lf 5838675991) (lf 5838675991)) (node (lf 30239992635415) (lf 963880277192015912) (lf 30239992635415) (lf 30239992635415)) (node (lf 1843423) (lf 8559964864919107715080) (lf 1843423) (lf 1843423)) (node (lf 3522845) (lf 118760544075846) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1597579) (lf 3293521) (lf 972868784883171366) (lf 1597579)) (node (lf 29140078338053) (lf 702640709391581200) (lf 29140078338053) (lf 29140078338053)) (node (lf 106115624304816) (lf 8265105220901695832128) (lf 106115624304816) (lf 106115624304816)) (node (lf 62129453998121) (lf 11812306956) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 110511187435657) (lf 3383707) (lf 891820483728162884) (lf 110511187435657)) (node (lf 97318390292645) (lf 783709901133512728) (lf 97318390292645) (lf 97318390292645)) (node (lf 128107668906121) (lf 16845946950) (lf 128107668906121) (lf 128107668906121)) (node (lf 141303419347177) (lf 135249863294996) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1225023080250851336) (lf 810733698323603484) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 3691421747) (lf 8264925057125391384604) (lf 3691421747) (lf 3691421747)) (node (lf 119311441649815) (lf 138001997496390) (lf 119311441649815) (lf 119311441649815)) (node (lf 3129454) (lf 108862657576996) (lf 3129454) (lf 3129454))) (node (node (lf 963853893275631750) (lf 864790095440904244) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1107989974220062870) (lf 7896017206044386557996) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 942181) (lf 738665109437841416) (lf 942181) (lf 942181)) (node (lf 3309863) (lf 134154915053656) (lf 3309863) (lf 3309863)))) (node (node (node (lf 10000343173) (lf 3318163) (lf 11811815480) (lf 10000343173)) (node (lf 25841275035655) (lf 963849490866176016) (lf 25841275035655) (lf 25841275035655)) (node (lf 13490495621) (lf 85221278416904) (lf 13490495621) (lf 13490495621)) (node (lf 7449960523) (lf 1153029266142167052) (lf 7449960523) (lf 7449960523))) (node (node (lf 15944059559947) (lf 783715955024183312) (lf 140750776565830) (lf 15944059559947)) (node (lf 8707709976289488437388) (lf 6715398552731947221016) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14966907023) (lf 747687708499165220) (lf 14966907023) (lf 14966907023)) (node (lf 16309182643) (lf 972858889278717972) (lf 16309182643) (lf 16309182643))) (node (node (lf 10109185075051545919507) (lf 1080949679992365084) (lf 10109185075051545919507) (lf 10109185075051545919507)) (node (lf 64325255864371) (lf 8855301932278463594524) (lf 64325255864371) (lf 64325255864371)) (node (lf 53332287348761) (lf 1130538760896692312) (lf 53332287348761) (lf 53332287348761)) (node (lf 3449251) (lf 135251071254566) (lf 3449251) (lf 3449251))) (node (node (lf 10330428896601853558792) (lf 864791188510081078) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 499755) (lf 8855401020266358947884) (lf 499755) (lf 499755)) (node (lf 1990819) (lf 891809492369981448) (lf 1990819) (lf 1990819)) (node (lf 3162419) (lf 7231871364596804927524) (lf 3162419) (lf 3162419)))) (node (node (node (lf 2617368583) (lf 3260777) (lf 127555160834128) (lf 2617368583)) (node (lf 22542605918217) (lf 8264925050528321617936) (lf 22542605918217) (lf 22542605918217)) (node (lf 8486466154191170060422) (lf 16845471756) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16175177901) (lf 17181032462) (lf 16175177901) (lf 16175177901))) (node (node (lf 95117487743109) (lf 734172511369134104) (lf 1153049062452035672) (lf 95117487743109)) (node (lf 105015240155279) (lf 8855256894083166552088) (lf 105015240155279) (lf 105015240155279)) (node (lf 12396716473473078722576) (lf 91269867438118) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 7986667575) (lf 135249997512726) (lf 7986667575) (lf 7986667575))) (node (node (lf 86321931657363) (lf 878297596391964716) (lf 86321931657363) (lf 86321931657363)) (node (lf 134702859460773) (lf 1008901980485435432) (lf 134702859460773) (lf 134702859460773)) (node (lf 1008925627905540248) (lf 81372987424776) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3408145) (lf 15570108472) (lf 3408145) (lf 3408145))) (node (node (lf 1286299) (lf 1008913531800387648) (lf 1286299) (lf 1286299)) (node (lf 2056363) (lf 7896107279136445759534) (lf 2056363) (lf 2056363)) (node (lf 15638241445) (lf 8560172030501967134728) (lf 15638241445) (lf 15638241445)) (node (lf 3473723) (lf 140748494667812) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293511) (lf 1153055656032239652) (lf 77978150488493595035746308)) (node (lf 303139) (lf 1080987068958376032) (lf 303139) (lf 303139)) (node (lf 12953575607) (lf 7896071254737473241142) (lf 12953575607) (lf 12953575607)) (node (lf 16577798375) (lf 1153049057083326472) (lf 16577798375) (lf 16577798375))) (node (node (lf 40134926016521) (lf 3342711) (lf 1098986069003108408) (lf 40134926016521)) (node (lf 15772000427) (lf 8855446040869469945872) (lf 15772000427) (lf 15772000427)) (node (lf 57729796874249) (lf 1130522263792844822) (lf 57729796874249) (lf 57729796874249)) (node (lf 62129856946257) (lf 82473304375316) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 9731956871) (lf 1008895936929988632) (lf 9731956871) (lf 9731956871)) (node (lf 132503030849681) (lf 6641602571436743295004) (lf 132503030849681) (lf 132503030849681)) (node (lf 65426915254343) (lf 138004547862584) (lf 65426915254343) (lf 65426915254343)) (node (lf 135256306680024) (lf 140747555143702) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 3691175943) (lf 864786790463569966) (lf 3691175943) (lf 3691175943)) (node (lf 11437233557518980268054) (lf 1080981565829988392) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 23623114840) (lf 11812274184) (lf 23623114840) (lf 23623114840)) (node (lf 3473695) (lf 135253218738246) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1089541) (lf 3424597) (lf 1153029267886997542) (lf 1089541)) (node (lf 88255274414891845003001860) (lf 6715317483540607893520) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 140750441922736) (lf 8855401035659521736776) (lf 140750441922736) (lf 140750441922736)) (node (lf 13282128667113555558440) (lf 127552744914956) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 900803497552822404) (lf 3506559) (lf 972885277557784644) (lf 900803497552822404)) (node (lf 130304007577765) (lf 900803493189976088) (lf 130304007577765) (lf 130304007577765)) (node (lf 8560262138234951729288) (lf 16846094424) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1153054011731837160) (lf 8560027921910960783380) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 97316511015049) (lf 864776894657355804) (lf 97316511015049) (lf 97316511015049)) (node (lf 7717969971) (lf 7379508363183486566428) (lf 7717969971) (lf 7717969971)) (node (lf 135804116066455) (lf 1130538759688732742) (lf 135804116066455) (lf 135804116066455)) (node (lf 17248821441) (lf 129753378816036) (lf 17248821441) (lf 17248821441))) (node (node (lf 963870385950048390) (lf 900827139937992756) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 31339772813337) (lf 7379517379178834346028) (lf 31339772813337) (lf 31339772813337)) (node (lf 1925349) (lf 9002749773083725561864) (lf 1925349) (lf 1925349)) (node (lf 3244331) (lf 130857453863016) (lf 3244331) (lf 3244331)))) (node (node (node (lf 11074117765) (lf 3490145) (lf 134152230699064) (lf 11074117765)) (node (lf 88859811120685952419553314) (lf 6641602564839673528336) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 12027664485213765386246) (lf 1130512367248523272) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1941613) (lf 6051207674188580175886) (lf 1941613) (lf 1941613))) (node (node (lf 24740152582149) (lf 900809545336029200) (lf 8707908146763358076998) (lf 24740152582149)) (node (lf 61026049810447) (lf 8264925054926368129048) (lf 61026049810447) (lf 61026049810447)) (node (lf 14899789966) (lf 137999715598372) (lf 14899789966) (lf 14899789966)) (node (lf 7852679221) (lf 1153051256911921172) (lf 7852679221) (lf 7852679221))) (node (node (lf 14161207443) (lf 95668450738216) (lf 14161207443) (lf 14161207443)) (node (lf 64325255864357) (lf 8265105201110486532124) (lf 64325255864357) (lf 64325255864357)) (node (lf 5973286937) (lf 1130538762775740532) (lf 5973286937) (lf 5973286937)) (node (lf 3178761) (lf 1441872) (lf 3178761) (lf 3178761))) (node (node (lf 10330573028832560988168) (lf 1008906378532118582) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1548467) (lf 7379508373079091216430) (lf 1548467) (lf 1548467)) (node (lf 7852597349) (lf 1098975075229401096) (lf 7852597349) (lf 7852597349)) (node (lf 3391797) (lf 1153012775078117412) (lf 3391797) (lf 3391797)))) (node (node (node (lf 4765048839) (lf 3195245) (lf 1044953872617767000) (lf 4765048839)) (node (lf 57727112241161) (lf 7379508356586416799760) (lf 57727112241161) (lf 57727112241161)) (node (lf 57729259987013) (lf 16845537300) (lf 57729259987013) (lf 57729259987013)) (node (lf 7584211051) (lf 7231862345302922264590) (lf 7584211051) (lf 7584211051))) (node (node (lf 11611021453) (lf 774702701744513048) (lf 1153055660864077932) (lf 11611021453)) (node (lf 131403384971431) (lf 8855301930079440338968) (lf 131403384971431) (lf 131403384971431)) (node (lf 16309215443) (lf 1130522264866586662) (lf 16309215443) (lf 16309215443)) (node (lf 16577781975) (lf 738672806019235862) (lf 16577781975) (lf 16577781975))) (node (node (lf 99516339658901) (lf 819749701120606252) (lf 99516339658901) (lf 99516339658901)) (node (lf 1098981675319574692) (lf 963869282075574312) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 2056413) (lf 7305577260705321746440) (lf 2056413) (lf 2056413)) (node (lf 3162391) (lf 16509747256) (lf 3162391) (lf 3162391))) (node (node (lf 1279055281468375052) (lf 963880284506996808) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 4362575925) (lf 8855401021365870575662) (lf 4362575925) (lf 4362575925)) (node (lf 16443547845) (lf 7969885227341442498568) (lf 16443547845) (lf 16443547845)) (node (lf 3375425) (lf 8781532974780047196196) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1335429) (lf 3195211) (lf 96768163971110) (lf 1335429)) (node (lf 1351843) (lf 6420151563962208682000) (lf 1351843) (lf 1351843)) (node (lf 1581121) (lf 8265042165009354391606) (lf 1581121) (lf 1581121)) (node (lf 16040911047) (lf 6051171644292049518604) (lf 16040911047) (lf 16040911047))) (node (node (lf 79791760605869319544422404) (lf 3375485) (lf 1098997064119550008) (lf 79791760605869319544422404)) (node (lf 59926403964965) (lf 6641530511643681980440) (lf 59926403964965) (lf 59926403964965)) (node (lf 128106595147973) (lf 16845684774) (lf 128106595147973) (lf 128106595147973)) (node (lf 1657386792662138960) (lf 91269397528596) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 783705509597364358) (lf 1080953530968047640) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 132504104607889) (lf 7895981168451274506268) (lf 132504104607889) (lf 132504104607889)) (node (lf 65426780905495) (lf 17181925432) (lf 65426780905495) (lf 65426780905495)) (node (lf 2056427) (lf 1044917583902015510) (lf 2056427) (lf 2056427))) (node (node (lf 100615582834835) (lf 963865983540813870) (lf 100615582834835) (lf 100615582834835)) (node (lf 100617327796375) (lf 7084333445201925619756) (lf 100617327796375) (lf 100617327796375)) (node (lf 141302345474265) (lf 9127460872) (lf 141302345474265) (lf 141302345474265)) (node (lf 3195173) (lf 15838576720) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4630585349) (lf 3424599) (lf 1153040263003439142) (lf 4630585349)) (node (lf 125906229436549) (lf 8264843985735028801552) (lf 125906229436549) (lf 125906229436549)) (node (lf 614467) (lf 1130484879457419272) (lf 614467) (lf 614467)) (node (lf 15638257865) (lf 17181016076) (lf 15638257865) (lf 15638257865))) (node (node (lf 1006739467) (lf 734170311808974864) (lf 1153040265016705092) (lf 1006739467)) (node (lf 103915460010125) (lf 6641602569237720039448) (lf 103915460010125) (lf 103915460010125)) (node (lf 15906611397) (lf 16846258284) (lf 15906611397) (lf 15906611397)) (node (lf 1153054011597586608) (lf 1044931880506163220) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 792713258540826760) (lf 900827138327379996) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 16308936883) (lf 7084369465202851627036) (lf 16308936883) (lf 16308936883)) (node (lf 9076770979996205891734) (lf 138004279394384) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3187075) (lf 17181212708) (lf 3187075) (lf 3187075))) (node (node (lf 48929945346069) (lf 1008905283517022260) (lf 48929945346069) (lf 48929945346069)) (node (lf 35737953542185) (lf 7379562415175108132908) (lf 35737953542185) (lf 35737953542185)) (node (lf 1925351) (lf 7305658325498614562824) (lf 1925351) (lf 1925351)) (node (lf 3391789) (lf 135255768875116) (lf 3391789) (lf 3391789)))) (node (node (node (lf 13221798021) (lf 3195235) (lf 972885283463430212) (lf 13221798021)) (node (lf 100617059360903) (lf 7895981161854204739600) (lf 100617059360903) (lf 100617059360903)) (node (lf 14430052551) (lf 1130522262853320712) (lf 14430052551) (lf 14430052551)) (node (lf 7584194605) (lf 90169483231246) (lf 7584194605) (lf 7584194605))) (node (node (lf 9887652990688889487364) (lf 963849490866397200) (lf 1044953867785797712) (lf 9887652990688889487364)) (node (lf 1360147563759878158) (lf 7379508360984463310872) (lf 1360147563759878158) (lf 1360147563759878158)) (node (lf 62128917192777) (lf 1130522264732368932) (lf 62128917192777) (lf 62128917192777)) (node (lf 16443662517) (lf 10066788374) (lf 16443662517) (lf 16443662517))) (node (node (lf 29139004465171) (lf 109962102112296) (lf 29139004465171) (lf 29139004465171)) (node (lf 93091568025198314593337380) (lf 819749693805658152) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 15101272279) (lf 5534662808028219293704) (lf 15101272279) (lf 15101272279)) (node (lf 3178765) (lf 15973351534) (lf 3178765) (lf 3178765))) (node (node (lf 119307280507017) (lf 900825483422752832) (lf 119307280507017) (lf 119307280507017)) (node (lf 1564851) (lf 7084369475098456277038) (lf 1564851) (lf 1564851)) (node (lf 7315693637) (lf 74772159856648) (lf 7315693637) (lf 7315693637)) (node (lf 3424567) (lf 1098975077108449316) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13355786375) (lf 3162479) (lf 1071984266475061352) (lf 13355786375)) (node (lf 57728185999369) (lf 7896026197850478526480) (lf 57728185999369) (lf 57728185999369)) (node (lf 44535120453641) (lf 137998641856532) (lf 44535120453641) (lf 44535120453641)) (node (lf 7449927727) (lf 9076536752677232869390) (lf 7449927727) (lf 7449927727))) (node (node (lf 11611119757) (lf 810731499300347928) (lf 11611119757) (lf 11611119757)) (node (lf 131404458745999) (lf 8265105198911463276568) (lf 131404458745999) (lf 131404458745999)) (node (lf 7852466259) (lf 1130534359494672422) (lf 7852466259) (lf 7852466259)) (node (lf 1112522164304265398) (lf 8781388851895389683734) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 702645114753925252) (lf 963864889196724268) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 1098981675319459988) (lf 900819985864507432) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 1826971) (lf 1153002877594271752) (lf 1826971) (lf 1826971)) (node (lf 3375385) (lf 118760409858116) (lf 3375385) (lf 3375385))) (node (node (lf 103914386137229) (lf 1080973872671359048) (lf 103914386137229) (lf 103914386137229)) (node (lf 4094074925) (lf 8855256909476329340980) (lf 4094074925) (lf 4094074925)) (node (lf 1892455) (lf 9076689871766028861448) (lf 1892455) (lf 1892455)) (node (lf 3506497) (lf 7969885242734605287460) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1335431) (lf 3178833) (lf 1098975077242667046) (lf 1335431)) (node (lf 1351717) (lf 7379382255796850196496) (lf 1351717) (lf 1351717)) (node (lf 21475369020) (lf 8855446061760190873654) (lf 21475369020) (lf 21475369020)) (node (lf 15503777959) (lf 8559955859918876213260) (lf 15503777959) (lf 15503777959))) (node (node (lf 110510650499207) (lf 3473789) (lf 140753326932024) (lf 110510650499207)) (node (lf 11068532865973856059428) (lf 7895909108658213191704) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 128106595147913) (lf 2056248) (lf 128106595147913) (lf 128106595147913)) (node (lf 132507192107185) (lf 9932767252) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 44531361898505) (lf 774708756574732316) (lf 44531361898505) (lf 44531361898505)) (node (lf 8855301943827497320592) (lf 6715398554930970476572) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 119311441748167) (lf 1130531062973005892) (lf 119311441748167) (lf 119311441748167)) (node (lf 25502253116) (lf 91270471270436) (lf 25502253116) (lf 25502253116))) (node (node (lf 118209782161559) (lf 1080959579020197934) (lf 118209782161559) (lf 118209782161559)) (node (lf 855784546461073558) (lf 8855220876281263800364) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 140752589668572) (lf 134149546344456) (lf 140752589668572) (lf 140752589668572)) (node (lf 3162407) (lf 2097232) (lf 3162407) (lf 3162407)))) (node (node (node (lf 2483200005) (lf 3391835) (lf 1153052357631524902) (lf 2483200005)) (node (lf 1026919682161262724) (lf 810727101253877776) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1728707) (lf 738675560167014408) (lf 1728707) (lf 1728707)) (node (lf 1080992019110461640) (lf 7305649320498383061004) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 11476770955) (lf 89619861667856) (lf 972886377069412422) (lf 11476770955)) (node (lf 8707709976289488486564) (lf 7895981166252251250712) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14765555852) (lf 16510050422) (lf 14765555852) (lf 14765555852)) (node (lf 16577896691) (lf 7305793440084505690132) (lf 16577896691) (lf 16577896691))) (node (node (lf 1204243) (lf 1008892084880695324) (lf 1204243) (lf 1204243)) (node (lf 8929043885775664726162) (lf 8855256896282189807644) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 6510288983) (lf 1044953871208480856) (lf 6510288983) (lf 6510288983)) (node (lf 3260675) (lf 118758396592166) (lf 3260675) (lf 3260675))) (node (node (lf 31337759285257) (lf 1080962877555081268) (lf 31337759285257) (lf 31337759285257)) (node (lf 11511056563710617616424) (lf 7896107278036934131756) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 1990891) (lf 9002758780282980319240) (lf 1990891) (lf 1990891)) (node (lf 3359023) (lf 135256305746036) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1543577607) (lf 3342691) (lf 1044943977013116998) (lf 1543577607)) (node (lf 1035923583015338118) (lf 6715398548333900709904) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 118210990497927) (lf 1130538755527983112) (lf 118210990497927) (lf 118210990497927)) (node (lf 132507057873069) (lf 9530114062) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 95118293049483) (lf 1008913528579162128) (lf 1108013059601662032) (lf 95118293049483)) (node (lf 131403519221931) (lf 7084369463003828371480) (lf 131403519221931) (lf 131403519221931)) (node (lf 1513271053890756680) (lf 1130534359360454692) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 7986896983) (lf 118757322850326) (lf 7986896983) (lf 7986896983))) (node (node (lf 3556974613) (lf 123158389325864) (lf 3556974613) (lf 3556974613)) (node (lf 99517816152213) (lf 819750793317302312) (lf 99517816152213) (lf 99517816152213)) (node (lf 14564384921) (lf 792711608869699592) (lf 14564384921) (lf 14564384921)) (node (lf 3162383) (lf 13153894456) (lf 3162383) (lf 3162383))) (node (node (lf 118757524684948) (lf 963875879145463872) (lf 118757524684948) (lf 118757524684948)) (node (lf 1466539) (lf 7379562416274619760686) (lf 1466539) (lf 1466539)) (node (lf 6778560549) (lf 140746615619592) (lf 6778560549) (lf 6778560549)) (node (lf 3309881) (lf 1044925280483213348) (lf 3309881) (lf 3309881)))) (node (node (node (lf 11208417415) (lf 3285391) (lf 1071986465498316908) (lf 11208417415)) (node (lf 10920940896786378440712) (lf 7896071233846752313360) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 48933703852101) (lf 1130522263658627092) (lf 48933703852101) (lf 48933703852101)) (node (lf 16175194343) (lf 1044931880103510030) (lf 16175194343) (lf 16175194343))) (node (node (lf 1140973575) (lf 900803493189935128) (lf 1140973575) (lf 1140973575)) (node (lf 8781505959783715651726) (lf 783712100156768284) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 7852466197) (lf 11812429880) (lf 7852466197) (lf 7852466197)) (node (lf 17249001689) (lf 96767090032662) (lf 17249001689) (lf 17249001689))) (node (node (lf 810733705035423876) (lf 1008913530458210348) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 65424767508531) (lf 900825483422728232) (lf 65424767508531) (lf 65424767508531)) (node (lf 1843421) (lf 675614714654539784) (lf 1843421) (lf 1843421)) (node (lf 3391773) (lf 134153572876356) (lf 3391773) (lf 3391773))) (node (node (lf 990895282651873420) (lf 1008923977362178134) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 499757) (lf 8855301945472603127860) (lf 499757) (lf 499757)) (node (lf 7047274535) (lf 1062924286098538504) (lf 7047274535) (lf 7047274535)) (node (lf 3195205) (lf 8560262117887677497380) (lf 3195205) (lf 3195205)))))) (node (node (node (node (node (lf 90117) (lf 3211591) (lf 1153049058962374692) (lf 90117)) (node (lf 2342926) (lf 1080987063388209187) (lf 2342926) (lf 2342926)) (node (lf 12685058221) (lf 8855401024664405458996) (lf 12685058221) (lf 12685058221)) (node (lf 7986798631) (lf 1153040260990173192) (lf 7986798631) (lf 7986798631))) (node (node (lf 22541666164741) (lf 3211639) (lf 891820483057057848) (lf 22541666164741)) (node (lf 90068884478223274941366282) (lf 8855337954478412857360) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 57729259970569) (lf 1130493676490096662) (lf 57729259970569) (lf 57729259970569)) (node (lf 1080995317913796782) (lf 140747018469390) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 96216999387275) (lf 963853888912908312) (lf 96216999387275) (lf 96216999387275)) (node (lf 132503030849709) (lf 1008892084880736284) (lf 132503030849709) (lf 132503030849709)) (node (lf 1531287650483863572) (lf 138001997414456) (lf 1531287650483863572) (lf 1531287650483863572)) (node (lf 17248887001) (lf 140749300744214) (lf 17248887001) (lf 17248887001))) (node (node (lf 47832447000599) (lf 819750800632234030) (lf 47832447000599) (lf 47832447000599)) (node (lf 65424633258023) (lf 1008916274136809512) (lf 65424633258023) (lf 65424633258023)) (node (lf 1827031) (lf 9002686722688942260232) (lf 1827031) (lf 1827031)) (node (lf 3359007) (lf 127556637229126) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1335443) (lf 3342673) (lf 1044926379994841126) (lf 1335443)) (node (lf 55528894341157) (lf 6346382602065745772560) (lf 55528894341157) (lf 55528894341157)) (node (lf 1153027620231151792) (lf 8855401031261475225664) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 13282160193960349040712) (lf 9395699724) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 684626317392527492) (lf 3408255) (lf 7969885260326791331908) (lf 684626317392527492)) (node (lf 97318390292621) (lf 810731499300388888) (lf 97318390292621) (lf 97318390292621)) (node (lf 1044953874296258756) (lf 1269840) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 132507057856689) (lf 17181081620) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1225023080250834952) (lf 810737553593761820) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 3557187603) (lf 8855220867485170778140) (lf 3557187603) (lf 3557187603)) (node (lf 135804250415255) (lf 1130522267014070342) (lf 135804250415255) (lf 135804250415255)) (node (lf 25636552814) (lf 11006509092) (lf 25636552814) (lf 25636552814))) (node (node (lf 963870386017198226) (lf 864790088998453300) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 9076653868811560468630) (lf 8264952087519248678956) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 827427) (lf 7969732104954111623176) (lf 827427) (lf 827427)) (node (lf 3326247) (lf 135254426697816) (lf 3326247) (lf 3326247)))) (node (node (node (lf 11074084997) (lf 3375457) (lf 118759067680824) (lf 11074084997)) (node (lf 56628003282983) (lf 1008885487810969616) (lf 56628003282983) (lf 56628003282983)) (node (lf 15369543813) (lf 137997836550152) (lf 15369543813) (lf 15369543813)) (node (lf 16040960235) (lf 9076842996352382992396) (lf 16040960235) (lf 16040960235))) (node (node (lf 24740152582155) (lf 810737552788455440) (lf 8560262136579375169606) (lf 24740152582155)) (node (lf 1433647) (lf 7084333434206809341976) (lf 1433647) (lf 1433647)) (node (lf 16040648847) (lf 1130494776941264932) (lf 16040648847) (lf 16040648847)) (node (lf 9224480056519836713138) (lf 1044916484390387732) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10134659219) (lf 1080953531236483100) (lf 10134659219) (lf 10134659219)) (node (lf 29140480991253) (lf 7896107269240841109532) (lf 29140480991253) (lf 29140480991253)) (node (lf 48934106505241) (lf 1130533264412213352) (lf 48934106505241) (lf 48934106505241)) (node (lf 3482023) (lf 17181229094) (lf 3482023) (lf 3482023))) (node (node (lf 10330573011789929414664) (lf 900827140072210486) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 417835) (lf 8855446056262632734764) (lf 417835) (lf 417835)) (node (lf 8929278100447367282850) (lf 96766150705160) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3277107) (lf 7969741127546529169444) (lf 3277107) (lf 3277107)))) (node (node (node (lf 4764852231) (lf 3309929) (lf 129754184122448) (lf 4764852231)) (node (lf 57727112241189) (lf 8855220860888101011472) (lf 57727112241189) (lf 57727112241189)) (node (lf 1646665) (lf 10403037198) (lf 1646665) (lf 1646665)) (node (lf 15906676909) (lf 6125057700878335901710) (lf 15906676909) (lf 15906676909))) (node (node (lf 9731940485) (lf 878287699444989976) (lf 1153051261475323992) (lf 9731940485)) (node (lf 131404458762415) (lf 7379562404179991855128) (lf 131404458762415) (lf 131404458762415)) (node (lf 1728595) (lf 137999849816102) (lf 1728595) (lf 1728595)) (node (lf 13798700558169410289718) (lf 17181098006) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 99516071190675) (lf 810742494416699427) (lf 99516071190675) (lf 99516071190675)) (node (lf 134702859460757) (lf 819754091852234792) (lf 134702859460757) (lf 134702859460757)) (node (lf 23220338762) (lf 6051198663690790535176) (lf 23220338762) (lf 23220338762)) (node (lf 3457297) (lf 15838576696) (lf 3457297) (lf 3457297))) (node (node (lf 1269907) (lf 1080969474624847936) (lf 1269907) (lf 1269907)) (node (lf 2056347) (lf 8265042160611307880494) (lf 2056347) (lf 2056347)) (node (lf 16443613413) (lf 8707745983091911983112) (lf 16443613413) (lf 16443613413)) (node (lf 3506491) (lf 7305793448880598712356) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1106053) (lf 3342663) (lf 96768163774502) (lf 1106053)) (node (lf 319523) (lf 5756068777307456864272) (lf 319523) (lf 319523)) (node (lf 12953575599) (lf 8265006136212335362102) (lf 12953575599) (lf 12953575599)) (node (lf 15638257863) (lf 1153051256106614792) (lf 15638257863) (lf 15638257863))) (node (node (lf 40134926082057) (lf 3449251) (lf 140750642249784) (lf 40134926082057)) (node (lf 11745452171) (lf 702645107438092312) (lf 11745452171) (lf 11745452171)) (node (lf 57730333745161) (lf 11007123492) (lf 57730333745161) (lf 57730333745161)) (node (lf 62129856913489) (lf 6051207677487115059220) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 11745239183) (lf 1008889885857701912) (lf 11745239183) (lf 11745239183)) (node (lf 106114751766673) (lf 6715389547731715719196) (lf 106114751766673) (lf 106114751766673)) (node (lf 48934106488855) (lf 130852286480440) (lf 48934106488855) (lf 48934106488855)) (node (lf 140753999036632) (lf 882787995705966614) (lf 140753999036632) (lf 140753999036632))) (node (node (lf 5838659591) (lf 900815587817930787) (lf 5838659591) (lf 5838659591)) (node (lf 11437512781245968695334) (lf 1080987063388209192) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 23623114832) (lf 9127264264) (lf 23623114832) (lf 23623114832)) (node (lf 3490079) (lf 17181491270) (lf 3490079) (lf 3490079)))) (node (node (node (lf 872488965) (lf 3539285) (lf 9002902911963730853926) (lf 872488965)) (node (lf 88255274414894044026257412) (lf 7084252365015470014480) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 140750441906352) (lf 8855446071655795523656) (lf 140750441906352) (lf 140750441906352)) (node (lf 13282160193960348811304) (lf 129751768203276) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 900803498022609030) (lf 3539327) (lf 1044942872669454404) (lf 900803498022609030)) (node (lf 103915728511117) (lf 1008889885857480728) (lf 103915728511117) (lf 103915728511117)) (node (lf 1044953874296258696) (lf 15570526312) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 1085498367919587504) (lf 9076536755975767752724) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 97316510998665) (lf 864780749122306076) (lf 97316510998665) (lf 97316510998665)) (node (lf 92487031301390908245950482) (lf 7896017197248293535772) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 9076798002144061571270) (lf 118757658394704) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 141303419248833) (lf 130852890460196) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 1253401) (lf 963869282075574307) (lf 1253401) (lf 1253401)) (node (lf 35737953558569) (lf 7896026213243641315372) (lf 35737953558569) (lf 35737953558569)) (node (lf 1990885) (lf 1153011673687425032) (lf 1990885) (lf 1990885)) (node (lf 3309867) (lf 134155988795496) (lf 3309867) (lf 3309867)))) (node (node (node (lf 13221601413) (lf 3514795) (lf 135251742343224) (lf 13221601413)) (node (lf 88859811084653856798556166) (lf 6715389541134645952528) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12027736542807803314182) (lf 85221278613512) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7584194667) (lf 792716007318929422) (lf 7584194667) (lf 7584194667))) (node (node (lf 24740957921293) (lf 900827137522073616) (lf 9076843028238220197958) (lf 24740957921293)) (node (lf 61026049777679) (lf 8855220865286147522584) (lf 61026049777679) (lf 61026049777679)) (node (lf 15973531790) (lf 1130511269615927332) (lf 15973531790) (lf 15973531790)) (node (lf 958565) (lf 90170020102166) (lf 958565) (lf 958565))) (node (node (lf 7748434236364146507923) (lf 98966985670696) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 64325255864341) (lf 8855401011470265925660) (lf 64325255864341) (lf 64325255864341)) (node (lf 53332287234073) (lf 5460866824533992112136) (lf 53332287234073) (lf 53332287234073)) (node (lf 3211529) (lf 14496956504) (lf 3211529) (lf 3211529))) (node (node (lf 10330573028832560971784) (lf 1008913531129298998) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 1548459) (lf 7896017207143898185774) (lf 1548459) (lf 1548459)) (node (lf 7047258181) (lf 140749300629512) (lf 7047258181) (lf 7047258181)) (node (lf 3424565) (lf 96768029556772) (lf 3424565) (lf 3424565)))) (node (node (node (lf 9597689991) (lf 3244397) (lf 1108004267401068632) (lf 9597689991)) (node (lf 31338833158153) (lf 7896017190651223769104) (lf 31338833158153) (lf 31338833158153)) (node (lf 40136939708425) (lf 1130493676355878932) (lf 40136939708425) (lf 40136939708425)) (node (lf 7584211047) (lf 7305649321597894688782) (lf 7584211047) (lf 7584211047))) (node (node (lf 95118293049477) (lf 774708756306296856) (lf 95118293049477) (lf 95118293049477)) (node (lf 105015105872015) (lf 7896107267041817853976) (lf 105015105872015) (lf 105015105872015)) (node (lf 14430134419) (lf 1044926383417786406) (lf 14430134419) (lf 14430134419)) (node (lf 16577781943) (lf 7231862349700968775702) (lf 16577781943) (lf 16577781943))) (node (node (lf 99516071190661) (lf 864785690750451747) (lf 99516071190661) (lf 99516071190661)) (node (lf 1098981675319574676) (lf 1008905279020367912) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1810587) (lf 666607517010395144) (lf 1810587) (lf 1810587)) (node (lf 3211543) (lf 2097208) (lf 3211543) (lf 3211543))) (node (node (lf 156132597465100) (lf 1008916274136809507) (lf 156132597465100) (lf 156132597465100)) (node (lf 4362575917) (lf 8855446057362144362542) (lf 4362575917) (lf 4362575917)) (node (lf 16443547813) (lf 8560181037701221892104) (lf 16443547813) (lf 16443547813)) (node (lf 3408193) (lf 9002893903664964468772) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1597573) (lf 3244363) (lf 972874287676063782) (lf 1597573)) (node (lf 1368227) (lf 6641512492847125954576) (lf 1368227) (lf 1368227)) (node (lf 175926223011896) (lf 8855337975369133785142) (lf 175926223011896) (lf 175926223011896)) (node (lf 16040911015) (lf 81373255860236) (lf 16040911015) (lf 16040911015))) (node (node (lf 79791760605869320014209030) (lf 3391869) (lf 140751984590904) (lf 79791760605869320014209030)) (node (lf 59926403964941) (lf 6715317487938654404632) (lf 59926403964941) (lf 59926403964941)) (node (lf 110514274869385) (lf 1441947) (lf 110514274869385) (lf 110514274869385)) (node (lf 1657386792527921232) (lf 11812372500) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 1187857) (lf 89620666974236) (lf 1187857) (lf 1187857)) (node (lf 864788446912544912) (lf 8264916049926136627228) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 12618104419557713788998) (lf 1130512371275055172) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 25502318700) (lf 140747555340310) (lf 25502318700) (lf 25502318700))) (node (node (lf 118207768879251) (lf 1008901984982138926) (lf 118207768879251) (lf 118207768879251)) (node (lf 135801968418983) (lf 7379481350381815316524) (lf 135801968418983) (lf 135801968418983)) (node (lf 1153045214564942040) (lf 118756383326216) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3227941) (lf 15972810832) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1409392645) (lf 3490135) (lf 8707908129171172032550) (lf 1409392645)) (node (lf 810742502000967812) (lf 8855139796094808195088) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 680003) (lf 698140414741495816) (lf 680003) (lf 680003)) (node (lf 16175145189) (lf 6125057699778824273932) (lf 16175145189) (lf 16175145189))) (node (node (lf 2885787659) (lf 878285499884830736) (lf 1153051260133146692) (lf 2885787659)) (node (lf 130304812884133) (lf 6715389545532692463640) (lf 130304812884133) (lf 130304812884133)) (node (lf 14832672909) (lf 15973179502) (lf 14832672909) (lf 14832672909)) (node (lf 7986913395) (lf 140749300727828) (lf 7986913395) (lf 7986913395))) (node (node (lf 96766755192972) (lf 963859940924637212) (lf 96766755192972) (lf 96766755192972)) (node (lf 12282388627) (lf 7379517370382741323804) (lf 12282388627) (lf 12282388627)) (node (lf 9076798002144061472918) (lf 138004547862608) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3195139) (lf 11812519974) (lf 3195139) (lf 3195139))) (node (node (lf 31337759301641) (lf 1008905279020490804) (lf 31337759301641) (lf 31337759301641)) (node (lf 35737953542169) (lf 7896071249239915102252) (lf 35737953542169) (lf 35737953542169)) (node (lf 1990887) (lf 7969741112153366380552) (lf 1990887) (lf 1990887)) (node (lf 3440941) (lf 17181802604) (lf 3440941) (lf 3440941)))) (node (node (node (lf 7231862348606289805445) (lf 3228003) (lf 1044942877501489220) (lf 7231862348606289805445)) (node (lf 127005875364007) (lf 8264916043329066860560) (lf 127005875364007) (lf 127005875364007)) (node (lf 15503794375) (lf 1044920334828765192) (lf 15503794375) (lf 15503794375)) (node (lf 7315693613) (lf 91268994875406) (lf 7315693613) (lf 7315693613))) (node (node (lf 86321394720907) (lf 963877532305375248) (lf 1062968266563715152) (lf 86321394720907)) (node (lf 1360147563759845390) (lf 7896017195049270280216) (lf 1360147563759845390) (lf 1360147563759845390)) (node (lf 53331750363153) (lf 1044925283906158628) (lf 53331750363153) (lf 53331750363153)) (node (lf 16443547829) (lf 107762206408726) (lf 16443547829) (lf 16443547829))) (node (node (lf 1946329107) (lf 117658683621416) (lf 1946329107) (lf 1946329107)) (node (lf 93091568025198314593337364) (lf 900814488306286632) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 123709622509721) (lf 78074452492296) (lf 123709622509721) (lf 123709622509721)) (node (lf 3195149) (lf 16376004724) (lf 3195149) (lf 3195149))) (node (node (lf 119307280490633) (lf 900827140743299136) (lf 119307280490633) (lf 119307280490633)) (node (lf 1564843) (lf 7896026214343152943150) (lf 1564843) (lf 1564843)) (node (lf 7315693605) (lf 1044909887320424456) (lf 7315693605) (lf 7315693605)) (node (lf 3178809) (lf 140749300858916) (lf 3178809) (lf 3178809)))) (node (node (node (lf 10134610055) (lf 3211631) (lf 1099005864239333480) (lf 10134610055)) (node (lf 10920724715757726105608) (lf 8264961079325340647440) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 57730333745223) (lf 1130511268542185492) (lf 57730333745223) (lf 57730333745223)) (node (lf 13503521126143666995246) (lf 747675607227482126) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 6346382602072256233604) (lf 810737553325326360) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 7010555477762724118670) (lf 8855401009271242670104) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 7852417045) (lf 1130537658029604902) (lf 7852417045) (lf 7852417045)) (node (lf 17249001717) (lf 9076536757075279380502) (lf 17249001717) (lf 17249001717))) (node (node (lf 810733705035423890) (lf 963864884029186092) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 1499191) (lf 963870381587218472) (lf 1499191) (lf 1499191)) (node (lf 2056403) (lf 82472499068936) (lf 2056403) (lf 2056403)) (node (lf 3408153) (lf 127556503011396) (lf 3408153) (lf 3408153))) (node (node (lf 846763051944411276) (lf 1080973874818842696) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 4094074909) (lf 7379562419573154644020) (lf 4094074909) (lf 4094074909)) (node (lf 7449944167) (lf 1153030365385375752) (lf 7449944167) (lf 7449944167)) (node (lf 3522881) (lf 8560181053094384680996) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1597575) (lf 3211601) (lf 1107982276497424422) (lf 1597575)) (node (lf 29140078370853) (lf 7895891089861657165840) (lf 29140078370853) (lf 29140078370853)) (node (lf 21475369016) (lf 7896107289032050409536) (lf 21475369016) (lf 21475369016)) (node (lf 9076870068535266164902) (lf 6051207673089068548108) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 110511187370119) (lf 3506557) (lf 140753461166136) (lf 110511187370119)) (node (lf 11068532857727317475340) (lf 8264843990133075312664) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 128107668906181) (lf 13154607172) (lf 128107668906181) (lf 128107668906181)) (node (lf 141303419363561) (lf 118757188632596) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 44531361882121) (lf 878296495806578716) (lf 44531361882121) (lf 44531361882121)) (node (lf 1080969475564880016) (lf 7084333436405832597532) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 119311441748119) (lf 1130533261996294212) (lf 119311441748119) (lf 119311441748119)) (node (lf 208914994790460) (lf 11812503588) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 118209782145171) (lf 819754099167117364) (lf 118209782145171) (lf 118209782145171)) (node (lf 1107989974220161190) (lf 6715425585324827770924) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 140752589668568) (lf 135249057988616) (lf 140752589668568) (lf 140752589668568)) (node (lf 3211559) (lf 127557845188696) (lf 3211559) (lf 3211559)))) (node (node (node (lf 4630683653) (lf 3440987) (lf 1153055656166457382) (lf 4630683653)) (node (lf 8412526040113556504708) (lf 819734300642836496) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1613893) (lf 1130493675550572552) (lf 1613893) (lf 1613893)) (node (lf 7449976939) (lf 8560027917512914272268) (lf 7449976939) (lf 7449976939))) (node (node (lf 11476787339) (lf 774698303698001936) (lf 1044943972181082182) (lf 11476787339)) (node (lf 8707655931444491223180) (lf 8264916047727113371672) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 15839297676) (lf 16846340214) (lf 15839297676) (lf 15839297676)) (node (lf 16443662547) (lf 882786896194338836) (lf 16443662547) (lf 16443662547))) (node (node (lf 1543675923) (lf 1008895937198424092) (lf 1543675923) (lf 1543675923)) (node (lf 1482805) (lf 7379562406379015110684) (lf 1482805) (lf 1482805)) (node (lf 5973401673) (lf 1130531064315183192) (lf 5973401673) (lf 5973401673)) (node (lf 3293443) (lf 127554489745446) (lf 3293443) (lf 3293443))) (node (node (lf 48929945329673) (lf 1080971125033140276) (lf 48929945329673) (lf 48929945329673)) (node (lf 11511025036863824265240) (lf 8265042159511796252716) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1925315) (lf 1153012773199069192) (lf 1925315) (lf 1925315)) (node (lf 3408175) (lf 17181868148) (lf 3408175) (lf 3408175)))) (node (node (node (lf 2617319431) (lf 3178857) (lf 1107994371796418630) (lf 2617319431)) (node (lf 1035927981061849222) (lf 7084333429808762830864) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 15503909063) (lf 140747891343368) (lf 15503909063) (lf 15503909063)) (node (lf 15906726061) (lf 118756785979406) (lf 15906726061) (lf 15906726061))) (node (node (lf 10537246859) (lf 1080943082922598416) (lf 140753863868496) (lf 10537246859)) (node (lf 105015240155303) (lf 7379517368183718068248) (lf 105015240155303) (lf 105015240155303)) (node (lf 1513262256791027728) (lf 1130537657895387172) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 7986896951) (lf 127553416003606) (lf 7986896951) (lf 7986896951))) (node (node (lf 29139004465157) (lf 131952334995496) (lf 29139004465157) (lf 29139004465157)) (node (lf 134702322573477) (lf 864786790262095912) (lf 134702322573477) (lf 134702322573477)) (node (lf 15101272265) (lf 639585917635510280) (lf 15101272265) (lf 15101272265)) (node (lf 3211535) (lf 13288128568) (lf 3211535) (lf 3211535))) (node (node (lf 972861642219094152) (lf 1008911876090232867) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1466523) (lf 7896071250339426730030) (lf 1466523) (lf 1466523)) (node (lf 15906709733) (lf 7305793433487435923464) (lf 15906709733) (lf 15906709733)) (node (lf 3359035) (lf 1062939679261130788) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13355901063) (lf 3375473) (lf 1099008063262589036) (lf 13355901063)) (node (lf 10920940896786378424328) (lf 8265006115321614434320) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 57729796874309) (lf 1071941933398343700) (lf 57729796874309) (lf 57729796874309)) (node (lf 132507192058031) (lf 1107982274886811662) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 3154255887) (lf 900809545872900120) (lf 3154255887) (lf 3154255887)) (node (lf 8781505959783715618958) (lf 810733698323644444) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 7852302357) (lf 16845766712) (lf 7852302357) (lf 7852302357)) (node (lf 16577798361) (lf 891809493309505558) (lf 16577798361) (lf 16577798361))) (node (node (lf 1237015) (lf 1080958476085461027) (lf 1237015) (lf 1237015)) (node (lf 31339772698647) (lf 963875879145439272) (lf 31339772698647) (lf 31339772698647)) (node (lf 15101304989) (lf 7231799291609604079624) (lf 15101304989) (lf 15101304989)) (node (lf 3440925) (lf 135253084520516) (lf 3440925) (lf 3440925))) (node (node (lf 8117414155484147122316) (lf 1080981565829988387) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 499741) (lf 7896107282434980642868) (lf 499741) (lf 499741)) (node (lf 7986864231) (lf 1107960283043332104) (lf 7986864231) (lf 7986864231)) (node (lf 3227973) (lf 1153040262869221412) (lf 3227973) (lf 3227973)))))) (node (node (node (node (node (lf 155653) (lf 3227975) (lf 1153051257985663012) (lf 155653)) (node (lf 19193315342) (lf 1080987066810892384) (lf 19193315342) (lf 19193315342)) (node (lf 12685058205) (lf 8855446060660679245876) (lf 12685058205) (lf 12685058205)) (node (lf 6912794663) (lf 8707908112678497615880) (lf 6912794663) (lf 6912794663))) (node (node (lf 22541666230281) (lf 3252619) (lf 107757508788280) (lf 22541666230281)) (node (lf 11745468587) (lf 8265105194513416765456) (lf 11745468587) (lf 11745468587)) (node (lf 57730333810761) (lf 1130511268676403222) (lf 57730333810761) (lf 57730333810761)) (node (lf 1974385) (lf 1153049057485979662) (lf 1974385) (lf 1974385))) (node (node (lf 9731956875) (lf 963877532842246168) (lf 9731956875) (lf 9731956875)) (node (lf 106114751783057) (lf 1080949679992406044) (lf 106114751783057) (lf 106114751783057)) (node (lf 1761367) (lf 138003205521464) (lf 1761367) (lf 1761367)) (node (lf 140753999134952) (lf 891795194289520662) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 3691175955) (lf 864786790262095907) (lf 3691175955) (lf 3691175955)) (node (lf 65424633258007) (lf 1080973869248479272) (lf 65424633258007) (lf 65424633258007)) (node (lf 1843297) (lf 90169080578056) (lf 1843297) (lf 1843297)) (node (lf 3408159) (lf 129755660517446) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1597587) (lf 3375445) (lf 1062940778772758566) (lf 1597587)) (node (lf 88255274414894044227608610) (lf 6420169578360718196752) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 140750441922748) (lf 8855446067257749012544) (lf 140750441922748) (lf 140750441922748)) (node (lf 13282160193960349040680) (lf 9395896332) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 7379382255801213173892) (lf 3441023) (lf 8560181070686570725444) (lf 7379382255801213173892)) (node (lf 103915728511141) (lf 819738698689347608) (lf 103915728511141) (lf 103915728511141)) (node (lf 972888033719779464) (lf 2056272) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 141303419347121) (lf 738671706507608084) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 79724190736521) (lf 878300893853155356) (lf 79724190736521) (lf 79724190736521)) (node (lf 7717953587) (lf 6715425576528734748700) (lf 7717953587) (lf 7717953587)) (node (lf 135804116164807) (lf 1130531063107223622) (lf 135804116164807) (lf 135804116164807)) (node (lf 17248952545) (lf 118758262374436) (lf 17248952545) (lf 17248952545))) (node (node (lf 7896026202252887867526) (lf 900818886352863267) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 35737953558581) (lf 8855247897879028072492) (lf 35737953558581) (lf 35737953558581)) (node (lf 106994141370981130044981282) (lf 8560027915313891016712) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3424553) (lf 17181638744) (lf 3424553) (lf 3424553)))) (node (node (node (lf 13221568645) (lf 3408225) (lf 127555160834104) (lf 13221568645)) (node (lf 30239724199943) (lf 1080943082922639376) (lf 30239724199943) (lf 30239724199943)) (node (lf 1026930679425286276) (lf 882790748243132424) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15906726059) (lf 666610813934665742) (lf 15906726059) (lf 15906726059))) (node (node (lf 24740957888523) (lf 819744752043212816) (lf 8707836089169320017990) (lf 24740957888523)) (node (lf 25841409253391) (lf 7379481339386699038744) (lf 25841409253391) (lf 25841409253391)) (node (lf 16040845455) (lf 138000521789476) (lf 16040845455) (lf 16040845455)) (node (lf 2007157) (lf 1153040261795479572) (lf 2007157) (lf 2007157))) (node (node (lf 14161191059) (lf 1080971123422527516) (lf 14161191059) (lf 14161191059)) (node (lf 64324987412517) (lf 8265042150715703230492) (lf 64324987412517) (lf 64324987412517)) (node (lf 6510288969) (lf 140754334580840) (lf 6510288969) (lf 6510288969)) (node (lf 3514795) (lf 1441848) (lf 3514795) (lf 3514795))) (node (node (lf 10330573028832560988180) (lf 963870386754863158) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 172627352502314) (lf 6715425586424339398702) (lf 172627352502314) (lf 172627352502314)) (node (lf 1876069) (lf 972874285662797832) (lf 1876069) (lf 1876069)) (node (lf 3326259) (lf 8560036937906308562980) (lf 3326259) (lf 3326259)))) (node (node (node (lf 2617434119) (lf 3342697) (lf 130853695766608) (lf 2617434119)) (node (lf 31338833174537) (lf 6715425569931664982032) (lf 31338833174537) (lf 31338833174537)) (node (lf 44535120453701) (lf 16845488142) (lf 44535120453701) (lf 44535120453701)) (node (lf 1080994218402152620) (lf 792723703900438542) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 95118293082253) (lf 89620398538776) (lf 1153052360986968152) (lf 95118293082253)) (node (lf 131403519221903) (lf 7896071238244798824472) (lf 131403519221903) (lf 131403519221903)) (node (lf 712787) (lf 1130511269750145062) (lf 712787) (lf 712787)) (node (lf 16577880279) (lf 6125057705276382412822) (lf 16577880279) (lf 16577880279))) (node (node (lf 99516339626131) (lf 810742501865848876) (lf 99516339626131) (lf 99516339626131)) (node (lf 134702322458773) (lf 864790088797028392) (lf 134702322458773) (lf 134702322458773)) (node (lf 1827037) (lf 666607515399782408) (lf 1827037) (lf 1827037)) (node (lf 3522833) (lf 15972810808) (lf 3522833) (lf 3522833))) (node (node (lf 1269899) (lf 1080969471201927232) (lf 1269899) (lf 1269899)) (node (lf 9224227824150015983770) (lf 8855337970971087274030) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 15906676933) (lf 1153029265873731592) (lf 15906676933) (lf 15906676933)) (node (lf 3522875) (lf 7969876235535350530084) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1138821) (lf 3457353) (lf 882802295128490022) (lf 1138821)) (node (lf 352291) (lf 684626310882066448) (lf 352291) (lf 352291)) (node (lf 12819292335) (lf 8855301946572114755638) (lf 12819292335) (lf 12819292335)) (node (lf 15638257831) (lf 1153055654153191432) (lf 15638257831) (lf 15638257831))) (node (node (lf 79791760533807327459983364) (lf 3187075) (lf 127550328799288) (lf 79791760533807327459983364)) (node (lf 15772016811) (lf 6346382606463792283672) (lf 15772016811) (lf 15772016811)) (node (lf 99135754527527676485877768) (lf 16845668388) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 62129722695761) (lf 675621313334919188) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 11745222795) (lf 1008913529116033048) (lf 11745222795) (lf 11745222795)) (node (lf 132504104607917) (lf 7084324429206577840156) (lf 132504104607917) (lf 132504104607917)) (node (lf 65426915254295) (lf 138004682096696) (lf 65426915254295) (lf 65426915254295)) (node (lf 140753864818904) (lf 8560172038198548529174) (lf 140753864818904) (lf 140753864818904))) (node (node (lf 5838921751) (lf 963865983540641827) (lf 5838921751) (lf 5838921751)) (node (lf 11437512781245968695318) (lf 6641611587432091074604) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 193520556769360) (lf 107761266884616) (lf 193520556769360) (lf 193520556769360)) (node (lf 3522847) (lf 14496235600) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1409359877) (lf 3359063) (lf 140748629082150) (lf 1409359877)) (node (lf 99517413499013) (lf 7379400270195359711248) (lf 99517413499013) (lf 99517413499013)) (node (lf 565315) (lf 8855446079352376918102) (lf 565315) (lf 565315)) (node (lf 13282160193960214593576) (lf 134149814779916) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 900803498022609028) (lf 10939293736) (lf 140750642348100) (lf 900803498022609028)) (node (lf 130304812916909) (lf 1080947480969150488) (lf 130304812916909) (lf 130304812916909)) (node (lf 1044953874296242312) (lf 16846225512) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 1153054011731837104) (lf 747678905762365460) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 792713258540826760) (lf 900809546141335580) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 12282405043) (lf 8264952078723155656732) (lf 12282405043) (lf 12282405043)) (node (lf 8191327264458147414166) (lf 138003205521488) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 141303352131776) (lf 134151425392676) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 13745439023113) (lf 963869287243235380) (lf 13745439023113) (lf 13745439023113)) (node (lf 35737953558553) (lf 8264961094718503436332) (lf 35737953558553) (lf 35737953558553)) (node (lf 1876163) (lf 792724803009429512) (lf 1876163) (lf 1876163)) (node (lf 3326251) (lf 135255500439656) (lf 3326251) (lf 3326251)))) (node (node (node (lf 11074183301) (lf 3539297) (lf 17181311032) (lf 11074183301)) (node (lf 88859811120682653817520134) (lf 7084324422609508073488) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 98531217821732469624815622) (lf 137997836746760) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7315742765) (lf 675618013189423118) (lf 7315742765) (lf 7315742765))) (node (node (lf 24740957888517) (lf 963849490866135056) (lf 1153051260267364422) (lf 24740957888517)) (node (lf 1360112928808026126) (lf 6715425574329711493144) (lf 1360112928808026126) (lf 1360112928808026126)) (node (lf 15973728398) (lf 891802896575283236) (lf 15973728398) (lf 15973728398)) (node (lf 7852564533) (lf 91269531746326) (lf 7852564533) (lf 7852564533))) (node (node (lf 1220629) (lf 100066497314856) (lf 1220629) (lf 1220629)) (node (lf 64324987297813) (lf 8855446047466539712540) (lf 64324987297813) (lf 64324987297813)) (node (lf 12691792317210438467608) (lf 76974940848136) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3293449) (lf 15570698344) (lf 3293449) (lf 3293449))) (node (node (lf 84122774184073) (lf 1080963977066709046) (lf 84122774184073) (lf 84122774184073)) (node (lf 1548443) (lf 8264952088618760306734) (lf 1548443) (lf 1548443)) (node (lf 7047258149) (lf 882780298319167496) (lf 7047258149) (lf 7047258149)) (node (lf 3359031) (lf 891809494249029668) (lf 3359031) (lf 3359031)))) (node (node (node (lf 10134560903) (lf 3309933) (lf 140751985311832) (lf 10134560903)) (node (lf 57728185999397) (lf 8264952072126085890064) (lf 57728185999397) (lf 57728185999397)) (node (lf 48933703852103) (lf 1130494775867523092) (lf 48933703852103) (lf 48933703852103)) (node (lf 7584210991) (lf 7969732108252646506510) (lf 7584210991) (lf 7584210991))) (node (node (lf 10537246853) (lf 783709901133471768) (lf 10537246853) (lf 10537246853)) (node (lf 131404458746023) (lf 8265042148516679974936) (lf 131404458746023) (lf 131404458746023)) (node (lf 16309182611) (lf 1130533259983028262) (lf 16309182611) (lf 16309182611)) (node (lf 16577650871) (lf 7305649325995941199894) (lf 16577650871) (lf 16577650871))) (node (node (lf 99516339626117) (lf 864785697394393132) (lf 99516339626117) (lf 99516339626117)) (node (lf 1098977826827436180) (lf 1080962874132037672) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1827027) (lf 8559955857719852957704) (lf 1827027) (lf 1827027)) (node (lf 3277079) (lf 108864805060676) (lf 3277079) (lf 3277079))) (node (node (lf 156134677913620) (lf 1008916274136809539) (lf 156134677913620) (lf 156134677913620)) (node (lf 4362575901) (lf 7084369478396991160372) (lf 4362575901) (lf 4362575901)) (node (lf 15369543845) (lf 8707754990291166740488) (lf 15369543845) (lf 15369543845)) (node (lf 3440961) (lf 9076680879959936892964) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1138823) (lf 3293515) (lf 1044931881714122790) (lf 1138823)) (node (lf 1400995) (lf 6715299469142098378768) (lf 1400995) (lf 1400995)) (node (lf 175926223011896) (lf 8265105215404137693238) (lf 175926223011896) (lf 175926223011896)) (node (lf 16577781959) (lf 6051198665889813790732) (lf 16577781959) (lf 16577781959))) (node (node (lf 79791760605869320014209028) (lf 3416479) (lf 1062977062656868408) (lf 79791760605869320014209028)) (node (lf 59926403915789) (lf 7084252369413516525592) (lf 59926403915789) (lf 59926403915789)) (node (lf 128107668906183) (lf 2056368) (lf 128107668906183) (lf 128107668906183)) (node (lf 132507192107241) (lf 9932570644) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 9346855575561) (lf 107212853018652) (lf 9346855575561) (lf 9346855575561)) (node (lf 1080969475564880044) (lf 8855211860285916020764) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 12617969311018801217558) (lf 138001863278660) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 208914994790460) (lf 1153040261929697302) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 100615582834823) (lf 1008901980485607470) (lf 100615582834823) (lf 100615582834823)) (node (lf 105015642742935) (lf 7895990184446622285868) (lf 105015642742935) (lf 105015642742935)) (node (lf 123709958095064) (lf 127552476479496) (lf 123709958095064) (lf 123709958095064)) (node (lf 3260709) (lf 16375513168) (lf 3260709) (lf 3260709)))) (node (node (node (lf 2483134469) (lf 3277145) (lf 1153049059096592422) (lf 2483134469)) (node (lf 1026919682631049378) (lf 774698303698042896) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1614019) (lf 10402988040) (lf 1614019) (lf 1614019)) (node (lf 15638241481) (lf 738667308461096972) (lf 15638241481) (lf 15638241481))) (node (node (lf 5033287691) (lf 734172510832263184) (lf 1153052359644790852) (lf 5033287691)) (node (lf 130303739076749) (lf 7084324427007554584600) (lf 130303739076749) (lf 130303739076749)) (node (lf 15906414733) (lf 16846274670) (lf 15906414733) (lf 15906414733)) (node (lf 7852679219) (lf 81369229623316) (lf 7852679219) (lf 7852679219))) (node (node (lf 96766755192968) (lf 963856087936163868) (lf 96766755192968) (lf 96766755192968)) (node (lf 16308953267) (lf 7896026204447548293148) (lf 16308953267) (lf 16308953267)) (node (lf 9076798001593970114710) (lf 138005084799056) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3219847) (lf 11140530214) (lf 3219847) (lf 3219847))) (node (node (lf 48929945346057) (lf 1008913530995081268) (lf 48929945346057) (lf 48929945346057)) (node (lf 31339638497305) (lf 8265006130714777223212) (lf 31339638497305) (lf 31339638497305)) (node (lf 1892547) (lf 8560036922513145774088) (lf 1892547) (lf 1892547)) (node (lf 3457325) (lf 135255903092846) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1105927) (lf 3260771) (lf 140750643134532) (lf 1105927)) (node (lf 819750800901554310) (lf 8855211853688846254096) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 13490512007) (lf 1130533257969762312) (lf 13490512007) (lf 13490512007)) (node (lf 13429734148749317144620) (lf 11812323342) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 95117487743115) (lf 1008885487810928656) (lf 140751984590928) (lf 95117487743115)) (node (lf 97318524510375) (lf 8264952076524132401176) (lf 97318524510375) (lf 97318524510375)) (node (lf 62127843385361) (lf 1130533259848810532) (lf 62127843385361) (lf 62127843385361)) (node (lf 134706416615604) (lf 108861718052886) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 29139004497941) (lf 123151745089571) (lf 29139004497941) (lf 29139004497941)) (node (lf 93091568025196665124454420) (lf 963864884028997672) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 14564384969) (lf 6051171642093026263048) (lf 14564384969) (lf 14564384969)) (node (lf 3244301) (lf 16510222454) (lf 3244301) (lf 3244301))) (node (node (lf 84122707067016) (lf 963875879145439267) (lf 84122707067016) (lf 84122707067016)) (node (lf 1564827) (lf 8264961095818015064110) (lf 1564827) (lf 1564827)) (node (lf 7852564549) (lf 1062924286098341896) (lf 7852564549) (lf 7852564549)) (node (lf 3211577) (lf 882795691481956388) (lf 3211577) (lf 3211577)))) (node (node (node (lf 11208351879) (lf 3244399) (lf 1108013063494090856) (lf 11208351879)) (node (lf 10920940896786378440740) (lf 8855256889685120040976) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 48933166964745) (lf 1130512368053829652) (lf 48933166964745) (lf 48933166964745)) (node (lf 16175194347) (lf 8560036925811680657422) (lf 16175194347) (lf 16175194347))) (node (node (lf 1171471) (lf 819744752580083736) (lf 1171471) (lf 1171471)) (node (lf 8781505959783715651750) (lf 8855446045267516456984) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 7852466245) (lf 1130538757541249062) (lf 7852466245) (lf 7852466245)) (node (lf 16577896681) (lf 792724803948953622) (lf 16577896681) (lf 16577896681))) (node (node (lf 810731505810817156) (lf 1008900880973791267) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 31339772796967) (lf 1008906378532012072) (lf 31339772796967) (lf 31339772796967)) (node (lf 1728667) (lf 6124994647185017716744) (lf 1728667) (lf 1728667)) (node (lf 3424537) (lf 129755526299716) (lf 3424537) (lf 3424537))) (node (node (lf 990878240020267148) (lf 1008923970718318627) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 499765) (lf 7896071253637961613364) (lf 499765) (lf 499765)) (node (lf 7986815079) (lf 972852292208951304) (lf 7986815079) (lf 7986815079)) (node (lf 3547567) (lf 9002902910864219226148) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1204363) (lf 3244369) (lf 140749300875302) (lf 1204363)) (node (lf 24741763391493) (lf 8264825971336519286800) (lf 24741763391493) (lf 24741763391493)) (node (lf 141300197744817) (lf 8265042170506912530496) (lf 141300197744817) (lf 141300197744817)) (node (lf 1908841) (lf 90169349013516) (lf 1908841) (lf 1908841))) (node (node (lf 84122371432581) (lf 3539325) (lf 1108019656671526968) (lf 84122371432581)) (node (lf 11068532865973856059404) (lf 8855139800492854706200) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 119310502109321) (lf 16845930564) (lf 119310502109321) (lf 119310502109321)) (node (lf 132507192074417) (lf 129752305074196) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1224988445433233416) (lf 783712100156727324) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 1080969475564863632) (lf 7379481341585722294300) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 122610110881991) (lf 1071964473856475204) (lf 122610110881991) (lf 122610110881991)) (node (lf 25636552814) (lf 11006312484) (lf 25636552814) (lf 25636552814))) (node (node (lf 118209782145159) (lf 819754092724666420) (lf 118209782145159) (lf 118209782145159)) (node (lf 1107989974220161174) (lf 7084360466799689891884) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 140752589652184) (lf 17180983304) (lf 140752589652184) (lf 140752589652184)) (node (lf 3227943) (lf 129756868477016) (lf 3227943) (lf 3227943)))) (node (node (node (lf 4630814725) (lf 3490139) (lf 107763951239224) (lf 4630814725)) (node (lf 1368103) (lf 864770297587630096) (lf 1368103) (lf 1368103)) (node (lf 11953940559313576148996) (lf 747682759421771784) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7315742795) (lf 9076545758776975998988) (lf 7315742795) (lf 7315742795))) (node (node (lf 765696608578928779) (lf 774708755769425936) (lf 1062958370958999622) (lf 765696608578928779)) (node (lf 8707709976289488486540) (lf 8855211858086892765208) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 15839494284) (lf 2097307) (lf 15839494284) (lf 15839494284)) (node (lf 16443662515) (lf 891794095449096212) (lf 16443662515) (lf 16443662515))) (node (node (lf 3422724115) (lf 1008892084880957468) (lf 3422724115) (lf 3422724115)) (node (lf 31339638579237) (lf 7896071240443822080028) (lf 31339638579237) (lf 31339638579237)) (node (lf 5973401625) (lf 1071975468972752984) (lf 5973401625) (lf 5973401625)) (node (lf 3326211) (lf 130853024677926) (lf 3326211) (lf 3326211))) (node (node (lf 48932092846101) (lf 864791188308672547) (lf 48932092846101) (lf 48932092846101)) (node (lf 11511056563710483300376) (lf 8855337969871575646252) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 1925283) (lf 96766150508552) (lf 1925283) (lf 1925283)) (node (lf 3457327) (lf 17181884534) (lf 3457327) (lf 3457327)))) (node (node (node (lf 4764803079) (lf 3211625) (lf 140750777352262) (lf 4764803079)) (node (lf 8486322024707295297670) (lf 7379481334988652527632) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14430036103) (lf 1130484879725854732) (lf 14430036103) (lf 14430036103)) (node (lf 16175177957) (lf 127552879132686) (lf 16175177957) (lf 16175177957))) (node (node (lf 11610988683) (lf 1080953530431176720) (lf 140753998102608) (lf 11610988683)) (node (lf 97318524477583) (lf 7896026202248525037592) (lf 97318524477583) (lf 97318524477583)) (node (lf 1513271052884049936) (lf 1130538757407031332) (lf 1513271052884049936) (lf 1513271052884049936)) (node (lf 7986798679) (lf 129752439291926) (lf 7986798679) (lf 7986798679))) (node (node (lf 1946329093) (lf 783720896249823267) (lf 1946329093) (lf 1946329093)) (node (lf 134702322573461) (lf 900815587817930792) (lf 134702322573461) (lf 134702322573461)) (node (lf 15101272217) (lf 8559928836122088685576) (lf 15101272217) (lf 15101272217)) (node (lf 3244303) (lf 655416) (lf 3244303) (lf 3244303))) (node (node (lf 118757524684936) (lf 1008911880586788928) (lf 118757524684936) (lf 118757524684936)) (node (lf 2056371) (lf 8265006131814288850990) (lf 2056371) (lf 2056371)) (node (lf 16443580645) (lf 882780299124572168) (lf 16443580645) (lf 16443580645)) (node (lf 3391803) (lf 1098968476816965668) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13356032135) (lf 3457393) (lf 140753327489132) (lf 13356032135)) (node (lf 1400875) (lf 8855301925681393827856) (lf 1400875) (lf 1400875)) (node (lf 44535120437257) (lf 1130537656821645332) (lf 44535120437257) (lf 44535120437257)) (node (lf 16175194287) (lf 1044913185855307790) (lf 16175194287) (lf 16175194287))) (node (node (lf 3154239499) (lf 900803493190197272) (lf 3154239499) (lf 3154239499)) (node (lf 8781505959233624260750) (lf 819740897712603164) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1531287650886631492) (lf 16845766736) (lf 1531287650886631492) (lf 1531287650886631492)) (node (lf 17248985321) (lf 972874286602321942) (lf 17248985321) (lf 17248985321))) (node (node (lf 1677910035) (lf 1080958479508570156) (lf 1677910035) (lf 1677910035)) (node (lf 65424767508519) (lf 1008911876090232872) (lf 65424767508519) (lf 65424767508519)) (node (lf 1810589) (lf 7305586267904576503816) (lf 1810589) (lf 1810589)) (node (lf 3473693) (lf 17181474884) (lf 3473693) (lf 3473693))) (node (node (lf 19193315342) (lf 1080981569252753494) (lf 19193315342) (lf 19193315342)) (node (lf 12953559221) (lf 8265042163909842763828) (lf 12953559221) (lf 12953559221)) (node (lf 7449927751) (lf 140746615816200) (lf 7449927751) (lf 7449927751)) (node (lf 3293509) (lf 8707908128071660404772) (lf 3293509) (lf 3293509)))))) (node (node (node (node (node (lf 286739) (lf 3260743) (lf 1153052357497307172) (lf 286739)) (node (lf 1335331) (lf 1080987063388209219) (lf 1335331) (lf 1335331)) (node (lf 12684992669) (lf 7379562420672666271798) (lf 12684992669) (lf 12684992669)) (node (lf 16040927463) (lf 9076842994153359736840) (lf 16040927463) (lf 16040927463))) (node (node (lf 40133852274697) (lf 3277175) (lf 1044942872669356088) (lf 40133852274697)) (node (lf 11611234443) (lf 8855401004873196158992) (lf 11611234443) (lf 11611234443)) (node (lf 48933703852041) (lf 1130512368188047382) (lf 48933703852041) (lf 48933703852041)) (node (lf 62129856946281) (lf 1153052356020912142) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 96216999387271) (lf 1008889885857439768) (lf 96216999387271) (lf 96216999387271)) (node (lf 132504104607919) (lf 6420241642551826022428) (lf 132504104607919) (lf 132504104607919)) (node (lf 48934106587207) (lf 127553751547960) (lf 48934106587207) (lf 48934106587207)) (node (lf 140753999134936) (lf 82468741251094) (lf 140753999134936) (lf 140753999134936))) (node (node (lf 5838659603) (lf 864786796906020910) (lf 5838659603) (lf 5838659603)) (node (lf 65424633159703) (lf 1008923970718318632) (lf 65424633159703) (lf 65424633159703)) (node (lf 193520556769360) (lf 91268592222216) (lf 193520556769360) (lf 193520556769360)) (node (lf 3440927) (lf 134153707094086) (lf 3440927) (lf 3440927)))) (node (node (node (lf 7158066364012550996100) (lf 3391829) (lf 140748628885542) (lf 7158066364012550996100)) (node (lf 88255274378863047984037892) (lf 6641530507245635469328) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1153027620231151792) (lf 8265105225299742343240) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 108807456308923179341512744) (lf 118756651761676) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 900799099506311300) (lf 3473791) (lf 1153030369411907652) (lf 900799099506311300)) (node (lf 97318390243469) (lf 864774695634141208) (lf 97318390243469) (lf 97318390243469)) (node (lf 1044945627757707400) (lf 14496784472) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 141303419314353) (lf 7231862348601457147924) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 97316511015053) (lf 819744752848519196) (lf 97316511015053) (lf 97316511015053)) (node (lf 3691405331) (lf 7084360458003596869660) (lf 3691405331) (lf 3691405331)) (node (lf 135804116164759) (lf 1130537660177088582) (lf 135804116164759) (lf 135804116164759)) (node (lf 17248952513) (lf 127554355527716) (lf 17248952513) (lf 17248952513))) (node (node (lf 963870386017198214) (lf 900818892459933748) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 31339772813353) (lf 7084369473998944649260) (lf 31339772813353) (lf 31339772813353)) (node (lf 1892581) (lf 8781388844198808289288) (lf 1892581) (lf 1892581)) (node (lf 3457321) (lf 129757942218856) (lf 3457321) (lf 3457321)))) (node (node (node (lf 10000375941) (lf 3473761) (lf 129754184122424) (lf 10000375941)) (node (lf 56628540203047) (lf 6420241635954756255760) (lf 56628540203047) (lf 56628540203047)) (node (lf 1630279) (lf 1130511267736879112) (lf 1630279) (lf 1630279)) (node (lf 1126030764565946538) (lf 82472901722126) (lf 1126030764565946538) (lf 1126030764565946538))) (node (node (lf 15944059559941) (lf 864780748316999696) (lf 1153040265150922822) (lf 15944059559941)) (node (lf 61026049810471) (lf 7895990173451506008088) (lf 61026049810471) (lf 61026049810471)) (node (lf 15973728454) (lf 90170355810340) (lf 15973728454) (lf 15973728454)) (node (lf 958579) (lf 9003056024455457079316) (lf 958579) (lf 958579))) (node (node (lf 12013723795) (lf 94568939094056) (lf 12013723795) (lf 12013723795)) (node (lf 31339638464533) (lf 8855337961075482624028) (lf 31339638464533) (lf 31339638464533)) (node (lf 6510288921) (lf 1130537662861443182) (lf 6510288921) (lf 6510288921)) (node (lf 3547567) (lf 13154779204) (lf 3547567) (lf 3547567))) (node (node (lf 84628054252196339615170568) (lf 1008906378532012067) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 1564861) (lf 7084360467899201519662) (lf 1564861) (lf 1564861)) (node (lf 7315726437) (lf 1044931879700856840) (lf 7315726437) (lf 7315726437)) (node (lf 3375413) (lf 8707610890496253411364) (lf 3375413) (lf 3375413)))) (node (node (node (lf 4764917767) (lf 3178861) (lf 17181311056) (lf 4764917767)) (node (lf 57728185999399) (lf 7084360451406527102992) (lf 57728185999399) (lf 57728185999399)) (node (lf 48933166964805) (lf 10403086356) (lf 48933166964805) (lf 48933166964805)) (node (lf 1957999) (lf 738668407972724750) (lf 1957999) (lf 1957999))) (node (node (lf 10537279629) (lf 83567380332568) (lf 1153055659521900632) (lf 10537279629)) (node (lf 96218744414351) (lf 8265006119719660945432) (lf 96218744414351) (lf 96218744414351)) (node (lf 942163) (lf 137999850012710) (lf 942163) (lf 942163)) (node (lf 16577880247) (lf 792723704437309462) (lf 16577880247) (lf 16577880247))) (node (node (lf 86321931657349) (lf 878300894926897196) (lf 86321931657349) (lf 86321931657349)) (node (lf 846776247694688404) (lf 900818886352863272) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1810643) (lf 7231790284410349322248) (lf 1810643) (lf 1810643)) (node (lf 3490067) (lf 16375513144) (lf 3490067) (lf 3490067))) (node (node (lf 1286173) (lf 963880277192015939) (lf 1286173) (lf 1286173)) (node (lf 1548349) (lf 8265105211006091182126) (lf 1548349) (lf 1548349)) (node (lf 15906676901) (lf 891787498379329544) (lf 15906676901) (lf 15906676901)) (node (lf 3350935) (lf 8560172045895129923620) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1204357) (lf 3162443) (lf 891809494383247398) (lf 1204357)) (node (lf 417827) (lf 6346364587667236257808) (lf 417827) (lf 417827)) (node (lf 105565935550638) (lf 7896107283534492270646) (lf 105565935550638) (lf 105565935550638)) (node (lf 16577847527) (lf 78074720927756) (lf 16577847527) (lf 16577847527))) (node (node (lf 79791760605864921497911300) (lf 3219847) (lf 17180524600) (lf 79791760605864921497911300)) (node (lf 1417261) (lf 6420169582758764707864) (lf 1417261) (lf 1417261)) (node (lf 119310502125765) (lf 11141341222) (lf 119310502125765) (lf 119310502125765)) (node (lf 1657386792662171752) (lf 90169885884436) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 11745222791) (lf 1080947480969109528) (lf 11745222791) (lf 11745222791)) (node (lf 132503030833297) (lf 7379472334386467536924) (lf 132503030833297) (lf 132503030833297)) (node (lf 65426781003799) (lf 138005084799032) (lf 65426781003799) (lf 65426781003799)) (node (lf 2056435) (lf 1153029266813255702) (lf 2056435) (lf 2056435))) (node (node (lf 84023517546404981246148614) (lf 963865988708352046) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 11437512780695877238806) (lf 6715398563727063498796) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 141302345490649) (lf 108860778528776) (lf 141302345490649) (lf 141302345490649)) (node (lf 3178789) (lf 15570108496) (lf 3178789) (lf 3178789)))) (node (node (node (lf 2483101701) (lf 3408215) (lf 8560262118987189125158) (lf 2483101701)) (node (lf 125906229502117) (lf 7895909104260166680592) (lf 125906229502117) (lf 125906229502117)) (node (lf 581699) (lf 698139315229851656) (lf 581699) (lf 581699)) (node (lf 16175145191) (lf 135249326424076) (lf 16175145191) (lf 16175145191))) (node (node (lf 1138699) (lf 131952334995523) (lf 8560262135479863541828) (lf 1138699)) (node (lf 130304007577741) (lf 6420241640352802766872) (lf 130304007577741) (lf 130304007577741)) (node (lf 1486246156182241290) (lf 15838961772) (lf 1486246156182241290) (lf 1486246156182241290)) (node (lf 1153054011731804336) (lf 96766955814932) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 79724123619464) (lf 900805692213452828) (lf 79724123619464) (lf 79724123619464)) (node (lf 12148170899) (lf 8855247889082935050268) (lf 12148170899) (lf 12148170899)) (node (lf 9076798002144061571222) (lf 127553751547984) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3162371) (lf 135250937036836) (lf 3162371) (lf 3162371))) (node (node (lf 31337759301653) (lf 1008905279020367907) (lf 31337759301653) (lf 31337759301653)) (node (lf 31339772715033) (lf 8855256905078282829868) (lf 31339772715033) (lf 31339772715033)) (node (lf 1876131) (lf 747672308692598792) (lf 1876131) (lf 1876131)) (node (lf 3375405) (lf 17181769832) (lf 3375405) (lf 3375405)))) (node (node (node (lf 13221666949) (lf 3162467) (lf 107763951337540) (lf 13221666949)) (node (lf 88859811120685952352403462) (lf 7379472327789397770256) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12027736550504384708614) (lf 972862740790706184) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7584194661) (lf 8559964868217642598414) (lf 7584194661) (lf 7584194661))) (node (node (lf 9887580933094851559428) (lf 963859940119330832) (lf 1153055658313941062) (lf 9887580933094851559428)) (node (lf 1360147563759878182) (lf 7084360455804573614104) (lf 1360147563759878182) (lf 1360147563759878182)) (node (lf 130856783495310) (lf 1130512369127571492) (lf 130856783495310) (lf 130856783495310)) (node (lf 958517) (lf 11812388886) (lf 958517) (lf 958517))) (node (node (lf 15944596496403) (lf 105564055535656) (lf 15944596496403) (lf 15944596496403)) (node (lf 93089501971846011145191444) (lf 810742494416699432) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 123709622509769) (lf 9076428662987640897544) (lf 123709622509769) (lf 123709622509769)) (node (lf 3326217) (lf 15839133804) (lf 3326217) (lf 3326217))) (node (node (lf 119307280507029) (lf 900825489529700416) (lf 119307280507029) (lf 119307280507029)) (node (lf 2056381) (lf 8855247898978539700270) (lf 2056381) (lf 2056381)) (node (lf 7852630117) (lf 891787497708126216) (lf 7852630117) (lf 7852630117)) (node (lf 3408183) (lf 1062946280089419812) (lf 3408183) (lf 3408183)))) (node (node (node (lf 11208302727) (lf 3342701) (lf 1062977067220303976) (lf 11208302727)) (node (lf 57727112224777) (lf 8855247882485865283600) (lf 57727112224777) (lf 57727112224777)) (node (lf 57729796874311) (lf 138000521658388) (lf 57729796874311) (lf 57729796874311)) (node (lf 7449960495) (lf 8560027918612425900046) (lf 7449960495) (lf 7449960495))) (node (node (lf 11610988677) (lf 783715955561054232) (lf 11610988677) (lf 11610988677)) (node (lf 131403384938639) (lf 8855337958876459368472) (lf 131403384938639) (lf 131403384938639)) (node (lf 1089988771729391762) (lf 1071947981182058534) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 135805995245751) (lf 8560027923010472411158) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 6641530511650192507012) (lf 963864884028997667) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 9002857884217955877012) (lf 864791188308672552) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 2056415) (lf 9002677715489687502856) (lf 2056415) (lf 2056415)) (node (lf 3326231) (lf 13153992772) (lf 3326231) (lf 3326231))) (node (node (lf 156134677913612) (lf 1008916280780783688) (lf 156134677913612) (lf 156134677913612)) (node (lf 532541) (lf 8264961099116549947444) (lf 532541) (lf 532541)) (node (lf 9003074085041038983332) (lf 9002902895471056437256) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3473729) (lf 1153029267752779812) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1204359) (lf 3342667) (lf 1062946280223637542) (lf 1204359)) (node (lf 1466531) (lf 7084234350616960499728) (lf 1466531) (lf 1466531)) (node (lf 175926223011896) (lf 8855401025763917086774) (lf 175926223011896) (lf 175926223011896)) (node (lf 16577781927) (lf 666609714423037964) (lf 16577781927) (lf 16577781927))) (node (node (lf 84122371432583) (lf 3441021) (lf 140753058463800) (lf 84122371432583)) (node (lf 11068316684945203691532) (lf 7379400274593406222360) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 119310502125705) (lf 1269816) (lf 119310502125705) (lf 119310502125705)) (node (lf 141303419363565) (lf 107762072190996) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 44531361898509) (lf 774704900767768604) (lf 44531361898509) (lf 44531361898509)) (node (lf 1080961229026328720) (lf 6641611578635998052380) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 12618104419557713788950) (lf 1130522266879852612) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 25502318652) (lf 1153051257046138902) (lf 25502318652) (lf 25502318652))) (node (node (lf 118207768879239) (lf 1008913530592428078) (lf 118207768879239) (lf 118207768879239)) (node (lf 135801968320663) (lf 8264925065921484406828) (lf 135801968320663) (lf 135801968320663)) (node (lf 1153045214564942040) (lf 129751499767816) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3309861) (lf 16509747280) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4630618117) (lf 3359067) (lf 1153051258119880742) (lf 4630618117)) (node (lf 1026915284114751620) (lf 783705503087001616) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1630403) (lf 16845438984) (lf 1630403) (lf 1630403)) (node (lf 16175145161) (lf 7231862344203410636812) (lf 16175145161) (lf 16175145161))) (node (node (lf 9597722763) (lf 878287698908119056) (lf 1153055658179723332) (lf 9597722763)) (node (lf 6936768500368374268044) (lf 7379472332187444281368) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 15839494340) (lf 16846323828) (lf 15839494340) (lf 15839494340)) (node (lf 7986896947) (lf 1098959680723943444) (lf 7986896947) (lf 7986896947))) (node (node (lf 96766755176584) (lf 963877533110681628) (lf 96766755176584) (lf 96766755176584)) (node (lf 16308920467) (lf 8264961085922410414108) (lf 16308920467) (lf 16308920467)) (node (lf 1777753) (lf 138005219033168) (lf 1777753) (lf 1777753)) (node (lf 3227907) (lf 11140726822) (lf 3227907) (lf 3227907))) (node (node (lf 48932092846103) (lf 1080962874132037667) (lf 48932092846103) (lf 48932092846103)) (node (lf 35737953443865) (lf 8855301941074556616748) (lf 35737953443865) (lf 35737953443865)) (node (lf 1892515) (lf 8707610875103090622472) (lf 1892515) (lf 1892515)) (node (lf 3506477) (lf 17181818990) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1006706695) (lf 3309923) (lf 972886382975057990) (lf 1006706695)) (node (lf 1035927981531652258) (lf 6641611572038928285712) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 127008023060679) (lf 1130537656016338952) (lf 127008023060679) (lf 127008023060679)) (node (lf 16175177963) (lf 9529917454) (lf 16175177963) (lf 16175177963))) (node (node (lf 9731940491) (lf 1008885487811190800) (lf 1062977062656868432) (lf 9731940491)) (node (lf 97318524510351) (lf 8855247886883911794712) (lf 97318524510351) (lf 97318524510351)) (node (lf 62128917192721) (lf 1071946881670430756) (lf 62128917192721) (lf 62128917192721)) (node (lf 2023543) (lf 10066984982) (lf 2023543) (lf 2023543))) (node (node (lf 1946361877) (lf 123156241842216) (lf 1946361877) (lf 1946361877)) (node (lf 93091568025198314593222676) (lf 1008900880973791272) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 119311441666201) (lf 6124958618387998687240) (lf 119311441666201) (lf 119311441666201)) (node (lf 3293453) (lf 2097328) (lf 3293453) (lf 3293453))) (node (node (lf 972861642219094152) (lf 963875884313002048) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 2056383) (lf 8855256906177794457646) (lf 2056383) (lf 2056383)) (node (lf 7852564517) (lf 1098953083654176776) (lf 7852564517) (lf 7852564517)) (node (lf 3277113) (lf 972867685371543588) (lf 3277113) (lf 3277113)))) (node (node (node (lf 13355835527) (lf 3260783) (lf 140753059053672) (lf 13355835527)) (node (lf 10920940888539839889416) (lf 7379562399781945344016) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 57729259986953) (lf 137998642053140) (lf 57729259986953) (lf 57729259986953)) (node (lf 132507192090799) (lf 96766553161742) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1140973579) (lf 864780748853870616) (lf 1140973579) (lf 1140973579)) (node (lf 8781442908838841073806) (lf 774704900767809564) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 5973254165) (lf 140754334040102) (lf 5973254165) (lf 5973254165)) (node (lf 17249001705) (lf 7305658333195195957270) (lf 17249001705) (lf 17249001705))) (node (node (lf 810733704834072708) (lf 1008900885470511148) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 31339772796951) (lf 1080963973643681832) (lf 31339772796951) (lf 31339772796951)) (node (lf 1126021967398977690) (lf 792716006916276232) (lf 1126021967398977690) (lf 1126021967398977690)) (node (lf 3375389) (lf 130855037943876) (lf 3375389) (lf 3375389))) (node (node (lf 990895282651873428) (lf 1008923970718318659) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 4094009373) (lf 8265006135112823734324) (lf 4094009373) (lf 4094009373)) (node (lf 7047274567) (lf 1044909887320621064) (lf 7047274567) (lf 7047274567)) (node (lf 3178821) (lf 1153030367264423972) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1335435) (lf 3260753) (lf 882796790993584166) (lf 1335435)) (node (lf 55528357437477) (lf 8855121781696298680336) (lf 55528357437477) (lf 55528357437477)) (node (lf 141300197728433) (lf 8855337980866691924032) (lf 141300197728433) (lf 141300197728433)) (node (lf 62129454243881) (lf 91268860657676) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 110511187370117) (lf 3359103) (lf 140753863868472) (lf 110511187370117)) (node (lf 11068532865973856010252) (lf 774702701744554008) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 128106595131529) (lf 13288824902) (lf 128106595131529) (lf 128106595131529)) (node (lf 141303419363505) (lf 134150351650836) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1225023080250851340) (lf 783715955829489692) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 1466419) (lf 7895990175650529263644) (lf 1466419) (lf 1466419)) (node (lf 135804250415303) (lf 1130538759554515012) (lf 135804250415303) (lf 135804250415303)) (node (lf 3129462) (lf 107763145932836) (lf 3129462) (lf 3129462))) (node (node (lf 819738705199775878) (lf 864790088797028387) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 1107986125593821334) (lf 7379508371979579588652) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 843877) (lf 6125057697579801018376) (lf 843877) (lf 843877)) (node (lf 3260711) (lf 130856380121176) (lf 3260711) (lf 3260711)))) (node (node (node (lf 9463472261) (lf 3539291) (lf 108863462883384) (lf 9463472261)) (node (lf 30239724216359) (lf 900799095143464976) (lf 30239724216359) (lf 30239724216359)) (node (lf 15369576645) (lf 1130494775062216712) (lf 15369576645) (lf 15369576645)) (node (lf 7315742763) (lf 9076680866765797359628) (lf 7315742763) (lf 7315742763))) (node (node (lf 1155085) (lf 878296495001272336) (lf 1107994367903793222) (lf 1155085)) (node (lf 8707709974640019669132) (lf 6641611576436974796824) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 129757137633420) (lf 2097403) (lf 129757137633420) (lf 129757137633420)) (node (lf 16577880275) (lf 8560181044298291658772) (lf 16577880275) (lf 16577880275))) (node (node (lf 3422740499) (lf 1008913529384468508) (lf 3422740499) (lf 3422740499)) (node (lf 31339638579221) (lf 8265006121918684200988) (lf 31339638579221) (lf 31339638579221)) (node (lf 53332287348809) (lf 1130537661385048152) (lf 53332287348809) (lf 53332287348809)) (node (lf 3416479) (lf 134151559610406) (lf 3416479) (lf 3416479))) (node (node (lf 48932092846089) (lf 864791194952532022) (lf 48932092846089) (lf 48932092846089)) (node (lf 499763) (lf 8265105209906579554348) (lf 499763) (lf 499763)) (node (lf 1990851) (lf 882802293115224072) (lf 1990851) (lf 1990851)) (node (lf 3506479) (lf 747687701855387684) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1543626759) (lf 3228009) (lf 118759067680848) (lf 1543626759)) (node (lf 31338833174565) (lf 7895990169053459496976) (lf 31338833174565) (lf 31338833174565)) (node (lf 127008023044231) (lf 10403020812) (lf 127008023044231) (lf 127008023044231)) (node (lf 132507057823917) (lf 135249460641806) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 86321394720901) (lf 1080971122617221136) (lf 8707908156658962727000) (lf 86321394720901)) (node (lf 131403519221927) (lf 8264961083723387158552) (lf 131403519221927) (lf 131403519221927)) (node (lf 1513271053890756624) (lf 140754334023716) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 7986798647) (lf 134150485868566) (lf 7986798647) (lf 7986798647))) (node (node (lf 3557007381) (lf 783720904101576748) (lf 3557007381) (lf 3557007381)) (node (lf 103915996881045) (lf 963865983540641832) (lf 103915996881045) (lf 103915996881045)) (node (lf 14564270233) (lf 1152999579059339272) (lf 14564270233) (lf 14564270233)) (node (lf 3375377) (lf 14496235576) (lf 3375377) (lf 3375377))) (node (node (lf 118757524668552) (lf 1008911876090257472) (lf 118757524668552) (lf 118757524668552)) (node (lf 1400987) (lf 8855301942174068244526) (lf 1400987) (lf 1400987)) (node (lf 15638241477) (lf 7969876220142187741192) (lf 15638241477) (lf 15638241477)) (node (lf 3440955) (lf 1107975676205924388) (lf 3440955) (lf 3440955)))) (node (node (node (lf 7305658333200028598407) (lf 3482023) (lf 1099009162774216814) (lf 7305658333200028598407)) (node (lf 3154485291) (lf 7896107262643771342864) (lf 3154485291) (lf 3154485291)) (node (lf 57730333745221) (lf 10403102742) (lf 57730333745221) (lf 57730333745221)) (node (lf 16040943791) (lf 140747018272782) (lf 16040943791) (lf 16040943791))) (node (node (lf 3154239495) (lf 963853888912646168) (lf 3154239495) (lf 3154239495)) (node (lf 106114751783085) (lf 864776894657396764) (lf 106114751783085) (lf 106114751783085)) (node (lf 1531272257321074708) (lf 138003206242392) (lf 1531272257321074708) (lf 1531272257321074708)) (node (lf 17248985305) (lf 1044931880640380950) (lf 17248985305) (lf 17248985305))) (node (node (lf 3691192343) (lf 810743593928343587) (lf 3691192343) (lf 3691192343)) (node (lf 65424767508503) (lf 1080969471201902632) (lf 65424767508503) (lf 65424767508503)) (node (lf 15101321431) (lf 675614716265152520) (lf 15101321431) (lf 15101321431)) (node (lf 3490077) (lf 13288210502) (lf 3490077) (lf 3490077))) (node (node (lf 19193315342) (lf 1080981565829988419) (lf 19193315342) (lf 19193315342)) (node (lf 12953559213) (lf 8855337974269622157364) (lf 12953559213) (lf 12953559213)) (node (lf 7449927719) (lf 8560262102494514708488) (lf 7449927719) (lf 7449927719)) (node (lf 3342661) (lf 8781695104366632828964) (lf 3342661) (lf 3342661)))))))
set_option maxRecDepth 524288 in
private def p42196 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4a0e21a9282a51b1de43c2528b851a0f92944c4c3026947c68f887f8a50f07c40bb5283809e4a0a942c20b0c0a0932941c49b08894a063a7927f8fce202c902527d885e1804284844ca4f70b7c8c8527990c618a293bc37b0696495e8de9256855717e41bd925723de49c2151c2ab05460f9293ac8410f411cc639887f6a4e716e434152718b8e18a2937c62923c3475442d4533886e124c8f045318a6215b4299526d8bd2478a88bc435222d49ae1c39256a4d348cc02e886324cf02443a6c8410e9949960e8926380da02a21d0c61500e211821cfc39f07a20e828dfc209237d495e1059256a4c3082c1be8267049a47bc315475d910a1d7292fc5bf0b6649762908460a4b7003c005819ea4b3002c0d051f98416099412591f90121495e2fc806504991db6105813b035e0dec126818f0f3e0dc643c876c86db0dc41e4836ca4ab1c7c929d101040149462c184510a55457603e915ca49f16042cc524d87de0fe45ce41a7834e3a540dd8f5e834f06e40df8e9a8347069c00b81a2a497492c9268f2704d63d82926c26f04e23c72925cd951b1609b46c252499f763cc41a68ea2a48f08440248232a48b0ed41d383b115b1490e9218e9b1ebe06bc76c5243a4863a540db8e88a48706f40d88ed0a483050c0b7523f8ab6489291ec55b24771c942cd5239803a036c88d5237853a48d644c87b590fe1ed2919c5f70c5148c62f6823aa45f02dc079522d886a17b411d816501b6009a915c40d073148a60a181a0a44f169c2d48682a44b1ca42cd510fa21e0b42432c7e710c9488e2f2914aa4431a7c3864227841200d414a8226a43f050c0ba521d816e0442832c5830aed418e83190650d0e41828d5c40b2355486e2b284c68b3b1604263459b8b3a15942cd521991561f961e287f50fc9485e1c69215914a1f4644587d083f307840fc521388161a0a908c215050e009a8f5c05d23d5483e1be824ca41b102c210520b821204d2904c7490e631cc4400844aa40f00642e152058c0a112e217844aa4070b8c3415201885e01a422651ff865a0f928fec1d1234d47ee10986130b8547e688a87488a37052428d84eea3ef160426451f58c2601bc12c51f380d646e23c8c79123e3223c3a551efa22a216a410c841104147b68ea8818a3d710bc225808f23d32004446874898fb343c1a38c7ca3cf13f48f2c8971053222c41451e3886a12748f0c0450889477e2e1870f0d7e15da8eec3c50fd222843ed48938412454c115473f91261cfc8edc8450b1147661f68416a3af0fbc38a443d885a10f28eac88d1001474e78d8f4d04c63cca8e8c56b0971473e1be8b70a39b082411351cb80da02928e4c0710991471e50d818d142947161fa8714a38710b42e5847b087947062c08594a37f0d1c2e68039045146f61dd91bb8f3222343e951b9850a02ec08851b7828605c28d7d1af0b1146d60bf8200a36718dc35851b18b1646be20c91ad9092212c3f851ab850a0bfc17c51a98a8a161a215c51708531d043c341798b1213e40f6417382e6003c0bc40ad88560f1c21440ab815a002c05551a780da02aa39ac74b0e67002439a8732a34b162c8d1c7212343227c421519f85fe44fa3bac88b0ee946762f08638a32f017408d91971efd466e2e68226a333084c12c51978236016c02b80551e92396479b82dd232b084c30c8258a3270e741968176a323084c306825885cf02ec1738110a31f0cd41f2518d865a0e6a8c5c04f02e946261f784188fab45fc3ea5187911a216a3ebc8790fad09561098254a30b10d41088051004d460e8c0862890e322344385181a2fe21723fec8410ff945fe4478790a2fb0e94551517b809a0d940ba5179804e02f60f280bc906b0b6c16a83e4906721e441a478390661e0a8bbc579097145a68b48782a2eb199c17c517383f615a41f251719086162a8b7c61704b50976109825ca2db051c0cf516b8286067a8b4c8a11085459e14282f8a2cb45642c5515783c2455a8b1c2130c3209728b0c401084d1d564428754a2ab07848aa486b910a21aa8afc88f0ff1457630c825a905b2284416515b8ef221123d8c8950f6145668858844906722844484831909620ca3a0c7411061455e2be9155880207e28a9c7fd10821e5a8a8c3ff226d43ce2be90f2a29f1f2c445877aa29b1fe4447885ca1f3169487c8866a297190c33251498f96222c44b5147850a0bd28a2c745113521f605f8649226d1d0e3a1887ca2870fdc8935141913e224289fc3ff084144f61d183d905f944ee07681f8a273085410b83e4a26f0a1415e513581ea0bf2899c7eb0ef322543bc5131a24210523e4c8950f9144be21c8576a25b139428b512b81de08b415f51298ca20a72893c6510e3144961969123850a100c1f25121a2161faa88fc40502d207da88ec31b0579446e0fc81f5080a05d288cc23f1e65445e2f48444a22b22343cc511381f63952888c8ab0fe710543a3c7470fe5213e398884f0b49443e39088a70f7b21fc3de47b991421ee2886c143004d442e44a8892a2131064883c203220b1fa4881c8a10f054406454878b90961e2a44fc8a1113d43fe05f82bca1fb0f241cd50fb87fa108287cc88d109d43de20c90f5913e22843f450f383c203c420381f8a1e30fb4877c419019643b63f881ef0e8b1d143bf47618ef222543b041f783c207da875c3ed03d9) (q (ReplayFast.packedGroup 6 0x39ac2328e68a65b1cbc3fb532b80da4c24994c00f03414c960e8809d264a4c9e72881171c394c9653f91f7150214e479248a1a612003c03681a100da07444508f1c8f3b1e741275321a29a4c82985d30b1fe611ec7f153239c7611ec71b53218b96189a98fc61108c14c76737846f1cd54c6e737847b1cd13f067e2847b1f814c269848f1ca63349d49425317a2de3c6298ac70d0d721c2a985c46f08ca3f9a984c06d015249940e688a12236132c30393090c721a6c79853099d1e3c942ef929f89ee3c7a450cf251e463c9c45084cb1e424a7c980d1f91e354a7e2fb8485261e3c64225885384ce4a7c8ea8f2f10b6214c79886f31e592286793848508c24b3c89486111ca23c9c78c8f2f11423caa975c56d09914b5e206839aa5733c9c2378f20a37b46f457752a781a6009a951c72901594a4639580aca4d3442c8a152618b021332916c4cb23f30b7c7f8c61323313f968fc8ff108ca3f928fcc47908da3f8a8decae323371c9c05648a180c21a2c450513b8dfa02b2894c61908c1446e3058460914317e4930489580b647e2447c47724d12236108922c9117078488d48878bf24baa442c05b237921fe03492a68557099c155487987f244a242cc0752615215e01f930890ab01ac980485388e64b5a425c607259121261be929090830194951483f80d24ae241ec69f240520ee104919a8feb15f489d422584120892115c209045508a61048228849f082c127444d885e1132125c20b049509261058248889f10bc227478d8fea1e323c0c7f50f011d963fa8764901f212c4074141909605023f3c84b10911eae3f387aa8e731f9c39c473d8fce1cf23a7c7e70e9d1f1642087c48e77210439d4809908220223abc8410ead203643f880c8f4f21fc3d3476390fe1d8a3e5c88b0f951e9644587a48fc722543f147ad912a1eb2408c8a110211f3645087cc8f5321e43d4483990f2221a3f0c8850fc11d9e4428766903b221440e47df911e1f7a3a9c88f0ea51f7644687dc86572234195472f911a1cba2d2c8590b4920de42b85a4902f21542d2481590a616922b1c83f0ac5204e41d8562902320dc2b1480f907a158a3f1c8390ac512be40b84ae8fc3204c25747df902212ba3eec80f095d1f1640a84ae878b1f8c1e247c38fbe0f123e0c7e107891eb63ee83c486571f0419547ab8f8a0caa3d4c7c306550a0e3d582828ecf1ea414147398f5a0a0a0a0c7670281002639c80088e6f1cdc004472f8e5e002239dc73b00111cf639e8008a62716e4332529580c64a5292fc07b24bd4a160349284874310dc1d05231842248c28fac21323e9089e2e982268a3710e428d520580d248128dfc26d237d467e205919e85cf01d4173414b83c6052a361c70f0d85095e109825683e707840f941f583c207d20fdc1e103f508ee108823a8473084411c4235842208d211bc211046d191e388864688c310dc2304339842e0ce2277c43909dd08ce1088232a6230fec38b516f80f245ba967c615259d4a6e03a929aa2c701f48b1530f80c601a4731530d87b20f4c1cd4259804e16d412c51a78252469a985c129014d4c2609580a2a60f1874384424d8bf2082c974824c86bb0d741f242c180de084c16e825885770aec1e582c0a60b19f43555303829a0762980c12901454bfe3438622a5eb158c1e292f510794bf6376852ea5f705bc00e80f2a5f3042c099526b8bea4ba493551878aca13223ccc5f70f32461c9195125881a449297bc04501511dfe3bf83c525eb212c3f152a1867605d23d1c7e70f45200613392a08f33082c21787991002093422683730a0a0692976c1d300824bb2979c1110626487418d80bb0d4a0afa978c58309914bbe022849d24c949de1339276a5db01bc05452eb84ce0254974d1ef0c5145be109839722dd47868f08626a5cf160c29752398afa48e2413c895104d4b968998412a5b310bc96c52e3855e0c72970c20b04994a8610585f9254148262fb9208a5bf17dc22552dd805a06ec04852db821a009a96cc50b08994b5e2e4923290cb1d3c4328626a5ab04ec0d8818ea5a71e8c2d287e710b1497603d925ca5a313042bb52cf886e01ec2948460a59b17ec965c63b10a319cc2d28873111e21423b6c0650ed94a46132805b25212226376915c8edf0dcc8ae40078bf618ec37188831112223c3f388510ede1694003818ea5931a7431c4869911e21a2963d27b099546f6132837d237a02523acc88d0eb121d64428874a557074c95552838bbe4a0a962c0af02011f6e45087db07894b0e201836ea5834a0494a52bfa5760232953c50b254d4af62cf844aa5771d3c3f3880b089310bc22452a7885e099430292a725730dec94252b783a64ad602080a4a4ff01a493f9284a2bb084c8ae52918c06025435986e325221e8a959c6ed073d4ac60e680a8a55f0104051529f80d24a7a93fd27f0f454ab61ff82b6a557010405452a98dda14c2222c43508894a9e93a844ca50304043ae88048ff31fe4447806925014a961e582f28ed322343b452a38b46167c950c37b04994a7e93e9275012b082c04a529d8c76195292ec60b086e125492e529b85ba464294cc5b50b6e009a93ad27510114a5e2598576a52b17f42255293892218e2948c7e711114a3e44788510b49096e109825aa503200c902520fa502023204ac603241d024e04980010129) (ReplayFast.packedGroup 6 0x12647934853a29a188a400cf23020218ac03791f91002118c79084931e563c7c2f985cb0c46201642f881d09b92006791868b1e5518ae3158f1a8ebb15f49a347319dd21372315c62b02021cc4250875d1e491e7616183168ebb3cc427a86fd1e591cc624f8f1e8c570404791862b10a61cc47318e6f1cda39ac987849d1cd2118c2af85cb0ff216a4708875d10b6445442b806d1c922004733475da466099c733473190a618ac0808f231c6e128c78c84631e421cc4793920510161e8c3ce8f1d00c220144008eea8e634814405842f00c2082c03681d110ae1cc471a82670eb920162e582670c52217442d915f11ce16a403681d110ae201271bc49d1e49201e93e8509100d214e4298f189c6b01b442b8e3b0162068491481391d5200cc39e4e1b8ef243aa429c8531e4d38562e3868d0c45214e315885291cf018488a91d51002481477648538202118c7908f1d10a64812315cf190c563942316c065100118ae793862d0c55221e20584248c5b099c78e462b8202125c7928f230202118c2498061092e18b4315888711ce04ac79385f91f82217442d915f222a4b8470a85a91c360dec71a4e159dd60dec7ea48e7910e18ac03880610146010479385f91d1647bc7e0488780e218ac7ff812b24523c9c2fc8fc110ba457c78f84f70b523852315c62b110e0e7c4738fd51fbe3f642e5926a91cf4c940db8aa48c5701c4030820b1ffe04ac9148ea50c5638dc4738fe7200238ec0d08095016200dc09c93089c6f0184752862b11ce068409c8e370eb613dc1be8eaa9c6f01841058fed1d4e38dc04a80b100664c227ffc0712652028a316c10100c2124c2318fff0c5a3c9c2fc8fc110b6445478e88011d953a2e75288011dd613dc745462d839a18b27ffc0610926118c7ff8fdf20023fb43ad84f7264a07347554fff8926118c7ff8887073e0e1c2868b729fff0184249849708c60734752837d1e3e1d6c7934ff38b0a1cb27f5c44b0d1647827f4c1b706fe143456e4fc18c5217242e58feb0de63fba778c85b1ddf47549024e398bee112c2e5926e9c67172c31448a18af212da402ce391c6638dc90285cb23aa216c919475da4fe0dcc0d1475b8b960932315ce8f1e3a06f47924101820201bc31580ab015200fc3ad47319fb238d43988fd48eb744a49a545f18b9218a22d4c037238504067288f1b1e32228431585f10eb64cf47908063015604ac0898605240a200c402880b22be1d743d181011dde132c303884b0d3a16a47788373049e0b0c3414ef1830205fc6074eef95d614442858f2f0df63c92080ce1b016204041658ef1109617142ef8eeb13cf00dc21e475b9ca217c43ad935111423b2a3adc5f10c5622847918071263e02ac05481130052011401f80411d961d6c02f8f271e3205f40c08e1d1e3e082c4f380b126591d6e02f88fd1e323874795934901620b2c3ad81008be317c4791862b1dde4cf499785df266a3992777d31d23ea4c6a2f8c62b0be201bc8948eef00de02a401f80ab258e04ca777c5f100de44a43158f2325ee4c2a39bc737020117c677785f11e363c8c99b929e9ddf17c495c479d8bf218147f945f18c56228479180710742446c98f84610be23bbc02f80a90156011401f81131f824c8c0588fe905963ffc08083870eba1e727ffd00108f63fb27f4cfff08f63fa2777d2f71ddd47d60228071015118ae9a281d3266247d431588a126823c84380836d1d963a3c796934f06963c729a7cbfb0a221bec7975341807e4d049a7934ca68f10040fb53459ca222848fa9331268a4d3c3154807900e20cc2a653459e46132c8fb934701f64d145f08c270cfa135c61453519e3a3c641bd8f1d1e4e3c6413385f900c24b843d08809240a3c827ebc37b24fd3a967ea8ea509ee3f5a998c62b26624d3e0958f1aa66301c401f80a6a3eb3c8c99891f4a69b01bc053534394ea06345435331a66218ac01f9338a5734ae47914ee58afa07d2315cf230c5622848fa8ee526754cb699691c2a677461c25c4ee580e20e8488d9129073e4cec7248e671cde3b94731533b873e221c78e8f271dca3c628fad1f5253f3c842328f1ea3eb01c488d8f1f08f63c9a39bc75d0e6d3bbe777847b1dd51cc601b91c30bee1cc2779c2df23e93ba640e87fa9dcb0dec1338b70910f3bbc7748eeb1de63b942e58061110d18b694f8e8e8c574cec31685df267a4d0c0e9926d1e464c9c265884b026618aa9a1c62d0bbe4cec7919327267a2284265884b02664d1a316d33b11424cac9a181d324da132c7658f23264e06ac3158097026647e47938e8f1e3a3cb493b8f188c570db45348f1d1d1e0d2c796459f8c5a167c315534980c2082c7478e1d1d9604ec01980b10e654d0e791932726564cec9a1806f26924d2e9168132a69322849a3ca7f268b3c84792850b1d954d0e995933b11424d0678c8f1d26820dec7655341a682099c7935341a4fe3c8299fc5e509794cae022807126554cf6038911aa677011499893398bbe111299bc5df266b212c26553319e464cc403892b8a6633c8c99892b8999b33346678576a6670dc40045331808a4cae23085a7088944f6206913ca64b0dec1be8ef2a6131cec3d052bda57a10f2450c8a126553f9634a863891433f9403688a122364c2401f93251e453f9603688a122364c24022800f1e463f940e881a0a65f))) (q (ReplayFast.packedGroup 6 0x15fc2cb548986ce1b4c9c054878bd608daa42c61704ad520e3678352a90313ac0a5547f88160c5aa3ec45d099151ee02080a6a8f31ee43d754618dc25182a3bc3fd084951d603a8254a8e709fc11f82cea8e34574265546fa59e44a41cd5433a866225aa36c7cb06a151ae2058305084151a605f8296a8cf05a40f954658bce08daa24c65128921c629f2c14d27c951062059440a4e716cc93954638af6470290cd2190e3d1afe35f84eea8c306343919101040945d607a9174a8bf1f6c3d78298a8bb1efc168545b8af6493aa2cc07904a9515e7e9907d28ab179c11a47bf8f161efaa29c23f059951462008ef6a89f45241a8544d8aba166aa25c4010849512613f889111321ee43da8743059e0a64131868ea88f1edc3a281e8a88b039c8ab544388160c1c2135441860a43eaa1fc27f053950f62bd9426a8771f2c3d95439864250de36793caa86b19f408584cca86720a4280543184a248aaa17c73b106d50b632f86590b8550ae04e8136a8531b1498854278e4a493aa12c55d2475508e2048420a8430fd43678716a83f20c428b53ef880e03940f9816102ce025c013921127de04a405e541d8af21652a0bc0e1282d506e1d88414a83319b4390541781aa009aa0ac1050179504e196836aa823448438b540f897a503625c940b8bca1112a04d1310e2d501e36b817b073d501620a9403a2421c62a00c38d27ff485438f53fd86424f2e1fa93cb0e2d4fee3e88786a7f3184c12b53f3880e4fca9fbc251020e0bca9fac78110554fce2bd93a4a7df03940f993ef05794fc69f682b6a7df0adc0b393ed8bce08e29f5c3fb0c921c629f4c16906d54f9e1ff82ff27754f96362836a871708fc1c553e3861a466a9f0c14d06d9154e2a991c0a7bf1ca42ae85810b2d4f562bd93d4a7bb226c3f38586a7b7442c38953d98cc203a415e53d7821646aa9eac72b249d4f4e3289143246a0a623e0c321047e1f043de82cea7a31b8419092a0a79f1c7c8808202a79b05540f653cba2920d4a9e4c3d905714f1e3338bd701ea46aa9e2c3d305714f0e8a08716a783203c45453bf8afe15442cb53bd860a4eee2058426a773102c17c53b78af64d1a9dac2910f594ece370871ea7630c843ed53af82be07a29d6c23d05e94eae3068256a7531dcc0e04831906222a29d3c6d70e3d4e9607281f88ee71de43b953a3809a08ca9d0c2050e3e4e7e0bd86d707394e762f08234a73708d411985a7001646629ccc57b03f13bde20484249b631d8c3c44d759dee36c403480671ae936c677b8db100ca35f277bc05900b6017477b539780b611d4302809123d211329cac1cd24514e4e2f09391808608da99ec49926794e3e9af83490fa94e360dc93490f22024a886c07322194e2e302824a90771734017874b0e9245fc88a883b04523c7c1f8827f2715465e048919701254e2e2fc805b1e3e4b84190938985a21ef43e05387822647aa754c0751d514e163a68863270717e43145287808e4a1c0bb9139254d4e060248236a6ff1fa420c537d8bd608d29bdc41d07c94a4e2ef9292a6cf17b49b34f218bb23c829bcc00b04714a1e0239286a6ef17b402892d4a6eb01341af8233080e49029b9c04d0bd60d9411c5371905e144a9b7c02d0372223a9b6c40921f54dae0188090a6d314842479128a6cf01442224865805617cc08d868b10ca023a28ec51d0a3215da93cc74d24f13fae2f98feaa6cb014496c5363809e445a9afc34926bd4d8644e871aa6bf175c114535d8bb210f29adc5fd0056046c8f553598c1618e29abc32d07391f563ea83baa6ab3bbc3a45353873e0dec5b8535180f24b6294ac057252a47a4046534f8e5e1d463a880d0a39707448e5534b86f62a929a4c03b068e08a29a2c4a1008649929a0c06506f64b82409c82910254cde2f58238a63700f4234931b04514cce8fa885c900320040535331865a10341ce532f8aca14ba996c403226d4ca607484baa64b064c0a5532383224842990c04300de4b6298ec5e1046d4c6e8bf885d24654c3e03680a2a6173bbc3c74ef19de2189a984c1cd01454c0603680a6a5ef0d1c8df87d507794b6630685e125ab096c8cc8239224a08da963c5ed04714af61ff842125730f4c15e52a1a4321c7294fc5ed046d49fe0218232a30746fc2e69182a4fb0114053526f8b061332935c06f014548b62c1852aa3eb45fc11451e180e2126405351c3808a127c053514d80d6028a800c1691fff10147f6c57d03ed3f9e3138fdf90ba3f568af843c9f9b20244318fc18bf238ca790c03d254208a278fc5f904d2092a776c05b04d24b72775c61902164662765c6610d553aae90d84b89d530bbc7f84ea7a64216a2752c06725b104060808e5089bb10242114037806e1372745c7b50f8139a62c487e31089137626e881b1032457c8ea92bc9c930cb41b34e3b8c2e4662481c033027606c496a88ff12064cca71bc8a30e4138d614685c29c2315b426648e78a1a1b8a42fc571099120062af80a28c5701bc9164101820218ac0379301088e132a080c8010c5601bc080922d1f99040608084971e492006315806f0202118c79188011e364c9c79091f910ae1264249915d1e5606ac7938f1f06e617cc34585cb0c46217c40e84f71d1e0734765805f09b2217442d915f0ed2470c0028539031d200678d862b00de47e440084cb0202) (q (ReplayFast.packedGroup 6 0x12ba3e2c4310f891f7621887dca4ef06bc93b556f8af212f2ab6c03d26b931063078c40a71701a49c554f980f653e2949c60b25254e560369394a74b101c9d2536980f64da2ab5d13123891fd60f087f4a53f014494f512980fa44a2918c051246155a6881889f0e3e080436b817b0a5d559e44e95658e8e46229f2c3fb0ef2442c0f693e52621558e0ab956187f607b2aafc6e70dd65382aaec3eb0825556e881889f04020dfc38f533fa67e12e2aacc0e528cd555e42185888b2715e42c9442b88560802aaac89f0e41554e1018db1024155460c08200a357162c8d288430cce440c8d5954f81ea080aaa6c5892343468438f554b8a7244b29e4c40327920da2aa4c1ef2a8f1e0444e8718aa6754cc26655398afa07e2a9bc3fb03dd54ce90e8077098d549e13f8413078a54761ba82ccaa03178ca7e488f8062172c44785f70b9648cc42d91d50a7a5402a7dc02f0b9a223a78fc05b1e3d0ace2f382b3046d3c868bf8f20a5ff171c97f54ed8c2e096a9c6c5df0a654d2624884448eb7099c3ad534180da050c0e681a4a4eb3a9493a9340a40f01ec9679206a4cf01ec903c52129d947461bd824c994f326c6538467193d454e2ec803d22a5473600d9206a2a710f48a991cc9a7b331c0dc92670f2d34762ec938c998f17649a44cc19982284c0ab8a269983057c0ac8a0a98f71e3c3b4818e98b7172c21e4c418c861a5c3414c39a2ca1c62619d1590e3130be6178c92856b012415a4c2f995e31046178c33198254dc622804923a130ce61c8c7b198e30bc62d8c3298f718348fc82df003601e4a8e825698b754dc0268c45001649ec69e8c7b09ee347261cc5710cce53ea619ccd704d6342a617cc2f18ce549c61c8c3300f249ec2b884cc987330bc30695270ae230e48ae825705be133a61ccc6702f60f541ed8c5b073930be6338c2f1872341e0269536985f319c6178c39188b0144a9b4c2f98ce30bc6638c4f09ee3112620cc41195d334e03a95389883319ca998c4119a6341a620cc412a8e314aa99cc672a6e30f400591f92a91331e63383cd07b6552c2f395370552013411a836b0e0230f4a939532987b331c6298c3d04ce3102a99d54b2a6e002c2b89532aa97319c2b88c392a4e553462095472a96314aaa6cc671872549c2b8954d2a96341aaa6cc671872549c2b88cd32a97550424a84c89873330461c8c3d04be3102aa4c57129f7549c2664ceb809e53ea670cc9704e232aa663cceb2a913306663826b04ca3302663cce104c2331a683cd0704de331a669c27119a55526683826919c133ae138826519d5551e13682711871334e629826b19a555160cc81d8aa831a8c306951aaa73079416e8110aa1f0b7426742b58bce0ad411b4c679926551ca9c806d0d465514109916f0c1a543ca8d8c9b09425504653939509ee319aa9cd547192654e4aa49545aa8a323aaa4d5430082078c1e681e107aa0f6c037860d04b60e7437a836902ed54e61ea83db2a8e5514647821300de1834a87825b073a1beca9c5545992e097caa25547992e32ac13695459916324caa1c0432a6d55062b8857509321284295553f8ab61652a9ec6a30bb64d62a9cd539194d54560f181e52a2954ee2d88664aa73319c27b8c9aaa6f0aa4a3255358f2246faa99d1f9099954c62b881e502220b94263552f83c215ac0f280f3009612daa96c2710366024aa93c2dd00ea47e4a93552b84c2023a774cee9087954a62e382690c4d549e2b89195098d54961fd8718aa47441420b519580fa4652a90c4890b9a09bc432551f8f6a1fba9adc47126b53f962ed86071fc9547632183d507b6176c8fd86e70739546e2ed863890ff11d443f5519836a142c9cb551781f62f4aa8ac5ad0b5e009aa74d4e91935544e21b84c6aa230664a8351e582b24792a87c1e303ca10d40228026aa1b042c098550b8bb6190c34a8664aa13054c39955078dda0e72a82c211004d316e37b8c5aa9b30134a6c55038a72234aa80c05d089953fe1b28176a9fb190c8fd44a9886a10dc25454fb83c607840b854f983c614840d054f78bea18a2a7ac22d056d53c602e826b29e153ce13294f1837e024294cc1e303ca4a62a77c37d16c553b60f183d507b60e6c0d454eb8d0e1892449c893087953a664f846919551cc6398843ca9cf1b441b554e58a3e0e7212cc21304b1538e2d68236a6ef186403e9376a9c3195c32e85c2a9bf1c442bb54dd842a084c17954db888212b2a6cc3652955535e21a84b6a9ab021409154cda99a12daa69d4bf22b61622a68d4bf22b6162aa67c765109953362f49363088a532e07681faa993080c14fd1690b110a6e14f83c10535531e44f91030e42080c33380f5099d53162c184cea9871b5ca60c17b24a952fe1fb80cb03dd52f68558df708d642eaa5dc46508fa373aa5cc10905f552de027940aa3cb1b3c38d91e5296552d62bf85510b2952ce272853d0a0152c63369078a95f05a41b65149a2920d5aa56c5e30cca16e436a54ab8bd608ea17dc58308ba133a17bc2fb07a60bdaa33c40528cd52a6085867d06120be2a53c07708c1529605f812ea9471b5c1cd54a182f603d4102549f8aba518aa4ec19703b9526e2bd911ea1eb43d438f53ad84fa4eb2a4cc0e703e9525e824937d1f95525607a9260a9271cac2cd54918f9a1f1aa47c72b2899523620582f4a917) (ReplayFast.packedGroup 6 0xd9ab52d6a5076e0eb45ba56a595be0eac55556a38156362ab50c32f02860d9ab4fc41b08320fb4b4eca9b075a2cdab4dc3ef0e2d5a660558d9cad2f1ed43c4545d8cda5172b4ad5b9172d5a4e2ac870cad230fb41f58b12acef199cb3b568fa51a56e2b46c32d224a1034388958cad17160c8945589880656241b356898c6e12aab43c66105755a163688708ad0708641b45681829a07b2b3fc0fb2bad59de07a84ccab9f03ec5b054bb80d601cc0eb5487809207ca39cc1a903b502ce059873902260c7439c94118e5a3d5a877cc192b222cda39cd0ef0e720cb49f486c513970fbca0884188e7359fc39c90ef0166044c33e857d290e59dc1e883d90b6a272ca6b95cf0d4a05a420281fb0cfa59dc076908f086a006c21b89ef2116029ca5d567f8e7219f487780b30c6e157cadd857d2cef521c10b9676acfb1144265567ba2ba14c2b3cd3e906ce17ac2be938103f559de0b484050afa07ec076948707a20f641979675a5b6132c8ae82fca1df1ce41f790ef2ce70cb420c840d2ce31fa49cfd103113e1c7c9cf8200acdf159c25f566d8abe076a877c0b307de10643f487eb113e1de4885960d2bbe4eccb1790ef07561c7c2ac8f6b1e8a1b5c3538708accf08641b6562fac5e2d22877c3ef16ae43bc5815629842e5772059d64d01661cb465e87392cce0fbc20c87eb0ef21fa444f910301661cb4201828f0e720b0c7b5966d0756306459b89c7139258a4a9b81ed04061c8401980c1040203e4334828302761ceab36d55b16e957961299146a2eb1c848ba820281671ce434282c30166593418195e52cd7325488e55e586065792b34ccbd2ccf32fc8925665a28a54dab1fd10b0ef254dc38c80bf0c924cb2ad4c565097902ce1f780b2a23b324c892473982261ce439695a90e720fbc089840308321facb25911d2c7e2c8288ed10b0ef2100c9f295370e320f6488e566380ea4662b30c559073e597e8ca92a8acbb1c4414483e4acb7100c11786d306d15966201832d07de10643f487eb22064f94b1d8202abaf440c3dc95d70fb5595e33384cc8e731ce41f784190fd61de4b258b97297e4004590565588321fa4b29d1032b711ce6b25964d0e715946448889d2c9f556c3f9564d82d2100cb1e55e18c6e5782b25c0fb220e462239cc68507de2c84059c41908060a3c3f596290ef2442ca9b93110e3202cc2e78738ac9301ac0535647972e564459056458ca209fc14c5643978652fc5a6564181f62faab1fc1692c7b03c40f9511d817e192488e563b81f62c82b1cc77903d958deb0081ecac6b100c1f28367045a4842b19c22f0da60db2b18c6c527d158bea5f8bbeac5b2e5ca5f8b20ac1b58345d6562b882644141005301a6020762437c27d05711ce631f873910de1952b14c7eb0fd24f94b13c31f0fb54b6e08792daac4b0fecb0881ecac47155c0ee5621859a0f0c1c7561f8da61c22b0ec22d02d60db2b0dd02d1e260dec84754cb82da532ab0cce7728ea402ab0bcbdd18162df4a3a83af2c25585672b94751e69584e11f8f34ac234514988560f8f6a1df2b06d4bf166d582e15f86a5056d5826201865f045e0afab03d3e50f0958160f284c7099a1154088560382ca05b40135601a2661062affd1050831521e20293e902d207ec1b380ed290d57f63f5841aabcb2cdcaf28b028cf7155433d55fb817e54daafcc079233157de0428b8aabeb08fc1d5900a87bf0f641e583df1c6957ce0c68af0abe30f641e58368abdf058c01355ed95be060460a55eb86621b0aaf4c36906d6013411b55e792ee25e42e155e587563d12af1ca051412170aaf0c55f0e11577e3628716abbb0cbc01349cb93960eac4ac55db8da61c12aecc403224644e419885c2abaf0b341c081fcabab18dc354554787f2551ca5f55d3a2161c6aae8d10b0e31573e17a95c505f154be2b5952f097957367c78f2304c63cda71ad1391c6a0f92ae5d1b515355726024931cab8f012491755c580ea096aae1d1330835570611f8e52ab7f046c71055bd86620f92addc435086e128aadcc0fb040556de0c681fc86df56241b7479390d61e4aadac3e522720a242e155b3845e0aeaad8d523236956be6c48f332b5b01bc12a55aba52641daad4c3191ead569e18e8f56ab4b08b415d55a3817e12f2ad0c6511e9d567e41c8816ab3b101c07882bcab370c6c7ab55998512191aacbc18d040156561b4929f096d564e21f85eeab23450c8a294beab1f0edc20d558d8b86560c129839aab1719447d9558987b20afaac3d12506355616363928eab071b9c37585c2ab030a643d68219063e0da2abed57d0d5155fe33a86790b8555f630786750b8555ee20281f6aaf303d4937557788060c0c1178285057155d614686468cf7114429846778cee19ec2e153d387f64f4a9f7d55927dd21962448864806f119401b488f88d2223a93ac60524e954a62fc9528aae70fbca0254f380b653caa78c47529e14b0603192c09fd711bc7f5531b8bb24c6a753c47b1d4d1d6e23f875a9c7311a471c5239801a48e2446c04f11194bfe2f992feaae31724a7b51e587ea47929f4c40527d14f361f993cca32f00ac8cb53d9861e4f62776c48b1dd93bae03e8eeaa6bb00d49ae432b841e0caa3d5c20f0f551ea610787a8850708341414739841a1ce23b3c20d0ecd1f8621887e08fbf10c43ef44af8862)))) (q (q (ReplayFast.packedGroup 6 0x467c13d5635865a0e62b0cc7750391573e201816d01d607caad7c0a31c9601040f953239122227c9d94e4b807e028a6bcc565099d356611e8257290a0954a3a860d00f235645b08bd5159202141d7817f1af135666ac8e4a9003100c40052998f0a080273dc23d04ae51d430692991c9a5bc2725cb752b9e392cb0c837f1cf54a6639396df1ab303ec6ac961904e239e28bcc06d033d3a1688593109abb46e490e82bc858b0dd41624d5188a2344213dd58704f63544201842117ba27840898b7d192a3d146498d5d065a0f94742839d0c2e466403a91129d0b3d146ae832d00f246643068f4d04da09c478d8d89045a4c8cb0b4d5d847a095cad7860d04e23d326a8c403084235445ee4d5b807e02926a8c403084227840898b7d223232547a28c931e66302c132832d073236240369617032258d26a2d68d1b7534462c184c699c335546ad826d1ab9200611785dd06d10b9e6888d4504da337a13dc80104f63544b75830d0806109419684032cb60b9c1ce86170dce1bdc8cc806f239a5974669cce118690b9e19682130806044c03c919123f246641738cd32da6492c11682a105524a641f28e85196232b465a86872c81334e2da832d032245e4669924aa2f3100c0e6836719a708b415382a122f10b9e03c91f9232a334c17383e52cc715bc2634e7f8c2e598a61ecc3d298a5bc261ec0fb18793546400830d04f608f4a42947504aa01e473f82570c1a56b4201924b054256b412b860d2496095403c9475290a08f4b678d5115922f5404283af1b153546b7680fb1aa2357cb0a56cf822607740ea855906b25bc407d8e85ad9e31941f24e7fab9e2dd4b0a8e471abf0dfc72f4c3d9abe3a141388e7e84f7200413d96f308061094196839b0dda0e6418684030dee1bccb6e836b272a30f2b79c8012dd70c34b6f56e980d65b2405156e7829a0d9ab71c06b014e5b26006811084f72004186827b2dbe3b3676695c1adda2f52766c1131d9a2b240429307875e05fc7688d8b24b64c3a766d5c11e6a0ebcb5d8af484f709ec4004761aa6e1d8408e4e919e1208041be878b11521c7a13dc30d28ee5b7cb73855904f607640a681691d222f5459083fb03da1ddc881889f2ab6080438f83871e693a4620196ed2b823cd46488c8f1d9a0dfc7a086f72d923cea13dd6df2dce15640bd8193032e3a44ae0899717aa08043c4878b0f4e22a438f86d706fa325c64c963504f6077c6c5835904c23c7213dc081039a09ec1b68f1d0dfa098c7b0427b84320d6c983827aab8308fcb764e9188063cd46478f391d225b8cb754e91991e3cd40e696e91d225bccae0836cade70d6c27c8f3eadcf5bc4b7696e7047e323ab78cbd517ce5bbe9d9818d24a55b9e20196e72dda08fc79a8c911d9a0dfc7a086f70df23cec0ec96c984da5b2478c56edad763062b73c4032dce5ba40b19395035201ccb7296eb9b0e0a841f28c3704ca3242b74c40306d60d9c37e82a107ca324464c826719595b9e19781a900da01ccb7196e581f6395ab71d6e10e06077c1ac8d879b0e09ac1328f189b0f361c12f8d84adc35b8413382651b295b8679d82711b0d5b7e5b096bb17155b76201832d2cba0e6cb2d86eb0dce1bccaf1868306d20844150958307ca265c3368cb4adb709b479d53a987f64ea40f656c985425a9e1ac83e4a5431f343bb42c586fa0b1495055c19e3209b437e8f3a9c9f226c3a295629003561c2018bdd2b822004727832d22e62cfcb0395b8a2e7100c0f0816906ce0a9c15091729c9f2f7407d8b7d1816095cad6825528ea183403c8d51031a3084726c5592d5535466a88e4d04e2393a400d58717ba03ec089831b13ba27844008c0b065a0e6c1cc86d702f607f43c588a90e46199cb2d95830cb25662400d58716fa044c18d8bdd047e200479a8d87011209c460e92218c6e3cea400d58716fa2f7411f80fb02260c6c2018e53191e32448f9806b022248741f2800d2c12029c40086370cc212f425d82bf0aca14cc1ad9221098d57065ee80fb16fa100c0898ae7010a570411e96cf2d4e0cb4b698c372d92354ab53cb7d18160ebcb0a55c195ce100cae0832d0732585c61b8d53186a0f9403982870221585e201806d2d4e028aae0cb7d17ba302cb0b95c0adb305340ed56d7a04e36ec1358fc8adab09b478c56d3880649acb53c22d2d4d5b4638f93e511455b3e6698c62ad9b01d403c8e46910315640ee41a580da06923b2c03f056d1a4609086910eca2202b65c6d70e455b2617383e4ac6b100c1f2963502d64842b63c28505e6451c07a86672d8b5ae410156c3845e4f22b60c06f1c755afe037825aad7b1c3caec5101a2025062b5dc66d2b725ae68808720ab0f1044ac356b789ea422aabbc65f2aed44b629e912cad3b4fe4b4e56b5a7f2458ca3a94c4ad6703c4b58c57d09795abe975852cad5b02246c556aba90a458c12a80790a61561e8799586ad3f02140438b82ad3b458ca3a84caad1b36ac1318e08acef59dc3905659865a596c892870f2d19561e08996590e5a32f465f8f572b0e02ccb2c872d2d555966b2c80b3060659ac1f7969f0fd658fcb4e8f44ad530b341e18388acb3596405996a92d575a947b556a981661a1414796a51e8a1a94353869f1ec63d747b08f650b8e17cc31d96a310ba21a432a56a38b8e044c70a862508c60224b5156a78082) (q (ReplayFast.packedGroup 6 0x10241b3875f01ea5c0c6d781cd08421094353924b1cb936be19696351cfe0e723afcd5708121d7cb7e83fd0d8a09ec6d780fb1b6a39765ab8b031c8f5a3ca5f4db5884210947288e570d4e09b472e4daf84f62c84b1683fb0eee1e04881889d04021c6c0bd86492c6a12f48ca91869aaf5bf413d83fd1c8e355c07a94752e06575c73a823f1b5d1efe3df82cc9b5f108421296151e321a9cb6d4d9f9b5e367c1368db49c8f5bf413d83fd02260f441b3816b1aae03d4a3a97032bae39d411f96151e32361c136806b1abf48840534d578ebe09ec44297032bae355c12a94851cae357cb664d579c1e394c11f960c910b03ec4c989971cf51d7e089827b2dfa0ff4723875f065a0d9c0b5922f01e6007c01081e501720f942b4856f0e1e1c4426686790b8653842f484b68ebf0ff4b7e97051c8e044c13d80bf03565c0caeb875f023e04746ab800d0026002c008816b022209541b383d9066222126abc0bf04f65c0caeb875f023a047c089922f01e6005400f802101720954368888581020ff413d833b0da61c9c2118885005e398c6ab8e7d1ce609bc2fc85cd09124ccc3144e638d4618bc34e9172910b020413d833b1cce398c6ab88850dea39c23afd6530ebd5c16089827b01ea5c140798013002239eab82c0f5003e008473d4e47822609ecb7e81ab07fa0f44204836702d648bc0798015003e008412a8e471cf65c0c13d84092bae0cec72b8d531ca6355c44286f51cbd5c0eb16928d040539ee07d827b17aa58b43bb9103040206345f386d30da255fc9374e478812044c13d96fd07fa0f441b3816b01e6005412a8021003e48bc05381cd03a639ec7288e571ca6391c1bd825f16e939ee07d8e7a86ef1ddc1bb87da9cf758ec362827b2c5a0fec8cd8781083a227438d86490da61b4431b8e7aadfb09ec1fe81130bd608dc1b2800f0016010cb7e8421084a5c063938316adff5b847b0961504d2362ab06cb5701962c0aaebd68f2c19355e6ab8e7596ae2c0c1fd94bf04fe575c3bb4d57847e39d41388d56adfb1024b7c56fbadc2362c79a82691ec15be60ef81d50ab206a2b7bc8270a015bd630b87048ee71dcc0e556f3a2ba133ab73d3f920395b4e1f696d182ae07b2b56c2631e695a3610c96e6ac2f1a0412d82f2ab0f0654a1853c5a78a108aabec15729651d96201822d0ec953b6009802502e13b363098682987b0f4421242ed865a0e6ca61963485a72d343368b2084f709ec169840b2b0e103460583d102262df41768ae7010a05fc1d78ed12c2e362a176c2d32b0e09ec2058c3d05b65044abb840d22ba0bb460589dd13c20f4c76696ad0eee440c100817b031a3084b20965d0c2e4a62766d58704f60b4c2058c3d05b643cca088b3f081a302c330932d017e54dc3bb9103040205ec0c68c210ab245740ed965d00de53b261ed58704f60b4c2058b7d081a302c1e88403187a0c0c3968f432dba3dac76682671f7a2cfc7d786f527d130f6ac3827b05a6102c5be83d10806044ca088c3d01ea0bc410187850ef25ab41b3822d2d1a01ac0538d598c6e3b2a61ec67d05ed0b4e6ac823d2b0e30f45ee827b02262df48ca840f01f656e41ca87892afa1ef457382d3010a199c26580750222131c006858301463084b5ec1811ae555f66ac9587187a2f7413d840f01f656e41ca87850f121de43b196ad2afa07526accd592b0e30f45ee827b07a60f44089840f01f65aecadc8c250f0a1e243c5876311522df4b5e8ae7010a047405f96092da20e7cb0b8d8b2dc21a9c6ce56d193ba278436b87230cce1b9c3759298ad7b1de413d83d12b0e100cabe968d2d5b05340b49561167d5a361b581df0abe1c0460e96e12d5955f613d83d12b0e100c040811d017e519c9f28b3e9d23114c2654e7baafa1c2a6acd587187a100c5ee811316fa3d1479982651b1203ecb5d8e55184a01ac3308d5c987b09ec2048e91187a56b40568e7b1ab13a467488c3d2335590627486e52c7f1b44af55299a85a45ce32385c29d9b5b449f2838725313a4613d84092dbe570461e80ad1e8a3ccc1be82671eaa1bdc7a64c3d84f61024186841d2dbe3a448b1825727f251d4ad6860d18793a4613d8409061a5704186827b08125b7c20e83d108063d0c7668f6b2dba0dec13382651f7a3a447d78d9d0dea07341b54801847e3d0a173c16b014d09eeb6991732b0e59044ee89e104f658fc1968253223a5af45be822f2aee200439682e6ac7f5904ac3827b181658fc33e827b2da6561cb20968caddb1394215568d850a5bb417c563fac82561cb69917313c209ec14284030e5a32f4b7682f90cce184c33f92530e425a340bf88a30b5608bc573963f05722cfca8094aeaddb03d410187852c7e43cc59f56d384f60c0cac3964113ba27843968cbd2cb245cc13d915d05be0b74265517384f65b1cb2095872dda199c8b98c0b2c6a57660bd9253a4a61c828b9d6ed2da65904ac3866704f61c8465e88a311521de43c591b504022b9c0bd818d0cfe1a0461089e10ab25bcc8b9816907ba5762b79cb3f07f64c0e98181ecaddb5904ac3827b050a0bf407a96ed18160cb41cd96f18dae4f3ab76c27b050a0bf4b6980f52dd74f3cb6ecf4306fa3daab69d64104f65b3e181872cad7b447438787110b855a36b5e91faacbb1564298563388d2379aaecd6332bb158fe1fd963eac83) (ReplayFast.packedGroup 6 0x170ab4fd683245d5a4644f96912d2b199c3905691a206227c101838501ea5a443ed5693a97e55543bb569184fa0be2b0bd61700f20bca1c2c71f070a0802adec70f2b795a0e023804906d9585eb0b82f89c53387c7148d4d04d259fe70f8e291a9a38747128e2b005e1734114848922fe2174a94566789f23d2ab29cae7010a2df2b23ce4b007e0054079563b957602145ab54cb8afa1014a65562d89d615dab0cc3eb0831575e88187b92b4707f4166817b270308f41cc4e758f0e07163ba81c4921302fca9c47bf83c215f48974247aa0e4e041b341c1838209ec73a872d1212091cad184090f7d575636296828f7f568c13f87beab4757041fc827f2b45574e4539418ab4703ecadc93cf0f0a1e243d687bd07060b32123c27b1cea24240e0872d17d60fe43288247065a10249cf8e7791221c62123ce7517d609ec484865107f2091c80095d52ba21e1273ac24704f6574cad180b31cea575cb0c827f065a0fac20c87eb22161ec4202857d0e2e07e436280bf1ced58661f584190fd2227c8818ac92aa2080c3908be72c2b03d4b06c66724dd575e1f584190fd2440cb2995d5959246d45ea55a3aba609ec123840517ba2ed41fc827f2b721e14885857d0e2e1c6436286492b4645323dfc0fb0f7d3fa67f48f4aaba71c9c0e055818d3e54caa83c3670bd60daaa43c40502da521c1b6545d875e2df23d5c7ab0b4945363d8914d0f5939fe3af95b8838309ec0e081131cfd39d65da83ef08324414b4a4db18a7a5bb24cbc0fb28ba56e20e0c0ad022609ec0e08316921339d45cb475f8f160f120e0c247080a1d7c4cb8909038219246d8827b2a4e0c7c1e8832d08461a8ca83827f2b721e141fc87acaa0f2d845ea80852a0e05fc1d7870d0f0e14dcb0c552786d2179caf44db1848e101456483f904fe56e43c287b12b0107061238405084a07041238405121209fc3af83d106d256e410c878507f21ec4b0882968383091c3af8997121236c4123840516c202140e08424aa0f46d4100955117aa05ec5f39469865a541a0e0c3d108120dac5ea814d02fe46d41d787870eea07026d8c247080a2b241fc827f2b721e143d887ad063e0da42be821928d212f2484c27b048e1d7c4cb8abb172e101407d96950f121e1c3de87d112122d5c6d88bad065a10241b4836b1a0e108a484c27b048e1d7c4cb8abb04f62e5cb4a87870fa21e243de80fb048e10144848b57017e36c45d6832d06d2522694f84ba932f4fa41e894768ebf1b144cb875f0c92549ca44471b8f6a226438d552787f2574cadc54898ebe192413d86c52d2a4f6c3c2475f848e549c3af4db182fe08fc1d796a88ebf09ec1239489132e15f413d875f121209fc07d95b90f121d8c3de811d05a25a7c33395d492132d5c07d9695010a36c23afc90d12121d7aa44c40502d2519ca3b83d12911265e12389972c1a575cb08c0bf22ad5836202816928ce51dc1e882b506cd575e4cb864904f62e5c1fc8247080a2b24aeb869916c2021413d8b9707f21b1438d88911132440c3b1811d01ea55449378be6abaf2b24362842308122f548da95d3aba61e12a93c0bf2d61265e123857d048e265c4c9875e9b6336c408e475f880a399435486372999091e3af8247167e2c8413d8b1307f25952877c23d073539fe1898f569cf3179c8a5475f848e1d7c73c8b208ebf091c73f875f1641091e12390f1048e1044059827b157630f61f684190fd61de4b68424784f60cec61e8bdd176a0fec06594bf01f643ba122c247048a50baa8ec073033d39760f48e5d052d521613f8296a29b0c7c73bd683052d30f613d9485187a39dc3af8c3c9cbb0534b33475f8e4e0ff43af827b0226109477b83d12bae0da41b58e5d2bd208fc02685a70c6603ec12b96ff229a394aa3ac0f51aad30f613d947507fa1c9c61e872704f658b43bd877515920ff43af836b029a3bdc5ea8b6102fe0ebc04281c0a90b09eca428bdd1c8e2ed2a42c27b1cfe39e4a3ad64717d54d862af86370e1939fe1fe875f04f61c9c77b842507a20da4af485ab0b4e1784aed96930de11d7e73f875f04f62cfcb488b3f08321fac88595dea443388c72b9121a43a002c917511986325042877c27f0eee1df43bc87450f721f6c3b187b50fd60b44166820f023a0a7414b86710cde016c13085d3005e08a43c7911525c20ca4a9389df109d39fe3af86c504f639cc5da83ed083244849884e718d8a39ca732c6d30da255fa6abd1950995221622d84c68ebf355c13d8e771aae1d7c73f827f0d8a2214739963b0f7e39c459b48858812221413d8d570812575c1e8875f1cfe09fc1fe8a9b2c760fe40bf8e651da2395c369925b00e645ac11b8366910b355c3af8e7f07ee09ecaeb827f1cba08fc4428e652c29221607a88849cff09ec55d8b132d2a1e1473dc7792ac5355e362827b1aad1cd639a80909cf309ec73bce751c8e5aec5a64e75ad762f0a3dfc2ed2b7208f43df4e73ac2252fa738c3f904fe59fc44895de9ccb56e46d7c7850f121eb43de951c8ebf09ec3af8113062e4db46d74e63a1de2eb26d7c27b0d8a1d7c7318e5d1b5e044c18b94752232575a731cb21172e2facb1683fb0ca236d63c093609b5f044c13d875f062e5bf43628d571cba02b437e80fb1cee39941368e788ec3032c3b04d5796425844b16475fadfa0ff413d8d57065a))) (q (ReplayFast.packedGroup 6 0x86c78d57778cda1f0613f87c0aeeb1fa4b0c577381da07d238ec5ff0c061c72969c20b25a60922bb8c3ef0e315dbe2748576a3bf1b94274852a8c2b18548ef576d82b252cabb5c8a30f761c8c36b9730aed35d2c448576784fe0fc43d647c98cc256721a9c7850f920d4abb2c00d003a05d24cbc0b31746265c5e64345a2161c543d887ad068a0a62ae8c65107f25742ba0d14b0c865d024cbc27f132d5d8e13f83f90f621eb419e9644a1df1e143c487ad0f7a0c7c87782ccab870eccae193ccaec30ecc74a575f9e3a5c4eb8981ecaebb037415f5381803e006408843c387860c7c9c082ccaeb70ea41c657598c920aea360c87d0fd50ce636084eb06715c8617f840b07fe5c82babc33507350d461908350aeab1594266575389da1b0aba8c6f90dfe1b0aba7d53716595d3636a8704ae97440c44f9174a7971b3c0ac93caae930ea41a75747960602cc5b59745ae224514a1047f387f6228c45597170fe55d0eb8b87eaae630f0c18f9730ae83169c341573f8306485ab9cc333073951b6881889f04061c8407a9738912b11d430288948f8751b43e1573d803e0044079573b85be1332b9cc66705f9453e8a781e8ae6f182c2e15735913e5062745c347067e3a2c14b573387e25cca1a1c343052d1f363e69103071207f411e80f505e507160e2877aa5f7011c97d571787f65c5ab99c7770efa1f6c3da972eae630e6c11e82ceae5f0f0c19e8296a42f1b8490b93b282b705440ad873cae5b199cb65572b856e5ca62f39724ae4f178411c5725808608e2b91d103113e4e7c1ec9174ae430a1443e88a30f0a45d2b8fc66d2135598637681992cc15c760598b2d17465644602571b8d121c62b8cc649097539be1358e6eae2f1de488581ed06964c42a41c15f2905571630695c4ae270d34988571187e6057c0f6543782be50da43ec3fb0ef2442c43e570d808205ba43ed53710fa1c62b79d5690eed4b1e02892c6ad9b010400b816ead7302fc25d56adad5a2fbc1d88c0aad5b0e9c1d58bf6ad4b4c44b51c89b0e8a4f32b49c00f002e028ab3cd6bb180936d61fd8db52a6d4cde15e82b900924cda7b0d6ad1ec1396e7c68d930232396ab3ac1191b1159c614a8f4eaca7055c6b0563b801605c2afbd1b72df9577e1b5804d06d1572e010801301e54536aad87769dbb00fc9a642d9880a453213dc55f09590706b7e804306cd02ce0598edd03820b64206832d04f6577c0e0832d081a09ecae583f9080a07840e0840d065a044c176939f04a21fa4ad784192ca6362461b8834abbf572c9cf83f90eee1fa4a5f8419167d572e5da945d87de59c420c40b39dba0b6405989dd13c20704206832d28ba2cfc0f0840527d24a2cb6d545d816609ec5da81c1081a0cb4a5f939f0eed3b76a2e83fd05b20704206936d060e0cb413d8edd03c24a2cb8895cb05da07840898251106a56bc6588c370ca257daae5c1c1065a10340f0928b04f6044c4bc89772c765b6c1769487106a49ac61b545d87fa0b64196827b1dba45360b496789dbb0ff416c81c1081a4db4183832d04f64e7cb6687772e320daa731c777297d0b9e324930485b30b64173827b022621ec7a2831d04f60b64173887b1e8a398c0e082c30d0a21ec7b5869f0d4a1a9c7b28f5d1ec63d8432685f32d46216c438867290f75a94605945d15cd0b661fe81c10816108418382e704f6398c1fc82d918322b7c32887191122440c44f955104061c84b0a8c1485b309ec17381c107fa102c2108e6307f221ec18395cb0cce0b640bd82010f0a442caef91570afa02fc0fb914d22d609f4039807905f90b6617381c107fa102c210830710f609ec73195cb0cce5bbc0f087f50afa07dc0b282d9042e0f641ee8edd2ce9572e1fc87212d72228c32895d09dbb27e42c1912e85b30784b7781c104f64a2cb8895cb07ca0b6416b926f185a2bc4328817f1db9572e6588c810ca205fc57a53078dfa492a731d307175921ee1fe81c10816108418382e704f6398c98395cb0cce09ec0e083fd081610841838e632dde5c6c43d82d724dd21ee0e0827b0b0658bc07a82032206354443d562fade60bf2ae5c7212d2622a43c595caa60f044c55d8b572c764c1a173d00104f65c4cb8b81c104f643ec1838e6305ce05ec100878522061e2c3bc910b11521c7c9d986d72e361564b86827b07f65a04aef836d03be4e4c38442e784f6044cb17871f27661b5cb8d85590a6207740ec845100e20b9ab8dcb49185a56445df562f84f6228c454889f0ef21e2c100818d2c5e15640ec9719ad025c36b868b12ad030fecb405717838209ec205971381662ed46058b3f297e1ddc8818203040203d40bd818d184215640ee81d902d65c4ab8ac67d09995c4e08996af08a201c40534dbb84ce36eab88d7092a4d5b3636281c1081a0cb413d96cd273e2c4c4489310ae1f0a2c06d80bca7c31b149f055f7abee2bd2b21c4512d5d21ee3bb887b297e590c5818b450ca21a4e31084d50d255c361fc827b0eee22448939642ad5f160cb57570b8cce03d417b5471a8e20bdab84c5e30cc908c60b6823106d95bd631796f4ae0f44443905705851602f2b81c6511ced1a3e3a1868eadff4fec1c456fd86ce541c11b56b998322bd4b5c91b4addb1b8439156db865a1b4c368958ca5171c4494556cd87f20cb4aef96a9a73e224233fc67f0d02) (q (ReplayFast.packedGroup 6 0x57bc054405382d6014a712ce571eba045c7114d539aa6408c71281151b21408e08b81191a9939660388043014d383e8b482009aa73964707811b1aa53fe672a96751e910a7e14f82009f8b5df4bd14fc3a4960cec25681df009e5d8c91789471172244c0658e289f7f4bcc20183129b6701948e84da5a53e5e2c2564d9f9b4a3efc6d9826304de367a7dfcda504e2099c6cf4db39b4209a47df4da59b4a36cc12f826b1b3d36ce81182611ba536967ec8fc504ca36926d1cff91b46098c1378db29b47368c1348fc29ff33fe46ff8261205d0dbe201804b009e0dba713ce271f363e347cf8f391f3a364c2e3805b10c95e8e7aa8f331e923d1c7108f4d0c063a9a7f4cf551d9e3fa47a257a1888a12eabcfc9471172253cbc0d0f1122556fe7a495bf1b115df6bbe900b202a09c46d6577daefa371c1338dbcaefb09a41329044aeef11842d984eeaec7058c0b592daae630cbc0b1814aadcf097c78d55dd9476565c52055d3880a0784a3cd1392bba0f929fcc6612d654fb60739538a77b162c8b482028edb17fc3b653bb876e0eb451d517587f22e428b0c89f22060a14180840d22e91f0600b800b02ed1c16a3c943e85a7265c16984010e0a30145b58a6d277a2f3477b8bef22c20c2c3e0516196d62f345f78c0517464fe43de95d28d1f1a3c453470585a610044cb916127da4eec38293e714e6290c1d397a2a7770b4ca2293baa8f35cd43d753bba7da45841698401132e290c5298a7328f25b9c9dd8a60adcf0fc4bbb5479aefa0c5a9f6d45105a545861698997288a2a22382c0e5061607cc8b083d3056e0af402693ec85a71c141699478a7f319b4a39521582e63a4a3e0c66d2dcd0b4e0568705242a0c2c18297312ec64fe459b8b1316420b4c1f887c0a7f31c1490a830b060a5cc4bb193f917aa2e5c1d3821b2f022e5a9fcc705242a0c2c18297312ec651245d683a727f15d8e5ab8b612f362dd2b98cb4d17862fac60c83f304fe0c843ed87772e214856382921528f330145b58b2d28f202b2727ce4f228551e6185830517462f34a24c66d07ee512290ac4090e0a265c7b592151dee02b41e483e707fe0c14a3c97632f3e2c4cb988b20af3f5e745cb91431122440c44f93a10e424e9c07a86671aae0e6abced4192ed75dec45157318cda086cbb597231e461a34a0c90031146229cbb387bd06825cc437a9008aed709fc14c945f0f625daabb1cb5716c25d8cba6c8a3283151e65a6945717862fac13f8e8b2cc202fc0629479253e515425d5479985a3c8c26f881b28f257ce080812ea8f309fc07a84e52be61f7c320864d05a251e414c55f38fc6158c3c287bb0fca08140bd83c2a42b3dac20487052f32485421183ff2be60ed4ba68abaa42b0c2c18295f3076a485454d55f3abe62c0abcccb8b076a2bd2ba6c21b1fa65c8e94f94552dff491c25d55f387e62d5c55581552f3207b29e9c2530d020bda90acabb159238de10d827f27a51c164cb8a6d148628c471b83a7076a29cc50e80ad2e460bfc4cb8a6d1486294c10d8a890ca2450c448889f0e3e1b5c38290052be619942dc85b12e9a546c2af86d50e0d38de4cb8a6d15125e7c71b8a7306425e744cb8a7314862a24530866d047e4854b7f8a85143a1564b55900a9c6f5e7c4cb8a891c6e5e769f3979c9c6f13741ff8e36af3f265c54497a12f3e265c54497a394c229cc9fc8a42adff05fcb7f57a1932e2a24b91979f85fe5e765368a4314a6086cbc0c6512f015c8eb918316aeb30fec3bc910b2a6e1c6405f9758adff5bfc8da579b8cda0c84bb3827f11461e143dd872304020e1c1675799a28a450abcbd1410e315a8eb5191429c6f265c5308a890cda294cae88e36af2b0c84bb35793832a09441cf4705a6fa4e74382543ba48e4e8c0f9434fa8760d3a1c9c393106957ce2ed85e30e0957b6af995ec9a7b00c469e4e6fa70239bc2e156c980d65b24052579180f20972bc7c37b1dc554768e6951cabe705fcaf956adad5a2dd45b583a516f95e36367815f1add5e2e02180a2a39b007400b81109cdf4734010811099c333841388e6e9cfb399c73e826f19c15bb663382bea42b1b84b76921507154ebe1f993aeaf13086c5be578784aa56b403c81d4af0b086c6d556e7a10208fcb7357738afa059cbb9571fa2224eca9fcc23f2e3e4fe4813574f831a485ab99c19700d60772b1ed3fb040957060b4946728ee50be1e882469d175ccc74581e8a213101cb1e47cd82fe1f324cbc0b3132e570460290f301665aec5e689b3135e2cb41fd972117ee442420c80f901ee1fa43f59103113e1de488582010e3e1c84ba781ed26221c6409d86b30cd219ac063864f285d57064cb90f32b825b7cbc1c3e908325dfe3f5977ba2165082b6fd745167d57064cb83ff27ce3bdc7b595c1074e5b7a8b6c07922d95c8e1ff8ef6ab4f0e9cb094997932e044c20895a6ae3b1034b9154579716086c5e149978166515c5fb971d2efa265aba3c21b1e6151fea3f8424a8af02cc08997472ef62df418e8c25176a086ca2b577baefe5144bbd8bad074e3daabbdc0b304365844bbd5781a13251547f0577fadbe5df6205944aa7970c841d493caae8f5d1cba28b12ae8f5df4ba3821b2efd515e3289456aeff02cc79894552b155df6ba380b3169a2f0c065821b2ef738c49238f30932f02cc4cb8c04aef3) (ReplayFast.packedGroup 6 0x1bf4af59674911b5d5420281f92af6078426584370d0a0cec2318637095a115425a888d24963e7491c8fc5294d5f0e9378460af833e6c6c98f8d2df6122451f517387b20cc48b94a198a8a2862bdfc54714195ef68b7852aaf7715144a857b98a8a14e45c045ef8da617babd8d5eb253117be11785eea533170c1449298aea30fdc0f651a1a342162ab4fd1892a5156fe1e883c706d147be0b481de9c5305140b840bb81761a5c34f8e2908061d8433a8679098619f434d91ef239a00346ae801b00e639949e4822f1cde0cc41b581712cfe07749b397512a5f159c25b51ef817638a434b96b28ec308443b04e2981761a7c33e869b0d2e1a1419d87272a5e4484b4f95bf23de492c7548a351c5259c6b388f1aaa5f54bcbd790012472044402a807300ea5df494f97b11e363d147a68f4f1e663b3c23185d323a15a7e393869f0cea130c34d86970956129c21f86f90dfe10d4b4f84bd0ace57acabf91fb2f6f5df4bcf57b58dfe5ecab3fc55f0955571e10997b8a41b0f1caf451bd87fa48327dfc4530c3505b624190a8817703d405d816d0e4e46f435283032cfe571c0ee8073299a3efab3fc00d2cfe1b4c22284b709761594a99567f801a4734b5994cd02e20db2abac40305d658a41b451b99b4646e2a66d367054e12ea175c0ef05d612ea50cc547143146f60b691bd1d96100c37e86a10e0658749e481dd03be084403981631aba4b6c21b921b29ad46f60b691bd1d95529eb0181f6a45f0fb40f74761842a0ae20b6c0bb02da1d8435286a723de533491785590dfe0db4b4f816b097612f4222921b0b4e529a917c1df03ba05ac91784bb097a4d8c90d92cf0e115336202857d299a52ba3b0c16d017603d43b086a12aea571e29b94c8aaeb40040ef81dd02d6502c9178eab2b7e4b3c38483651e96492c78fc545147d1d8635591ef0c661bf4a57836d2d3e05acbd042e18a8a23220b6c727017603d4342833b2f6e1a94353831305860b8416e95752df647bc0b685372f6a3c7cae384352f761b4c9b196db088a012ca65925b2cfe490c3b08a0caf7714dc07a96f1ade21c22ae3c5372f5e12dc25d95cb0aca5a7cb6d86f32f751d86269811b16a61d8458051b99f1a364c7cd8489237147be9b397af2b8e12ea7c9d36709753c7e7c88f8f1e6e3e4c6c885c70be6122c31191ef1e3d5eeebd784b7097621942b380bf245e0feca9b925b0ef214bc3f584192a515ee621b8619225259042e157b7a37a1c9c05d97b0af6b08449258fc4af633d246c48f4d1e8a12241388b7915522d4c1f581bf235d46f605d86850dee1bf4350870311fb3d246c48f511eaa3d4c7a58f451e9e121c2fd85cf0d6606fc31d91bd155223f447c8817075614e441c86e29c73017471c56758c5e18cc37e86a12bd2085c1ec9172a64b13ac99256058c325382afbc5dd0bc20da2aeec6a1267212da9ffd3ff071d3f0e7ce89cb2a513e767cd8d931f3a3c942cf85c71f8554a62a395278a722b928dccf9b1b263e7479c8f250b8e54a47e1c02f26650dbe1f791ae85d701441b740bb81765a24159c53702db03d4a6440bb856602ec18184030e4e1a942298077098210dc9c08fbf2a6646e4b02822f097a191c94c85670da256f4af59583081d02ee17580bb05661a94917816d091e12ea0b6c43700ee0bac159872706260434b1480bb0d4a55d416e922f0d4e11442298685067612b4655929f1c525bec7e18fc525b605b41f3843f0b861b44ba9836d2b06053443281ed0eee549c88180cb2bb9549e5a896ef16a921962a38a8a82db0c4c16e922f0d0a0cec714810d2c5205b4afb88649f8b151c4724865990232d46568c37194a323402c952085d70acc35282eb091e1bfcb4184ba85d70acc35394da85af151c505416d821a0b8418182d705ba48bc432947881770acc35386a508a2114c03b8437080a1c9c0b682eb095a1be437f97b3017602dc086864703f23efc1898567045e57ac73742eb8e4e101435386a505d60434170830305ba58a4bd9929f2dfa1bcc6cf9603073628f64a996ef12990baeb59831282db10140b682eb03e612b402486ff06d90bae202816d009607ca159c4511f8a0acc393855f0c6e12b435585e52f623b2c25a82372b7e492c51a8a3d144229041fb92f285673f1422984370c6e1aacbd882eb095a1be437f97b52a4e0f1c20182b3245e59d41b6915d236e0e72bdac2172f69549ea93836906d6596c32c821102e25d4c2e142eb8c6e1aac6498453098210dc2f284b11d96195c25a82372cea084c8ca915d05d64b6ca708615065a5b6cba957b188a610dc00897b1091e1be437f9683097253842b395eaaf6b0cc4a7057b18c6e536a398c5d10e613f1603b84370d0a532cbd8848f092a1be437f97b3016e04348ca8fc4af671014b14836b06d20844b0157b1880a18dc35584ad096212d40fc57af8afa12dabd6c3ef082d5eae0bd829eaf53038c01357a78bce4e42992c32f26495e9652c959714bd5e8e51e8a212f170fb48d74f619ec23c72b3acf491e363d347998f511c4259d46c4400d801a002c088567580b65482adac4032b6957be0c881d4a5e714e48d7516983be07740b181a8a05f3e6c79c82671ebd389e02395ee996742e486884771be932ae7cd8d931c4e09a479c4865995e32cc6518cab191e30d462f85c700b609a443250238082))))) (q (q (q (ReplayFast.packedGroup 6 0x54a41f681ef22665a7a069c0b90996115421b812f0176034c06f97b51119195e05c82b306121a9c35280bb0d0a132c8ca96fb2eaa161419d84b724de4a7c619856123710ace05c813701ce02e409a810901ea04dc48a82b30176389c35086570cba12d425695c72efa399661994c89c4f10dc35586330dfa18bc31b968308c208dcb2095f106da191c2e1802302e130ce2a385451551245605c8137099603d41599689122a1a842638583056a492c9784915856602e409b84cb0212042c05d86ab0c661bdc37e91912d0608dcadf836d231a45ac6888fe88d2f10dc10996048ceb377c23d8dfe88a70da49b1836688870fe438b42b38566538a0f5c3f703dd038e0cc92a8817702e448a91ef01761a6c22984c30956131408281090d3e19e433e8ea92efa1ce4bdc97bb1e8e110c07180bf004e07ac21c96f2888702e448a80bb0d3e1a6c2298ea92efa130c2558105021203d433a86790d2e4bc4a6496411e8e5eec25d84350b86110c0134a3d878e0e7248ac4530176131426185370e731624a63884288a702ec34f94e283d7006c8cc977d2a6e245205dc0b90e4e02ec35286a706120c3c0f58109020a049ca33845303be05340b5816304b21ce425d8435004e251c4a7891307f258da39cc1df02c605ac8084453856607ae05c80bb061e0c2435386a50d0a0cec2659755086e46540f584bd096e49bc07180d7253e077c0ee8d9f02c601ec0138e65237107ae05c9755223e02ec18484cb232a0c3c35287270a6e1bfc37c8559097a12dc05f929f06da56fc0a6918d0b1221143bc81eb06de389a05dc0b908a602ea30acc330b11114e0748ecb0cc212ec15d863726cd02ee05c84530d4218dc31786330dee1bf430a810b0212466405d920d0e7102ee31780b9021604248cc86330c6e1a842c196412a2659d41e586470b86004422282111e8a361c05d89508e7318dc381911b0e72486caee4615aeaa04c425b80e30889114e05c86ab1926538c07a810b02120414159813703be12d40718163095a0964bbe94c908a65984bdc44538c921c9c22985832c82544c263845b29c2251c4a783f90983559c38c445381ea197432b94c92f7212ac25484ad08a613042588a3d0c2a5a14a7054e3826a02e24f4c5450a7227a2992c55f0ab21182978d7b929914836196920d23191ce6007816b0e7140466cf94e303be367c0b595049e8f058c99242e19b86098480840bb9b123d2423e8f468173161405d80b905c21a7c35284cb2eaa4bc425b926f091e1582978c72701760b8434f975509961a9c35280b90a6e1bfc2af8559225212f425b80bf26ce52bc1b68d9f029a1624422884d0ef21d1c0f5918915fd0b861708667017214dc8b9d1a30b113c7e07d94c885c302e405d85850dfe3c7c17081e1290e48e493784cb0ac210dc22a97b285c31c9c05c86f90dfe0b8429b80bb09965d5470886ab1ff257ac937917322525df4bd151738cc210dc229848f29c25cf425c50ff80f248a278fc0b90e4e0b8429b80bb0abe156426597552252447cbbe8ff92f45396e9f2953707b243fa713cb312dde2cf2481cbd12dde2f6a402d12909950b8638180b98e4e02e405d868506760b8434f86a50d4e0c0c2659755232a396c0ef81dd00f65bec4028903086e114425e80dd1c4e399629c89529cb702e417083030d3e02ec26591950d4e1a94342833b2df62014481833b0996465440296fb086e118c22884551cb6354c153833b1f861b1406e9574900b32ac15391b885c302e405d82e10d2e1a6c33e86791cca077c0ee816b02c63fe47a59173100a57e4bbe8f1ea2e7100c3b0843700f6484401380dd0579399605c82e10d361a5c05d8ff91e9639944028a189ccb100c3b0867d086e4654732977d2792396c11796412afd0b8605c80bb1d96100c35082e11c221d8421b860b0c661bdc37e97b0a1db0fbc876841aa2d315bc266480589560b8634d84ca85af160c29640b98e4e02e434f869722e60b5c0ee80bb0d0a3fe48b4880505c258fc8c392f1096e4d9c92597b8ac7f10dc9678e650e1145a616b81df02d202e434f867522e6077425584a9095a114422a9169087e58fc38486d106ca39948fd8d9f2f3d58fe1cb97b72b0502e605d84cb22e60b5c0ef81dd0d0a02e49678709100a0d949258903a4de5ee205cc1dd099601ec21b8e112eaa077c0b4816b1d2212b4228916912061a9421f84bd01e6007c05c86470b86560cb1f49038d563fe4be0821112055f06a70955f2c7d45ce05d869b0996182c16b81dd00f618dcbe1456d8ada133a7e2c07b08c1005600a800b01e5383e707858a9f3b18642e14da5974e5bbc5d948fd842e45ca16bc0bb05ae1a6c34f8ff911fa28647a548fd9ff21a14b44845108aa23f44024903a49622e247ecda52496396a16bc0bb0d0a132c16b88fd100a49bc89496fb2f7120166c98f8d1f36122440248fd85ae1a1435386f70dfa1a8447e42d79f3a02ec26584372eaa1c9c34284631d2218dc256845108aa2014a948441087e0b5c35284bd01e6007400f80b902e2191c2e186d11b4a0db216bc3ef0d563fe432482d70e32224444d96512206227c3a2820104061c7ca9b81ed0a1a017c05889029cb729042a08a0c900b396c6c98f5f1f1a3e6c13888050b3d3e7605d84cb086e3844202888d1f3a49bc89496fb2f72396cbe04f9d8dee) (q (ReplayFast.packedGroup 6 0x113a3fecfe30f2e177c2f086f50c121bec37b90b30dda5afc40087fca167119c99e909f89ea433a802c7970bbe176c2f086090dee42cc802846700de096c86686ed2679402678e8f3504c2362a78bc03d04551ff67f7900909ea3fea3cbcb7f0dee1bec37a86350bc2176c2ef87970ffa40ac36b8bf311275dac38f47fd8b8a40ac3fe8c0716f20db40a695f106761b5c44983af15c652bc59d83fb2ad619445d88403057e02fc0f48777113e1c7a3fecb790dda0cb460d965b06d22ec43fe865121c64334802850b22de3c5a815c6d71b51224e84590991fc2194401e88929feb43ac3bc8def8fd646226dcc5390b1136a687a918896ff1e5c31985e10c6a1bd436b8b7f06da05347f18da9170a307c1db8aef295e2d1c38f9457114536a637b85df1efa3f8c2f086f516fe57c41b686f70c6a177c2d785ad213e4444233848109ea3fd46f78da92e0a097c376915d1b713fd6a89806f00e240ac12f8ff4aa27010405390232a13035ca0a5111a13e3f8c5bf86f70df61bd431a85e10c124442a45c579277d515e3bc9560a2234444376832d06d21ff4863846521a944467fd95dd04be5afc818509f8dee1bec319909f22213c5686392cf22ba3c541bd9030a2231bdc37d8fa4a13f151429d8b8b171215e4a45508991461de40f44fe38dee1bd42ef86fb21265adc84f4d83a2221c7a5bfc63316fe2db43cb8bf90dee1bec31a85e10bb6177c6c18fe32d6e424a7f1cbff07562fc43768c030a763feca89825f1c0641b4aba90309b0718cc31a8b7f17fe2db43cb8bf90dee1bec37a8d8307562fc4376908918052dfe37b86f50c6a18cc3cb8b7f170a307c1d886cf213d30ae84583491fdd2dfe37b86fb0dea18cc3cb8c2b16fe1b3c7f18b77074a360a7f1c6ed21122e22615c6f70df61bd4319879718561b3c7f183a7181a1bb461190898a76439a7f1d0930a8a166c6124c2b8dee1bec37a86330bbe1e5c61583b12126375e23c908e9b071bdc37a909e98571b3c85890890a760ec41d38c230dda30325a9d45718091ff61e383c9259e44a41cc47978f2e177c2ed86330bc218d437a86fb0dee1ff46158b531b061bdc37d86330ffa3f8cb024d838dee1bec37a86350bc218cc2ed85df0f2e1ff46158b531b0654243678bfe9b071bdc37d86f50c6a178431987970ffa54245ff859b2cea581429c8c29213e1bb41d38c1298575774615908309ea3f8c6c1900904d6427a6c1cdab1bae097c6dc916f1b0606dc0ee8aee9fc71514b794c2bad065774a2288a12d3e30ac5e185491af20774a8492cf180a3f8cbc2569f8a8a2d1ca84974517fd420eb4f8de49fc7120423a908304d63f8ab82d7051b56097c6ec5705adae379489484671be55bce2cd9674aad755ac87456c38f8251eab3ac997151158eebcc8c04a07704ac25d4d7995ea15145774b53897604ac05647fd8dee02b437b85e10bb61e5c3fe963b1c1635e4802480184be13d481d47fd8dee18d437d86f50bc218cc2ed85df0f2e581432887fd10022d4cb3a84f51f7559d63cb85df0bc21bdc7f7908b04be09ac8148d791bc9200632888a1100259d452784d70dae4682b3ac6510a8a20064cb8a528ffb1ff4450950905a602b4182880109a259d2400c8010a722ee2400cb930dda5aac4008ba8ad3f3fbc135908aad0b379427a8e0cad070c2c5a95675a15a13d486d563f9e46436c1a4908ea06f01bc8cc5005a132401412f9036ac77401413590989113222489455dda12657747fd56058f2e178437d86f721263fec135825f1c0640c48368d798c1201bc12d86ed267a177c2ed863525363bcc7138d79097d57761358e02aaeb389c25d55139ff609ac84947978df61bdc2cd8796a78b005cb1d4b5387fe4f123cbc6f70df61bd431a85e10c66176c2ef85c52aea1e5ca8986512bba15145a987fd147e5aec26b91ab16b957764cb8b5714861ff6074830b05751e5e87390b10d9e13ec8498ffb082200f411487950f2e1f5c3fe956d077a06ac76295c71c06010405480ab002e51140b855c788d606cc86392cf1e2955d637b86fb0dea18d42f08633170a2e2c2a290e70d9e54245b65513aa2643a2ab5d0e32a2713d48595509ab7e51daa82c3e90ca255aaa7dc17f053d161e2c39159262153c63939360a44b157491254e3908a51be3bc910b2a6e549405f9718a51b55849468200a8674f349469550a8070c84b9f52f1a20e106a91cc3ef0b16210c422889f22161c7c38b86d70d8a1c22906c3ef0ca2500cb0c51b9ae46404610d8f229fd3508436794329f8701d48c84e7daf86132a670cce11cf908ce11982350016169c12d488391061b8a775c26f29f53b7601794f09ccb078491c4e2782563b72655c10d2e09245619b9752907709a441d479980d21e62446c42d2a11219603992288e7301cc088465780f651ba05dc5450a8e2b8a05cc0b901760c3c262c0e9026d034e2ee96c28177034c34f869b017602e409a84c3098a3aa4bbe87390a6e12ac61942b38a423f12069c2b30172034c09383110d4e1a9405d833b0cae118c34284bd0976354490d848f253e3bac655924b1f865a7c36287e90e121a8644f93a68caf0acc05c80d3024e03d435386a5017612ec94f924b1cc9034e05c84cb0cae114409780bf05660c248ca975506221a9c35280bb0d0a0cecb7d80d3096e123c94f91b910ca) (ReplayFast.packedGroup 6 0x5d14b9b95031d32079c21b8025002610d425280a1121a05c40ab8ec09d33538cbcc84e12ed6079cb9e8e990abe53b2b9ec1570abe2432651cca3194a579c7cc572d860a4db2a71c4e10b1610d4a7155e389c2280621a8f6e89c35dac1fd8a0109c251bc29b85550ab6157c4fc890d09ca578aaf3c5910b1e44baaf1d6d102ae1dec41484fea8df280429b946f23b5109e1fe842689c35dac500853707f6079c2dd85b50b5a009400985bf086a5d14bd188452bc6157c2c481712a06243408996d102ae1e0444e95250c924ca4af3865109c200f411b8e8eabc7156c500c437086a128c31b8a01086a10dc252801b00265cb405197990b7616d42d685bf2bc624342dd85b50b5a16fc21a95630f022274a9291430c924ca4af3572d886a10dc50084a501425cf42bc97452a07236405989b4940310d4a718435086e128c25285892e5a18dc482c5391402151c26b89050142540ab96d72d07f61de48858df2ae5b228c21c92512e5a3542a37c43528dd5e7e8a29524aed75e644f7976b086a5e7c7b891db2f471de4885956109f64c42bcfd79913de5dac21b84392e0a27a43c285830992528416b57998af25cf2bc2c6c5029a5892bb5c537086a5cf42bc89ef29c61622ba9d705108a162ab9ec43529ae12e432480bf2ccb5994a92573789ea13dcb125705a2161de4988906b89f2558277ec437086a121c23a90a090a741ac2888efc8b5316a423d8852ade7190c32282f8adaf015c08c8489011d5a7e02c969ead6f1734313569f805e06cc1358090a8871004a21512787f2449a2e8c5d113cd5a0eb418f9b1f1a11bc7c05685ad0a3b542868f88ad0b142c2848ee09d2f5a1474b84f51d3d5a1627c84f71ef15a0eb418f8f08e63dfab41c48508da3e0ab3acf4d04da3d12b1fd06104da41023fcc4650ff255b2425c49f0bbe212a9b5c3fb226254926ebd36b1bae3252b0dc6892539581616e9168a61301b49844c5b90ba457c62d403780c6045c01b55c78d060b9426452df80c64b7a841c85d10b6457c8ea9082ab7718dcadd55759922099c64c534186e614149a0556b80ba4b7aa95c05d005a06e404855138d9e2d9aa7fd69302e93b3638882df1d993f7e7ef8e32a9d71a1c65854e59942515e61b846b19394dae2b484b9056a12da626cc4d189234842438d22989b4dac626846d18a14dae23884751a5934c66508477186d34962b784ce9a33349468c84651a6134ee6918d3b08de34b298cc12b0979375e2b48c451bae12f296ec63b0d0e1952958c20b0d660e1c2d287a38f46093a93ad15d29ca44a27cec7110e1e10dc7ce516f8a4645ba900d2bb012145be3878617072e1bc2888cc4d090a314287ad35525b9439e98c8b7ea1cb1c4438784372e6d014602894fea1c700ac08d808ea19f120c9b550cd8b8e53aa863d0c71a2e11ec69650c788fe121468a50c19952121465250b7994211cc65450b5a16a11bc23d8d12a16b34842348d14a16742cc23484731a2d42ce691847f1a2542c62aa852a9dd314840e881a289c3174477484e0a15b51dc0bb50a78e4e510a84fc40103e5422e0338511089d420e23285d10896000421e503b8c0e1a6c31c50298d1218ec14a8654838b055c0e296d0a00b15e49274fe38cda469278ac4d71e2703ec9de4ec58cc21ab2706c3f90ca230e23cbc7970c1218e2701c7eb0fe21de488587e71be705e49884de582ae55848ad8db89b57097c93a4d7180da01049584aa39bca3f8c6f947918f224d7a104c4630df61bdc1048f13008a2a8c4448e0295471bdc37d880104123c4c02780450dea014400586091fde35c41b684631c06111c967846103b61bb45518aa52c7e3c542438e0d069236aa701ce031d8a431c23890d49d8b11d424390c09c07380c6fe846d1be535c67628e03037a35c2762c1bf03723b127f7d6d704ca097c6d54fe3a14e12048634de59bca380c23590b09bcb119c23a8de484130824789c6fb0dee3e947be84791f310826104846308893c3e03580a49d0300bca954dd7854e4a7a615c2a72b912dfe302920090031bdc7b54209985620043fe82090f2e2dfc2ef85db0bc218d437a86090dee4b3c99e86ed2d7e3a0423c8f23007a375cb0d8f1321b606dc9c74dd78f2e200437b85db0bbe2dfc1048635259e1ff499e86ed0c125afc6eb8e819e1e40a4740837b21153a0685684d111422dd2720c3732d7d30ae40087970bbe1bd437b8f7d08ce427a400c6fb0dee41b42ed85df0ffa40ec3fe88010bbe176c8f0803f0975200640086f70df6431a400c6f70df6177c3cb90b108ca3e323fec5df0df61bdc3fe90b10dee1bec3fe8e030dee1bec31a87970ffa424c10485e10dea00c42358ffb2b8e439c9c783731e291ff610487970bbe178431a86f50dee5a1423a8481211606fc85390b71fde4b3c0178f0f271e0dcc1bd915d205108263cb85df0bc218d430486fb0dee3f8c10490832bba120423397051b561bb412f96d71be601f412d42098dee1bec37a85db0bbe1ff4858842d1fc62dfc2f085c50c123fec87390e30412097c01e83490c961944836903104563bccb5f878f21ca1bb499e90c70d8e17f442747fd9fc62dfc2ef85e10c6a171437a86090dee401432887fd216e3fbc615825f20aa40a494d8e271de645bcb5f8e811c8242d478786ed00be00d499e822b214e1e3c28585fd23aa))) (q (ReplayFast.packedGroup 6 0x1efc2aa88d2802710dc012801b002610d42c085790aba156c2a884c91166232c05288d303420b940c08c93225e515c6434ddf9bae0ae24fcc0a1026927ce8d1858c93df10d42be80f1097126ee200946a82e326ec0b848b78cca5eba0b8c5bb0b6a1a0c333953f086e05c408584c90b0654fc01091a3120905c64f0802113de3e640b888b693df467c39649e18b7616b421a95cb0cca12ea4dac401084125e61d283e92e3d2566a919550927f44148c4490d831a3b8a46fc3ed236123661f791b08f7f1efc46f84d313e51efe26b84d111951dce23b8ddc8d235b440ab8772895346b420b4259ae224fd42804021927e540c12c893f11b2256448680850036004c051802113c2540c1d883ef0f7e1a4420987ed0eea072c29b8ddf13de18dc25445bf8116072a21cc6cf1d3d096619d802113c21a442d685bf087244c42ac89ef0daa27e43678e9f039e3b7a11dc6d501c71b3c7964021a2b626d43df86910b5a009400d801300424b54183830d04b225e411d895904363c7474783b51b0e24340e980e2a5ab466c3df515b8f7e0cec86695028f7f1efc49fc171127e3eae21a857d01ce12e2504c649097d1efe5048fab12f2540c19d80130b5a08ec2dd86650ca21efc7944fab82e243cc49f4f799d2e3a6a4e9d52522821c823dfc21b12b11a464e987bf0d2224fa3dfcf790ad215943df4f7993a624340a681591ef13e1e2be80e703f53de6abd89b49da70ff4a094a018afa52624e9c0e30ab2157c4fc89ef1ef207447699633140213ec76f86ff13a53b4e21b84350e021bec76f84fb1da63db42888f7a9ef3038c2af89ef12b210dc21a94e50b6a16b400d80131f0e13ec7bc87012df653a496a924a9f0f10dc21a8f6d1b1a11c47b74f79886e10d46cc915b1f0d3b7e21b84351dbe3de47c384690a223eac37d8fb8a2b711ac7bc5133829a1d72898c55f01c53e861f794089ea70fd489894209e7f02840ef4ca7a26607b24f4c4090731274e21b8f8b2ed611a47d749a9a2b61632348c1571219038e2d685bf0d220cec07186d50d9e3eea471c4d70b15038e21c953f01c6377c4e98437086a329c39640e38d220ceca9f85b50b5a006c00985bf0472038c4ac86d50d9e3d9c796825f04363d4c79f897905fe4662071c0e30d22238c0b889a9138752bc2c549a9886e10d425284a3014218dc45bc8b709ae2512471c6910d9e038c348833b0b7e16b436a94f103c20fd465b871711c6226c89787e70b062412071c691067654fc6ef85ad086e16fc4f786d50d9e3d9c7d089e901c6270c49bd55b12632244a1046919bbe1a444988ddf0d2240044d44691ab7605c4a0d94ed02e2251421b8435094a128c05088b709ae1a4449b8f48a9db56ec4ddc5bb0b5a10d44dd541baa7e26d4af3893e937753b4bd749679b0e402249bc5bb0b5a10d425b892589720abc3324439926e0fbca9f8435283626d40b88439124a2414422910b0e321924bd189bb0ca2259c2be80f1097d5e8ea0d8ddf2b7626a2a57d77b1089506e1f78937295e506c21c942122b22412b9bc3b10835506ea9f89b528362562a57c9372a7e1fac88594af284226d2a57c7f10fce10e4482d737086e10d42c4858b120a129249bc43902e254fca57893f126e5e7e8c487f12f331f9c6dc490593d210dc21a8ca7120952be4e586c5002652bc2d6964d046d579e19d953f1bbe579c4f7573793d2162221cc3ef08721062af3d503014247ba21cc7e9113e1c7c36b8438aa7f15e48e0515185fe4542a76d0f30cc924c60b88930a84f1b543865057ad0a3b62429c85320ad46ee1e98420a19b0c448cd4ddf9bbe46ec23695e72ed643328ddc4352bce10dc7b645978af6165a866c437086a4334852848521414336239846d21550ee604a837d23760ee285cc5f321993bf623d90b89bbf10dc7c084351dfa004c00d84631bbe029c2da85ad086a18e4a1381290d3a39f2a13d05f08ca414277ecefd215211a48684efd88de119485746018c02422a6efcefd1bbd48b6adf918c887310dc21c922c9bbf10dc21a94271bbe37a42328df4a84f10dc21a942708e211f48515427886e10d4854846b2171329e31b84a291c715f40b88591127e25144718437086a129425186918c3a020421b921b230e199c07a8ca70d2222da653c1291e91238e2b28437086a135c25288b70992028407a88e31937151ca6445918af205c42c88c9b194e509ca6bc55b2381509e2c889310af616ec2da8437087216042bb966309921a0c1728c94994f16440b894270af648f44984ca38af2535a64fc5810aed326e0f089310ae215aca9f4591886e10d464d94ed0b22329c64f8465194553b621b8ca108d21194bb58cac8b2353b464d84392bce163c2c88576abcf10dcb9b976b2d0553b664d84371f1653b42338ca31f49326e5008437086a32747be8f6d193611b4af38f7082e310d4b9e8f6f02e25e64234973d2ed63e3abccc4372e7a3dfabb5c4371efe3e6450084670e063e32b9ec171086e10d4a7696330e065cdc7b6846d1ee15cde23c84651f0158ce21b84352c663db42378f72ac67119423d8f82a9db10dc21a8f7d08ca3e2a77ecefd086e10d4a7655e3890658caa76d4ed1bb611b46ee54ed88f2119c6f34efd89023bf2a71d79f2ac13b06106820f0f593a66181932c89c30ff48534171aed61384af194e32f32) (q (ReplayFast.packedGroup 6 0x17142cf885d22be327401e843c8eb717146808c43007a09bc3ad8c3f0d3e1e5261fc03d0eb6171476687959a1a17cc7f3475b8d0a3b34686868709ea34242f18d0e8beb33ec009822922520eec10988070c3a1c442b783d70ae609b48ae91950dda1c24ab496db112250845b345958bea31421ddc80704520eec2ca90b50beb515c67f45958c3a34ea1ddc473090a348424290b528ae33f2155d181237d08a64038229216a0aaa1d0d1410e3d0aae4038dd7045255d465f8c99055631446688ce918e2473c1d042ab9bae55d461b8c91191a06fc77591cf0b9a328465d92cf18b108a640390c1197e201c64a82290d4a15a41558d71077612da155cc81192232641558cb0877701142b484bd02564c04055424b874a104a114ccbf04520f3c2b783d70ad210842ca872c8453201c65f82292836173462b824b1ae21bcc1dd8cf519c631b42fa91bf22fe21746738628877732641258d71283632a462b8c690b9a46fc0de83470f2a45fc3eb885d07764e0c1be84850de634da1d0c6f31a81092e6548c912836315c64c8c810b9a0dec032862d0eb647443cd848522fe46fc64e936318ed08a64038dd7222208a46648cd11986099c1258c7d1ae2320c03291d1090a3c8a125cdd71992330c1338cd10496320c0db837b24ad092e6eb8cdb19a235c427c8c6a8453201c30e8cbf074230fc6b88c7d0e124b3c1148cf309f231b2114c8070bf232fc1d08c3f18ae44446eb83dd079e0da4626938317fe217442d917f222a08a4112803507f219440008705049531368598473008a349c93181cd09f231d261fcc570c3a341461f8709259e348c98d8d17008a498c0d581cd18f24bdc208953f0e590e864038c4d19320e8462b911118b332446d98c80874301c43888569218e01141d086110d06316491184bd0256029a62cc301014d0e8686380450c3a1c241d0947f24dd3136626880698af09b41318ce2989b42dc6508c99195232446d58c80900f32fc65686fd100e22dca0d4c3f9a0a0d2469f48b7a96e3262403ccad100e22dc2ef8045088922de6568cbf192a1a9c40386f70e061bf461f83dd07ae0e6c6eb83cf06d222dc62b8c5909ea343c6798c4d1a9131661ee83d7073634146748c4d1a81315e1ee83d7073634046728c4d1a3d30fe2b4860d1c4e550431c85df097d201e6568cbf192a1a9c6eb83cf07ba201c6218c3b0e06314430486fd06d2315c1a48c3f0c1a18e42ef84f5188d30fe62c8dd71876310c1eb83dd187e0e6c626c25f29dd201e6568c95197e1a9c38186090dfa34546668807189a121c23e92931a2d201e2b48c711a5a201a638cdd707ba0f3c1b48d051a7e09aca0448078ae615bc2958dd707ba0f3c1b488071a1e13e427a8c711a02013c99c480784d606fca8997b91a92201c6934ccd9bae0f741e783690ade15a42b98cd119b633742438d350a56333428486cf17f534d62b48d2da52654f425b4d158d4e34542ef92932076598a44ac1bf1129345637e87031a5a34d427a8d14a9cb0eb4ad854b7869232da63ecdd718fa332466d834b18d531f663e8349069a31c2a4cc60d2d7d47c69ae91f121c5515e7799456a8ff04a4b24480780ba11d44034e8180b63a02888cdd70b9a172466d50b5a22212242458d2c9a3342d468c546f80de169c8cc5457ac0a4652673cce7090a33a2a0dcdd7191950261a48b66a39f0f5c1ee86d70736473a9fac3ed25ab58040f752c187662562953c4bd296e12e292cc4d7236146b622d94c48ffb0f641e583668c1318243fe8638a34702c4960515b84360a6a898c01301ae5ea206fc01301be4a9a21bd529086d332e00985e729f91ae600792588b231ae4bab4437984214f4573402195a636e456a40139996210c2c88021002610da897c3e9235d332e8818cca8c83190433987df10e5332e6658202a20b0cb49cf51018b1246b48ec4e1b9c3621127f7c28506020be2482c3e90766105a21bc5890a6e2412009c013086e344269ec26b1a793eae88082029dbf10249ab4ddf88160bfc8a34ddb9e823ed41658e5e999703d400984370995328e18680ac990f0fdcb6849f39a8a0984137903493df1c9c31b870a93c31c0c7de4961a8fe02b24a2cfef1ed5246e08582f691a74f7489348cb87f2185245fc401284522de6eb8cd1199613d466d48b387c2377a3dfc46f0912376a2ddc0e909710b861708f228027004c2c880208b6b13940ac8fe88b5b04a408044358aba54fa178c727288505c61fe84dc8027004c33391a4802710d400984b70cce10dc8c380f52d89004eb9e80130cc2192433381711f565a54454878b1146442c009871907f222fcadc867d12c105c648d83f900375e5c39040138cce10d40098171234a00842c091770af2328c1578cfd192644ba009c5bb0b5a10dc21a8013003505c62dd85ad086a10dc00dc01b230e199425b401b8b6a16ec34185ad086a042c45b89e0802716d42dd86830026006c17882ef05ca5b1a012c7792bf5006e4f78945086e10d48c384c909721604074802128de1efa009c5b50b761a0c2d684370026160465184c905e20bbc17296c70cc9004e009802109ae05c429b866713e5004e2da85bb0d0616b421b84350026042c8c384b9096e03a433240138cce05c42dd85b50d06004c010872111521e2c3f3801b0abe1efc8d488ca803714dc459858d2aa2) (ReplayFast.packedGroup 6 0x338c2c7857b080a55ec9cc92b7133a4722671cce31b150696681855d15c229d42ad8c13010e154460b8d9d034a06047714d03a8c628049f6814d080a2fc4673c5370aa217a460b4b779a2e344c5bb872918312dde6818b770b1214e42a28c171826160c2289001298e24c45f84b779a0610044219103113e080c673872101ea2ebc3338b772002347c5f8943b0232086c93781011b09347e5bb8baf1a0610048008bf128764042681c57d1a06345a68cc54103020a7a681cae11a3230646818ae11a3230648aa80bf0b16211c3b194d516ed34663948d129a2f511453a4d0389a6304c68182032aa203d460b8d158b0611442644d03a2061e2c42188a90e42199c6a88d03182d344e8798401288a2582687c55524a110ae36b842a9a0b007400b8c729a0715042c441a5834a003c8e544c187de1302680c73f2841336ea598cdb2aa133fe22882d699970a146654cfd850a3fbc1808ccb85e644dc66582b699eb0a1406c810d0179329e1f68ca723b133ce2ad859a99d3440c1004ce7840656e49e3872099cb39d41004ce3876e2dda12cc15f04b133760c08db099b720a43c34cd188fa47c2667d3892715254e1bf837b20351fe6780837d1de90a8e30385bd240600448f082150032085c66782a307ca15bcae342a38c0e16bc00891e112a60ffc18d82e5042e17041e785bd240600646678c71080e0a8c05384a104223bcc42587f90032008c10b8cd119920e6c0d49685119e275c4d689c5074a3892668c01100461bd40bb8e9692a7004400c80a70942181c2de920323c2008c1088ef310960c5c18e82e508020ff44a986f5215a3a5c3fcc7f91e49254e0088019014e008c10b821119920e6c08081a912a65a143fc495392a625c410d89ac8ff33dc479c8f810ff23e32666c84b0c0e176c7f2849919990ab61568664999f54c442f4ccd8c861a0c49282e5230d026e04f809b004d3326975925099871bb40cc965c996f17dc2e584690c4532d613393169953172c02d8269270a433a652c0b7008e004a4cec06b024a4ada2d8c5b1065a16cc2d3899c99434a7cbd384ba993b190c30885c299133e5c72f81191b3532163e28282990712ec9188f2299031ddc4488c7898fb110407684b898f354dca9280bf0c9255ba63bd103113e080c39080f50cce49822ccc5790b310d860c8819522610ac602482b106c252aa009c013221931d600994a698e7004cbd94c71802656d2637c013253123f600988fc98db004cb144c6b80265d8a634c01328f1317600995d298b3004c8114c578026580a628c0132db519fe009867e989b004cabf4c4980264b6a623c0131c690f7e00983de9887004cb2c4c3b8026557a618c0132a01279e009942c933b004cac64677802619da45bc0132b05222600994e090f3004c943483b8026505a403c01327dd1e5600992108beb004c8fd45c38026170a013c013004d0eee2fc805b0b9a09ac01783bb25c217d404883a926664e0a2fac5cd24f10eee2fc85cd04d64ba21dcc6a325c50a0602d883b1d01097608c91ea8453073c290807b2451025602692d880c301e41ca916a806b08a465f86f9197e08a412e8807077600d464a8c910dfe0f741eb839b193232dc3ca8ca500ee122461b81291dd24adc640927718d100d6403825d045232fc37f86f92aea375c01a84111922323464c8c65197622dc03083b8806b1bfc8888dd707ba0f3c1b483d70df20e6caba8c91191a32646328cbb196e082c2fc88b700c20df4359809517da26743cd9115231245fc947885b0fd64d7c11282810c4a1ec401a88788777201c12e9575045232fc6488c99239e1be465d425d84ba3252155c0671fd509762fa822907760f5c1ee825d00de3bcc2ca8d2503a2469a12ec25d111232fc403822907761bfc6eb8c7d0c3a279c8b7924b0555279e6eb83dd079e0d9c0ea8c8115a230dc0d68c688557375c4f38d03199e349c6948c75055655c24f3d1111bae48cc42e885b22fe4754ab58c3b188646fc618425d997e08a46eb83cf07ba4bb412e888f8dfe0da212eccbf100e08a42fa825d0dfe0eec30e8dd7249632846468c9d116e4c6a12ec3bb07ae0f7402784450b4e223c8c580170286097437c839c911f375c0d58ca1191a3bac61b48898bea201c11483bb0c3a34c41eb83dd00de346497785948f2b32842378ca48beb08a41dd856f192a0b7ca8745e989ca3fa21ddc3dd07ae1864159927484530eec11488070c3a17a438488890ade598c75484c88bd3375c38783cf07ba17a49b183670da9165671d839d04a90eee1dd8229100e375c2fa8cd11a0a345c3ca888f0e9621744f392cf19125a7c2ca49e79bae3344682826d0b9a53dc6a0488f9bae30fc66847959bae3344682826d0b9a313469145f5877608a44038cbf0bea506c2e687951a02344c13685f72466217442d886322fe47543a691bf1d4a3b746398c851ae2311a3cacc990b9a09b427a87951892223c6938c3f13cd31262e68c49189b48cc42e8c3fa2be55b23cac7951941279e42e94f70de634a23cac26d09ee17342fb923310ba216c8af91d51d4a279c3ca8e2718dd279e3ad8c808f2b279c62e475b828607340208f208beb506c11482131f3a0eec4038cbf0bea515c3ad87950d0a3b3464e826d007a13d42e28c3f0bc6351c2f98fde987f53ac65a479584263e74a2b875b04da)))) (q (q (ReplayFast.packedGroup 6 0xff44728971015a1c9c108821323a619242db85af0022008c00f8639093e12ec07980a102de244432889b911d6250a4b8c8e512e202b24d3cf5711ca084c1088967128e25c6328872712b5239664988e5227123ee23d8fe691cb349c47248f39f9636f4130900a91cb10041fe89471296239448948eb82aa3a4a472c5bd0b5e08448cd86651ec63ca4b3883491b69233e39590048873324c1f240e391921ca4a2d88c9247e233c21a85af0b82084436a843911e623ac07188e48873008c008816f0b5e170436a843911f616bc008801908c6022c0548445134d10e62d785c10daa10e44a549518e52522a467c8c90e5234944648729119e166c0118435002205bc46487290b5e00642e082110aa2156c36a88fb088a02944d38cf3086a230c69d88b0919f23241ff821504220c2c07482b6919310d446488f7134216bc00880230b821b540ba8438919310d40088023119e05d45008435119e254446488b0919f10d42d78011004617040b786d51a6a10e461e8922919315ec0088023086a54fc0ba81f7080e156c2a88537119e2324a1e89b8919300642db84610b5e00442228a01014a23240ac8cb4919f233c4b285b512e1233e3288a0111864794467495192a248f42d78011086a111401181750b821b540898019014a1c9410888fb134e33ce043924911e5269e6c68d6109f6366247dc011004605d42d785c10daa23ec4d3843982b210e24a8ccf3022610d4109801100320844a9f855b0e0602946cf894f1296254447283b3010e362a679ccf31a4b16042bd93bf03c210d400880230b8205d427781f7079e15da679ccf30226166c0118435002205bc2db85af003217042a8855b0daa34d423080a5088a34a46928e9f0d9e269a69ac4351a6933ce2db85af1ace33cc31c4d67822610d400880190146359610982111b3d34de7988f6b068e34da6b1c77922165c5cbaf4d5f8426085c96b4d498ca224626a3c57f2839350631f828298f31de48858c789a7f237407d89989a77233ca1988b493d3084c10b89e8849b0934a104d378692589269ac8f32e8a2382694c15702b2248a692c2111a4a05646948087117134a66b48d671ac611a46b687011aca0d246b74d259186248c0439652996b32d46928ebd08fa3ae2692c46b08e23aea65acd691ace11946b54cad8a921a42646c19925653176295852d0dae05eca00496d842608446cf8912849b22743a38904800317349c1824d10ba00048fa47d58022007c7f680f287730d1c8df81bd0fa90d3632889b88223044c088834d128e084c00880190422007c69280f30afa25b464c8f6120123d1469491c3077212da4b6c011003e03cc2be8947042600641088d87191a392c4b69001076225921a6c111042a085c1088cb5069a318470e8c5f1c4631744a784091a520f9448983fd12960d247394c5d82220d347118cb5022610447108313081a5e041088e1d18c216bc00882150032170400f8c5d12960d2436a8e2c869b32d408985b70b5e084c00882150032170410b8211003e03cc0f08cad19323c747a28d2906261034623839b18ba07c44a58e95069a3d9c3798f6a9a5307846944cad8226004400f80f303c232d42db85af042a00642e08217042232b464a8f1b1a6a10346238c5d03e2252c1a38e929a6b25240899381222532b6008801f01e615f4646894f195a0c4a696c7e9231132b610b8213081a40ac1cd4c8d83c2084c0088217042210242008425268e0e6c1cc9139261232346488035186e118c1dd86f7195932d608881130426004410b8211003e349407981e10afa349c65a840908024d1c1cc91392612361c64c4d279a4e3d1265ac011003e03cc2be82130032085c1088313063a1034915839b1a5a3c746c38cb51e4e470c35184b69a5b0c740088213003208446968d8704be09b46af4d2d842608447b086a71ed5349610982111c3a387c12f8e228223044c10881111a4a34d469b8d231a5a1004189894f1a6255ca69bcd351a4a044420680bf042608546919157129e5574a3687e89a6b04444a34d25822234944a349118ca22442698c2951e3534960888d25017e00440118d230afa222a696c0bf2a72348a692c1111a46044469280bf035603241088373271e34b46c2811b1e4534b610982170afa3b940fc81cd078e0e62692c0bf28ce16bc2e086d50426085c2be8ee503f23e541e3811b073207346cc41119a4a0442071c21b01c534a62048401227134966938ccd8226004400c82110426361c05f8d250226004400c82110426361c05f825f04da333479d4d2784260844b738f329a4b3c641338f27199b47848e184bb0d4633347554111817e044c10980110032084400f8f61201247848e18f451c4a04441728eaa9a47251c065891299970c84bad42f9881a0a1417c81e1080e0f9419983351996036407580269a4334846bf8f0703723a32690cd211ad606cc75a4d21835e06b46e841218242533c2c54d1f81662a0268bd74b1085344e8e9894698630cb488e870f1bae22cc61883689a070cb4a184ce78cce132a5bbd0f3223106968798b77181a2ebc1f584190fd2440c44f820304021c7c39080f50cce069460c8b77181a0dbc286926f182d06960d2953e99c75abc265817b133b199c92941a58aba2b840d28bf102b2339a0d2cb77181a156c2ae8ae11a0629d46098087034a) (q (ReplayFast.packedGroup 6 0x2ce269ac5e12e4922ce1e788b29a3b196cacc4cd59bae335266ccdd719b133166eb8cc499bf375c66f4c7587ee3a2a162c2cb058909161058244911b00ec4464c6f87e65c4a628c26723a127162068c50931f101463a4983989a31ba496c2a92999249616e973a921b0feca4143bf877e5cba47ac3f92c890f861358d1c81a7176c06943df87c20f7a477c3350d85223e26984d717091f2607a879f8b065c522d0d71d0fd1148e14287c8895312a42c442bb8666064491542ad881a2312127c0e92d0d092607482ba8457084c7a182111e620b2c7ab8e61061e04a40938d9d1c623e64130805b2a42251c7d782950d463eca002c41105861a1465e8cbf0b7a16dc10a8217000a0f9411586831f6d08ae2de85af0d0a3d5c7cc8689055a3eca002c0010cda084c7a1822b1f7a09241c38005081a223c4c342499ed608ac7de800104263d0c2ff82111e62097c1be82490f361e7c8bf8839000a10344c38201121a440c2828c8d0fd21b8c4779619120a1684112400584563ef44c189bf000a2432115c00104263d0c2ff82111e6216dc2e0822b11ea0dcc3788523049e5e3a47ac00111ea34d449248f5921a23d4376898291eb0fbc161800521ee1c7a291c00110023ebc3458f98849f141429185291f4a3e2c034938b0f422024226820908e63eba115c26304be20047d7400584261b5c496840d07de00041098f430bfe0014aff8200800b14141088f3104263d0c032824f0f361e7c3d0917f06e220e440486e3211616843598f8b1f76114400288f504223cc42d78011088a09347be920d1e2d001628285af0b8206ac0c786d5000a0cec906822a921b084c7a185b70032008c2e0888f081a06a43788ee31f7a0e1c4e281810a1a144447a8fa5264a3e2a447c88f129123864c18019004606a4486898e911f084479882131e86000412f8f991eae1a2418a936b21e60bb2000c88f1f6e223c000841d1ea1000644783c70e5a038c00088c911c224aa000c0e30af607dc19d82111e56084c79e82171eca0da412f86fd0dfe1bcc7d48f9f1f6a0df4000846308fe4d8c7bb488f878e085c1088e211c3e1cb4071888f2a7d38862de85b72425387e7ab85bd0b6e480a6dad31f0991237e1f688df0832045c8834db387d249626d8c943297e25f2664c4511991153e2a791c09a6b10344df492593c619b44c3483d883a1cb2157c3c7042a084415780e9057d0abe1578d350b7a16dc41e85af09965d5409785331249361e33692529adf14e414f4d35883a0f1c09481271a69359e464872c9a6b08541088d35057d34ee109821112cd1a3e34787209a6b192410982110982259c4a74d3187fe32461098215042e323c7a18c9126f534a64a383fb042a08441ff894905fe0adc3b080bf0c925522692c155076a4ea2689c6cd0d921692679c50d0e3d269e1768c95134d32d6422834c992b0fb463cce030831269e2d785c10daa008c008817711920bb44d886cf02be255c1d88eb69303100c4704977842e084496148c985da104446482111277272c362836d029a3fd2470c21704220da4bc2836685db0bb44708933127625b62a3836e92670fbc493cc7726fd24664718415aaca2132176c41505da249c109821112260eac4008f608b271c942c9441585da249c20a86c5123124b6b6e8fbc882b105438385370aba0dbc49d4923874a3d4a20ac2ed124e104420a88c9124624ec39683a50d9e578484e892d0dc21514499855921211056176892707de16f42d7821704220da4201896d12761c944a186651a925dc47d88891113a440c44f87470e421054333837f292a08124b6c4110b0a1cb4af0892d0a8a0dba48ccfa10756244a176c3ef0822084c646893312da24ec48c82ec92db084c646893307de084c10b82110a72162414f884502f6442c1cc871728420f1c3628369124524661098c8d1266085c10888c908060d9c1b4814d0d8a139438b8891112e440c44f88290e3e1404286820085db0fbc17692f312750bb648c82ed113a1d1cb0c42ed8426104446489190422110c36295bf05d9254eb388e2b129734c4710491187da4b94b69490184065c2c39041c582fe0712475cc790fd523962a38900869b151c2c4419f91ca10241a683c7042e08441b48367033e23ac10987f90de602b20cfc14d0d8a0064011819f122205a405686fd2c4a25b23fcc94b12a61fe477c4953870e254c805494ba096254c78049118032008c0e6819e91d723941a68409129a0f1c109821704220da489d91d2869b2394205891111d6257c1a6894691d70fe448888eb11ca102c4a5898112920c8410d83a7289e110a4a5c91112960d3611f8213069a40724a5c91112ee252a1a6c91111d6239420585bd0b6e1c9c341834c922323ac4728409042608444b4899b129a086c7e98fd10dfa474a1a6c5bd0b5e1994488834d0642269a488c91112fa19b484086fd20fd269e1fa827f0fca2274221497787ea2596190827f0fca2274a1048eb815a239439388eb081608444bb896512be25f41fa9419114622a4885878b0e3256e445e9445134e35224bbc5bd0b5e1c9c33285b711ca484c20586cf13020d361a694b1137123ae07186cf1361239664a88e508420f9c1fe840111d625948cd80ad12fa2464108872912ee269e6b188a3108a25c639086890b15244610982111a2523ae4d384210802) (ReplayFast.packedGroup 6 0x3da401c81d307723b84316879b22fe089c717812b01550ee602784450b5e050c03683b9004d188e30e802d26c61c221dcc04f1cca46da01cc3b91ed100b60168fad1ed2188c01c83b984da0aca01cc0391f12188c3128ee100ce1da47b48f55005a3eb475083b91f723adc93b8d9b1e823bcc7da8feb1f2d0ee631180391f123da41dc802d1f5a3a849368d9b26ce11dca9595351e5d188e01c8f891ed20ee40168fad1d42118c24e8d9b04e2017431146258c4a1da60168fad0b9a0aca312c0391f123da41dc802d1f5a3a8475b92ef1b3500e61dc848f00720ace9b38f2e80730ee424788691ed200b47d68ea1007217348df826d22fe21743b48d9b24da3ee431282b31dc249dc0d78f41271e186472042b3856618447cb868b1f691da67b4802d1f5a1da47a087d707751da67b48ea1037200b47d691bf0f1e1da41dc848f26d244a4770850500b204ec3b7818e90d33da41dc8f55005a3eb47508cb90bee17e42f98f891e823ed42478e9726d244a477982df1e5e3b842828d9b22c646fc02c81ad02760dcc63d48618bee171c7c447d7805a3eb431fc4891f2d0ee61dc8f688b8f17e42f98f411f6a01f48fc43b98c7e3e240168fad1f46171c6cd848b1eaa3a8413887d71e5e0eec8c183b91e8217cc1b98fb505be458a3ebc02d1f5a3e8c2e38d9b04e218fc7c4848b1eaa3a8465c8e971e8217e4776874d10c649c42cf8fb10d0a0aa47cb868b24463ed231fcea11f46171c6cd802d1f5a122c02e8f6904e2188e904952a8b8f3e8c2e38f2f0c7e3e240168fad0bee188c7508f6904da460a31fcfa30b8e3cbc750802d1f5a188c2498f6904da0d1c5b387090da614ca311c02d0c463eb22e3cfa3005a3eb42e38623890a3e5a2e3cfa30b8e3e2424993668b8f3d54aa18fb10bda011411c833b046e0a3c0168fad1d423e5c7b4868d0bee171c0de862310ba216c4308869222a47543eb8655253a389431f8fb51cbe3aa47a08267250a0ef41ba83ef199d126e9028f4084bb171c78b402d9eaa2784016407f88e20972016c49b005a366c9c685df093e4cd2016cfa309363a8401681bb00fe397c0408f971912121c2488f8925261a9c7de449180ae02343a491d5240a4a547a0927b1f6901fe7508fa3037600b424d8e5f00ae020403f8ee100f601e47c48f4108ea3224907407f9d423e8c0dd802d093602040bd81d701023e8c08a8f2f18623d0403f826109222aa42438f969863397c02b808100fa3e24b428c8908ea4afa08ac0811f46397c6158e2f022a3d9c2989685025e286a24dcea1093601ac03b80751b363e247a0802d13c23e8c61884751ee247a45bf449b893627847d1449b9972126c7978f671f1239d47a08ea11eca366c016847526aa3dc6a798f689ecf12449b34f659d263d5224dcea109363d042e9d29b1ea9126e7aa8e931b3609847b28f890922130c7da8f970936049c71785d32a7a3ec27b2c0391dde3e5a79ec1b91ed13bbe3028f551d26366c130849b08e24e1a3b6ceef1f11126e7aa82811f5a3a4c6cd8261005e1db479e849109363e247d195191dc23d947508f670a0a439c9cb8373035645aa7b3cf5505023eb47498d9b04c200bc79e84911f12126c7d195191dc21db47b28ea100b63d9c3a48091035648a27b3cf5505023eb47498d9b04c23cf42488f890eda3bba7b2cf5505023eb47498d9b04c23e8c02d90f49e7b0a047d68f551d26366c130876d0bbe28fc08d8e2f1e57012c222476d88c611c42438f891f46130c88d925d25063ed42828ee11d421db47b44e9380d604a48e142819eaa0a04717804b024e12d47d8868d1e56366c0358e9308c6029a749c06b1eaa049c02582630bf21734313885b1dde3a4c7c44f2b89120eec7b4428181ea3cac6cd805b0912046ca9082809e573d540358129008a3cf493e849d10aa3e8c7c4846f1ed2098c2fc8dab23063caa79ec0451eaa04a40358e929e573a840e68ee09e2f38bc25a8fb09e0f4d7c77ac7011f711d6e30280690eb61e6c40192e126822dfa5c0c5312d0a2e02749c493014d32de1388d9a8b533bcc7da85f31ed209b479795431f621a1c2d4849d092e3dec7c48f97210632da2d4c26d1e5e550c7d884631de63ed42d4929f25fe0a3c42e88691d2516a630e8f7b0b52128a775c4f71d4116a62318f970b523ba67a08ecd84ce3da2438c4f51f7116a62e58ef3232a3ed4161868b0be616a43118e2f10b621c4339863b1f623da415a826d1e5d34f68f88d3d1c5e32947504c3180e601dcb42483b8dce0cd41ce42098e0e08243864793860644da391c6070bc24b222e9c5d3044e1e4c81445f587f2501217cc40d0602537414282f304a220ec2fa8c9307ca0ffc17c8fef1862199c7668b6515fe494c0bd839d0dae1c8c4518edd8ef25c42766c40d0602537414282f304a220eca2e4ebba58e12ea67ed63f1e4517d618088b30e2210347f7828505e61c3c33185f4907710341e48333066a20ec67e4c31880630c275cc3ed0fd21fac8818779040206c40f64eb784e24dba628c06518a131f62be8c7c9d6b0fa49604e979bae4dda04acdd701293a4e2e392dc9d1b11ecaf14e8b861e3b12740c3a9280539d66eb93649c97375c9a8424f861e093a71dc041261134160078d049c6b10248c64e2d89424bb2712c46f25bd0f7e1e983de9c3f375c9904b39834a))) (q (ReplayFast.packedGroup 6 0x3dec02b8265006253ccb4f8fa31dc249747c4802d1e824c2c783405780563dec23e8f96805b00b47aa40518abe077a016c02d1d4200ac7bd80511b363e5c23e80611ed20f84797805d00764a6c6158e5f1c5e015c058808d0e96457c3a9843d019e168c44640618ba6322202ec0511b3600b479e8ea080a300ac7bd802d1d4200ec65c8e1f00de3cbc8c882c300a238bc2e98e5f01623e5c08b8f551de63ed402e80d1052a3ec4aa084630932468c7c4405d8bb21d5c3aa886d0ff640a49ae8fb108c6550202cc4fb1f71014601f805100563dec037802d1d4213dc7d184a1015200b475081d9009b013477a405180563dec037802d1d4201440e884f71f45014642b8f54809b00ac27d8f7a80733bcc7da402d8c1a084c65c8cbb005a141401c8d9b1c5a01bcb5f8041267a3e8c8c8840d2d0a050c0e68391004e219414583e5017a07c48db40399f2e00ac7bd8cb9010200c423e80391dc201640268f2f012a4dcc7b480751f7206cc64485d5011a3f543a5404d80723b847cb8f6900563dec23e803100c2014201ccf970c1a084c65c814300f257e47b480950586013479780391f1249747d181bf00ba174c72f405d80563dec23e803100ae046466880911c5e1d240238759258a009a01cccb900f202547978f690c1a57e4026814300563dec7cb847d00620204109844700ba334469e8e2f1cbe32240238039011e12943a581cf1e410186b4f826b0f2100e67cb811901ea00ac7bd847d0102018a016c60d00563dec7b4802d1b3600e42e98e5f1f2e322423e8061009a018e51f81350612550416f8b851f621a247da406180563dec23e805700624654afc8f891dc206cc95f403980723e2424a8fa300563dec27a80519f721bf47de403988c600ac7bd802d1b3600c47b4860d00ba00e47e195f91dc206cc64492be807300b46cd805d08c600ac7bd8cb900a201d475480951f6a3cbc2fe8039089901467b4802d1b3601342318050809b32e465d826b1e5e3d54026931d2e4e0b6c1ac912280a3366c02e802b1ef600c464492bb011d00b6109806f00824644161802d1ae2050c71d84630932009c08981031f1202bc72f806325021122016c06f23221834b5f840d1972387c7978ee126620e74016846309323e24033802b1ef6112401ccc3f100500b6020821300de1834b5f8333004e0f648c8840d197232ec9a68879282900ae65c802d009e00ac6cd80511f1200e47d69283093e3e8c9b18fb900c23d043068e1f00de4664b5f8f2f1f2e3da40548d712662330c1a4846d2d0a2fea030c02d00723eb49418fa30056366c24f80511f1208f403486051ae23b84b428f551d26212c6ed844f1ed2202c1bd87a2807300ac6cd805101263d5401c862b1e8100e601c807f1012218c0308f2f0b9a118c13193828127018479780511f1200ac6cd80391f2e3d542e6802d050204a47a08e3b1de63b847da85a9055501fe0158d9b00723e5c24e8fa308c601447c485f7005a3a947128ee11cbe38ec0948f5480c300e423180511f1217dc0158d9b093a3e8c0308ee11d4a20244318f971c2a3ec46228f5480c317b40158d9b005a013c65c8cbb028601b40e6807f1e8208dc11c93750f2a0d6403083e480ff00ac6cd8039005a050c0e6917b1f721724036846300a23e24766879880a300ac6cd938d092600e47d6402b80a23eb40498f2f00563d9c7c4402b805a01447d680931e5e3da465c804f022a3b847258f4104ca016c10592831f4606fc108814d085e11d403f8e5f194a004c71780af0056465c39a8895272e1d2c3a485070ea64454942837502823e5c08d80cf01a20fdc13f83c480ff024c79780511f5a32e4016804f022a3b847258f410c0a3da41328f55185638bc7cb802b00fd045601680511f5a4a0c7d180931e5e3da40df8081197205ec0ee82271f1221fc7a0809500ea04547aa422780a23eb40498f671e5d024e01680511f5a177c027809326923e22049c09304d63da2049c02d00a23eb49418fa308ea0174223802f01263b84b4281b52401024e0498f41005a01447d692831f4611d4017808100f23da40df85d31cbe32242488f5481273e5c017802d00a23eb49418fa32a321814770807f1cbe01cc777405180a23d041138f890072118c0408f9704ba01d403c8f691cbe32247708e2523d254b2028c2690bf200e4231802d1ed20eec7aa8f2f042201441dc8e2f054e53647dc85c90be2314442d8ee123aa32942318081191248140498f89037e123c7d140518bf200e4231802d0e921d3488a88630c5a17c47708fb90286536487980508773016c23190e31f2d089e03e822684bb3d5412e82b384e23da212ec25d23f23ed212ec2271f1201747cb8feb26b60972113c03908c632e47cb82271f6a17cc3458f551d2e3cbc137802f2d6e218c3a696d71cbe0b748ca4227a3f23d5201cc02d009e4d8c7dc80391ed2089c6cd93671e5e00bc9af917f10ba502c7d8863f0b3e08a63468f96844f0acc01682290072013ca058fb10772089c7178e271ea90ee6016804f28163ec4114803922fe217485c8fb51de63d52114c02d26c63ee47b485c91e824d9c797822918a20eec7708d9b039a0ee2114c02d0c464d9c7978f411ed200e49b18fb90c4a366c23b802f1f124d7c114878f1dc2445431646259e8200b431193671e5e3d54027940b1f62) (q (ReplayFast.packedGroup 6 0xffc008801f080203cc20f80631ed638c46668d2280ff01fc2de85af01260b0c17f8665011e44e4648941b19623264328825f128d023e10881e1195e35243288c911916023c6944095812a44e43948cbc812b1ca465f409380fe018c2de85b70b5e1704737809301f6318c63291388127084c10a82110126264c26b858b1c1a2114423895f22161d8c4a489670102048c05f82bf0c925494879891e812716f42db868324c101fe2e085af0b7a16dc2058e6f1c42107403189611a6201fc07d866d1d0d01fe10889491ed6097c79840758806269a031c8b900c601fc46383ef04220c7403a840708060bb446183b11ac657f203ac07f0126018c18d88c7012a02bc03a941b227102be2db85af0b82085c1088cdf1fc2311c1d582ac812b01fc049806306360c7446380951ed6018c03f831b0126231c18e809500ea326489c407580c60fbc20688c5107a5394464807501c50256109821704220ec41d5825f118623141b48d5f224a1bcc67b4093842608446458c8f011f097c64b407f80c6237403f841f083a023c46188b901260bfc46085bd0b6e084c10886830cda025489c8d0b19de097c66b409599b2343412f8cf0812723742de85af0cca22f4328821b195e335489c408f883a107c46e85bd0b5e084c00882150032007c0478665117a19446578c6919aa3424676825f1171023e20e841f11ba16f42db8011042a006400f82ff11821a0c336808f1a163434634408f918222e410b821106ce23742de85b70cda1a0c047823f04be09944628da71c7627a2047c2130022085400c801f19de33c4634407f80c62374109807f07fa1094710840908162314460866d207208fc45c407f9172230c03188dd0426084403f90271fc2098c130821b212e376445e82a305fe426c33688c080ff08441d388c51dee100469b88b480c70844031830d117222f403f88c304361c9c798407f80c61c9c03183fd11720c1c46084250812231411f8c9080c7018c460830300fe22f445c8011003234ec051808d1186086c46185af0b82084411d408d880a05a43ea946680ff231c10882ed1276269a03ad49b1161018e46382c307de10643f5877922160c4c87982ed2ac24c4402cc14d0d8a25dc4d340578fd20136881889f0402501c38f403d836e06cc6c9403b87de539201cd15d2f7900de1ca839107c900c609d805f0e5d00b602f80b10e6d00ae0158f7b005a3eb4018847b1f2d00c6016802b006e3dec6cd80311f5a316c016802b1eaa015c7bd80591c663eb201bcf5500b200ac7bd802d1f5a172c01b8fb11f2e1a3401c862711f63a9c42d8029007600f471791151d423cbc09582a729b23ee471d84f51dc23da47d1862d03a649ac7a04039805a3eb42fc85f300723d0201bd5431e5e01d47da8ef31e8201340158f7b006e01fc7dc84f51f46125c031407f8d3200ac7bd80590bc6452c147915280eb00ac7bd95431e5e00f402c802d1f5a172c2f98fe7005a3eb43458f9680b33d540168fad1dd200dc0168fad1ed216a465b4037806e366c02c802d05663eb202cc02b1ef600b47d685cb00b23e2403a86290b8e3d5203ac02b1ef600dc6cd8031005a316c7d6405980563dec01b8d9b005a38e47d64057805a21847d64037806e015c7a0806f25563a840158f7b09f63ee437f8fbc806f3e8c01b805900563dec5c08d711dd500de0168fad006e3cbc1368f68806f01647c480571e823d54021802d1f5a00ac7bd8ef31c4e21647da8e2f1cbe3e5c345803680b33d5402b8f4122525a2c037821300563dec7139195195601647d1805d1dd50186199948080bb01046b88027028a14ba02cce27232a32ac16d915d06e618641608e5f225214140378213005a3eb497685211d423b8409d805f1ed249d40d78333031e009c3b5804322fe46fc7974057805a3eb476680571e5e01647d895431ea9016602b8f2f005a3eb42fc802b1ef6172c02c862710ba457c2e88e2f00ba3e2472c812b1ea901760158f7b005a3eb42fc85cb1de2016601682291f59015e0168fad04c6018442e802b1f823dea026c02b1ef600b47d682631f9900b602c8ea1009a3cbc02e80571b3600b47a0802b1ef63da412f89e11f4601d424c8f891b561d6c7704075809a3cbc0168f411ed2097c02c8ea100ba015c6cd8d7126a63b8202cc02d1e820134797805d00ae366c0158f7b1ed2097c66384f70f1e3e8c8ea84a100b2018a026c0751f4601fc0268ea080ff015c6cd80751f464d1477084a1272601740168f4103a63da41cf80ab06f62b6c5b883b7180e0c2c7aa407580fe01d4750407f805613dc7bd407580563dec9b9887080cf34d49c985e104224cf430584990c7259044c1405d80563dec4f08fa308f23e5a02cc02b1ef6015c6cd807125561c0402c8ea080af3da40168f4100b600ac7bd803104ca015c02e87a10e9a2024a7980911f4606cc770925d00c501760168f4104ca016c0158f7b006201743fb87ff0e9e53cc0488fa303663b8492e876c80bb00b47a0826500563dec018805d1dc2210421e405d80563dec0338f8900ba3cbc92e8fa309ea3ee49b98eea80cf00b47a0826500b600ac7bd8031107e4e2c9428ee105860dcc033880b0e9e024404781ab022654740408c8880cf00b424d405d80ae01743a58061a2be0182031d2051f110186015956d1ef501760168f410056) (ReplayFast.packedGroup 6 0xb069d98be0856702f463642af8fe21f9c3f4889f12e21302156c2ad02b2057c54b42ad9652055c56842ab8d66239a151c6c300bb159c25e400180020172148c0011949026e000809a850300041b0425d8002327211dc0010b61037e00080de8457000489840138002004a114c00121c9089e000898e844300044c14217800231aa10ac00118b1084e0008c56842300044e2420b800219fa103c001189907c60008c48839f0004621419f800230ea0a0c00113cd048e0008676822b000445b411180022222079c001100d023600085c2804f0004013401f8af2039ca06956e80030004693801e80eb1344706401f80020854108807512ae023400f894e811b0004109821107de02344a38c9512263c6c79984c10832252c14887e90fd61eb488180e7040222e41c08111129902361f780010422130420c86490fd61d84bac8407122501d600085bd0b5e01d44ad808d129e232487989470cca5682046c001042a084400fc19f003e0ffc87982b9017e244c324966480eb000403a9291129d01d6a1e88c8803f000410a8211255a067a00cc40f18d1001620293ec80030064079808d003e253c4ad80010b7a16bc0028949060201d2079c019011a007c00085bd0b5e0c2c4ad8075928e1994ac54019811a000400c80f3129e01d432484c1129d01d607482150422038c03a82be81e70064046801f000216f42d7866501c6359c4a740e381ce5ac200cc08d003e00042de85af060a0c2c20f841d288a256c4a389490cca0064489865107f209fc25e9525017e48da046c01f000216f42d7808d1a7604ac071830b083e107433280190979038e0008d3b0256038c079811481c7007c0468d3b01c604560008d3b003e023409585bd0b5e1994ab7872c81c7000409485bd0b6e16bc2e08217055e0c04341872d22d231c407140f3842a08441e696ec814704ec019802c811b00041098211011a084c10889450002007c2db85af0252028c31c849f09324cea051c2130422024e798808f9f5e098c7a1408d82562512031c25f2069007e047808d003e00042d780e70afa12f425c869900c614cc265408f80020c441878309011e257c4c3891f07f223248c48e031325023e047808d0002084c1088f431e6208ac1318fb70d3a3eba047c01f00021a7c352975526321a9c6b2808d811e02343f4408f80020c444a7830f2c32251a046c001011a1a9c1848949061e251c13f8311129e0fac881889f0fb61c84337871f0d6e17ec4568213040e08440478201070a03fc16580fd027e3c6479d85cd106e205c39d82210f5102360008311129e0c244a4830f128e08acb0c95550fd1007e046800101ea0c3c00f8947011f441cb0c408d80020c4400f894e80c7084c10886a50d4601664f98d451f9209a4801401f800204a41098211128a1a9c6cf40198ad215ac89c401189ae3832000c001003e1c9c0318001003e0c3408885c10b5e16f418385b71cde016404680fb0b8216bc2de85b71cde084c0088019042223844a28d15014d023610982111ca6394412f8e5680b30c341838949128e09fc1fc80fb02222534adc8daf1cad008e9ee9420803f007c04980010426004400c82111e863cc44a7894504c63ebc34e86a323c2470c90d84b6803f0fbc00f90f305da272c02c9636803f008c1f7809300c6044400f808d083213043f487eb113e023a046c2111e62084c0088019129a25a410d894513360234051408f8c92084c7a183ef042203cc04783830e3d03ce4a383ab1ed5007e008801f05da03cc46f8e308047008c4ee811500c5024e01180630126277408ac957016626c404ac3b11ea5024e000806301261a7c04a84d3139e35444eb85390b12340442189a1113e4ecc4df811121e6045204ac6a704260844ae6894e81270fbc8d8806300021a9434f8207012a46244e5836f09821fa404990f105da16bc00897af088a354429c88e5011a1b3c4d6409587de081c14784c10832272c3f48093913e173c390871f0bf618ecb0d86b310ce213c03fc43108662042011c023119250f4000402380fe0004031809311ee004400c8023247a154405289cf13ae068404396bc812748ec000407fa84a000603f800107f60fe44a190f312f9000603f8093140a00044f188c921e60c74000c07f0126281400083fd01c5000603f8093140a025403f80630b7a16dc2d782130b8210242058001139a39bc69f89992b72394c72b82c71b5d024e03f80630b7a16bc109809313c6048c0f0840121e61994088897d139a32440a09139083a3dacb6e837b24a90506a0d8cb1052232641be83752431048e03f809313c6018c1098215042e08444a1812302820bfc4ad8999039e02fc15f864919221c6411f8891139a227c20494a30e3d073eb479536828301fc4a180630022007c079897d0196317c6309139083a38c2091c07f1286024c4f180630b7a16bc0088211003e0ff41ff89b90cca03cc088897d1b6227340658777064238ac70e82910fb5024e03f80630126273420c87e9113e4ecc8d889fd09a61c844f880af8cce3542049c07f00c610643f4889f0982272c2e784110b0a22bc109820702220a3c396871f1e861c84359871d253a18ec87c408f9e624ed47d9407f80fe023c05780930e5a038c4648115930224aa068c51b0aed02be0319005132e135c7cc4093a1e6023e18e807f80fe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x233433b8a792312559c1f787e90fd6440c44f820104061c7c39080ff0bf60b2433786e50f5a04fc35b862b00fe4c44a9285f50b9e1eaa33bd3e30557028c52f8a5104fe19dc53c83eb2c321fa43ed86e522060804101889f0e421c7c2fd86b70cde03d4333807f2c321fac88588cd24c22a14221836f09820aac329959e8cef29440518a5f0cee2a1c397d4190cff5744451467794a20fe40518a5f04fe19fc535867714e21b94498467794a219dc51784090e3b1c9ca25467f8146297c5288677145e4f5454283f904fe19fc53887270dca210c4488589088614dc36282090e1a18dc53f46e5a206227c1c287da8cff294433b8a2f08020fe419684952216110c38c86c50c9215f4aca467787f2028c52f827f0cee440c44f87db04021c7c1c282030e420c7c0bd86d714e203d43338409099646541d146778eee210c4488c81262205e4542463f87fa18b619693e5092918ae9fc8a2e8c4722a407a878b040517f6142840d224a5b1cade88b304a60502051c5fd014623341618a6b14f20abc54283e9124d0abe03f83e908321fa444f87210e3e17ec4e584c1055e1b2436692ca85e350ec78d40a3814617f41788a85276e1ca453593e714a229049d1974685e317f453583f501460bc4543862314a219448938e0d0c2a224426885372206227c53f820104061c8463e817b01ea199cb8784cb08aa009c2a38a1b0c5305840ec462388160a1417f959d2e96192473b45f580fe0fcc20c87eb0ef2272c26095372ac218ec058815b1a2513761e584dc814717f45358a2f07e60b0c46685f514f23fd48c489cb0fd60d2c3bc92f121da028cb1545f5945e0b0c466972114a217d45438619860e466a2fec5fd0c322a14a4d8a1b0c4629e48c483ef29ca1fa45388627881a4412311d49b143616bc2708a51150e0fe432887191122442c8818495236a29c230cc5fd0c322a1c3118a790c4b0abc8c446238b5e294489388912216440c24a857d14e2447c8da8a1a8c3301fc16188cd0d0a138453c84c1139646242e787e9113e1c7c39086b3259917f65178619150a17f4528833b119a188c53c84e1150e450c63b88908c4701fc1fb96190982272c3f486530c9a0dec881889f0fb6080438f8721027e0e1435a85fb0f55186651785fd14a20b0c4668619150e17d603f83f7224e1944448889b2cca440c3a280cd0402080c2fa81ec8c3328bc30c85fd0c461c9c53c462394a218161fb86048c3328bc2fe8a5107ee3d5c1838a790c0b380cb0c45fd858623342d78a7907da10643f487eb0bf3440c3bc82010406028ca9b45f5827600b2051c07f014643aa2d7c2ff2379158e1e3939e892b1e14451871f04021b5c0bd8ede88671ca477b4431861a10be39384dc81b313e4988407f81b210c4219807f101e226c21787810fc6211421ec3fb1be510be21984310ac510b637486e5011901fe217807f092a277a123c6ed1dbd01fe06c842f00fe1ddcb8889b30166235c2179441132a10cc21890cd140e203c454941881b310bc21e893d085a14dc21984310bea27dc29d853d13da242c40888910b5e50844e489b3065a10140b4946703b2077c123819101b2026a2dbc57d0b6d17d621e842f085a17d4485854913da10cc21887e3114602ba2fac42f087a24f4216853700fe2244a1089b301be02cc46b45b783c2160c68a8c7d0aee041408484eb004d10f62db842d087a1514497443d8b6e10b421e8539126910f6216853708a210f22f9cd9f2efa0c3c94f459f88ba03b221ec59f087a05ec45193a70a6103b606d80ed004d17c632885f48b6f10b42db8539086210cc40887e30f0a2244879897307f2449c38c89ff0c92038c46884952b7227641788990816f02dc0eb94bb007e009a06fc1691e8e519c06f8197012e075a057c0af0e41175621f82068b6f10cc21887e30b47228c3c2852f8be61c82216c52f0baa168c21789f7085a16dc485442d8be2167c0d7842c8be310bc2f889df2f5a0fbc2fbc7e92e0e440c2f9c6672af2080a2f8c42f0be2242c2ac8f5e8be310bc2168159136602cca2288d6885b10cc2188813085a10cc27f45e381ea34522ecc667021649ba2d1c5a30bab10bc297893c8ba7157c4f745cd8322065406f45a38b4614bc21785b7a00216dc4d945a38b4610bc297890a8b971cb44cb45b184fe514a2d1c42f0a5e24f421785a311ae4fb420285b51365168e217842d086602cc03f89b3104a056427f452f80fe555a217d0050e52401449985c913b214bc4e8853b086610c439289e50fc616dc2d1842f0b5e228c4d1817b0dae2704a0c9331131110be219842f0b6117262a8953e8b8f1ca42cb45a3886610bc2d1401faee6007a214c4290a29170e63b8c808b831c9480245bd87da23ac20c45b7885a10cca1086cf23cd16c621e93708b5f10cc21893c1276516a632486a88b4710f441785148b3f10cc21885630f1a08022b5c50d1b5114be2ad953e8a0f0284097449b8f0a080a24ac433086255942b1449188a2338a247c3fd23fd113e84b8e0904ca40d2024c28507920ccc15c87930092009a226d3cd2542332a21ec43108661f8a207c3fb18710f86a1083c591361f9c1a643bb9ebe0dfc76c43b980ee446a1cad5bf2c690e06022849f26710dee14992d486eb558c2a389a886c30fac8d843599b96099480e42ed9a3e2ff216dc3a72871) (q (ReplayFast.packedGroup 6 0x56e49e7878522061e2c36f86db2216210c45493112a4a162c39085cf2c3618ec3a4476789ae5aec61c91a5277a46842c5898d17a6193c325866b01ee1b6c42186e50ece205242dc85b171121861388dba90b321645a5485dae8a300a3fbcc210fee028a152c2a1054a0f9242dcb871e2a2d7a42ccf15163d03ae0b380eb213d215e339887510292156387918e90a31b8c41c873a877336d4930411f877224cc08f474990d6205203fc749088900c603f8030805b01fc016484f80fe4ac2420c07f2b0920fe03f92d282b701fc0ad424580fe0912004c07f00111cf603f873c800f01fc003481580fe205241bc07f106d205e03f928e8b4b01fc2d2473b80fe205a399c07f0e75164e03f873287730ee408f873715c90ee62c983b8804b00943c247a1861a1e8241ed56f281645da218c3ff086120be36791c4902700d4968480f8da21b4c10343b987722cf42e1811e901705fc404c15725190ee61dc85938e6e047a26cc7292d310ee608f880909b21604b8a80f504061e14885923d0b025c5433e859d077219f439286a90c92202a26cc11f101201fc5ed93f9176609fc05183f901f61a144ea85850b26203c23184d9103631dc73f93cf221e224435b86710cde4a3c3298718901f2f6c9fc8bb304fe16042bd81e1006a15dc2c080a317b603ec8878667099a16748e680772eed164e2c080a317b603ec39285931d06156cb648c1b010e37f2404c11f1012308c4078c771122202a407c6490ca25acc5d9480b8b02508438c8bf507f2532c5d980f122125acc67a91770426502c08784550991202661180a32d762f6a403c54515d5148e18185228fff151c30a47fb876e0ecc5b447f797b63c54611438b86420e2a3eacb5500222e22139c27309ae2f023cccb4b0b5339ec65a442f9086211444f910b0e421c6433385a884e72e547f18bc0823f028c08f842f15e230840598c0107660fbc2e594e52c965c1cb158905182a2f9c333817b0fd21fbc2069103113e1e9c101871f01ea1b5c89e8b87047a0214139821b177e0a14181974a885f047c051842f05861e641f792590faa1cb457989fb197a32fca7287d7182e2f0489282af18051f563cc811f014610bc1f7925905861f5447f867d0fae2ae418188d909a6356457547d780fe586426089cb0fd2173c326889f0e3e1c8435985fb10a11f564b687998146047c2178ae50f321cb46118cbd197e135c008858b1766210c4229103221646d4604912528422fd23cccae505861e645d9828506061e3c881974b236a103460447998d0a2b944ea834d00fe0fe44218845113e442c3cc87208f5701fc1fc858b234a210c422889f22161e6638f84430e321acc2fd85cf0c9a2142217c0a3085e43cc3cc8bdb163e1e6e46f93f48f3303ecb258798885f028c3ac83f9085e2b94b2a8ac6885f0fe43cd842f17b51e6e1fc965501f61e66a9494c88f1b2cf4b2a8b1e8eb32e54b258bb2885f151c8d7411f81461d6408f842f0edb5c848798b48885f2bc40598c01177e18646169591169210045c38223a8760ed410d8f1c823f028c5f38af101663004b5d95b9185a047c5df83ff061a10ba08fc07f2b721e243de87630f0a1ec43bc96bb01f602cc60083f513ea09fcbb394bf05a20c945a486710cde455c05f811f023a0a5c043822309b2207440a475981461d6430c876d15e6135c00891ab15711db63ac840b0eda0a1417f8d1706991db605187590c321db43cc80110f191e6620591570f1e440c8da8c170f27227c38f86d7220608040bd839f04a24e7c19980ec8f23102c4da476d81461db43b7d7211696135c8d5476d81461e3400887ab16951d6e43e88448eb3028c3ac875a8ed70cb49f2475b8eb643cc3b6475b8f361dbc5f48b1f09ae46842c586d710862114881877904021e649e6817b0f211d66051876b08021d6456395b901f64f3c3c487bd21e62ae41fc827f1cfe0b343938ef707062b723acc0a30eb21dac20087271dee068c771817f17a62dcc07d80851cc236743fa88548eb3028c3b587930eb61d623b5d19b061a1dac54c8ac71c8e2ae23b5d19b061a1c9c3b581a30f323b8c3c2817f0ef22cd4a5f8baa8ed71c9c2048ef70ed60f241f383fd273e1d843bb8b1f279a2f2a3d5c54729a51e8e78a801117291e8633091b2885f1e1c3e88af1085e3054af683a906420e2411f8b868f372b1cb5d8af28f270c343c987990f1622a439087270cce3b123ccd5b9236a2f4a3c9c30d080210ba3c8cedf17951e3e421834c8f1b2f045aa84d7010a46842c591a50dae210c42391030f4e08048da817b17564cc41cf8ba1047a0fd41da82790d0e30e23b6c76d00222bcc5f4876f81f6326a3b6cb952d762f023b5cb9516aa03ec04293cf2aa6532436b84d30a6e27bc5dc4769892e132a3adc4010eb51d86adc80fb04fe4f3c36b90ee8eb7028c393842f03461d6c55c8ac715ba09fc1fc95b901f636ba3adcf03036e05fca8b94c88eb31c9c8264757ae1e009a3aac21b074e3f823a5cedf21fe38d2024c14100911d2600784ee8e6f1ca48024735a1ee506233bd4190557227c155462b80be03f42fac7790be90aae1fd8777108604fe4488df281472334155828f027e2a1c0518a5f0cda494ca0c88a30ef222a43c5820301fe03f42fa90f3145d17d603f83fb2ac207bc09d8033269d04fe15580a314be) (ReplayFast.packedGroup 6 0x59dc10144f78eee224487594211651075e0b98e9b1f1a134c156410d8326065c31487952eb902de086845121e613dc2ac858323be354468a86672bb21e5c67f865b0ace13ac0eb84bd02ee02da086cff309ee156408690f31f4a1514293452994de5d145194527945a5d14534410d89ee156408684f70b0643cc3cb852723be14b432d84eb03ae05dc0ec41d781de075cb3745279fe643cc2288f9909a6135c5ff9745168d04367f984f7032e064c29386290f060434acd452789ee3fcc29485270882027c25245279fe614a43b785270dc51dbe7f985290b06477c3b7878d022d14a6294845108b61dba436c1e32c59075e022804f03ad13de436855510da11442c1858521e6477c0b9872d1f4a3a8c27b8f7d087e1b5427c8fba90db43cc0b9858510da33043968ea290db1614396886d1f3121c60b9887090eb487425e48719432330474d47838f060374013486d89a6135c5ff8c1f049a2bba435c289057903c6884857d01e24a9a434c19d0336009a432c8432c9e213242eca190b1221343a383ef10b9218e38395e10e5921862288cc290bb105c9dd8a150756283242dd56511552166a108a669073159c99747f78c8e02323ebc22f2be258221d1c32d0745196e331865b01191e0e3c180268fab218422747c58dfe0daa3d1cdd72d4d1dcea5e8e8d0ee642823d0c72d0ffa582a3cbc45b0dd214c23c6c5a70da91e0e3ca80bc8edf1c1c38585dd0c711db62b990b100691b0e27486c28ecf15b416b475983324cc2125c3e9049518a60cb86288db71b6c41b474fa842135c8b246e38b060b5ca61852a8c47188c05745ef8282088431985ee8d6f13448d44697847e0e22343c45d0a6118a60c980268c33064c31445c78aae009c04d949c8b4b15640ec44f186fe383a22ac04129fd10f62a38af28847094489e4371802e11821a1d6972b710b061a19766831f063c1b88008839302141da81c884e71034026883b0f261a5cad442098aba171a08fc5ab2625045e38382090f2e1c32012c025086a047a012c1170822009208bc0a3004a09cc01283ef022e0b0c05192590982272c20c87e9113e173c38f87210d6617ec31d867310e621dc40b8839041a1b943714117822e0094051827381665e0c6004117804a0fbc05182830d0a10643f4910304e60fbc20c87e9220646c49fc82030f1a045c9fa42838e5a566a139d5b90eb226343eb405b81da455a012c02500b618640518273016630b4600876d177e56443288b4908021b3c5c3943b04363cb4a568f2884e7047c051827305060b0426b89fb17822d2c73994bf29a6551c2e7877709e219343639103113e2044101871f0e4203dc2fd83838f8a20da160c58b10862114881889f0ef2442c16094bf2a6e5584a92931112de2f0406080c70c9e192c8d0820304021c8435985fb01f204ec168c733106d0b065a5801116210a0e139840b058615f48ab944b20024d1c06d92470faa058414184d709a62f046018c290d9e086c04d93071e590a0e2c5884522160a0c89389fb0f550a0ea108ba084e7102c17f89b50edd016e6108025023e028c02d827317661a144ea82c30f56134c60d8283167a39cca5f86c50eee227c38f86d72bc10a0e16189d50d0a2ecc3d5867d09a6306c1418bf518fa508444891030406080407a817b2e1e132c7088455004e05840a583d107b20ccc8ae946c85072ecc1fc8169080a0a0c36286d30da21c5c09188911136440c3f3858b0b12134c29b8c1b0406080407a817b1d22076c08888fd03810a0e2be8169080a07ec06d94cb1a0a4fa463983d107b219f40f884cb05fa115489442738a46198459e82730606324c74c81cf1e8a02fc604914d2a6d016e61080250146308c26b80110b162ecc422877921e62cf4a9b80c1018e0b0c02d8273ae8a2fd202dc58b108a1de4ab0840f0c960fec4268bb313aa100c9f2831f1c1e4ef43f2805f02761ccc141402584e6009402d42758f065082130c7791cb50096051872704c202cc5f38c0107ea00945df827f04ea391c5a44275816630042008ef7182a0c8473f402587fe198418690f308462d241e982bd004a56e2130c11f0146098413a82c1172a39cca6886c509a653c45f042c18582134c78942c187f656e43c28779221652fc38b8bb90d8a53c213ac72707fe198418687a10862108c1e982bd017e54dc3bb87792206227c422858b09a6303cadc82c084c3098413a8b1f162256e41fc87852206442c42187170b161b1426994f1168509d6393840122ae3bdc80092471e6209d412b85b30b4e1b54b7a42759ed63d0c12f8b5f16e603ecb7542618e4e0c343d090f3086241345a18b352ab6134c8b8405b81462f6c61095b92206210c3c487bd0ec61e1488587b10ef203ec08f81ab04ea2ecc1fc827f297e0b4416687ad167a17fc2be83f913aa1c5c38c858b0b9e1ad4324864d09a6169425e874f017e0a5c08e8261005e016c048427581462f6c61095b92206210c3c2910b0ef209cc9fc843d167909ce3fb80a304e62f9cb5d8c2c84e7028c13a82730f460fe45f489fb01f656e413f93cf0f0a1e2488787ad22161ef4338866f0d6e1c6416686530706214213ac0a3051e43cc42c87670c7e216c42e83fb09ae5aec61c91a50b162f2c3438843108a211c026877922165c5c3d3823d18de09d23b3c3fb0ece2fa44fd8c1701f6))) (q (ReplayFast.packedGroup 6 0x1f5c22d86070c1a159c2b688b12dc6251415484bc917b3d8443ac87504ce5b5243acf2704be3cea42ec85d011e08bc38586ed2d560c3487988751ed63ebc1338f4290eb11446a88d150cce12ac07a80810241217642e808f045e1c2c37696ab0e1a1b143749315061a43cc32d88752dc60b5c04985e085af0a841538e5926ce010cb3780bd0c520b5a031c06304ce09b47e448758e1a1b1418685e1089f113c3ea8dd904d2409a2f0c88f0bc2162c07d88451d0a2be242ec08f045e1c2c37696ab061a43cc05596fb111e230a031c06320051e5e6ce8e3102363e62117c08f233e023c11787030aaa156429b872707fe1e5ca1180ab2d6a15d6b7d888f2f5615d23cbc08f0e4e08bc2aa87030ab202ac3cb888f125a492a3cbc5830a6e163442194c70ab214dc29091950aeb5bec959885d1e2653ec5ac422f811e467c11742e185fe0a141ff93f122a108be170808f07fe15d4117858308a2477c43a806b1aba354432d86670dc757643cb42bfa8465aac466422f8aea21d4035921d05c2114411782a9097a159c371422f811e22f4170857510ea01ac1ff921d1aa2199c8f9809f057e3104aec822e8243048426b8b0505561c8245ec5752dd221d62ba82e10f0711442c191df09561bdc31892510cf6196c2b3807310e9069e0d38d611b1606f46c945759a2a0b8219cc57506710b86047919f011e1c9c879878301ea0b84b7185e1117a135c2698b4711a3080c463c3fb0f0a440c460c7792216210c6f948bdacc25aac7ae8d9104ca3cda2f0c88f27790b8646080ab0f06023c39383ff0bc222f417084d709a62bbc0428dbd1b8a06dc6bb48bda84654722f0c0ab011e1c9c45e42e185c2597cb5542e1aefa0b8437b85e126b214c2460c08f0e4e231c46048cd801a5bec4b386f72e4e14c471a951c919359bc29548c78156135c269888f15de02142a38d92918302ac7ae8f8d1b2224b4619826b1e451e0e047872711821e0c444c58324de1324913927300e214cc12e8889014d1e0e0ee81df1aa6065c0c980470f0523060558ff9011e1c9c460926f118b489c81d48c1811e02ac39388c091872174789837515f123066a982a7249622f6447885d1eba3e340df8d9091734c54a1348b78a8a2b12435c4510aaa160c664886b09964bac37494df0d051f5e383870b0bba1f5a22fc45f00da01bc29887030c3522d60bd824691634874039868690d7159c2288cff24a2461c376951c90bb3c4c55047d78b061c2c295925108b618e22c8c6ed0b211e868e6800d02e917be15e85e7056d1646383870b0bba1b542d985912bf220ea2e2d2730d06196c435419d84a2067495943398ae60ce41f242eb9aa200d2171cdd707fe0a849bd422f8cf6597422e80a6844b4654381860d2bf24aa2077d1630e061bdc30697910a6103762ab8cfe816f122c23f8ddc811f08bc458822f01ba08940778a7d21e628ac05b9641011e29dc268854506ea3e942ac8a1681bb089407782e30aaa03747cc42e3816e08bc11280ef0b06590404780dd0b16210c08b86d304163474046845b298d023e6a8808f041508be07790f3045e28ac05b82e307f65904112889505d618cc29b842f0b1108be17180b72c8208940778895055a08bc31982eb0ab202ac7cc8f311f5e3674269826f16f10bae11287a1016d0b8eacd82259fe622c405b8ff3017217bc02287d681bb135c2698c1e811f0a14201828f0b8a08bc33182b9116e0afc06e808e81df03bc05b96410b0622f445a8cbf197a22e407780b72c82449414282eb08060ae415e822f01ba082c42e408f9e62118c65f8cbd0676141417182df18d23d0c22c8f8b16fe200c8af917f2ada08947be808f1096251245cc0ef016e59042c188b9117b198c32d820b110922e645a8cbf197a03bc05b9641224a0bac45c822f054e082c655885c917302dc0778285116e22d465f8cbd224a0bac20182bf01ba22e442ec8bd1aa2217245ec285116e3d1c01381f105f522e62c18cbf197a0b94171947d18d122de201912a916b03bc7f988b1816e55dcb208894915f21b40f848ad865a1bb4206875926ae0dacaef91b681df03bc29b836e912b160c1108283840e2212077c0b70b0a0a0c07787a190b6590444a87a090b71b4c319870c81df161405b885b050603bc3ebc6610b060ab42f79367088a445c3eb95812791216e05b82eb115a22bc05c885a915f0ab405548ad85d61614396885b9f4a286442d80ae912b1ba411047a18e0e1c2c369862f044117beb2085830bde19e444240ef880608b4077816b0f410bae64a841505d6188e3118d1485d702dc879858b09ae134c44a85830b120d3454b85370cc2559cb25969b163a1b1427c97152aee085c17584451ef122565a3888d89a646a2444c0ef097521e60af8ca690ef5c5c422479596765c445f941d788d242a205bc1d7016e43cc1568f990f2a21dc29385590a8a3e923cac4d310f21e5243fc7070d8a5a6a156c555055921de0b98cc11d45075e05b858321e6075c2ac82ad10ee149c2a284f690ef156415688770f2a134c2a28f8c855b160c156487790ee134c43cc3ef18f25e0c59448778ab248e43538f488f2b2cec2ead74517e5075e2c181d70a6e13de2c4878d1085075e05b858303ae0ab6228863723be128c2ea8d5083af43cc2c1887103ae02ec2a282ad09ee1e36881889f0edf) (q (ReplayFast.packedGroup 6 0x4e747e5494d8b6e3e1a25fd23128aa12fa12ed64104b9063e0a9818e8b6f039c2db92a692970284b1145a18b42105a4a4c21b16e9251e082893490d704240134767a2ba15b42ac858300721d9a350c1991101090e350886a8483090412182d09287004c0ee493d824e5d5249dc097004d0b6619682d880a30284028493582c605ac013428782f65b62107c28728290836106820f0fb524be1fd83f9151924ae333801a924f1ea4004491f8cda006a489cac10dc22b1a485ca930dc22a6247fca8b07622a4247ec8fd075645f247ecaa507622b32360c6c12f5917f620185fc84b31b3c12c48fba32a23de07a8ce691df034c45148eba15643442408df691cf0a14ba548e58ca2449c91a915a91871ddc3bc8781113e211444e87212e36162a0c1d3b30306230a470c3fd1ded1a5e190869691bf0c440b848dd83061b8489648d7847e3c62469c6cf2ed911360c1844c85430a843fe48cd8516217239dc7a90e7523161db8a38877f0efcbb34697875e1a5a461c6e1283d22de76f8e350d7201e491496fc91070264098458d87a24f92249c4930995149e385839d073618bcafc437baeea0fbcb2886e506f654921f1c3e32239133e268858c84631acc293888283371bb420681e1080a08ec196964126620674945808d03360844a838231004e0da4145835e836f0fb40db85890952133c14f48b187d65392447c21b0ca23f3a444c4d729a122168ac912689bb1c9c183840b2952137442748718ef2168a435c89f22060804480817b2cf5217620691fe909f19f4184810b28e117be184840d03c2101c14280e5226e17bc42a814102465792424c103020e009a024cdd7009106de1f688491d72105c3bb81b719d1212687583ed1d7206f420b4841ac322c22401c667021659f23ecc66712351f5e0bf82d68fa721b401347a38a8a008a3a6c5550e991e5e0bd928c8eff1dfca5f478389ae234a3b6c8a9015d1d9615f87768e9b1bb44f7473387fe1bbe18594228dc7216c10346bd8cbe56ca341c547116d190e2c285471af118c62c194c6899f06bc70d42258d362312077c22501dd117e374845e80cb0194267435f86be1e8a30dc56f0ed9123e204848e8b6b14f42da4391872245b22eec02f00491716249932a8477103411d452987f6358a293c5cf1081133e301884e88930fec701438184da4bda1adc67908b63442171c54729f50b5e0aa928c857f11442c19103113e080c10080f502f659f497586672d9614d2130c20724dd048620180d2821b09546cf408f890632a2024c285009100be017919f011d034e8858260805f023c0698ca3005d034e0478727005d024602180410ffa1d92017c08f07fe02440698ef72d6a00bc29380ad0ab214147a18f6b1f4a099c132825f1f5e3674798838100ce0aa41538f7d1f163ecc718806908ce043422440d3805e023c04883ff0ab2115c29380d31a2a3544b998667244e487409086e30b89048668a91cd001a171c0f280f51aa215643c182bf0bba048215fc8bd05c60d6cb7840d3805e0244293845721e60afc069802f0122156487982bf0a4e115c2c182d70dfa2314b0e85292dc647842674529925a259a16bc8bd2df60aa4b7182d68a4f43cc321435986b2413222bd6611c99034e2c184572efa034c46288850c71115eb718888857f14a429384d11fc615146808a5681230afc04783ff01220afc01786bd1e86115c7b582652dd2367222bc2bf005e3d0c65e86bd1ed609946ce886b015509869f5826086eb115c318861a857f0dd4047802f07fe1a0c22885550d7a10841ea886b2dd20afa35eca45146e5efc34ac66d22e51a0e017808f06ea0ffc0558a190d06508cb5a977d0e063d2a341ca3f148a28dc2e8c4d11fc50dd61ba85d10aaa5ba43c14643948a28dc33b8a208ba30dd407a802f143253221bacd15005e023c879841d07fe02ac50c80350b12210c1ba86430dda1a0c38196fb2496465415085d119a600da341c6ed005e286405588711ebe364c8c68271044a3e6a321d6b50c861c0cb7d4375947e29145068a2109a20dd2321cf5f1b263ce4132955b1475186e374861a8c0f36747b582651e85037631480dc8bbb190c30386950d0510e607c80f70e6501261288439066a094c02445d1ad6a53149ab91f9244e4de22bacef31aad08be274822e80c3066c030422f8dde23ba017c08f045e4f9c047822f07fe00bc048cef72d6900be01785590aaa023c1178575015a02ac18686fb0e0214142e880ab01211746447908f1bfa40b486e884921b515d60478575061a08bc33086b08aeb08bc04783ff1dee5ad401785590aaa02ac29b85748b23151c54e402f811e00bc11780ac877b410c834826720250d6e35e835b0da90436401915f0ba100be42e8583011e08bc2ee84510c62477c2c88d150cb600bc0868121893e01ac90e84ba821b08bc048c091128900be2ee8d1501ea3544333808f045e2174318859108a2118c18690f307fe04840178ef7118500be22880811a2a4734006858323be18c432d8463061a0ffc20887d7100200bc048c2a70f2d00be0d580810a0a04346ba81db02ee0cec1de87d30fb247543a68449012200bc7fb47d79a2a1f5c458805c918754747b58f431f163f5c7714591ad6a57e437684091dbe16422f0c2ab015d1776879885d011e0c3411781170d8a177437a85e10c72) (ReplayFast.packedGroup 6 0x27261fc8589108a1de488593e503de1c6418f82930f5926fe2ab8f3e92272f7c591879b14c523b62c4884322062734bd294d3172a565c5c742b387fa0804101817b01ea07544be8097013a0f64159418f87ee07ac06281ed0066063a2a5c4d3055a2f2206cc0d9157e152c68c8bca8a97036455f82898a8e271206cc2890a96036439383fd11da2b1cb778ef7158123b639383fd11da51141888a8f084e0f449f285a291db23b43428a11005e2abc3d582ad09a62b122a5c2891226152c2c494fb1086278c881955117a5244e06c89d7138903664e48acb137e511454783fb11865584489854b0b46442c06c49138b122714489954c937f2b2c50889bf09ae00bc8d0858b1227278c48949c993a2151c2c489e3139227844ef49e3939a210a4f0c589108a53ec1fe89c916320c2c06949d18a8e5114a7d89d113bf34642ee49d18b12210c881954d04021b5c0bd8edf14b22f5c0088b8e939b102488249c9a9f616244e48b8f17ae49a44224289939a2b0c4e88a8f13be0dbc3cd8a1105122abcbba9103113e0804101871f0e4203d4286866724de2b1a4efc9cd1596189456149d1939a274456189df06dd27464e68acb15860fbc92c8005142127364e689d113bf152c4ebc2ad0d0527461b789d08463193411849d19a32151c4eb49cd93a2151c4e681b713b3189459149cd8e7e100c58d89cd0ed6476a39fc73f139d27464e885470b12211488589d92ee2277632480e293b334644ebc9c517b527462c28b76939f2f7c8938b90939b1624426874729f62f44ac78b58939353ec58c49c5a2e62706b0a94c8937f28445658011155d26e61f591ae9367586458349b19646004458349af9612004459749ad88864c4458449a9a3a649fcbbe49a393462d024d3ce4f1765268e5868b3d224e45646dc499596823794611498b96161e0c59c4987aac628ca4c1ca330e5e288a4bbca33224e288a4abc2ad0175178601785e1055650642d48abc8bc317842c494d322e621143368779190e287a2f0c9570bc228624abcf15297e1d94321494f89a65342477c5391655093e07486611f26093a439d3b317ad152e2a38539158d133e2a584ce90af0faca4246bd861e03a433091b30d7a260cbd042a381d2198418784bb0d7a14cc098428981d2100c18793d90d7a0f6414482a30cce23bc39042a381d219841878e8b1d9618bc37b86fd05460232418c6e1276620c4aa54817a7662c2a339c9cb0982462446c86c50b9e1fa4269889f0e421c7c31d86d70bf61acc33995e110e6262c40b46df855a0092209c3ef2ae6104c7d097070b9e1fa431d889f0e3e1acc36f885690470ab4568481d81d2198475d824e8fbf4904023804102591a3e56f86e115e1187e30f866b0d1d1876b13939e8a53253c7e5861d24fe4e6cbbe415b903a0c2ca2283050622056c6028ba3165a2f34a248b6a897f491c25f415b903a0c14a22830b02b61f7c5cb8b1307ea19b4a0c801b114619244bb85288fbf056c40e8305288a1f7c8a18891113e50640ad881d288a0c143ef914311321ed444891030ca20fc41858b610436261c00d80bf0cce553c937975512ad1f7e3288b2104fe139e33689950e41056e40e944506220c14185811314062f0c5a98beb169a0fc413f815b01ea049c88789a10cde19c426f881b10460d0463a8653018a205c3ef832509ce4bd2411cbc307e22d4c2d647b7811636822d6d4210d9e057c8a4415b8226268c07f80fd02b604bc2d6926f0b065d0491384c90a6612ea0adc3f1017e491ca428f230f6e137c3a2882302b607a24d1c27f221e199c93785ad017e491c63a8e6693433c8ca2a8c82932b0d14451481d932a20745fb90f32dbd2646b9a8890903b26440858995103a30945fb8bb516fa268c32880bf01ce26848ad49a3932a2fdc5da8b7d04362074396812f24fe3cc24d0cb3f0f6a22648a1499b83225ce22d6c5ad025d0d161fa8344932b5e0c4d78113132a0a3c1808bcd133226245964999a3121fa43f59103040618ac1004995af062074602920d1745264ea0a886b025d264640e8314931f10ec50449898afa4e924a6c57d1299207640e8bf7061e49345d18989131b1924260498981c62cb4b00977512e354dc881889f017e56a43b7481d92e22df41878bb50436044c4ed830917ba207407196de903b09fc1f886850c921a6435294550532401c3da866f0ce2226440e497187de02547a9897115562624073857d01c65dcc25c933f0d461a94222855f11712626581974308310d06a2f83410e35207632494550e2a3c8c36486cd09be207440a471b8e360a6233ac0b70ce9261ea1f915b1799098e131898704da097c81949879ffa099c7e34263a12a3f6c131902484d309a44c3826704e236da4c3d03304ca381205bc987016e23aa4c3c479090a121c6f04269a12a37541349024836b3a6c74481b51ac111ce6fb8cb308e6379a33ac6751be925c64c3897116f9261e1da83b717ed09be7f09097012609bc8cc806f1bb1260e07095a48b2b16541cc416f801605ba17bc10b04160bda29ac5830c5214d24c0c07903b91d460508136806300c43a8497d8382075248dc3090cfa246a4bbd2312dfd16b693f85ac92e721b4115497187662daa4b4d103113e14ba4b0d24724fe04b24afcb6b06422dd24adc27f221e03d4a52870492af12fcaf9494fa08a)))) (q (q (ReplayFast.packedGroup 6 0x160c156894d0d0e2714b30854516762ec460383fb0b4609fc37288c08d0f02ec27b452583c210142be8583055a00d42bb886d136615640b4868703f6149448149b38b0615f405d94c91cca089c07a947c92ff03a4187895d8ea2093a4a6c24f0bb9240e07694bb099111062ab8440885f10bc4818c23129a32545a5494d87de400421e91ae920710bc06c8625120524769068b109207240c33b8b3c9233009403a91271836028414349038b0a4004476c4370d2923664ee84c08c3b15145a3442f81b21874439842e8fe31fa43f891030fce080c2c480f51a2a190a439d1890dd325a43f4442f885e2d04463820301ea34549378c1f0cce15148b9442f885e00bc53e8bb72b723c7c13f83f90f0a151c3d6910b15d20c7cb1887168c3b189430e46879e8e10142be94cb02d207ec06d80ed0c521a1a339d5f70e11187606c861d0ce63d1c4e8855908821a542a28677167519ce34a80bb1a2a03d47d5442fac8210147c380e30ce610bc32d8573006a1ba46874673880a2532143c8911136440c3a28201050e558230ec0d9005e3c543978a4c8b6f0a7ca64858900be03f4422910b0b6d110622880a11a2a12940848105088116de8a185f48a97160ca3e442f8afa16dc071974105d5036606f842f0a962f1c1ff80d910e61874377867290e710c4339d6ef1789187606f8a57179e135c06c858b108a187427287e28c3b037c52b8bcf09ae10bc2a58bc721e62c5c2c588450ef254dc060840f0c960fec06c88432206565c5e28409051e321430e40d981b2037c2a58bc7085e0ffc5e585dd219a1bbc1858bcf178a19cc2688bc90d6f03a43a8454b81be152c06f842f14ae1e6c58b86b727f22f3a35bc0df1232295a2a5c54b192a2c5a2a5c989085f037c06c8b8d085e2f1c2a58a57219a2f3c03a91271792226ca2280510e8a5a0458b454b81be2e341fc854b179625fc4f4454b81be10bc5e38b8d0a962c5c4c28a57219a2f3c2e9d5d10b45152e06f842f178e2e342a5944514ad152e06f897f00221eac2a58bce885f037c5c6842f0c0a2c5a217c0df085e5e7c5e5442f81be48345e7857d085e295c9f68a01079e16da217c0df0a9623620c7c779031d037e06c80df085e4f8c21783fd0ba65564399830b0d6e034c3c288450402080c2c4817b01ea14dc0ec81dd02661e5c04b80d504291ade59189d716322c7c33984d1139a2c72339c58b2342383c421837f070e18c48b18f348ba710bc2ee85d307f614e42728db9055653248b9954d0c2a39a442289e30bf61b6431e80b51d8221cc32783828ba71774b778539053e55340bd86d71dbe279a217c673085e433439386b7148e0aac38f86d70ba62e4c2a284d311da156486a46b78ce610bc866872707fa2724155871f0a6e151436b89ef0e0e39c452e442f8e7e43343938685144a2c1c48e83f90f56134c58e8637055a10bc6dc8b1e8ce7240c33983fb12ba2e6446195372ac202fc0a682b300a2440c5c988430d6d2576481867312ba26cc29b85450f2e2f924d9c3fb139e16244f18bd68f2f3cfc050814d0f2e07724aec3fb0ca2450c46196651122558405f91030db70534159467387fa26cc15587210e3e17ec1fd895d148e2e6426b88c30cd2162c9de8c392a6e55844f1864f0066054c33984390db526ce15587210cce27242a28539004a26146a88a5c930b21c4a5f4903a0022c8c58380750ca20fe48938b1d0c2a224415f8539163d1b8e2ac96410dc649ba39fc3fd02d21c74a17909e8ce72e3c52c959117ad037e06c80df0e7e0fbc3399559120631e458c9661163e14e46dc94c922e6210c07a89138cce355c02649038ce655641f78373192a276443289b30a8a162239fc4030e7e556458d890317a21dac4228db92cc22f6a481c73f2ab22c6c089828f06e6240c15587210cce26140c485451aa22f6239fc4030bba00bc6dc8903108a1dacb268b1a8ce75e7c2ee4319927e565a0c4c589053e532442281890ef217d4058953681bf036439f83190ce6037c48945cd8b9a25f2489c3ef12264bcc5ca491381b206acbcf89130a6e15145f080a10c6e47bc58f82ab0e3e1b5c0bcc0b90e15037e2ac80df2cc20fbc4f28b8f160e2194b28844923b25a6caad877702f1279628283ef0356244c2a28c7913672c74050863704f659fc8b185f315f119ce06c873f07de19cc97980248ce70c64342873f136619cc52349b38356141448985450d0a19cc1568a5c92270fbc2c494c9053e1854aa69173108a219402f86532216001c363969a86331cfc1f7831912264bcc4f2491387de156406f8c7913650c662c2872d063218941b789cb122613e40b48eb28e7f45d45c889850e7e27c45ed85391b72139430a954d2992210c40886530c9a1b6436e80b5070527c64f8855901be598458d8bd1139e15145ec80a10c6e09ecb3f91630be62d6a4e7c6150b12210c42286e50ef20a4ca9b473f8e7e273c29c910b0b462f6a4f8c98514b600445ef87ab09a62f6415689ed804a27a629c84e50c2a5534a648e690ca6193436c86dd01ee0e0a4f3d001163127965f4920d172927866dc85f9908617e442244418882009a4ebd6ef163126ce58389b307d646bc3f48545113e02bc58e49d18ab2037a4e6c0a1137e34542ab816b128704144a14569814202e2152d11f0ad205a40f083fd08120cb445f82a51c91) (q (ReplayFast.packedGroup 6 0x1b5c63994c1286118d66b7818d238e004455944958c5a040ca2294cb0afa0cec1e282c32c82063c50f890f157a1eac1fc84d30b462bbc8858d511a2a1c6438b820b115e192436286351bae564a0c7c18f092a162c4218845113e442c39091270cce35442a28ab6831f15f40c785888c5b040c2c38d190709161e08194cb06760f142be8547069a063e2c194c91086531c07a845108ba063a24ac4d71181063eb8780350fa5040e19d83c5031e12540818abd153a2ba4bba837b0c4e2b82081c495031e040c2c38d191695161e0db8994820712540c7833b078a16a458a8b4107f2040c376933102f62c141db962a892b063c24a8587125e18b419d83c5058619ac55c8ab511d21e6c4f0466b8ca24834a9386148b0f12540c785868c5b2a549068a8c8b0f174c3128ab4892b063c24a85868b2324fcaa845879a32161c48e8b3c8b0f34640db89a6892b063c2d485d305c71894586418f86760f141fe818f092a2af454e83f90c7e2b844e796ef15e616141718d78892b063c24a8d190f3112560c785a90b2253ec14f88b51671063e0c7858707fa24bc24a8ab9151a5bbc3168ab2892b0cec1e2840b224e1944008889122161854881889f092a080438f91c70a1a0c14b488adc8b0f0cec1e2818f07fa174c54688e907f6178446182e303de2adc01984d1118e15140a993bd081e46942c382010162193c31d866b0d8e017c16842e3881626fa0c7c2e3031e34642d48b1085c7174c19d83c508160b8c196939f0f1d17861fd85e085c716a41718b0a937f0b94210443d887a2b924d9c96f152d22c60bf83ad0a8e3392081c1b7167222c458a40bd8516040c06b80bc9307185c29848b7865a0ff445b496f821634524a6d03f1b8209c482c42278afa399411342e59a2a0b946a8493b83664d2a3abc2dd04a21d5a457c583115d244e196885d1bae0da2481c23b0da61b4410883df0222048c32348cbac722112442c4712185216e94582108edb1c041b646f182563282377c3d9079616922dbd3c506d91696afb95e886eb59041ba808c8a3f0c04142840329e90f161e2851f001a03642db90cd0e4e0ff477b85a48d5b16ac2d386f08b6f0364006851f078a1ab42db944507fa1b6c3168a9c8db714e434a45b78a7216da356c5a50cef1024196939f0ba116962d28623a20617464218db88b6f162414f8843031a227ca0c8ae08b4b565cadc8a148a3f147cbcf800c8a3f0f1400685050b0a10dc2c4829f2992210c0c680f515b2244c8b9443dadde2b621e2cd1900190aceacb8ad882f31fa4ac740d38b0a2ba455a912711361f9c21b8588817314e42c4829f109a06343a38ad92c322aca006c0b901a60034866802481a7036405c800d07fa0acc2ee830b01a605e437783c51696305c15588c70e3e08041bf8f44878b05e42ee830b21f60f441fe80e90ea20f149f2974c878b17445a140d381a62bcc1c2879881a7177418583fd070a034c15186948567036405c800d05660e1401283c517822d2c28f85890a6e1e5c2a28c28878b009408983850e5e25bc58885b70a6e1e5c2e88bb88567036405c800d05650e16a22802485670acc1c285a915710e161fe8385087a0fdc13f91431122226444d87db0f6a1d1418f88f52d1a07b21c2c3850b522bca1c2c8850b110ace012944516962c4454c818f878a449a069c0d32e99003605c818f219a0032017c1350266025c115400d831e003405c9001005e1564356418f8172003406c818f13a23d1c4e686e30b4a188cb3082b30b4615145de8c13118e09fc1fb82ab070a1eb2311c61d138916964e689d10c4619b42d192530ef205ecb4085a48c473f8c2d184d12216449c58742b39e8e53242c480f5108621142a591030ef208acb4082b28a3f21143bc884322060fdc0f581ed017e1b6a0c7c0d9001a4004017851f0c4619dc52a88db118e080c10080f501fe34540c78545150519de46395b88c4728ccadc8f1f0f161db430e451f805e3c5433b8982801b003405c86230622147c29b96410e4e216c217c207085d147ea6480f50e4e147a311c0d9288a271431186431fc650642a384d105562a5a2f0c8c303d9003605c80d9001a1782439c58310e5147eb20858324de132428f820690e7131ca99845b09ef044425e400d81b2160c00688c109ed0036adc878b11523c7c2c1802f0a6e1c8439382ad0cce216c93784c7001a5b248ca8237128a30ca2f0c5e10b0600bc43988c12992162407a8843108a3454885803512ee15f48ab886d01da1174a63487390e63c7a460c623143121ceadc8f150f161db4321469d8c5e1a7435187f68dc70c2c0748137041e1af604e893a8d5b1c9c42d96410b060ab43718207001a4484263844508b6044425d456987a257a22abc22b282914962ab89bf01421d4409a829185220772217c6ad0d5e18bc0884179aab2177205cc42f01b214940bc802511b20dbc43980b9129a15a435e40b991b20dbc64a887316221514ab3844316861b1405080b926c121ce1f795672c025a6c83582a38a8e2a620bcc873167a275401285a905562b944638203040203d407f87210e3e199c36b84cb05462ecc0c785370a8a306c31b80a102f1063e2d483fb0b12273c0c7884490e700942c29001086e4fe40718bb30c92232a28fc6332bb6147c42d46878afa038c073940c8a4b21cc21780d90a4a) (ReplayFast.packedGroup 6 0x442c03283f9224e040c4bb9441235e2d02081c3f90b1221143bc910b0e325d440f5829310860cec0a9954d22e6273c081407d87f210fc05c807d00ca14e42a2849509460c241738b432c820e8c599965108861c643628649260a18cc31786ef02461fda173c0b90a6e0eec31b830907f20dd459a965105ce1c62251c5390a8a00941568a2c892b138405c8a2b08b32cf421c8b3a887f01f4032843f28821164906861d0a7225bc5a5443f946601d429c843e88b3268c2e98b40887f00944bb8a2d030b0afc448407d80ca01f40c2437592060dd221cc63701421144b3f43858fd65862143c0a110c60a1ca14407d817214dc29c85450556231c22483852c32138403e852f183501f61848637014259fc1008901017a05ec03e840f926a076a1ddc0a10c6e59fc7a3845907750ace0bd82b2877702f4a6d8026870b112427080a32c320ab453b418580ca0e1405c85370a7206141dd9143241a442c2d189188777112446385450a720eecb0c8c228777042c29b80b907460eec100817b2c860dec60943bb8922307a1c2c0652882061629c85450556028c2e980af150501961c28065030a1a1427083bb06de2c321ddc589108a442c3bc884307f654dc0f687170e32030436584f3102218f432a87dd10cd061603283850b12210c88180b902260614aa682010dae05ec9988b0b031a00942ac83ba830b01941c285891086044c0c280250c4e162442191032b2e21148858baf09ae103c98883fb086f173c10841858f3601941c280b9058614141d1843f07fa1624422910b0ef2210c88180b903564c44a9283fb2a6e4f942e780c701820c7c0c2954d22e6080c10086c701f2001a0c2c589108a210c14f94c91d821f6c0c284391a8101961c28589109a1d1c42191030226534cb0c806509c224a41fc820313d219f407a8413a4de0092032c3850b1221343a3961929a6210c881811300ca00944d19597081644144c54065870a02e42ac83a329a6262c14f8589108a442c42182c307f2110c38c86cb0c9a5534318955b00ca457481043858a6e02e420983850a7215145888b0f1e8e11441ae86312d12210c4718b14870b044c1c28437092a135cba944958a8a231c5de85e3040510fe2c2872d176e2e9c7b584d709e2468221bc79b0226138429c8545055600940578bb08827044c1c28413086e138405c96411e8e14dc008861d08a20d746a884a50956177c105443782260b0c05c843707f2004421f8941074627b221fc0111682250411b8b38886f044c1c28437087b1ba4b0c44378a8a0ab459d4413a97e1de44228113130a36e401243a38dda1d621b1c201005a080a1aec09f03e23452159d15d1306096a01cc58322ba0b742b6803885170cb4ac3893503cb0794466423186c60d72113d0931ff609b412f90e1293240c20a5cc6d029502e60c780b908060cec1e2828527b202e419d83c5031e0c042c2941101720cec2d783c4831f02e419d83c50b0a16bc0c781cf2cd65b3c65e418f86760f1405c85af0bba05f429c8db91086440c1b782b282fb02e4201833b078a0a140be93d913bd05f605c833b078a16bc2c2872d2cd2161419d83c5017216bc396817d0a0a06040d18ee282fb02e42ee833b078a02e418085850b5e504205cc23101720cec1e2817d044e0a2c1d1818f0a72201a1d1c231044e0e1629c8024851702e419d83c509c208c42c28227086e05f41f7967305150dd631b8709033e4c12145c53915322ae41bd8adc844f02e419d83c509c208c429b828b044e02ec0cd817d0a8a1a141618ab711f22b6c11bd6190826556c3f44227a99615f420296410c6e07e41138459094612ac21f84b500da01bc0918531046e0dd435486f32be2191a0c7c309031d0a2e19d83c5017208c429b83a302fa13844ab828b07090e8eb20823b12061bb445681110e0e1c241e586330d361fda1c2c545156e2b6c1bd8a9685170ab405c423186760f1405c84e1138a05f42c488452216210c881833b078a553410086d702f64cc421e83ef2ee25a6c43285cf15ba08462c48843220621148b9954d04060804760863b0bf61b6428788151cd202d43f0418f817a3ffc0738213020e220a0bec54702fa0fbc2c494fb1a3221148858ec12ee25a6c2e7954d22e617ec359863b10a105f62c488452216210c88194fb031e0cec1e28d1922e6553410082030dae17ec0bd817d01ea0a2c7ff970f042608445d389bd07f2110c118861485171b5c19d933122161de45d38b31020654dc14995248423103412883a2831f02e419d84e10789040e2fd910b26221acc069d10b07f654949888ec10fb6173c31d873a81730e14108818f01a602e4bcf8af2817308440818385031e034c1f78fff02ca532c19d83c5241a24fc92c8ab90402283c05c817b017a0cb4a188026831f08441c2818f15d22af43f89618831f0cec1e281030422532c002818e8423040c1c28fff02ca0534a65840503c2079c19d83c50b0e1254145821116710a2e1c281031ffe05342c3849502ca532c20281e106760f143168211881a0cb4945821112260a2c01382512862530c8c6462d869a210c42291032216449caa88baa892b1614458843729f50e1608194450c5a12541c28635143e2af41fc890f13d118d6081862d092a0e14a2294cb0c6a0cec1e2840b080a0784196928b04223b4c489874b0516))) (q (ReplayFast.packedGroup 6 0x1e0038065046e2e744988103000e08dc29f8a4d0312440c44f95b9040608043908b9101ea05ec333878d0f3e132c1398da48207001c11b853f020608dc0038065295e2e7211bc43d00ca14fc0038237055e104c2c584d3055a0eec5f9443d8a7e0094003823700ca14fc6dc8413855e1a1442188452206227cadc820304021c7c39080f501ee199c2fd86410fc6143c20942af90b2224444d910b2206227c3f3843d0b1108de003853f00ca0abc11b8bf91b72105601283bbaef6168a11bc011046d0abe11b800700ca2114885801128422fe211bc0070a7e019453383f114fa01d4893865114ee224430a82bf2206227c1dd40078a7e001c11b841507de57fc15743638c6e4c12157c3ef2caa080c07a84190fd20d8c10682af01b236e43cf802486c70fbc92c965506c625ec157436380ca49645d24237800e14fc03297831491001e1b181ab0ad6130432983eb2c321fa410689cb0022440c10180f90402227cb2a871f0e4208dc35980068ad758643f49103040215ac1b743638a7e0fac1b14605aca250821a8c3a706a1161ebb98ee519560584013453f831207be9f683cb14020584bb980e7282a264c04d8686831306240f780f511a10b8eb8880d883df07bc0328b27031203d413a820283df07bc0c480f504060fb4aff41ef831203d4032820322061fa442083e9083106260f782e303120194ba28b9c8627228c3c288450b0e16220c4c1ef03120c4ca5f94d30eee1de4881889f087b168c1ddc58700490c4e0c482e303de0194ba28a6683df0b8c032818914560eec0f78b1b0626444a0f7cb0d164e28ac33e879f2eaa2bfc25f81ef0436394408081191b090eee1718b0d031228ac0088b4085c70b8c3cd82e303120fb41b1d1af08321fa4881889f0f1a080438f85830a1a028a171c2e300ca0d8c584891707d25954157436383120fac8d796190fd2440c100889f0e3e10f4286802485c706240329783144d0a1e29f82e2806303f401841eba20608341b14189831207ac2a2853907760a1a22ccbf3057e2fd21ddc0652e8a18145f94287831214e42a281eb08b20a1a0c4c1eb0b1221143bc83bb2e2207ac2c488450ef2062442143bb80ca3404593428783d60a1c2a285390bd20eec6118d15183d0eee03286270f0222741dd8d1522862ec21ddc3bb1765189e3ca97110c0b34545fa45e99676345459e42878b122114885877900ca0a1cb888bf922862e722f1d103113e161e679820083df2c342c38b2683d707ac0f785e30bd20fb403291af0a8a14e45cf84391741178e30281ee89530e94b8f41ef80ca07bc584893100ca2c24881889f225e14e43b78583162107be31680652eea440c44f85e30a721dbc2c18b2a83d712a40f585e90c4e01940f785390a8a2e8468a8b9e83df189c1f6811300ca14e42a286350e6a07ba31ac5450a7201945ff8d15180507be1f696190fd21fac7fa91030ef2054c0ae8201040607bc01689a51a2a26aa313c3ed053e16240bd88450ef24c0a254c4a92f06189a316d77f2c31189e03285390a8a2cac68a8b28895312a42f145f9899644a431b80a104f61aac25a81308bd3057c7fa42878b12211488582868b0f46e457f41eb8a6e161c2c48843108a1de46808189913e440c0898065164e2e744cf872104060804ba881eb07ee199c09d815d005a49bc13f8bf50dca06222c3c537225e14dcbc585e289530fa42c484a9109a0ec43a385868bc701944dc8b088b0f586457b456daf2610344cd80268ac72ca453494bf173d13c6b918d36894752bc6dc4387870e0b3224aca6f22862922224c21b29090a1e1438b0c887f14e42f443bba24e308a1bac16b013e077a083c0bd005e041c115942b004d0d760c6883080cb02e48008064850f449c5a04065850e0cec032800d0a720fe4171c6150ca608420c4c29f030e532407e81892a990a1e19d8065001a14e414382e30b120dbc4228843065a2c34173c5630ed50b8e19d80650cee0032143c33b00ca003428282872f3e3692143c33b00ca037c0068287219a14e4b778f1f14950a1e19d8065001a037c29c96ef0d2a2eba0edd1892a3e215a0c4c6d906e9040e52688e3176d01f61fc89e880cb019480080b880cb01f403280b902060624511944106122c341f781db0b1236e42a28b1108722c3a0edc84310ca5c74585418985c602e4161806500fa040c0ed81890a6e10442c282ab118e11242a282012f5a05ec38f86d706fe4cc41438ba885c702e4161806500fa040c0ed81890556231c22485390e3e0804bd680a306fe0e8c52541db817216140ed944106120aac463871f1202080436b817b26622e9cacb8bb30ab25974143968b2869076e2708a4c820701f4032810314462c54a2082e2820732541fd807d00ca0b0c0819441176e25ac46185e1118e07bc0ae82e6820702e4032807d020614dc52a88c70a72151410085e10146293c0bd814d1e8e0d740ed410387f60b0c2c48843108a440c3bc910b03da07bc38b814d00661b14081944112d60b9e0a9836283130fec2c488451d8217e2081c8bb149a06247698a4a80fb01f42c488452216040c1fc84430e32173c1739441235e1624421910322e6080c108866701ea49bc59e42e780fa0194173810307f213848d78a2a86eb16244228843053e532476087db00be249a081c07d02050b9e03e8589108a) (q (ReplayFast.packedGroup 6 0x28459d84d120cd0386bc18625165e0384bcf800c81c318940038301165e59ac59c80e107de161439696ef2ca22d2cb4d8f470ab21b1408b88490921089e0748226848713443d1422786024be2107c6330d3907b61f985ac816f14dc05b419b903a5c8a070c0e10a3d064e084854a82fb03645e64177851e001a0a9c1ab02f9037e19d83c4801b0cec00640d58676037a060c0d5041d026e206879280034aac0004047833622b2011d33d0995001e0238023013605dc060800702ee100403287271dee429ca1d81531ed63cc40c98539004a115c7a1825f126e2d420c9c5891e3e210caad8b8e82a7291c5258a3506ba0e9c11f834700490306003840100ca1c9c77b90a7173603041ae854502a505de0bb81930a8a14e401297450a7e2c3a0c9cd0102ef001c0328a491612231cadc80d90816429c18383cb1a2e22346dc8153973e0ab45d040c180ca090c524409b804643340034023808e03040a98177004650842518d01112200942a282bf1779008e0bb80470182054c3a7800702a65084448889f2832291c20589b50046151429c8a4f05ca0092011c0072842224444f9419148e28d4200806528761c84333802309a2293c04d8d5114960d74012417784f603020a9c065174a09ec52484d70b1646844218847101a2d3c0bb82af02a62e7c29c82bf174105de8818201088e14443188ba082a7135c1578b9f0abe3e32060c0470182054c11383810e9e2c520a9c007008e0304ba28b152842224407cc89f28321c840c98b06818f05dca3540c180ca2c244638ba507f6258c21f8a4909ae162c61c88450c961de488597052a6e07b44d680c70182054c2798e69040612bc07c873c887f01944b1811302bb0aac46383fb0bc2506446182030402054c0ae802d2a6d01f61f9807c87030fccb88807d0eee1de429c9103113e211410187210b1603d433384d724de2f02157c4d70a8a0aba113ca2307020fcc11343819446293c1f9854500f90d1e22b902684f751140034075860e22fa023c07504f6001ca78855f0e4e019431b88b90bd61b14023841103560fe438b889710521b7c29c84e5212643847fd83810a0109ee003827b00ea011c032855f087e12341a380248a7f0614a10448d80220fe425189b713d110fe003848d087e028c24ac55f068d10fe899843e891b001c200806514de1cbc06c840b136a50ec24682e50145123639780d9147214e41ae8a650137100477b88bf0abe15f4bb9915703ee036c0b0856d01361d5c37b8da2868f186419ed77322ae036c2e3427b808e01d413d83472842128c19e8890868f019414894bf29a61ddc29c833d857e009213dc065008e01d413d83f1067a089e03e97110a72089c3bb433d92ee2244251822684f729bc893889111361f9c6dc8227857e028a03ec15f04f501d6023800700ca01d429b85450a7201f42008025044e1c74393944308123daca1d96ab1e623d0c12f8b6716ba28fc1fc833d050f09fc73f4227808e01d42a2807d0a72009429b80070c320194113828728422244318859f22ad0a1e0088bfe844f15141dd8a6880fb01d42a285390a6e001c023806500fa1c9c01282271262440c44f82010e3e05ec36b87070e1618cc36a86bb25cd089e03288710ac501f62a2853900fa00942e98b4710e25c4203ecb2917fe22245344075800e011c032807d080201d438e8727214e1024a1d8227091a13941218db91ed63cc44228349068e5bda121cf1f01b1089e11384a30919089e51c8a65044e0d742ac802480eb011c12180650ab2340403a828709a63e32121c04700ca0094251802500ea090c143c78317fd090e1fc828680eb29bc03a8a6880fb001c1218727008e01f4246c0250ab23e9203ec04700ca36e4422877900fa0fdca699711050e29a203ec04700ca128c513892100f9090e6808242855f0224310848c8487011c1578065008e1564121843d1ebe3c94135825f04da364c79c8f9b2d865514a4c443da74649fc0ef42af80ca00946dc884522160a44a698494852326bc5134227844e5772121ca3915f622245b64047800e433402341a981420a4479f4047800e51140234193860a51ac3338177879610f2023c24303520abc003806506a21874028894b029a05ec0c98177008e5d1429f8b3905b62c1229fd1271122440c29f461d8ba65d1430e41a9855e090c03297450a6e151429c94211686224405081a900a2440c0ee817b032205dc023853f83fe03d428342af8486019429f8537055e174c2a2879717fd0abe1fc8b2f055e1944397801b1006036229fc065048623bc29b85450a721e5c5fd4243800e4334121427b91961622121c007288a001c13d824306a3156435081990dda1024aa2809d1336464a121c24304f6156431a84570a7e189c1a88afc8a7f019429f4635800e102c182946b07965d2caab46278b1221dc7af453f843640bc9ce8f24848709ec003806507f2090cb3080d90e5e2cbc4e78bf084871564205830528d60f24a8885890486210a21ec10b277110de1ae8b3884f7001ca22827a882719b44ad427b800e4334680827a86a30c841f894210d9e224444b87db0f9609fc0c48af8855f2cbc03a8b2884f701941fc8589108a442c89389ad0e3210dc601427382be10fa0d4c0510abe02843e081dd028606a211bc0a10c6e09ea0c4c3f104360d42081d71d1121) (ReplayFast.packedGroup 6 0x19f46a8979f004905060ae8123091a02e405d8113001a0504566818509a62b4433e8d512dde00920c2c48d02ba02e400681230a462ac4478868505861eaa0aec1230176044c0f0800d09460094069c67d01a505060918075001904fe05c813e824702ec08990f308ae02ec24690f30afa044c00689c309ae134c55e8aef18fa2ab410d84a3004a0b9468a8cc5115d043e20381e1021d0126142840d10aa048c024410f99ea19f4024c303050a103442a838104a601240a082b8817702ec0ae810f000602e400686250afa039c071810b097219240c282e3061219f412c84930261061656b8af307d224ac93740bb82ba043ca22800315ca000c05c8acf001a34044b780ba82bb043c00194452f3e02e42518ace821f123408780a3031e3404a1081851431043e24684a3031d037e18185fc81a7160c937810f01a5036600380030bb9034e263857d05d621b422d857701da13a427b40af800602ba03ec9dd0c29003600680d30a3e000c06c807d151d0366001944515861894565800301fa2b1c1dd80d880fb0364001827300fa5c4456387650d05034e00680d30b52000c06f815d01fa5d1456982ab118e14ba0aec00301be0356089974515ae23c40ae40d3801a000c06f818701a6346406a83e105130a2459540d5a88a038c9fc864907c249343ff40d3801a061c00180df07c2034c06a8b2e81a73464a2280d307de03545fc41878006037c14f80fd030e000c06f8a91288a2364567418780060fd40c38003288a038c32487192216559c2d18ae4853f0a7c0018a91095e5114567429f80060fd425180d3030f0eec54c40d38006511407186490e32442cab385a301a503562a3869481a716144768c22815f001c25185dc801b0bec00680d9099e177400383e12e8a2a3a006c0af05f656e478f8785221614e42a3800d0bba001cb829421152102be17d80af01b25d1451240af85f602bc069800701a9034e2ee8db906ba14e44218845109a532414f954d22e61d1c0c386dd0db20b24251918901a628a42188a2a85f702bc17d834d01b21a1407b8414869b02bc17d848d01be0d321e2c58305d65dbc439434d891a56e488188430f0a442c6dc834d111a0094a10882285f702bc24693f901ab035405189c5055a286206ac00700ca128c27940af815e035400682fb0c4656e217dc2fb015e0034b778a75065a36e4421884d273e1d1c204918914f90bee057800d0db60352057c0af05f6124407b85dd000e147c56540f78a721394aa694c922e639a436e80f70c810bee05784910a7e1774012800709ae162c42287790a9626c406c8db30ac610042be84d70b16210c8d28667277a03d42c182bf05f600d443683c48ac703641f08ac28a97001c06c93cd11122aba29fc49109ae02bc06c83f51872162c32788430bc60842057c4911e3e56e43c588a92d76440c421853f0c8636e41a680af15e514fe0038db90bb9124624884cf0bba001c508851f87c20362267c4a301b112462488a6f283222a43c587e7040603d428f80a30bba34540038a69099e284a28fd7991151124625185dd000e12441f08a1e89235064454878b04061a5429b80f50bba001c0518491143113ce68c8a1289a32ce453a879b181912be001811311e22b5c90684c1133219240718a90891b43cc0034145828a05d222bc00700ca2ac4509801115ad10fe9f1873e831f063c5094437887a3c721e2c0ed03f10e3e31b867d0d5d07ee92393a303f50e2e0658448802b00546ad43818606451a1abc3a707150d1e1f8821b076a0d5a171c10b0f3d0b2e190827f04360e9c3e142bd879228f2157c2cb071d096633e891b02162012113c21926ce5c6414c41a989ca09620bbc3091236042c33e85f8827f189456b40ffa206554207ecd19219a000c05c84a3159e207405c856b1561038631986b08007001c070800306160ffc21083d107a603a415b82bd01fa5ca409980f52c0e080a07ec00700060c2c26240318abe27e40d487508007001c113800301c2001c4bf803107f603f42c482af0eee04fa018c00712fe000c0708177022600c42c585890a7203fc00684d10ba900c61fd8843108a440c3bc82e32ac254dc019820d040200c410140ff8a8a307a07ec3fb10862114881889f041a1de4885820304021c7c39082e32ac254dc988952501fa03fc09d86b30bf619bc01985cf05a10abe44f82bf0bc61c84611866d17b5045e881889f009a080c47d8720800703841f68177022624fc100820300be3fd420c813b0fd21fac1068779133217d491780030059037606e844081e70284b3640eb81d2257206ec00f01b90386003897f000e038418583ff01d6001c070873301e62ce41ff946b022e2cbc1908b23160a0e9c11f974f1696115c79a4117886e0032079c0e1000e0ffc185811701d703cc07281f301d604b40b0827b818221aa121c6291101045e00380e104f60c2c08b83f50cda006c32480e92579045e00380e1061609ec08b80e90ea2090c58e427b822e036400380e10e6609ec59286db001909ee08b800701c20c2c1ff842107a60f4406080e90dc60af415b81370266005c324972901ea24d400695b706d61e1436293da822f001c07083ff28d5037627580dc81c3001c87980e11682001c2c2872d01d2045c58d94190d2a3f8c454853909a21e2caa785e8822f001c180810b0262))))) (q (q (q (ReplayFast.packedGroup 6 0xf1cb5686c08423000c5d686e1177d082600187350e3e2f9c3708bd483f3000c1f797450e6a2c8408585a12e3a0ec43f482f92c322c4a0dbc003169225e459b40eb800610d40ad81b7180230140758ba301be02d4bba82c3022d06de21a97450006025458141a580065d145a2418f822e1fa206fc00301be300205ad7752206227c10082030e3e1c8436e850f102202d4320418581d255ba0b6c5790b75057603a80250ab254fc07ec00301b229b47a980ed800603f206cc0d900ea00942ac953e81b3000c2be85cb00ea009415685830ab2078406983c5006a0364832886d09d2081c319933f01da1174b414153800650845d140b78cea02dc0a988eb08fa42ba0a9c48902d904fe0018bb52f122fda091c57f041103660018c1d2c962f8a06ac003284229b203ad001086a000c06a801101b201d406fd6ef17dd01d6001807517ee148c06f8ba281b3000c06a8011180a03645f7831917ee467c09140d9800603540088c05081a04fc8cf8ba30ca20fe406c8718827f000c06a85cb14d9035600880d508161c7409f80d502a606142be9157268e02fc0a6815d05b6061e47281a482bb000c1fa815d16e9061600183f5175a057636780f682a700448cf80d4827f004406a840b28420366448889f0e3e1b5cbc9899b00b50356001801101b204fc06a80b90a460fd4254862d1759035609f80d501b104fe00880d9027e054c06fc0df2c31054e001852316ae5cdc06fc0df0fd104fe00180d90b96000c54490f314a61b3c001950501fb0ec452140d98d9e03f48798003181606341908bb50dc25ab406c8b7c81fb0044a10889101bf103444f871f0dae266cbc980ed0b0d023e918823524fe4e7492382330d5a38fc6a78e3d011e390a06ac00312f229ca008c4350006004406a817d14c202ce00180b281ab004406f80fd01a9048e9d9867f174503f600180fd0166000cb778a7281fb000c5368bef01f656dca3087890cda1ef460293e3174616c45b540f7a6461c5a06fc01101aa100477b872701be0a9416c40df800602bc53640d5802240040018a6d2c962fda057c0032cf10046bc1801080cb0fd4190875f2b6d0046008943d015d0046057801108024f8c3938ef700ca1b3c06a800317aa2e5c5b0818d06421b841d380d9831252441c640d5800613941fa80fb01aa2eb403e827f0e3619242be9157268e02fc0a694850f6620a428180bb887612da032c00314c21b3c032407d800601f2008c00314f62f7407d90f3176a09fc06a8c0b002213942be8ee503f205341e483c701761b3c4138345131e140a008c00301b615f405f8bdd14f603ec8798bb501aa302c13f83f509ca00440b080ed032a036445187bb059a08f49d3839e81b3000c3d89789052d004613f81f707920f1c00880bb8f0a1eecad140118d9e209c05d80110a02391429b873903b103561fa818d06421b84adb94610f0a1e243c387ad0f7a1f441639620817709fc1fa87b1058102be21a8003015e2f74a108891113e4ecc5ea88bf21e60c5a057c003015e03ec1fa90f3017250844489103113e56dc05d9419183102ee204800311222274881889f0f7208140bd83c30fca09fca0c8bc28173000c2e540af80060fd45308a890d9e4f0ca0c407d92922eb2032c00314a629cc52183f1059500463d883be801b000c16940078216160c0c989730265000e0038065017200342d7807d00060c0c05780d908065bbc189887d2f3e2cc2001c00700ca02e400685af00fa000c00880d92dde0c4c268910b0c4a2cc41fd95250c9e14e410840af800e0194b35800c80430c0c1f180de802300340038065050a16bc20185850e5a32f465f885c800f001c057801109ba0032008c00d015e001c0088003004203f41718ad3036e2fd2057c0af0b520082057c021000e000c06a402180fa0044003800315223464144400781ee16a407b81230176001c0578011001a161455894bf129e1de456888450cfa3544010412381ee001c00885a9031d03de05d80af001a1a14008807d0586248458487ab002201f407b8b2b144e02bc00684d30cfa354459440f7802201f409140bb81ee177409f8539017504fe03e80110bba048e0038d19152103de003801101ee054c091813f0f3600445ce94d3297e253c2a084590eed048e07b80070245054e07b81530f36177407b80070022379456741538bba03dc0038011031e299c2a088c5220104fe56790f1156103de003801100fa2a444b68b26800f02bc342800701b2003416180f6800f03642e8801101b202bc00680070606227c9d9971d14c9048e008818f036e299a057c123015e048c008807d0b1221143bc9561027e02ec0038cc129a616a4558413f824600442d48153027e2b3a0a9c1230b1221141fd861522164c442e7821101b1048e008807d001a0a442ee853906de467c59340af8022151c29c80d90bba2b5c0c7888915610046ba28d010a8e3404008800300fa0034091815280235d140578d0102ba14e42ee802500220ab42a3807d0a8a2a5a008c54700fa2a340088a9c82bb02bc03e83e11415054e29c82a2824715144d940bb801a0bfc1ff875b0b1101f60ae9445024602ec0a985471312493403e415d817634642a39173138200920a0c6812359034e0f080d282470f8405dc00d0176044c24680b9024605740a08acf0a462ac41b084d315a2) (q (ReplayFast.packedGroup 6 0x13b42e3830d0b1210041df85870166088c0be408f8b1613b42e3830d0166023c2c483bf02fa086c2c582d301960fdc226854b074e15bc2c38559086d15be0aa914f04591136b30856e811f162c27685c7061a16241df80b302fa086c169808f08123bdc1e594bf0eee440c100820302f603d441d9723041e0404925408f8a9605f41df82cb0dc2162c2e3830d0b120b4c065844d011e1d52276c58b016613b22dcc9672322492a276c4ed027115be169858b077e161c04280b302fa05541da8e951b1614d6b49970c89db13b4879858889db0a3cb80412380ea048c012442d8b4e54ea207c4df076a0be21a7cc97186a323c49d8c7e866f151caa38592856f0fc413f821b069e0a5a0c4c59309be43cc23586cf2842225c3e5818905f10a862a593cb02f9093e020803f213d08e67b18d9703723a72116c32102aa5d220ebc32d28ce05a4aac84050b9906961b680bf2911015e2808f350b62015c8c440f78166538c18c40599f5e3dac6ce8f7d04e2120c1754053821204a42074051834a0a9200cc03510d9000606080e900a603dc04b809d0d7a01642d585b9066e075c00c8629290210b40004019818203dc35e805909da1c3c07480191926014c127805103ae15dc04b85b90b6607bc23084c92436042c03283ff242610820ebc5ab013a1594116405980a6006402c80f7013a014c07485a703ae08b622284b883af03dc04e80510b4e08e4029801901d207bc060856703ae0a8489482f704590a8606080f7013a159c0eb856501d2006402885a7047207bc264810b045b01941ff91bb056d075e22d85350c1e344207bc0190989016632d80e90bea12ea029c0190d6d014600c80e9026e03040748019026604240858051080607bc050809d0d7a25fc2fc8c6d1e8e192407b940b09723aac2b386671fca5cc40e8819106d61b1402c80531f3608540eb8efd214508564e9835c83af11bc0eb40f7818203a400c81330212028435e8f470216014422385f90c920274636897f080607bc2e284b90ace5cc40bd819106d61b1402c805309ca03dc448871281ef20b428a40598a460b2c28783fb123d014e29d835d0a820fec07b4051818205ac0b186bd04f604c200cc0e90182056c00c816b02c61af413d812e8033056c029805908060c2c18080e901820a84028812f10be132404b809d0ade0062028c15b00a6016420181090252075402882a92d425be2028c05102b5016620180e9065a0d9c154822d097a461c09495ef04f5014e02982a90bd5014e0ad840301d2030410a812f00b2042402989350bf908560508097013a08542fecc6d06cd01661879293051e07bc180830b232a044c396805906260e041f18999077d17ae2f580e9018212ecad484c9025e04cc35e85c51e8e056a2f5c5eb0bf303a425d87510beb4d9c12445eb821203040ad893500a303a4ac4805112590cc619894e68bd3025c8cc45e38bc20a4488e82fb07560aba2f0c3b105f5133e23e87308513133c2ae82888bbb0604404429184e60a422eac3d32e5607e2001c0030d1d174e001895e82b7000c0ad42ed80060bb22e8c0032c75172e00195ec8b8f000c4cb45bb80065ab22d8c00310f516b60018c148b53000c4e345a3800625d22d0c0031575167e00188d48b27000c539458b800629822c4c003172d161e0018ac889b7000c26d45858006280a2b5c0031511158e0018a7a8a9b000c2a6454b80062f522a3c003166d15160018bee8a83000c608453f8006302a29cc003177d14be0018c268a47000c5a4451f80063082287c003185914060018ae689fb000c4ed44f780063072279c003184913a60018ba289bf000c53644d780062b52269c003180113460018bf6899f000c60244af8006241a254c00315e1128e0018ade8927000c57a449180062a6a246c00315d911ae0018a5288b3000c5d6445780062ed220ac00317850f8e001895487c3000c55543c580062e1a1e1c00316d50efe0018b608777000c5ab438d80062dd21c0c00316f90dbe0018b1286c3000c59f435d80062d121a6c00312710d160018b2c8633000c518431380062c0a17dc00317150be60018a4285d7000c5c142db8006137a16cc00314390b4e0018b208597000c5f342c980062faa160c00317b90ae60018b4c855f000c60c42ad800627aa155c00315010a960018bfc8547000c5f1429f80062eea139c003054630142bd93bf18060a8cb778bf104e651445fc427384e62b5c14f95508547000c1398ad7180a0a8c60195510e520a7c5fc42a380061724602429f84e62b5c88187e92b1e2db2148cb2f0006170c6024289800654fc60242738006527c60240498cbe324c02441c389fe11ac0e1423589fe4f8427e42118e1e1c440464209900221fa0fcc3c7257106de03884608273000c09c418b80062d34ba28c0482732c84ba2817c81d715ecabd40658006037c5ee8bf72f3a000c06f8c2512fe000c06f8bdd17ee2cfc1f98c21176a09fc0758c0b06420634370979500ca4f443e782ae81d7000c06f8c2100062f745da827f167e056c5fb89db02262df409f852918ea02fc06680c5026604dc0848105013a49fc4d0802709be04e40c8881b0b26062c77340df800603ac21a83ef036e483406f8735174605f48b08d2c836f000c21a80eb07de056c0fc81b70fe64834104810b0e421c7c33382111fde) (ReplayFast.packedGroup 6 0x15445888181013e56e40ff8a2301ea0c4426684c9026a19e40db409f8f0a1e1c413874111a6237404dcb0911c22c2a029d48f06dd00f61b78307252100e6b5f898104b500a602982ff060a00a401c803d005a168404d809f09d21b3c03a8025023211641d3913327f9046664686a110c2093c9a6409f85fe00b41b7974509d1026e0598028805b00f41838305016600b414884d70ca256441a280750082009444c87430d261254176402d816600f4183811f04363c741d3809b005a0136ba282b8805b0c1c01e80b3023e171c10d8f1d074e026c07b941b083e0c1420586512b220cdc016804d1e4602fc08d84d5264e36141ae809f03e1013614d87af0f663c8c881889f009a1e941018721047a0464345827681ef124cac8849081370c1c04d80f70925026e183809b2c22061a07bc4d70ca2455c05f915b0f6a2264a10409b860a01d42be8025268e05840ce805a807b102c17f8305060e047c2e3841f010a171c04d8c350079026e2e381ab010a026c07b81670156591c0b486f7093214c40bd92530cce34420b4c1ab0156171c0b388bd05aa01bc93592af2486496c1c8839708a2011430d83e50ae2319c46441678e061554055924a81ef02cc04281ab0b8e00940c080f70e0622f492582df05ba1da405540f7835603dc35c9241261e069a07bc1ab1ae614d4921409b8356078401e95af00de01c403688bd0dee1c0c1cf85310b96415c012403d835630dc92589671b161c0c41a803d072235ca020d127052100e6029830700520bfc17d83bb0ca20fe401c83e12b220c4c05983c30d9e102c38a8891220646d4aa8838d078a06749cf833300b500e60298029007202cc1e1403985fe0eec1fc830705f619442e3841f060a102c19d803900820e342e996ef078a15642c1882f1122006c881889f0fb6199c38f827d0dae0dfc19c852b040a457489a403985fe0eec18382fb060a00e41c6804180820f1403a835e8083067435081990ab207640208861014d00e61909437287244cc189402d83c60aec1c9899a8053014c182811f03da00e417f846b07f203dc17c8c2f013603540298039060a047c17c81ed185e0bfc23583f901ee026c26f821b068209f420782d90816224444c889b2206227c3da87450e3e1c848ad86d70cce02fc4cd97931956009c0b482dd040200a418c8167213d00a6014859f1ca200b40a8956082d30bf4a50839e81ef0be42058593075e0b6438c88912206227c9d980a300361c7c333837f06f207fc3ed80f504fa1d9c17e409b88160ff4196885b06d100e618380390136107c006409b83da047c18282ff08d60be401c84df04363f6c1f883070ad610b4443861f0036137c2cf856b0cd2026c7ec868b1e45026e37e951b1fba118c36686c91e4620dc41084da80730ff42058425060a0bfc23583f9023e03dc1b686c508160be40f68c2f07fa1ff4ade8e4901360b6438a88912206227c2c993b30dfe1b4c05181d9041605ec01c913503fd03de182809b05b20bfc183811f03da0ff411c846b0ad6102c0b4828b06320fdc07b95f12286224444f85932766028c2c18217125658ba07bc30507fa0bfc183811f03da08e417c8c2f081608c416a828d2e12098c37e84248137026c07b423987ba1c44684970906d103de1fe840b084a047c1fe8367065e0c7c1b683051c92164cb9f80a303561bfc37981a7015645e433d409b83da0bfc182814d08d60fe407b91570e322244881809b236a164a0f6c30505fe11ac18382e483ab0fdca23829c823f0c1c17f811f248e4e749d1927f0596171c20f943b03aa08e40f6841505720a44065815f04d107b69be823924fe4e8c9ce82190ca20dbc27481ed0d9e5e340af82711d8d09a670c8e1704e2352a11cc2fb0ca20eea0eac30705fe047c93f939d28aa09a417d83070596171c17f811f28aa107c9d1927f04720d2c0ea42699b2e3d8c1388fa683ab5154657927f27464e746eb83bb0b4209a40ea823305aa00da1a5d43b24fe4e74a2a834b04d20d7eac8831286975154657943b24fe4e8c6eb823305aa00dcac881d509210b2e17f8307060a0b2c23582e58ca215aa165c11f060a137c17c82ff26fa49fc9d1939d28aa375c134823305aa0b2c84c8ec9069643a2165ccaf083e08e401b81d505b1047e10c8307060a0bfc205811f016615ac235865107f232bc16583190e3222643da829b053202fc13e835f213d0b2e18280b3060e15ac17f846b023e4a7c10c86512a4a22643da96b90535047e059830705fe10b42f3811f07be0c1432483fd1a0e0ad40f98e7928ca002cbd38dd705f20c6461795250596123c44880f505ba164c88195b701460b94a8d96fa8597102c08f842d07be0bf4247825a811f4e6ca2a939d24fe09a2029c43705a6023c18882c9061616248a18891113e5a540478311059210dc169830b0b1211348a18891113e440c20e815b089e152c9d982cb0b0652e493780f5020a131c102880b08b605ec2c3932500a5113e38f86d7065a4e84a3a918c889b023c21b82d306220b2418585890ca20fe40ad88e10a96006c8a186671122227c9d982cb2d6a160c1df8d5124de04a409384c7089e4a4ca9e84ba886f023c111c00502b5023e2c584ed0b8e0c34047840104465704047840109da3bdc2a5858b0b8e0c342c483bf02fa086c1d3840128763c72111c08f0b16))) (q (ReplayFast.packedGroup 6 0x15e464f41f3a08e3f3c136906e83e310349fb41ed85d24c320ecc3bb07c20c4c1e196a305f50726152824d09ed06ee0dd829e837f5d140df8490838f0a842c341c58cba0a0c08841c3ab2213a20dfd3cb0a8d06ee3ed83ff061a21ba0dbc4d12e8a0d82053c0a72c9251f20dac00505a506c626b83b107c10676007913e830f19b4a0c92532d8a18ac45141858eee5b420c1c17508de37fa0bac16502da12142368dea82db1224243888482cf532c343416588e632cc2458475217505762a7844481ff49941cf40e591fa4914567405982ba1dcc74687be801f03940b6800f01ca01640b3830101fe17940c240ff8ab61544222900500161ae437c839f232a47e42ce40e586160c3c07f816501ca1cb4303416582b600140b240e581fe056c201800f02ce0c040ba80e5054e060a0bac30b061e0c0407f812f1f861cb47b58d9d04e23eba0b2c167033a0f8207fc15b00b20c3c180830b025205d402b819d0aea1cb47b58f43076e099c12f84f305823ebc798866d09421c8c7db4057ab9e100c07281f302ca09ec07f400f80b2059c18080e92d3a015c2c0900522ee55bc007870303620aa46cf4057830e0c04b4e81670616161c1f084a3047e015a0c3d0f3030e0674007c16701d2016418783010b0245dc2bc81b129ae04bc084956f22ee17942bc85812d3a00d441e800f24b60d3c2bb81b5098e1544939807e836b1474bbb41b18252127402291c90151061e180969d01d201640c381b1075e0c04b4e90f300b214dc0da961305a506d61d783fb038906c6180969d21e603a402c81670616061c2d8853f1222151a0c3d0052ade0aa438188bc81ff061c0974059aa7e0164095812902b6061c0ba80ff033b0c2c1898157033903fe02c80ff061604ac094815b030e0d840ba81b10bba147a0d8c30b025604a40ad818706c20fec0ba808124de34547798023125a13dc43a8cac81ff059c02c812b0252056c0c38175076e563c3f4889f01fe06a403881b108a249bc05480450976198c12e41b19222148a0d4d6950995061e20180c1274a07cc1098071230d03feac780ff0fd105d60b3830106160a3c280858721e6124425781131331008e0ba926f004505d64258fe5097501660b38301061605d402c953f01d214041f0812f021213043249329097a4d9c0c3896680b354fc02c4187a32a47e490d40598352069c0c3817502ce0c3c180830b00b106761c08ff50625016639681b10da60d949b193c500b2464431c860b033906c638386090e1906a60028186833b1cb44a28aa305d5061e0b3815b27e605cc0d34175aa7e059c1878301061603a40ba41839c924f142dc4175825e05d43968d9d1f4a3d0c7b581bf04ca0f820bcc1b502f206b40dd8ed882f3364c0d88d7282eb46547e184aa82cf0004a9f855d000105763b9815d08fa11946f5415d9bc211c48524037806e516209dd1d91f421fac362910b04121c3208fc1590521017e2b585790ad604ec50f93df023e28cc02f8a7c823f29f409d8a1f023e0cec0ae413b823e04ec05181671d6a29f20b3c13b0146047c0b394331465059e09d80a3023e15ac7408a75080210ca09dc11f0ad604ec53e816714ea0ea40ba8a33276e0534a1c417582ce29d40bf82d7023d059e2b5813b14fa1ca40b3416989d605d20b3c56b0afe047c2a886ed0b2e1c1c51986c52d4904ee126811f852215ac09d8a7d023e526c02f8a32823f15ac50f8167023e05ec0c080a30aa21bb495492b3266246520b3ca1f14ea04ec01d8a7c823f04ec08f8a7c827705a42b58729289a287c0bd856b0e52059c09d80a303460804204874b1da61e14a2586c5104e55f451941698ad61ca40b48a1f02f2080409d878701461d044048a332896102446e8a7482f305fc0c08a75048e028a0b4c56b0e520ff477b949b0aba28cc0ec814d251a522c9a141678dae15ac912817b143e04ec66e80a2827708043c287790ad61ca42bf85510b2e261a08fc20122061fa4bd683b71489017e1fd88db0832272c26087e90fd6173c881889f0ef254dcab080330e3e1c8410082030bf61acc31d805f027602c416841198e522ba207cc6fd2b7d03ae20c809f865a1fa417387ea81371054a9f8bc1082a14dc2ae855b157a2ef42ee803d082a026c0a6815901d609ca04dc18109ca55443c387410a2a1dd43c288270385014e01e809b00a6027c0aa833b035605cc74d97110a7a1ddc3bd8bc122061f2c08c80f9175d0466376820102f620e4a5a409f8a6e15440d48bc080a700f419d81ab02e6055491e97110eee1dec881882d0eea20a404f8e9b0aa204640298b55030213940e18514823355445dc409f8e4a027a07cc3210752243204dc03d02aa1054b88877b0eea03e414f8549013503e60aa95610eee440caa895c3236a14e422b874d08b1026e1dd8053876a16fa01ec03d151a10d41b7403d86de00f40298951161900f61b78053161a1ca401e8b151622060408c8a23247e2bdc58785430116026c07c8771038e05642728b0911c2060c585409b876a0ebc04d4119962206041b78053161a1ca40d582010f0e1e2c3ba88a9102e1c7c36b8af7023222dc584411986de072404fc5370b35014e029824d1611014e0298b1507de1cd4a728b07161610341968af7273e05e2029c5c106dd00f6029809f007a2c1a04fca8d06de1cac91e94930b02) (q (ReplayFast.packedGroup 6 0xf2cbb480d480bf167c094805f019e4f8c39381a709e2137a0d3c59f0252017c8cd93e308d609fc39382f905860feca3b83fd11c20f441e985932d3a08fc79a81a7029a55841bb928c834f0cc40e0820f2df5033e1fd85632ace580438c95370c9202fcad4878d1a5902c618c82d907f6033c2b195c329ca137c0588592819f033c26f81a70b1600a48de41a78b3e0b0c094805f0e4e238417c8593047e0ebc0bf8f3528b23b42094c72f030d033e16b93cd286605ec0bf8777004a164c44f84090dda0e741e48ef728461c9c01487210cda0132058c09f23b20edc17c4083842e0d141b083b70106069c7a283b71e3a02cc18c83ef001e04ac0948417007a388c72b8f5d0fd6087488580b10632003c01e80cf0ea6206c89382da834f02cc18c8361076e08c43788f448107085c1a280b306320d841db8d8b010608e4118803d253e3d647a281a71a0e3d8c32884cf1eb908e61b083b71b16022c1ae924b1e8a003c01e8637241a01320d3c36107de0edc4ac85231b16022c1ae8555034d08c61b083b701660c640078f44842f09341b042138a8e08fc16941df87de0fe422b403b8ac6164c01d82d8836f06dc26883ed068906de1f483f306c1059e03e854480a7014c27440df8e4e01360db81df082a013415780df09260c840b397670f0a46d20b3c1b703be10541f8804d055e037c249817f02ce0ea419082c90052102c92982010cce1e143c387d107124eb43d641df81be0134157849302fe059c0db83a90642494c10086670f0a1e1c3e883f507121eb411e82c71bbe0b220dbc29102ce037c249804d055e06dc1d782fa836f02cc02f81b707fa3b44a3582c9009a0abc17d94592c2506de06f8493009a05fc157416789e60fbc02682af01be539424940df809a0abc0b3850f01be017c9d988ab0e8e06dc109802903bd084e02682af09e602cc125829083bf059c28780df00ea06dc164804d055e017c9d988a30ef20ae48de919f0522105406593ae836f037c02f81670a1e013415793b3114a1f4437082fb06ae02cc148418b87f2087c329829881bf037c0b3850f009a0abc9d988a32216062c16494410425062e0ef804d055e059c28793b3114e1ef4451910b0ef2037c2c2827f07f2511415c952526221eb4bca86530c9a1b1418f8329064e0a441fe836b029a07a406280cd09ca09143f182cf0ce20e0a06fc0df03160b2206fc1670a1e013415786e109e61c7c45181b70572037c10b800f0241085e0b3850f09e60b0c05a8414836f013415786e10e3e228c8859421000a0a420b3c04d055e059c16481b7042e13cc396823113a20a440ad83a5209908c627983ef009a0abc15c965106f654942ac813b082a192400788b30bc5085e0b382c9036e0134a208029081651ac1e5855904262244881889f0e42199c9dc82f501ea5ccc15981fe8427508414841b782ce017c02682af04260f040db84f3083202cc3f4829101b2556c43c82b8836f017c1648029081626d415c80b3036d084e02f82c9009a0abc10984f30052102c4da82b901660a4419083f32e421dfc20a4213809a0abc059829106420fa48ee824a82cf059c10980fb00bd084e0b380f52c1a000420a804d055e1c8445387bd28e60bea0b3c1672d89077e00084148317000420a827f09e60fbc02682af0dca5dd20b3c667009a0abc2ac81670002105413f818b05225e5445187850f761c7c1c381fe83173d1c0c9926f020a24d40ef416780be02cc0c5829107ea013415790f312ca1052026c167009a13cc1489421113a1d1c2f097ac836f5d14148404d82ce0a4420481b702b626d402641b78812059c148805f036e0ae445f90f3005210541f88760836f017c2048167052216140db82c900525c74b908777297e10520dbc3f32b7203ec3b087852d8a442c33786712a4a4c442e7929d0d921d220c1c2752b71059e059805f03060ae40eb81670925060e059805f030613cc1968213036e080438f817b0dae4d5c1e393e51bdd06de451889f036d059e059805f030613cc1f7832d02ce0ae4109872d04023dac0d7963682cf02cc02f818309e60fbc0b3850f12b20edc17d41678166017c0c184f3127e02cc02f820102f61bb433d816684271e1488181b7a7ca5dd42018414830718fca2282b882eb0c0c8b3416d8ac615f405981b682cb05940ba816d030637a2104c0350409040e18292a3007f0c148cd8305117e467c01f86d702060c4c1dd820905f5040e182972d020600fc400904d0df208c436b8217042508c621e96751e39085e182972d007e040c40089a9072e02b4b3a86f91e3a4e8c92142138416124a096c12d09d1040e08183050816467c4da803f0dae5cb48cd889305120d1410484e882070c14056919f081626d401f86d72e5a1c9c2e881d904160ed41a284e9025a040a105c4910b4208261d0914283e341bc3449070818f1ae4054403f860a00fc06341df8d7a077a081c1032a4900fe182803f015907b636189150341052626b85a1111e124a096c651052100fe18281ed03e210344da972d28d60f241e683cf07fe0e6c1ce82ef12c202f40a4812d0fbe082401f8101041613a414886511e9e3c6ca85967484170ed478e8e950436055401e410189ae5de42d0403f92c21a6c09a8133007e21a4b3a810084131c9c0ec412d8502266c35e812c829304cc1158149040b) (ReplayFast.packedGroup 6 0x926232801e848f122c00f42458912007a11cc485003d02d690680b484630cb4229411982320132024c303009107162c181c480230b0c00840d982260362116c00f0491085e1db83b3075a2d8a072c8fd01ca2a9a0b7c01702dd085623c801e84270a44ba28b4084231b4c33942018a7e3fd42a341f1862a003c18d41e58a92007a0edc0b30041073e429850b0a123c020e1cefb10a6143482d4087810e007a0d8d063036207c20aec57902b906c6831868b0d1a41e2063c06d018d00fe01f8f4c816f02dc256801e830b1a347a44165812e482a0a8c3a32cc1037e0008020815f037c05981e7035602bc0a8817d048a13a4a5f87772206554410187c909a5054605981e72b721e143bc80fd821e5582057c0b3009a070c05980df03ce02bc122817c815f02cc05740df816630f42684015803e021c14780b303ce06ac0898155002a358497d8d4c802b005470996cd2569035632e811104225dba067d29f08a5022e045801e814706140d8850080b31ab4b0f403b895600ea023d70706c100ee0b2801e806f129c02c801e804300ec2b180210d8a5a6c44e8747007646242b1402182a203f406a8037065a0084202948706d20864023858b121200ec2b181db08d5011e06a80370042101419683691bae0b640f28047081a31cc0518d0304a214f4272817b0856463201dc03708120354067936d01be04e4186803b009a0094336925302f651a206fc0370812008406a8405084a033c235872f01bd00ee16c80210302141406a8037080a080466e87850f161b5c88588a90e96504c362803b009a10c445b403b81aa5064221858b0b5e11aa01bc593004200ec0678037009a1cbc879846a806f035406782c3004210140f08727087e109416c82f907a60f5c0bf83af047e3c2401b90268077008406a9001007503f6010900101ab0354010856301fa0b6412684de8393225c0ac87cb068d062600f80ab0f6d035601081890802508c77b80290e4e03544c8804c83771ec43bc8e5c81e3508c382802880a30c4c1a2821b24fe0b0cad682131f9100fe7a4868b1ea1007e00f8217007e07242e184f6807f00fc3949005007f014401f80f1091a007c10a87850376070446f91b5039d06ee028803f01e2123400f8217054a0fcc0aa93cd29c61ddc3be877b0c921ed43e581bb015a00a40ad82ab07160baa0ddc01f042e0fcc078848d053e10c40e78321045a08640dd421581e2123400f82170ef208549e682a4842b014401f801f042e0ff40e083110b1a109a028c727007f00fc0e780f1091a007c4058216807f007c10b805105560134156803f02520a8a028c01f00a1075e1a1948481e303c4802801f042e085415581d701e252fc3be87b501960bb41fb80ad05d61124014421583ae03c405690cd00521cbc02640f18e4e03c2104cf47005d03c6394804d003e085c0eb91431122194407881cf042a19b4aad80291e89075e09c829e81e31ca409c829f003e085c393804d228619444488899113e1ed4a0c82a3005200fc8de8021054a032c8ad82ea803f03c400f9445055602cc176840121e60a7c0eb804d2d7600a4178821b05d5075e00f857d268e05348aa80bf01e243cc14f944505da100439394431dee0a8c17581cf074e0c8415b40f18e6e007e0e484f701e215f4a5a8c1b140205340028bf30d9e336c00f8ae281e3072427b81e10412072427b80f10b3629dc06c8ae303ae199c10e8551183508760c0925283af15cc27185370b0215f40f0859d099a111c28e80f5004a080c0c0842881e3072427b80f117621c9460f8c7707f25c0a0e4c93303ae104415580b3043a03640e4848c843b075c1558051816601420ebc21d046208e40e781d7042e027e04f91888473087411896ef0a5e274410b837b053e003c09082eb0fd60eac8ec4231854a0254175421d891a08c410e82ea84630fbc11885f7082d08c624683b705d508761db83ef12b224cc2974147875e2fb203dd195073e0e6c03d8147034106160c283b7076a13420c2c38107660f0a087c10f0922057c26b410f82b2055c1a240d3843a08c405983ef29ca1514089810f09d2462487887e9068a440c06995510049043e2068303050a043cba581850689087610e823187660fa4089890512b21fa44b48024843b02ccb25817c842f08745a182172dde073a10bc21716760d743948231152e085c59d88e11ed62ca41da8b0084630d742ae953f06b908762e4835c842f24cc1ae41cf839e301c39b8540839f24cc2a041a7826a3fe401041898312008209cd0f30002008411890f3047204e400081cf08160a1410b81a707fe5bbc12296c7004a0e9c190915d0ab20ce42c18c5c834f5c842a34139a1e6073c09c90f30002008410e81a6848b5c841a24239800243cc01083ff284608c6186804d043f5aec0144217a1e60c4c0008021034e085c10ed6bb01bd085eb9083be839f43cc00081c1816600820d3d0f3034e000401041a7a7c6171a0a8d0f3004103b6014919a81c35c448a2882e81630384217405f843e1b2c329871a804302c418c805f0b16033c2b180ed004211ac90680b506f600941d185928043158c201815100421cb465e81cf034d008601081a78b260eac17c41519ed65b3c36040ed8ac60fec26f80ed21da476465387e9006605440f540ed89be03b42b140cf8b1600a420591bd0842)))) (q (q (ReplayFast.packedGroup 6 0x39fcaeb833f0eee558202dc093015601f41fa8029016e0d3407d83f503ae39fc10180c901860c9419187850f121ec43de818b05320b34326824080a301f400a809306760c34183831100225c8c18680290126005403e80ab07ea0cec18387270196016c15180b700a1032e12a87c12f0d016e46b8458802300a40088025067615f49a3816100b6065c20081fb1102156419e80fb2dc601c47368f2304c639aa055c029061a0eec13f807d01260fd419d8307062203ec39380ab08023bdc2e986cf0fb61ebc3e3829706aa02fc065814d213e0c4a055c3bb0626032c63a922080fb1c9c014830d01f601f41dd827f0156102477b871d07920c4caeb8e62815700a4186809300fa0eec19d85d32ece1e14adc407d8432024c014830d060e02ac204807d054656b4ad340ab861a024c10d80292b721e143bc871d2e2200f200ac0150afa4d1c18680150802024c19d857d03f600a4183831101d60f8407d80ab0c6e11543d08ce0815700a400a80eb01f60f84049830d0b42086c200833b0afa07ec18383110156021c3d08d5481d70c3400a840101260cec2be81fb062211540798727010e109420480eb0752362a079c31101260cec18387a1029a00a4b72809306220ed41d4838d0d9e336c3a6802481d70cec1c68167076a062200ac09307ea00a418680eb06260eec1f0827f019652fc3bb877b276220a41c680150d9e5db43a683c481d703ac049833b04360c342d0868500a503ae04983f5067600a418683112e463c8c0758d852d265c340878e8e816f032c05b40eb823603ac18980b7077503ae04285a1092202dea42960f297d021e044808707c1024e18881db016e00a418383110786135c04280af068a03ecadc87890ec6024a05bc311016e00a400880252ee6455c06d86290eba0584013858308ba13240358880816f00a4186831103820d1472384e88127047405f909f08aa1e846a9407783ca022c3484063831e462202fc6111f89008e0ca804d0622008c031850100be1e04111956306c1017e0ad8005001e0654026831103be227438c864900c622ac011845700be56a4280836102ae5d443bb91030edd017e0ca804d0622008c031850106c2055c00781df1156056c184805f08ae09fc1c080bf024e04ac0f4877d0f6a0a5c10c8967232a06a2031c00f032a013418881df004610643f587790fd2130432482230f1a56a405f95370105017e1df82c10b0e0edc48881b48047003c0ca804d0622077c184815b2002008c16982c10b123fd42608419029a1fac3bc81a5052648ba011c15b032a01341848311001e024c0a680232002077c20c87e90fd61de4ab0803d04fe1b9408b82008047024c0ca804d06220e04075805f0a3e056c0b18309001e5a740c98441126a08ac082812f24de328401186790d3e018c137405f832a013418880eb0a7e003c0ef845704fe0e0402f815b20020d8427e8093029a139405b815b032a0134188800f03be0534800836100ee02fc84493b281d7003c0ca804d0622077c22b827f0702017c0ad900106c213f4049814d02a2147c27280b700ee02fc095828103aa07a40ee86490eee14dc44f84ff0e4210ec333893d096d01de272815b02d605340ca804d047609d427f843b09761a6403b40b7904a20ac44f88110f021c8438f81e90ce219bc36c80c50705024e0ad800f032a0134188830901d6024c05b90012cc203cc1b0851f09ca045c3bb8825112254dcab09525262202fc27d84f90c9212ec94f823481e7003c0ad8195009a0c440ef80eb0612024c05b818f083102de13f900103be151c0d2853e812703ac13f800f032a0134188815b044e065402683110702056c800836106e6003c0ef830901e606ec4518093253e043437880b6821b1a8c61584ba816f02dc2ac93b30a3d024e007830902b603cc3fe836d0da2083c086911701264654ad680368127367c04986a5055d0436005809d021903ce050823701e618dc94f94591b3d089e80081df054e0c4c1d595731f42557432486c50fd60db43d88219253e5ae4a4241bb8f62442c98886c506da06ec05f8226854f09fc0ef81a5898210644e586490fd61b140d281ba81d7056c800800f032a0134188803d01d60a9c22c40eb88ae077c07542a7801e0654026831108ae0eec1848373075608fcbc395731f423ab4813864909f61a9c15785f3203d0656111800f055a194401e819502260a9a157c15b001e04ac65080a1013a12ec88b836c854f194415342ad832a088c00782a9123d01de25c8eab2eaa01dc4a3423b8142141c2af8942832b003c11182a902b6065420c84c1241a272c3f58649007a1b143bc8ff5245e05340d241958052003c11182a902b6115c16083610ca202f48a188911136227c3a282ad02161c7c00d86d70cce1334265926f0a3e4ecc29f840d231a4cc40ca856d04765a2c9928374855b0d84b68850085570eec906838085530fec1fc803c854b0e0415283e0854f168c0c340838922020c18942a592b20f12151c9672756492a150d06104c6416214fd013201e092c806429d88c6136a14dc4630a990a36231844a803f120400f428b8c42007a144c483003d0a0e23f801e8113022400f427d88fa007a13dc47b003d09de243801e84eb14ec00f427388ee007a134c471003d099e237801e84c711b400f425d88d2007a125c467003d) (q (ReplayFast.packedGroup 6 0x2bc148924d09ca025429e8093001e2e7432881810e322244881882d0a2a111c00d88f703fd02be2da80958046026c2ae80950126008c05f8a95001e2ad41fb8581013e046439786511586006c0859656812b025438f88ab0e8e22943a096190179016e2bc805b2ade02bc41e40bd8136008c2a8800f0a6e15e455c84e50a26111c04f859d23ee049c085805a812b003c01180bd153e16f401e8005012a2ac205ec0bd0612026c0118551023202fc36b85bd0ca2242c206957311fe46342c08924817f026c011855b0af2280407392a6817b024c04f81f0815f10b400584610b39027e0118581200a1a9434f956f024e133204dd53f0045023e20691290cae48aa02cd27f272601649c84089a96a026a041c5650ace154497e406181264db200fc01f20a2417c13e8dc480ab1bb48c6405181ee01447b982491f05014613d82671ed900ce04f801c80130fb4011920d2eea01341c2820d06e61de488595612a6e4c4438c814d0066031414a82930d8a018478d87db045e04f435a832b0f52206400484fb05b6015482791850bda04141304047808e01440108001003a0fb4b0080fc80a302e4330801d07da10643f487eb0ef225c2023c01d03b6008c074813301ea076c0118051040500be0aa80ae803b007401e802f0002020a017c02f005a008405981b7068a030c1b0402f803a00f40168361004202cc0db965505a60a141a2802f081a148c1898eb50762106c24892f11b06011cb1587e901ea1b5c333817b0a1a1444a3684231ebe3d6c1299324805f00b401080b3036e0d1400e803d06c259541698285081a0c4c1d8841b25e2011c3f487ef01ea199c15f946d0f4e05d4044823d009a0a2c13c401d817e0d140ed80830046007408589f9011e151c9e980bf068a0cb4ac38133034e02f435e82811e8e5cc423092ea803b02fc1a2808f0a8e020c011828f02ca03b400e8105005d03b649a80ed03220a0435e813681db0cb44be83c70b29020e0168082817f00b4bc18360811f023c0108023005a0d841b983eb017e5394248855901da3d1c08382d306265aacafa40ed868a00b44918360817f148c0c6808f0042008c016836107d6539437093b30922229445487410f1656dc27280f50a2e27e413a408f805a0d840598923068900b605f8021011e0b4c0169441068900b605f8021011e0b4c20580ed055200f4011802d0a8e137407d408f817e00840118f57011e0d14076803d005a151c393979b0099023e05f802100460ff421083d107fa03b401e827f017e00841548023005a151cb7786e50a46023cb20804d0e4e02c60e280b081db04e4248802d025e03b49f185af009a361c16940ed805a04e4248834501da0b4c1898547025e46d49fd869681db00b42a380bf004204e4248812f08160d141d48321004646d43c387d1071208f4b6340bf805a151c0598345064202fc161840b005203b409c828509220ea43e6893081db00f407680b3068a0fc405f82c30052102c016854701f701343289691112220ba076c0bf058603b205fc02d0a8e0b4c0598345064202fc026801507ea03ec09c8287007903ee16980fb022612440978ecf2a3a395205fd6bb05a500b601680bf05a600a408181c1068a0c4c1da8f44817f055c02696bb0042008c0ad8161007a055c05f416187fe00840119422817f09fc026865109cd00b60168490811f19443d7889111ea575438a402d82ae013409c803d0ca20c4c0478021017e00b418b40bf82ae013409c803d0ca20c4c04781c1068a086c36780be811f04e401e802302064db404797790689056e9b6834482af00548cd4151843614a20a3c12f02ae05fc09781ab021e538c32884590046192407485a902264cb4094854a825f05fc2a3411d815e0d12087c10f09225d1426b410f837e1514405834481ef3dfc7b7825d1f1d02fe78d939d24fe4df4a4b8dc904e241ca001c7370952000cb7784a28007000c21881190e6e0ffc3999423043e0082001c7370b4202fc04980030206161c397919b0099000e39b80bf288a024c2e581a30006082c02687271e0503c607b8020817f1cdc01085a101e215f405f80118022466a05fc7370b42046405f83f90ca21c6439788910b0e00a444f871f0dae000c99880f881e31cdc01080f10e4e03da078c737092200842e3801101e20e3c723858681e31cdc01085c70952158413a80f10b0e13840b9810f1d3503c60108e47092102fe08c8737017e024ca22811d03464db424885a10206135c2c38e3707c102fe39b8119034604bc248857d21e610048aa85a1017e0fe432880f0825f00840f3812f2b221682097c02109225aec090d7210b0d04761ff80932846068a08dc579022e470208cc04d023224cc57441198236104408c411ba00a013208bc4b9267e478c09b410d878e4a9207cc3e109ae168425f977881e7034c1c040eb81ca03ac5b783a916c903ae9228146819302b407c90fa818718142a340b780ea009200fc01f04ee08546df401f9b86007c82740aba3da0a72049c737004501f638085a480b75d0425e405182421e1200ac311002a233c0104015919e0046014805104fe024c07d8011061a00f41018edd0f0900461868311060e024c03e80110029014603e801501260c34183831100220c34049833b00a25c8c204807d07ea00a478e805b007a03ec3938ef70792) (ReplayFast.packedGroup 6 0xf400880210092007402395c30012004a024c01100420784071857d038a16cc02e40298e5a00a201ec03d002201240104083800a3d1202ec58301a900f600880210002001402e8083009a1cb404280a1010e0a2c82690770b764e4ca4c803c810b0044041872d009a01740108001000a02148ae8dcb20ce4174b4e808b04d25434328855f094a12d483e408b88b25bbc29c40858022020c396805d004200141ac80868107020c008802100ba0014427969d010a3c6c04380bf04d623ca043c38d2dde0f12042c0110042213cb4e80010106001494f8237003e07bc00e80852efa0e341c0837b07750216008802103364a7c00286330e061bec38095c9085e57ac2b384b881070044010884f012e028404e805d000207bc0328083101e021402c8ca1253e5e9c0e981d101ae08aca97814a810b0db4af881630aae24d2041c01d00220084427969d03be001404185a70c5e01dc324939123a602eca92408388c239f490d8125281d01760088021000a020c02e926f020a021435e8f470b763d12042c011004215641ad84390b06001400f80410022008400280d900ee12c406a405d8106004401082e3000215640c981ef003a10e42c1800500ba130c042801f026200d40454085898615640088021000a021c93f85bb1e36021409f82250275021e0028208810b41048218239208901762ac8583000a13248ef81050162071434d803b013a0494314805d0a59020e2ac872d00220084002906d20ce0214041826320b9021668a810501b9020e002906d20ce08e4ad580f2807b02840028f1b23a6010499e803d03a61db201ec03d04be0a7a029c01101bd012600285b11e89010699c802f800a01140694029802200840028f568027014c2d040118052004400940298026044c024401581ea0fcc19092170dc24ecc9ff88a3047a0b1488582f322861622009c0b900520cec00a804d005e010400e80130afa5084448889f2832161c20588e701f1010600a80b9009a044c0f380f12d7604842d0402f808200bc05c80150226007405b80fb0ab2220430c824f067a029a017c11300520cec05c802f003a0106ba28028805f100407b402d90c2020a014c0b30052134400a84d7027213a40269591005a10040098041284622442a2955b1e8900a62e384110e59005605c8015035600a401780b3009a087c90a40298172004c45f4015817202cc0d5810f009a5aec01480b303561e440e34013810e0054042811300261362043c0150ab6518c00a4085802a044c0914015a1e60052009c7370226004c05b8003010a00940ed85b50785004e00985550e6e004c2ac808680271cdc07e80131a2a021a009c10722ae036c3ae84010fea004c07e873719fe021a083c0fd08021fd43ae87370226076c0b440fda2ae036c20087f50102090a07dc583016e000a07bd1570eba1fd406d8143243e009c0cb80b6815702ac14640198af216040c9854f003208aa079d067042a4152041c0f30332020c2a940f38d4203cc07b9661081a544207bc0f707b20ccca8486bc81e703cc204842107925442079c6a1000a03ca07bc021009202e2079ccc30ab21174a3d9544802b001401480150f39036606c80f31a5e091c62540f384ee08e462940d981ee313a069c04b026d02ee1c09651071902d60bd9617071203d4b1e407580ea0854141906080eb413c11c90528093076c0108075004a012400e80fb09a20474b2584d702fa43c42ac84e913963fd41819666809302d4268802101b214040ac816d0d9e01240fb8e9f03ea101c158813f1d1d012605a84d10d9e0fd401080d90a02056405180490a7e46d41908352809302d405d82c100420364bb284d10d9e14040798455010a36649b98d85027e101c181828500924cda05dc021016a060c26840b5804203640694075816a01d405d802101a75e0c06984d6817713442da8500816b007405a84d109ca057cb88877b02da20a436780e10a06192405d40b5804203ecb2580b5008e13a207dd745003903ae1f084d70436168205fcdad1e36097c6de409f839e070a04dd5c9026d025610b80ea805f00bc00e4093800a3d3a045c4b312e501de35581b10099016e82a905d049641b201ed03d207e092c821402382160432007c0e702360016011805b017e024c002800f17660fe404f8c230ca21cbc00d8bdb0cce042c9304005807a001404f807701160a4405f805b012a1fec2f8408b849a025203bc095013614dc05f805b001e008c5d08159076624143f6877503962d542ad808a807b01dc01e8c3d012900f604f807700b602fc007803d241a2d2a03bc05b017e024c59e809f00b6003c05f809317660254643877722060fdc04d80230ab646d460481f1081a2dec03b83b5220a2fd205fc023017e351a07bcd2b048a34e2076cd8d04f63652062cd6d04ce35a2061c0c5018609f413d8dd2818b42146e882892119030e6e68245210d02fe2a88022817b3c4413e8f0c80b7027c02d40af817a380202dc0af0a0a02fc02d8023000a15e404a81ab001e4014a9f84b729ae45dc38186ff1cf204ac0628036817f008c05780050af2141404a81ab017e030c802953f29ae1bfc9b380c58b6e4c7a061c50500b7008c2bc800f24c2049c085805a817f02fc04a8181133902fe2ce802280b7535c02d40af812a164405740bd84d24312057c00f0126))) (q (q (ReplayFast.packedGroup 6 0x4e00e802d00261682016c01107f6002402680210ca21cbc00d85d90b0d004e00883fb001200f402680210026192400d86670cda4f5c2c3401380220084074803d000a07e40ce400d805a004c306800900220084002804700ae102408191992bf226d402e816f001a1834afc903701de016c001405d82e21bdc76f4057808e004c0088021000a4eacae2840b00ae26ec03190fb00b9018e0048011004200142ed96f30cc90176009860d04b6002c02b931d00f252640168009009a0044010800502de07640a4805b028e3b8a02dc70302f1015e009860d04b6002c9d58047002200842d780e905c100b60088021005a042c0168fc3002500b6009860d00220084002802d0bd204d2016c02d0087004401081030012016a016c0130c1a00b43818038805b004401080850079008e22c818d0a71004e00980571a6a011c0088021000a43ec1e88023080602b437e836b0dee1c0c9b6813900ce010c04c916b0a6200b2021c04700220084002801300ae34d405686f70e06002487d840b26da008c09c8067008602a48ce9263044a117c016405b800a504202bc04700ae008c008816080af015c011803d07fe004c0088021000a067407485d480af00f40088021000a032201dc0110042001402e83c4805b004401080050ff2027c2d6402780121cb2011c013272600440108005008e00ec01188011e36009c38186fd2086412401680c900aa059c3fc81cd09f23aba02ac40921fa508a016c0110042001467d8cf900264e4c78d801d0102002402a8103261a0e7c247817b03b203ac692802c80ab004c004804d0022008400280551df21fe40a384a280ab01b48b5836d021d009e0088021000a008c826401f877e007c4e940238076011c00993930012004401080051e36009c2ed842d2a16199431c864509325234011901d2102419c82e85ff00d202aa011c0130942127c0088021003a001437e805504be008a02ad00d202613d480c402780264e4c0088021000a3c6c023800900aa009c12f901d0dfa40641a4812d07fa56fc210405580264e4c0088021000a3c6c01d801d0012013483e90170dfa1bdc12f907b1f620eec2eb86b30c060df41fd801b0e5e19a441f4049802251140104047801200a201dc01300220084071857d0022008407380090bb610b431c849f097100b6004804d1b0e05f2011c009009a00441f18129077d007e0088021000a1f62009c01f002200840028013056a04da009c01f0026008c4c683808047004c0088021000a02b401183ff02720674399944507c20f4437e801d06d2011a011c01f0c92004c1dd801100120134010800507f2104c1df802328d5007e009801f0022008404980278022002402680210ca208b41dd401f8022008400284c500220084002809a8027004401080051e663d141328d88801300440108005001213140048011004220740ab803d0012004401080050122004c00f80a1013200b4004832d2cb6004401080c1004e00ec103880f0dce245201dc63700120cb4b2d84030022008400280770cb204541cf8fbf2452539c046402d8022008400f8099005a002420190371fe23a4407a8057003a1dac24d401f802600240088021000a0244196965b0002002406380a900de0e7c37586e70441004eb208009065a596c44a400982ae00b40088021000a002401e806300265904024801f232a015467e803b206e184c0e280768077253401d855504ce09a46e34055800a18bc7e190370269007e19692b323a6015431b83c71c9201f40678d71003d01263769661065a0194959808300aa5df41e393910086498c2aa82108027018c0048157005a00f40088021000a016c94f806501065df4bd3804300ee1ac433380750142004c0244075aefa01d41de86f901fd020e94f832d0c6e4e4c00f807d0df60f1c8c64065a53e46540328037263a002c8c84065a8de4e4202dc063001200b400880210d0a001478d806504da09ac041919500b6371c67e9059206e5b0430990750d5e0b6c40c881f23aa20cc3008eff272a0db475886ff20d206f415085090535016e016808300220084002805b1f8604d2041c0110042001478d806500c6097c13591d300b636b2031c157005a00f4031838080b7055c0168009007a0cb431b862f267a40dc04180870e021bd4293805b078e08c202dc0110042001402d408786da4e541ca40838dee1bf491640658022020c010400982ae00b40088021007a01940ab81df010e004401080050146022c004809d1e3603ac4ac805c813b00440cd80208117021c0ab802d00220084002845702a21342004c1570022021c010800500125c8c080408782ae0e040ef808b07c20024043408b805a055c008803d00420196b3081ef00c9021e0ab80a30549021600280ac80bb14e4bbc84d2805b00b400882e30041011e1c687d7078500b60088021005a00141b18258805b0044010884f008e00b4008802102ee011e02e804704a2094c2068649010a475c362819f02220cd40f6883a810b22440088021000a5c7202ec0110042040c2068649010a017422b40858022008408180052cd617bc019405d851e0fe402e8719065a5aa202ec3810a02115c268882f0d9e0722023c01112360082019c01d01c21342009c6850e42227c02e8033008e5dd4009405d8022038c01040498a02087428f40098d0a) (ReplayFast.packedGroup 6 0x11142d5800d1a0a005c879802300c200447f68053057a04643708651156500360038023111613bc94b400980120002003c04b009e3b92000c01d000200e40128013001600fc38186f9006600ac00385111efe3e0c1228d8f008a3c3c02140079daa3b6c1338ed68003007c00680050026007c017940b222e4d9c1168021008200d4001800b005a0074018803b0032001c0d8800112a64a5c714836d0079001e9138007008500f6148811f2ec2084a001c00303c60f541ed8039003a01540d08079007a0e6a02ac3d507b60e7401ec6f91979002e0098039003a44a400583db07aa53e41cc8002801700e4009803d0016502c01a805c807b00e4009801f08c24c7c2d985a7007a01fc409400380264d9c00e8ceb079a0f6c1b3802d0006325a026c3330d7e0132016c02d007d014e02980551a4206b40dc82691e09015602980551a4206bc6c082671af900ce01c803280a7016c02c8ebf04d23b0a019c03500a6017c0288063003e00cc021807300c1018e00e86b9008d018602584452a2a16ac068405380a20184029405980b601641228ebc80c34da492f9207007a146c00f88128037006c86c8e0704d2432a028c063000a014401b8521259e3f1492f912924ce169c28d82f700c2007403d83d70099018602880370a420182028c1d1018e14840284063a3fa00dc29092cf24be44a4933851b006a0132030c01d0345015e02b80bd0512091478540559ba2373c1338dd2804300bc22240078212001a00ac021002a09a47c84015802a01546f68df904c602bc3818e0a80ab005402a8ded1bf2099c702405580aa091413490c880ab435c13990bc80433e1400acd97002a09f47c84015995e01840318065002a0154025806726720082033c055003e147402e40659a86346c2ef82288043008486b406380c2378c70285df1e560052030c0611bc6018c70082391bf1018e031851918aa32bc026406398aa32bc02e40619eea091c12290d3048a32bc69980610a320132030ccaf1a66017600a804d009611142d585a706e213ba02dc0c51ad5006e00d8df1048a42fa02cc27304ce35aa02bcd7f1af609ec6c040018112000202ac8a10001014e2ce8000809b081400040498b860002023c83d0001010e8fb8000807f4014000403da4c2000201dc58f000100e62a880008067160400040318e4a0002016c7290001008e2bd8000803f15e4000401d8aba000200cc119003a001401f8019003a001400f402184ee437a00fcf4f030a3d3200cc0010af2001400c933f097204dc0008581008a14cc8fb8109283a057424e801e8033000425a8023005a00840388019003d00b600e84b5000a00b2011c01d096a00a40028023005b4a2401b4029aa7e0002013c01f00e2008200fc0012a7e007c8bb8021024a009a003c001006a16042bc80050216001c1dc4027a63e4982007c00f0001008e24b8021800215e425c812523ed007e0008579000a17148fb8125022d00760008581283a1c0c2cc401b84ce09cc6fd4015aade0002009c55b000100460a28576801b493c0004009a8b60002001c09501c900060018047001200040d5801100425114399810e8013002401480110042511400e800301d20004004804d000a0674099936d07a203d40a380030806581c0fe4003801a002402680110042001400186490362199c00980e3008600040a39252800700440108013021600140998011004200140098003008646f401e4003802200840738013000600040d58011004200cc081810e8027011c00980150036012400e401b87f200240268651000200448a1966529c62244066814f03d50056004804d0026004401080050ca219b47a797411ea1004e001845700220084a2285890b460044004804d030e0072001c411008d00060068009009a0044010800500060004396908120ee1a2c83340018002004c00889890041004e3338013000614041f78009009a1684328801a8027000400881ef0041000e02480018002000c009802700a60034004804d0022008400282ab209a41dc14582710142372a009c01d002200841a8801100420014a1183e70792018409c81030812002402680130b12450c32888910036440c44f86670e3e4e8401886d701ea201402a40138012013439794191146442c0a940038002002402680110042011c20481030b0e1cbc0ce85a08003004c00080030079000600e80110042000401e813908165104a3583cb003e00540068011004200141c684590a8a26a41199778802b00240268011004200149d988a31152442c3c59143004613a400a95b6803f00340088021000a00ec1e28233135100060088021000200f401c800d0022008400280ad003e26a48e9977d07fa43ec050809700b20f4495587c4803f095cad694590196169c0ee83fd21f61bfc2b44013801a002402680110042001401e80130ab204e4016801f2d5600e48e9977d01425e9c145906e8073002402683bb0e5e0efa00fc01d005a00440108009007a04e42ac800d000a510421e801f135207cc2168038803f0b0c0088021003e00e40858140805b002401e80110042001409c85250ab20034026865108b200b4205944128d604b41e58321077610f41d391d30ab208f48ae80390c2e02d4b2e402d807a04e422c85590b125aac09c800d001201340088021000a0eec11f828b2029)) (q (ReplayFast.packedGroup 3 0xb401c8005004a00dc894800903c200d40058a0d154e0634b258aa515420e7c026808e801300740098001000e030c01c803722520022005c005002600e40008007006e44a4061802d0faa5df46cf8031125a0c72004d6e100922a2a002c013007200040038037225200b400e80052efa01440048019154e00c435886af07de192449540098006015a003c00700e201ac0214007803a00040098039000e009c6ad4007803e000425c4003818606cc0768d908003000400780130002001c22285ab281600d40018039003a009400480310df200ec0068017014a0054023800b0026001c99c801b222e007401c8003006a) (ReplayFast.packedGroup 0 0xa40008703007d00060008013000e00cc02b80030002001c0098057003a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42196 : (runProg 6 (evenMask 217) (s42196,get4 s42196 0) p42196).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1.H3 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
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
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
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
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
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
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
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
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3911 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4129 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4133 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4429 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [42, 47] [16] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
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
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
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
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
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
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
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
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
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
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h15 h16 h24 h42 h62 h63 h64 h80 h84 h92 h102 h103 h104 h106 h124 h126
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u29 := Z1466
  have u93 := Z1467
  have u31 := (R u63 (R u29 (R u15 Z1569 15) 29) 63)
  have u38 := (R u102 Z1924 102)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u46 := (R u62 (R u45 (R u42 Z2335 42) 45) 62)
  have u47 := (R u63 (R u45 (R u15 Z2398 15) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u127 := (R u63 Z3211 63)
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have u101 := (R u109 (R u103 (R u102 Z1899 102) 103) 109)
  have good : Claims4 f s42196 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3642,Z7555,(R u1 Z3 1)⟩,⟨(R (R (R (R u15 (R Z747 u13 13) 15) u16 16) u31 31) u47 47),Z4680,(R (R (R (R u15 (R Z747 u13 13) 15) u16 16) u31 31) u47 47),(R (R (R (R u15 (R Z747 u13 13) 15) u16 16) u31 31) u47 47)⟩,⟨(R u93 Z1529 93),Z5638,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2589 49),Z6864,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z141,Z3832,(R (R Z7684 u24 24) u64 64),Z141⟩,⟨(R u29 Z1051 29),Z4863,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1833,(R (R Z6236 u16 16) u80 80),Z1833,Z1833⟩,⟨(R u103 Z2832 103),(R Z7136 u64 64),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R Z323 u39 39),Z4098,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1230,(R Z5078 u84 84),Z1230,Z1230⟩,⟨(R (R u42 Z2159 42) u46 46),(R Z6496 u92 92),(R (R u42 Z2159 42) u46 46),(R (R u42 Z2159 42) u46 46)⟩,⟨(R u124 Z3092 124),(R Z7341 u24 24),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R u15 Z519 15),Z4370,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1374,(R Z5376 u84 84),Z1374,Z1374⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6773,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3458,(R (R Z7454 u16 16) u80 80),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3694,(R Z7581 u92 92),(R u65 Z30 65)⟩,⟨Z900,(R Z4752 u84 84),Z900,Z900⟩,⟨(R (R Z1653 u80 80) u92 92),Z5738,(R (R Z1653 u80 80) u92 92),(R (R Z1653 u80 80) u92 92)⟩,⟨Z2647,(R (R (R Z6934 u16 16) u24 24) u80 80),Z2647,Z2647⟩⟩,⟨⟨Z185,Z3881,(R Z7733 u104 104),Z185⟩,⟨Z1122,(R Z4938 u84 84),Z1122,Z1122⟩,⟨Z1864,(R (R Z6316 u16 16) u80 80),Z1864,Z1864⟩,⟨Z2877,(R (R Z7200 u16 16) u80 80),Z2877,Z2877⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z4137,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R u29 Z1255 29),Z5110,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2224,(R Z6572 u104 104),Z2224,Z2224⟩,⟨(R (R u63 (R (R (R Z3235 u31 31) u47 47) u61 61) 63) u64 64),(R (R Z7402 u16 16) u80 80),(R (R u63 (R (R (R Z3235 u31 31) u47 47) u61 61) 63) u64 64),(R (R u63 (R (R (R Z3235 u31 31) u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z560 u79 79),Z4426,(R Z560 u79 79),(R Z560 u79 79)⟩,⟨(R Z1411 u92 92),Z5437,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u49 Z2492 49),(R Z6795 u92 92),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3505,(R (R Z7471 u16 16) u80 80),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3756,(R (R (R Z7635 u24 24) u92 92) u104 104),(R u65 Z63 65)⟩,⟨Z942,(R Z4793 u84 84),Z942,Z942⟩,⟨(R u102 Z1751 102),(R Z5986 u92 92),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u49 Z2693 49),(R Z7000 u64 64),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z249,Z3994,(R (R Z7775 u64 64) u104 104),Z249⟩,⟨Z1147,Z4967,Z1147,Z1147⟩,⟨(R u103 Z2021 103),Z6350,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u113 Z2939 113),(R Z7265 u104 104),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z429 u13 13),Z4173,(R Z429 u13 13),(R Z429 u13 13)⟩,⟨Z1311,Z5144,Z1311,Z1311⟩,⟨Z2249,Z6648,Z2249,Z2249⟩,⟨Z3333,(R (R Z7421 u16 16) u80 80),Z3333,Z3333⟩⟩,⟨⟨(R Z586 u16 16),Z4471,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u29 Z1470 29),Z5495,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u113 Z2519 113),(R Z6820 u24 24),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3553,Z7491,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3797,(R (R Z7661 u24 24) u104 104),(R u1 Z100 1)⟩,⟨Z992,Z4821,Z992,Z992⟩,⟨Z1815,(R (R Z6044 u16 16) u80 80),Z1815,Z1815⟩,⟨(R u102 Z2776 102),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u102 Z2776 102),(R u102 Z2776 102)⟩⟩,⟨⟨Z285,Z4050,(R Z7822 u64 64),Z285⟩,⟨Z1182,Z4998,Z1182,Z1182⟩,⟨(R Z2056 u38 38),(R Z6406 u92 92),(R Z2056 u38 38),(R Z2056 u38 38)⟩,⟨(R u63 Z3018 63),(R (R Z7305 u16 16) u80 80),(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨Z486,Z4316,Z486,Z486⟩,⟨Z1351,(R Z5335 u84 84),Z1351,Z1351⟩,⟨(R Z2290 u106 106),(R (R Z6749 u16 16) u80 80),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3393,(R (R (R Z7438 u16 16) u80 80) u92 92),Z3393,Z3393⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4536,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1497 93),Z5545,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2552 113),Z6842,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3594,(R (R Z7521 u64 64) u92 92),Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3649,(R Z7565 u64 64),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4696,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1580 93),Z5657,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2603 113),(R Z6873 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z160,Z3857,(R Z7694 u92 92),Z160⟩,⟨(R u93 Z1077 93),Z4894,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1837,Z6268,Z1837,Z1837⟩,⟨Z2843,(R (R Z7173 u16 16) u80 80),Z2843,Z2843⟩⟩,⟨⟨(R u103 Z333 103),Z4102,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1237,Z5089,Z1237,Z1237⟩,⟨Z2197,(R Z6516 u92 92),Z2197,Z2197⟩,⟨(R u124 (R Z3102 u92 92) 124),(R (R Z7352 u64 64) u92 92),(R u124 (R Z3102 u92 92) 124),(R u124 (R Z3102 u92 92) 124)⟩⟩,⟨⟨(R u15 Z529 15),Z4379,(R u15 Z529 15),(R u15 Z529 15)⟩,⟨(R Z1381 u31 31),(R Z5404 u84 84),(R Z1381 u31 31),(R Z1381 u31 31)⟩,⟨(R (R (R (R Z2458 u16 16) u46 46) u47 47) u64 64),(R (R (R Z6781 u16 16) u24 24) u80 80),(R (R (R (R Z2458 u16 16) u46 46) u47 47) u64 64),(R (R (R (R Z2458 u16 16) u46 46) u47 47) u64 64)⟩,⟨Z3464,(R (R Z7459 u16 16) u80 80),Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z35,Z3710,(R Z7596 u64 64),Z35⟩,⟨Z907,Z4756,Z907,Z907⟩,⟨(R (R Z1657 u80 80) u92 92),Z5775,(R (R Z1657 u80 80) u92 92),(R (R Z1657 u80 80) u92 92)⟩,⟨(R Z2652 u60 60),(R (R Z6940 u16 16) u80 80),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R Z191 u84 84),Z3885,(R Z7741 u104 104),(R Z191 u84 84)⟩,⟨Z1134,(R Z4942 u84 84),Z1134,Z1134⟩,⟨Z1868,(R (R Z6324 u16 16) u80 80),Z1868,Z1868⟩,⟨(R Z2887 u104 104),Z7209,(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨Z385,Z4145,Z385,Z385⟩,⟨(R u29 Z1267 29),Z5117,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2235,Z6596,Z2235,Z2235⟩,⟨(R u124 Z3309 124),(R (R Z7406 u16 16) u80 80),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩,⟨⟨(R Z564 u79 79),Z4432,(R Z564 u79 79),(R Z564 u79 79)⟩,⟨Z1416,Z5444,Z1416,Z1416⟩,⟨(R u113 Z2507 113),Z6803,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3521,(R (R Z7475 u16 16) u80 80),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3762,(R (R Z7640 u24 24) u92 92),(R u65 Z67 65)⟩,⟨Z958,Z4800,Z958,Z958⟩,⟨(R Z1787 u39 39),Z5996,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2734,Z7054,Z2734,Z2734⟩⟩,⟨⟨Z259,Z4010,Z7782,Z259⟩,⟨Z1164,Z4974,Z1164,Z1164⟩,⟨(R (R u103 (R Z2025 u101 101) 103) u104 104),(R Z6360 u92 92),(R (R u103 (R Z2025 u101 101) 103) u104 104),(R (R u103 (R Z2025 u101 101) 103) u104 104)⟩,⟨(R u62 Z2953 62),(R Z7286 u64 64),(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4258 u84 84),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1322,Z5178,Z1322,Z1322⟩,⟨(R u42 Z2257 42),Z6704,(R u42 Z2257 42),(R u42 Z2257 42)⟩,⟨Z3351,(R (R (R (R Z7426 u16 16) u24 24) u80 80) u104 104),Z3351,Z3351⟩⟩,⟨⟨(R Z590 u16 16),Z4495,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u93 Z1485 93),Z5511,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u49 Z2524 49),(R Z6826 u24 24),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3564,(R Z7500 u64 64),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3811,(R Z7667 u24 24),(R u1 Z104 1)⟩,⟨Z999,Z4828,Z999,Z999⟩,⟨Z1821,(R (R Z6176 u16 16) u80 80),Z1821,Z1821⟩,⟨(R u63 Z2789 63),Z7085,(R u63 Z2789 63),(R u63 Z2789 63)⟩⟩,⟨⟨(R u102 Z289 102),Z4061,(R Z7847 u64 64),(R u102 Z289 102)⟩,⟨Z1187,Z5008,Z1187,Z1187⟩,⟨(R u109 Z2121 109),Z6424,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u124 Z3033 124),(R Z7309 u92 92),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z497,Z4322,Z497,Z497⟩,⟨(R Z1355 u92 92),(R Z5346 u84 84),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u109 Z2316 109),Z6755,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3422,(R (R (R Z7442 u16 16) u80 80) u92 92),Z3422,Z3422⟩⟩,⟨⟨(R (R Z692 u13 13) u16 16),Z4568,(R (R Z692 u13 13) u16 16),(R (R Z692 u13 13) u16 16)⟩,⟨(R u29 Z1501 29),Z5573,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2556 113),Z6849,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3614,Z7527,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3663,(R (R Z7570 u24 24) u104 104),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4737,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1606,Z5667,Z1606,Z1606⟩,⟨(R u113 Z2613 113),Z6887,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z165,Z3873,(R Z7715 u92 92),Z165⟩,⟨Z1102,Z4908,Z1102,Z1102⟩,⟨Z1847,(R (R Z6300 u16 16) u80 80),Z1847,Z1847⟩,⟨(R (R Z2865 u24 24) u64 64),(R (R Z7189 u16 16) u80 80),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R Z347 u79 79),Z4106,(R Z347 u79 79),(R Z347 u79 79)⟩,⟨Z1247,Z5096,Z1247,Z1247⟩,⟨Z2209,(R (R Z6532 u64 64) u92 92),Z2209,Z2209⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7371 u104 104),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z541,Z4399,Z541,Z541⟩,⟨Z1400,Z5420,Z1400,Z1400⟩,⟨Z2473,(R (R (R Z6785 u16 16) u80 80) u104 104),Z2473,Z2473⟩,⟨Z3489,(R (R (R Z7463 u16 16) u80 80) u104 104),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3719,(R Z7617 u64 64),(R u1 Z39 1)⟩,⟨Z929,Z4763,Z929,Z929⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5964,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u124 Z2662 124),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R u1 Z195 1),Z3974,(R Z7753 u64 64),(R u1 Z195 1)⟩,⟨Z1138,Z4953,Z1138,Z1138⟩,⟨(R u102 Z1967 102),(R (R Z6332 u16 16) u80 80),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R Z2892 u104 104),(R Z7232 u24 24),(R Z2892 u104 104),(R Z2892 u104 104)⟩⟩,⟨⟨(R Z402 u104 104),Z4152,(R Z402 u104 104),(R Z402 u104 104)⟩,⟨(R u93 Z1287 93),Z5127,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2239,(R Z6608 u104 104),Z2239,Z2239⟩,⟨Z3318,(R (R (R Z7410 u16 16) u64 64) u80 80),Z3318,Z3318⟩⟩,⟨⟨Z569,Z4450,Z569,Z569⟩,⟨Z1424,Z5454,Z1424,Z1424⟩,⟨(R u113 Z2511 113),Z6809,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3528,(R (R Z7481 u16 16) u80 80),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3767,(R Z7645 u24 24),(R u65 Z71 65)⟩,⟨Z979,Z4807,Z979,Z979⟩,⟨(R u103 Z1796 103),Z6004,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u62 Z2749 62),(R (R Z7068 u16 16) u80 80),(R u62 Z2749 62),(R u62 Z2749 62)⟩⟩,⟨⟨(R Z270 u38 38),Z4027,(R Z7797 u104 104),(R Z270 u38 38)⟩,⟨(R (R Z1172 u24 24) u31 31),Z4981,(R (R Z1172 u24 24) u31 31),(R (R Z1172 u24 24) u31 31)⟩,⟨Z2047,Z6376,Z2047,Z2047⟩,⟨(R u124 Z2976 124),(R (R (R Z7296 u16 16) u80 80) u92 92),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z465,(R Z4274 u84 84),Z465,Z465⟩,⟨Z1329,(R Z5315 u84 84),Z1329,Z1329⟩,⟨(R u124 Z2274 124),Z6732,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z3372,(R (R (R Z7430 u16 16) u24 24) u80 80),Z3372,Z3372⟩⟩,⟨⟨Z600,Z4515,Z600,Z600⟩,⟨(R u93 Z1489 93),Z5521,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2528 49),(R (R Z6831 u92 92) u104 104),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3575,(R Z7509 u24 24),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3818,(R Z7674 u24 24),(R u65 Z118 65)⟩,⟨Z1009,Z4843,Z1009,Z1009⟩,⟨Z1825,(R Z6192 u92 92),Z1825,Z1825⟩,⟨(R u63 Z2805 63),Z7093,(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨(R u102 Z293 102),Z4069,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1194,Z5042,Z1194,Z1194⟩,⟨(R u42 Z2139 42),Z6436,(R u42 Z2139 42),(R u42 Z2139 42)⟩,⟨(R Z3051 u127 127),Z7316,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨(R Z507 u106 106),Z4346,(R Z507 u106 106),(R Z507 u106 106)⟩,⟨(R Z1359 u92 92),(R Z5353 u84 84),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u109 Z2321 109),(R Z6763 u64 64),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3432,(R (R Z7446 u16 16) u80 80),Z3432,Z3432⟩⟩,⟨⟨Z714,Z4574,Z714,Z714⟩,⟨(R u29 Z1505 29),Z5594,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2575,Z6854,Z2575,Z2575⟩,⟨Z3618,Z7532,Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3689,(R Z7575 u24 24),(R u65 Z26 65)⟩,⟨Z883,Z4741,Z883,Z883⟩,⟨(R (R (R (R Z1630 u16 16) u24 24) u31 31) u64 64),Z5698,(R (R (R (R Z1630 u16 16) u24 24) u31 31) u64 64),(R (R (R (R Z1630 u16 16) u24 24) u31 31) u64 64)⟩,⟨(R u113 Z2617 113),Z6911,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z174,Z3877,(R (R Z7726 u64 64) u92 92),Z174⟩,⟨(R Z1117 u24 24),Z4915,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1854,(R (R (R Z6308 u16 16) u80 80) u92 92),Z1854,Z1854⟩,⟨Z2870,(R (R (R Z7194 u16 16) u80 80) u104 104),Z2870,Z2870⟩⟩,⟨⟨Z360,Z4130,Z360,Z360⟩,⟨Z1251,Z5103,Z1251,Z1251⟩,⟨Z2217,Z6548,Z2217,Z2217⟩,⟨(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),(R (R Z7398 u16 16) u80 80),(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨Z548,Z4406,Z548,Z548⟩,⟨(R Z1407 u92 92),Z5427,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R (R Z2485 u80 80) u104 104),(R (R Z6790 u16 16) u80 80),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3498,(R (R (R (R Z7467 u16 16) u64 64) u80 80) u104 104),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3735,(R Z7629 u64 64),(R u1 Z43 1)⟩,⟨(R Z933 u84 84),(R Z4786 u84 84),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5974,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2677 u84 84),Z6950,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨(R u65 Z226 65),(R Z3986 u84 84),(R Z7769 u104 104),(R u65 Z226 65)⟩,⟨Z1143,Z4960,Z1143,Z1143⟩,⟨(R (R u102 (R Z1972 u101 101) 102) u104 104),(R (R Z6342 u16 16) u80 80),(R (R u102 (R Z1972 u101 101) 102) u104 104),(R (R u102 (R Z1972 u101 101) 102) u104 104)⟩,⟨(R u113 Z2921 113),Z7248,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z406,Z4169,Z406,Z406⟩,⟨Z1304,Z5134,Z1304,Z1304⟩,⟨(R u42 Z2243 42),Z6630,(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨Z3323,(R (R Z7416 u16 16) u80 80),Z3323,Z3323⟩⟩,⟨⟨Z579,Z4454,Z579,Z579⟩,⟨(R Z1435 u60 60),Z5467,(R Z1435 u60 60),(R Z1435 u60 60)⟩,⟨(R u113 Z2515 113),Z6815,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3536,(R (R Z7486 u16 16) u80 80),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3774,(R Z7654 u24 24),(R u1 Z90 1)⟩,⟨(R Z985 u84 84),Z4814,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1800,Z6024,Z1800,Z1800⟩,⟨Z2764,(R (R (R Z7074 u16 16) u80 80) u104 104),Z2764,Z2764⟩⟩,⟨⟨Z281,Z4032,(R Z7806 u104 104),Z281⟩,⟨Z1178,Z4991,Z1178,Z1178⟩,⟨(R (R Z2051 u38 38) u39 39),Z6388,(R (R Z2051 u38 38) u39 39),(R (R Z2051 u38 38) u39 39)⟩,⟨(R u63 Z3011 63),(R (R Z7300 u16 16) u80 80),(R u63 Z3011 63),(R u63 Z3011 63)⟩⟩,⟨⟨(R u42 Z475 42),(R Z4296 u84 84),(R u42 Z475 42),(R u42 Z475 42)⟩,⟨Z1341,(R Z5328 u84 84),Z1341,Z1341⟩,⟨(R u124 Z2278 124),(R Z6736 u24 24),(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3382,(R (R (R Z7434 u16 16) u80 80) u92 92),Z3382,Z3382⟩⟩,⟨⟨(R (R Z614 u80 80) u92 92),Z4531,(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨(R u93 Z1493 93),Z5532,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2532 49),(R (R Z6838 u64 64) u92 92),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3586,(R Z7516 u92 92),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3823,(R Z7678 u24 24),(R u65 Z128 65)⟩,⟨(R Z1014 u24 24),Z4853,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z1829,Z6208,Z1829,Z1829⟩,⟨(R u103 Z2819 103),(R Z7112 u24 24),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R u15 Z305 15),Z4081,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1198,(R Z5074 u84 84),Z1198,Z1198⟩,⟨(R u42 Z2152 42),(R (R Z6450 u24 24) u92 92),(R u42 Z2152 42),(R u42 Z2152 42)⟩,⟨(R u124 Z3084 124),(R (R Z7332 u24 24) u92 92),(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨(R Z511 u106 106),Z4352,(R Z511 u106 106),(R Z511 u106 106)⟩,⟨Z1364,(R Z5363 u84 84),Z1364,Z1364⟩,⟨(R u109 (R u102 Z2357 102) 109),(R Z6768 u92 92),(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,⟨Z3452,(R (R Z7450 u16 16) u80 80),Z3452,Z3452⟩⟩,⟨⟨(R Z721 u80 80),Z4676,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u62 (R u29 Z1509 29) 62),Z5604,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u49 Z2579 49),(R Z6858 u104 104),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3633,Z7546,Z3633,Z3633⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3644,(R Z7556 u64 64),(R u1 Z4 1)⟩,⟨(R (R (R (R u15 (R Z748 u13 13) 15) u16 16) u31 31) u47 47),Z4693,(R (R (R (R u15 (R Z748 u13 13) 15) u16 16) u31 31) u47 47),(R (R (R (R u15 (R Z748 u13 13) 15) u16 16) u31 31) u47 47)⟩,⟨(R u93 Z1531 93),Z5639,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2590 49),(R Z6868 u64 64),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z155,Z3852,(R Z7688 u92 92),Z155⟩,⟨Z1065,Z4864,Z1065,Z1065⟩,⟨Z1834,Z6240,Z1834,Z1834⟩,⟨(R Z2835 u127 127),(R (R Z7151 u64 64) u104 104),(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨Z329,Z4099,Z329,Z329⟩,⟨Z1231,(R Z5083 u84 84),Z1231,Z1231⟩,⟨(R (R u42 Z2161 42) u46 46),(R Z6500 u92 92),(R (R u42 Z2161 42) u46 46),(R (R u42 Z2161 42) u46 46)⟩,⟨(R u124 Z3095 124),(R (R Z7342 u24 24) u64 64),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨Z522,Z4374,Z522,Z522⟩,⟨Z1375,(R Z5377 u84 84),Z1375,Z1375⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6776,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3460,(R (R Z7455 u16 16) u80 80),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3696,(R Z7582 u92 92),(R u65 Z31 65)⟩,⟨Z901,Z4753,Z901,Z901⟩,⟨(R Z1654 u92 92),Z5739,(R Z1654 u92 92),(R Z1654 u92 92)⟩,⟨(R Z2649 u60 60),(R (R (R Z6935 u16 16) u80 80) u92 92),(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R Z188 u84 84),Z3882,Z7734,(R Z188 u84 84)⟩,⟨Z1124,(R Z4939 u84 84),Z1124,Z1124⟩,⟨(R Z1865 u104 104),(R (R (R Z6318 u16 16) u80 80) u104 104),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2879,(R (R (R Z7201 u16 16) u64 64) u80 80),Z2879,Z2879⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z4138,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R u29 Z1260 29),Z5111,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2225,Z6576,Z2225,Z2225⟩,⟨(R u63 (R (R (R Z3237 u31 31) u47 47) u61 61) 63),(R (R (R Z7403 u16 16) u80 80) u104 104),(R u63 (R (R (R Z3237 u31 31) u47 47) u61 61) 63),(R u63 (R (R (R Z3237 u31 31) u47 47) u61 61) 63)⟩⟩,⟨⟨(R Z561 u79 79),Z4427,(R Z561 u79 79),(R Z561 u79 79)⟩,⟨Z1412,Z5438,Z1412,Z1412⟩,⟨(R u49 Z2494 49),Z6799,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3506,(R (R Z7472 u16 16) u80 80),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3758,(R (R Z7636 u24 24) u92 92),(R u65 Z64 65)⟩,⟨Z943,(R Z4794 u84 84),Z943,Z943⟩,⟨(R u102 Z1757 102),(R Z5988 u92 92),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u113 Z2708 113),Z7025,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z250,Z3998,Z7776,Z250⟩,⟨Z1148,Z4968,Z1148,Z1148⟩,⟨(R u103 Z2022 103),Z6352,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2942,(R Z7266 u104 104),Z2942,Z2942⟩⟩,⟨⟨(R u65 Z434 65),Z4174,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1315,Z5151,Z1315,Z1315⟩,⟨Z2251,Z6656,Z2251,Z2251⟩,⟨Z3335,(R (R (R Z7422 u16 16) u64 64) u80 80),Z3335,Z3335⟩⟩,⟨⟨(R Z587 u16 16),Z4476,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u29 Z1477 29),Z5499,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u113 Z2521 113),(R (R Z6821 u24 24) u104 104),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3559,Z7494,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3799,(R (R Z7662 u24 24) u104 104),(R u1 Z101 1)⟩,⟨Z993,Z4822,Z993,Z993⟩,⟨Z1818,(R (R Z6110 u16 16) u80 80),Z1818,Z1818⟩,⟨(R u102 Z2779 102),Z7082,(R u102 Z2779 102),(R u102 Z2779 102)⟩⟩,⟨⟨(R u102 Z286 102),Z4052,(R Z7826 u64 64),(R u102 Z286 102)⟩,⟨Z1183,Z5002,Z1183,Z1183⟩,⟨Z2083,(R Z6408 u92 92),Z2083,Z2083⟩,⟨(R Z3023 u60 60),(R (R (R Z7306 u16 16) u64 64) u80 80),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z488,Z4317,Z488,Z488⟩,⟨Z1352,(R Z5340 u84 84),Z1352,Z1352⟩,⟨(R (R (R (R u45 (R Z2312 u13 13) 45) u46 46) u47 47) u61 61),Z6750,(R (R (R (R u45 (R Z2312 u13 13) 45) u46 46) u47 47) u61 61),(R (R (R (R u45 (R Z2312 u13 13) 45) u46 46) u47 47) u61 61)⟩,⟨Z3395,(R (R (R Z7439 u16 16) u80 80) u92 92),Z3395,Z3395⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4538,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1498 93),Z5546,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2553 113),Z6843,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3595,Z7522,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3651,(R (R Z7567 u24 24) u92 92),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4733,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1581 93),Z5658,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2604 113),(R Z6877 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z161,Z3861,(R (R Z7696 u64 64) u92 92),Z161⟩,⟨(R u93 Z1082 93),(R Z4905 u84 84),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1838,(R (R Z6294 u16 16) u80 80),Z1838,Z1838⟩,⟨Z2846,Z7174,Z2846,Z2846⟩⟩,⟨⟨(R u103 Z336 103),Z4103,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1241,Z5090,Z1241,Z1241⟩,⟨Z2198,(R Z6518 u92 92),Z2198,Z2198⟩,⟨(R u124 (R Z3103 u92 92) 124),(R Z7354 u104 104),(R u124 (R Z3103 u92 92) 124),(R u124 (R Z3103 u92 92) 124)⟩⟩,⟨⟨(R u15 Z530 15),Z4381,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R Z1382 u31 31),(R Z5408 u84 84),(R Z1382 u31 31),(R Z1382 u31 31)⟩,⟨(R (R (R (R Z2459 u16 16) u46 46) u47 47) u64 64),(R (R (R Z6782 u16 16) u80 80) u92 92),(R (R (R (R Z2459 u16 16) u46 46) u47 47) u64 64),(R (R (R (R Z2459 u16 16) u46 46) u47 47) u64 64)⟩,⟨Z3465,(R (R (R Z7460 u16 16) u64 64) u80 80),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3715,Z7602,(R u1 Z36 1)⟩,⟨Z908,Z4757,Z908,Z908⟩,⟨(R (R Z1658 u80 80) u92 92),Z5779,(R (R Z1658 u80 80) u92 92),(R (R Z1658 u80 80) u92 92)⟩,⟨(R Z2653 u60 60),(R (R Z6941 u16 16) u80 80),(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨(R Z192 u84 84),Z3886,(R Z7742 u104 104),(R Z192 u84 84)⟩,⟨Z1135,(R Z4947 u84 84),Z1135,Z1135⟩,⟨(R Z1869 u104 104),(R (R Z6326 u16 16) u80 80),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R Z2889 u104 104),Z7213,(R Z2889 u104 104),(R Z2889 u104 104)⟩⟩,⟨⟨Z391,Z4146,Z391,Z391⟩,⟨Z1278,Z5121,Z1278,Z1278⟩,⟨Z2236,(R Z6602 u104 104),Z2236,Z2236⟩,⟨Z3310,(R (R Z7407 u16 16) u80 80),Z3310,Z3310⟩⟩,⟨⟨Z565,Z4445,Z565,Z565⟩,⟨Z1418,Z5448,Z1418,Z1418⟩,⟨(R u113 Z2508 113),(R Z6805 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3524,(R (R Z7476 u16 16) u80 80),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3763,(R (R Z7641 u24 24) u92 92),(R u65 Z68 65)⟩,⟨Z959,Z4801,Z959,Z959⟩,⟨(R Z1788 u39 39),(R Z5998 u104 104),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u62 Z2736 62),(R Z7056 u24 24),(R u62 Z2736 62),(R u62 Z2736 62)⟩⟩,⟨⟨Z261,Z4012,Z7785,Z261⟩,⟨Z1167,Z4975,Z1167,Z1167⟩,⟨(R (R u103 (R Z2026 u101 101) 103) u104 104),Z6364,(R (R u103 (R Z2026 u101 101) 103) u104 104),(R (R u103 (R Z2026 u101 101) 103) u104 104)⟩,⟨(R u62 (R u42 Z2963 42) 62),(R (R Z7293 u16 16) u80 80),(R u62 (R u42 Z2963 42) 62),(R u62 (R u42 Z2963 42) 62)⟩⟩,⟨⟨Z455,(R Z4262 u84 84),Z455,Z455⟩,⟨Z1323,Z5179,Z1323,Z1323⟩,⟨Z2260,Z6714,Z2260,Z2260⟩,⟨Z3352,(R (R (R Z7427 u16 16) u24 24) u80 80),Z3352,Z3352⟩⟩,⟨⟨(R Z591 u16 16),Z4496,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u93 Z1486 93),Z5515,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u49 Z2525 49),(R (R Z6828 u24 24) u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3566,(R (R Z7501 u24 24) u92 92),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3813,(R Z7671 u24 24),(R u65 Z115 65)⟩,⟨Z1003,Z4832,Z1003,Z1003⟩,⟨Z1822,Z6180,Z1822,Z1822⟩,⟨(R u63 Z2792 63),Z7086,(R u63 Z2792 63),(R u63 Z2792 63)⟩⟩,⟨⟨Z290,Z4062,Z290,Z290⟩,⟨Z1191,Z5015,Z1191,Z1191⟩,⟨(R u109 Z2122 109),Z6426,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u124 Z3034 124),Z7310,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z499,Z4325,Z499,Z499⟩,⟨(R Z1356 u92 92),(R Z5347 u84 84),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u109 Z2317 109),(R Z6756 u104 104),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3424,(R (R (R (R Z7443 u16 16) u64 64) u80 80) u92 92),Z3424,Z3424⟩⟩,⟨⟨(R (R (R Z693 u13 13) u16 16) u46 46),Z4569,(R (R (R Z693 u13 13) u16 16) u46 46),(R (R (R Z693 u13 13) u16 16) u46 46)⟩,⟨(R u29 Z1502 29),Z5577,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2557 113),Z6850,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3615,Z7528,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3665,(R Z7571 u24 24),(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4738,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R (R Z1627 u16 16) u24 24) u31 31),Z5668,(R (R (R Z1627 u16 16) u24 24) u31 31),(R (R (R Z1627 u16 16) u24 24) u31 31)⟩,⟨(R u113 Z2614 113),(R (R Z6902 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z166,Z3874,(R (R Z7717 u64 64) u92 92),Z166⟩,⟨Z1105,Z4909,Z1105,Z1105⟩,⟨Z1848,(R (R (R Z6302 u16 16) u24 24) u80 80),Z1848,Z1848⟩,⟨(R (R Z2866 u24 24) u64 64),(R (R (R Z7190 u16 16) u24 24) u80 80),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨Z353,(R Z4126 u84 84),Z353,Z353⟩,⟨(R Z1248 u84 84),Z5097,(R Z1248 u84 84),(R Z1248 u84 84)⟩,⟨(R Z2210 u47 47),Z6536,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64),(R (R Z7376 u64 64) u104 104),(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨Z542,Z4402,Z542,Z542⟩,⟨Z1401,Z5421,Z1401,Z1401⟩,⟨(R Z2482 u104 104),(R (R Z6786 u16 16) u80 80),(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3491,(R (R (R Z7464 u16 16) u80 80) u104 104),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3722,Z7618,(R u1 Z40 1)⟩,⟨(R Z930 u84 84),Z4764,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5966,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u124 Z2665 124),Z6946,(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨(R u1 Z200 1),Z3976,(R Z7762 u64 64),(R u1 Z200 1)⟩,⟨Z1139,Z4954,Z1139,Z1139⟩,⟨(R u102 Z1968 102),(R (R Z6334 u16 16) u80 80),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u49 Z2895 49),(R (R Z7237 u24 24) u64 64),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R (R Z403 u80 80) u104 104),Z4166,(R (R Z403 u80 80) u104 104),(R (R Z403 u80 80) u104 104)⟩,⟨(R u93 Z1292 93),Z5128,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2240,(R Z6612 u104 104),Z2240,Z2240⟩,⟨Z3319,(R (R (R Z7411 u16 16) u24 24) u80 80),Z3319,Z3319⟩⟩,⟨⟨Z573,Z4451,Z573,Z573⟩,⟨Z1425,Z5458,Z1425,Z1425⟩,⟨(R u113 Z2512 113),Z6811,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3530,(R (R (R Z7482 u16 16) u64 64) u80 80),Z3530,Z3530⟩⟩⟩,⟨⟨⟨Z87,Z3769,(R Z7646 u24 24),Z87⟩,⟨Z980,Z4808,Z980,Z980⟩,⟨(R u103 Z1797 103),Z6006,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u62 Z2752 62),(R (R Z7069 u16 16) u80 80),(R u62 Z2752 62),(R u62 Z2752 62)⟩⟩,⟨⟨Z275,Z4028,(R Z7798 u104 104),Z275⟩,⟨(R (R Z1173 u24 24) u31 31),Z4985,(R (R Z1173 u24 24) u31 31),(R (R Z1173 u24 24) u31 31)⟩,⟨Z2048,Z6378,Z2048,Z2048⟩,⟨(R u124 Z2987 124),(R (R Z7297 u16 16) u80 80),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R u42 Z466 42),(R Z4290 u84 84),(R u42 Z466 42),(R u42 Z466 42)⟩,⟨Z1330,(R Z5317 u84 84),Z1330,Z1330⟩,⟨Z2275,(R (R Z6733 u16 16) u80 80),Z2275,Z2275⟩,⟨Z3373,(R (R (R Z7431 u16 16) u24 24) u80 80),Z3373,Z3373⟩⟩,⟨⟨Z606,Z4516,Z606,Z606⟩,⟨(R u93 Z1490 93),Z5526,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2529 49),(R Z6833 u92 92),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3581,(R (R Z7511 u24 24) u64 64),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3820,(R Z7675 u24 24),(R u65 Z125 65)⟩,⟨(R Z1010 u24 24),Z4844,(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨Z1826,Z6196,Z1826,Z1826⟩,⟨(R Z2810 u39 39),(R Z7096 u92 92),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z294,Z4070,Z294,Z294⟩,⟨Z1195,Z5043,Z1195,Z1195⟩,⟨(R u42 Z2146 42),Z6440,(R u42 Z2146 42),(R u42 Z2146 42)⟩,⟨(R u124 Z3079 124),Z7318,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨(R Z508 u106 106),Z4347,(R Z508 u106 106),(R Z508 u106 106)⟩,⟨Z1360,(R Z5357 u84 84),Z1360,Z1360⟩,⟨(R u109 Z2323 109),(R (R Z6764 u16 16) u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3433,(R (R Z7447 u16 16) u80 80),Z3433,Z3433⟩⟩,⟨⟨(R Z718 u80 80),Z4576,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1506 29),Z5598,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2576 49),(R Z6855 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3619,Z7533,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3690,(R Z7576 u24 24),(R u65 Z27 65)⟩,⟨Z894,Z4745,Z894,Z894⟩,⟨(R (R (R (R Z1631 u16 16) u24 24) u31 31) u64 64),Z5711,(R (R (R (R Z1631 u16 16) u24 24) u31 31) u64 64),(R (R (R (R Z1631 u16 16) u24 24) u31 31) u64 64)⟩,⟨Z2626,Z6918,Z2626,Z2626⟩⟩,⟨⟨Z176,Z3878,(R (R Z7729 u64 64) u92 92),Z176⟩,⟨(R Z1118 u24 24),Z4916,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1858,(R (R Z6310 u16 16) u80 80),Z1858,Z1858⟩,⟨Z2871,(R (R Z7195 u16 16) u80 80),Z2871,Z2871⟩⟩,⟨⟨Z366,Z4132,Z366,Z366⟩,⟨(R Z1252 u84 84),Z5104,(R Z1252 u84 84),(R Z1252 u84 84)⟩,⟨Z2219,Z6552,Z2219,Z2219⟩,⟨(R u62 (R (R Z3183 u46 46) u61 61) 62),(R (R (R Z7399 u16 16) u24 24) u80 80),(R u62 (R (R Z3183 u46 46) u61 61) 62),(R u62 (R (R Z3183 u46 46) u61 61) 62)⟩⟩,⟨⟨Z554,Z4422,Z554,Z554⟩,⟨(R Z1408 u92 92),Z5431,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R (R Z2486 u80 80) u104 104),(R (R Z6791 u16 16) u80 80),(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,⟨Z3500,(R (R Z7468 u16 16) u80 80),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3737,(R Z7631 u64 64),(R u1 Z44 1)⟩,⟨Z934,(R Z4787 u84 84),Z934,Z934⟩,⟨Z1712,Z5976,Z1712,Z1712⟩,⟨(R u49 Z2682 49),Z6953,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3989,(R Z7770 u104 104),(R u65 Z232 65)⟩,⟨Z1144,Z4961,Z1144,Z1144⟩,⟨(R (R u102 (R Z1973 u101 101) 102) u104 104),(R (R Z6344 u16 16) u80 80),(R (R u102 (R Z1973 u101 101) 102) u104 104),(R (R u102 (R Z1973 u101 101) 102) u104 104)⟩,⟨(R u113 Z2927 113),(R Z7249 u104 104),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u1 Z408 1),Z4170,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1307,Z5138,Z1307,Z1307⟩,⟨(R u42 Z2244 42),Z6632,(R u42 Z2244 42),(R u42 Z2244 42)⟩,⟨Z3325,(R (R Z7417 u16 16) u80 80),Z3325,Z3325⟩⟩,⟨⟨Z580,Z4456,Z580,Z580⟩,⟨(R Z1437 u60 60),Z5468,(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R u113 Z2516 113),(R Z6817 u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3538,(R (R (R Z7487 u16 16) u64 64) u80 80),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3793,(R Z7658 u24 24),(R u1 Z91 1)⟩,⟨(R Z986 u84 84),Z4815,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u103 Z1808 103),(R Z6026 u64 64),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u102 Z2770 102),(R (R Z7075 u16 16) u80 80),(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨(R u102 Z282 102),Z4033,(R (R Z7816 u64 64) u104 104),(R u102 Z282 102)⟩,⟨Z1179,Z4992,Z1179,Z1179⟩,⟨(R (R Z2052 u38 38) u39 39),Z6392,(R (R Z2052 u38 38) u39 39),(R (R Z2052 u38 38) u39 39)⟩,⟨(R u63 Z3012 63),(R (R Z7301 u16 16) u80 80),(R u63 Z3012 63),(R u63 Z3012 63)⟩⟩,⟨⟨Z476,(R Z4298 u84 84),Z476,Z476⟩,⟨Z1342,(R Z5329 u84 84),Z1342,Z1342⟩,⟨(R u124 Z2285 124),(R Z6737 u92 92),(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨Z3384,(R (R (R Z7435 u16 16) u80 80) u92 92),Z3384,Z3384⟩⟩,⟨⟨(R Z615 u92 92),Z4533,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R u93 Z1494 93),Z5536,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2549 113),Z6839,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3589,(R Z7517 u92 92),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3826,(R Z7679 u24 24),(R u65 Z129 65)⟩,⟨(R Z1015 u24 24),Z4854,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z1830,Z6218,Z1830,Z1830⟩,⟨Z2820,(R Z7116 u24 24),Z2820,Z2820⟩⟩,⟨⟨(R u15 Z308 15),Z4082,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1199,(R Z5075 u84 84),Z1199,Z1199⟩,⟨(R u42 Z2156 42),(R (R Z6452 u24 24) u92 92),(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨(R u124 Z3086 124),(R Z7334 u24 24),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨Z512,Z4353,Z512,Z512⟩,⟨Z1368,(R Z5367 u84 84),Z1368,Z1368⟩,⟨(R u109 Z2359 109),Z6769,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3454,(R (R Z7451 u16 16) u80 80),Z3454,Z3454⟩⟩,⟨⟨Z722,Z4677,Z722,Z722⟩,⟨(R u62 (R u29 Z1510 29) 62),Z5611,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u49 Z2586 49),(R Z6861 u104 104),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3635,(R Z7551 u64 64),Z3635,Z3635⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3645,(R Z7560 u64 64),(R u1 Z5 1)⟩,⟨(R (R (R u15 (R Z750 u13 13) 15) u31 31) u47 47),Z4694,(R (R (R u15 (R Z750 u13 13) 15) u31 31) u47 47),(R (R (R u15 (R Z750 u13 13) 15) u31 31) u47 47)⟩,⟨(R u93 Z1532 93),Z5643,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2591 49),Z6869,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z158,Z3854,(R (R Z7689 u92 92) u104 104),Z158⟩,⟨(R u93 Z1070 93),Z4889,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1835,Z6256,Z1835,Z1835⟩,⟨Z2840,(R Z7162 u64 64),Z2840,Z2840⟩⟩,⟨⟨(R u103 Z330 103),Z4100,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1235,(R Z5084 u84 84),Z1235,Z1235⟩,⟨Z2189,(R Z6508 u92 92),Z2189,Z2189⟩,⟨(R u124 (R Z3100 u92 92) 124),(R Z7344 u92 92),(R u124 (R Z3100 u92 92) 124),(R u124 (R Z3100 u92 92) 124)⟩⟩,⟨⟨(R u15 Z524 15),Z4377,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1376,(R Z5378 u84 84),Z1376,Z1376⟩,⟨Z2435,(R (R Z6779 u16 16) u80 80),Z2435,Z2435⟩,⟨Z3462,(R (R Z7456 u16 16) u80 80),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3707,(R Z7583 u92 92),(R u65 Z32 65)⟩,⟨Z905,Z4754,Z905,Z905⟩,⟨(R (R Z1655 u80 80) u92 92),Z5743,(R (R Z1655 u80 80) u92 92),(R (R Z1655 u80 80) u92 92)⟩,⟨(R Z2650 u60 60),(R (R (R Z6938 u16 16) u80 80) u104 104),(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨Z189,Z3883,Z7735,Z189⟩,⟨Z1132,(R Z4940 u84 84),Z1132,Z1132⟩,⟨(R Z1866 u104 104),(R (R (R Z6320 u16 16) u80 80) u104 104),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2881,(R Z7204 u92 92),Z2881,Z2881⟩⟩,⟨⟨Z380,Z4140,Z380,Z380⟩,⟨(R u29 Z1261 29),Z5115,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2229,Z6580,Z2229,Z2229⟩,⟨(R u124 Z3307 124),(R (R Z7404 u16 16) u80 80),(R u124 Z3307 124),(R u124 Z3307 124)⟩⟩,⟨⟨Z562,Z4429,Z562,Z562⟩,⟨Z1414,Z5439,Z1414,Z1414⟩,⟨(R u49 Z2505 49),Z6800,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3510,(R (R (R Z7473 u16 16) u64 64) u80 80),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3759,(R (R Z7637 u24 24) u92 92),(R u65 Z65 65)⟩,⟨Z953,(R Z4795 u84 84),Z953,Z953⟩,⟨(R Z1762 u106 106),Z5990,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2714 113),(R Z7042 u92 92),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z255,Z4002,Z7777,Z255⟩,⟨Z1160,Z4969,Z1160,Z1160⟩,⟨(R u103 Z2023 103),(R Z6356 u24 24),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2946,(R Z7277 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R u65 Z441 65),Z4176,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1316,Z5152,Z1316,Z1316⟩,⟨(R u42 Z2253 42),(R Z6672 u64 64),(R u42 Z2253 42),(R u42 Z2253 42)⟩,⟨Z3337,(R (R (R (R Z7423 u16 16) u24 24) u80 80) u92 92),Z3337,Z3337⟩⟩,⟨⟨(R Z588 u16 16),Z4490,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R (R (R u29 (R Z1483 u13 13) 29) u31 31) u61 61),Z5509,(R (R (R u29 (R Z1483 u13 13) 29) u31 31) u61 61),(R (R (R u29 (R Z1483 u13 13) 29) u31 31) u61 61)⟩,⟨Z2522,(R Z6822 u24 24),Z2522,Z2522⟩,⟨Z3561,Z7495,Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3800,(R (R Z7663 u24 24) u104 104),(R u1 Z102 1)⟩,⟨Z997,Z4826,Z997,Z997⟩,⟨Z1819,(R (R Z6112 u16 16) u80 80),Z1819,Z1819⟩,⟨(R Z2782 u126 126),(R Z7083 u24 24),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z287,(R Z4058 u84 84),(R Z7829 u64 64),Z287⟩,⟨Z1184,Z5006,Z1184,Z1184⟩,⟨(R u45 (R u42 Z2084 42) 45),Z6412,(R u45 (R u42 Z2084 42) 45),(R u45 (R u42 Z2084 42) 45)⟩,⟨(R u124 Z3028 124),Z7307,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z491,Z4318,Z491,Z491⟩,⟨Z1353,(R Z5341 u84 84),Z1353,Z1353⟩,⟨(R u109 Z2313 109),(R Z6753 u92 92),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3399,(R (R (R Z7440 u16 16) u80 80) u92 92),Z3399,Z3399⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4539,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1499 93),Z5547,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2554 113),(R Z6847 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3596,Z7524,Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3656,(R Z7568 u24 24),(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4735 u84 84),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1590 93),Z5659,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2605 113),(R Z6882 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z163,Z3866,(R (R Z7706 u92 92) u104 104),Z163⟩,⟨(R u93 Z1083 93),Z4906,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1843,(R (R Z6296 u16 16) u80 80),Z1843,Z1843⟩,⟨Z2852,(R Z7180 u104 104),Z2852,Z2852⟩⟩,⟨⟨(R u103 Z342 103),Z4104,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1242,Z5091,Z1242,Z1242⟩,⟨Z2199,(R Z6520 u92 92),Z2199,Z2199⟩,⟨(R u124 (R Z3104 u92 92) 124),Z7356,(R u124 (R Z3104 u92 92) 124),(R u124 (R Z3104 u92 92) 124)⟩⟩,⟨⟨(R u15 Z531 15),Z4397,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1383 u31 31),Z5418,(R Z1383 u31 31),(R Z1383 u31 31)⟩,⟨(R (R (R Z2461 u16 16) u46 46) u64 64),(R (R Z6783 u16 16) u80 80),(R (R (R Z2461 u16 16) u46 46) u64 64),(R (R (R Z2461 u16 16) u46 46) u64 64)⟩,⟨Z3467,(R (R (R Z7461 u16 16) u80 80) u104 104),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3716,(R (R Z7611 u64 64) u104 104),(R u1 Z37 1)⟩,⟨Z926,Z4758,Z926,Z926⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5853,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2654 u60 60),(R (R Z6943 u16 16) u80 80),(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨(R Z193 u84 84),(R Z3911 u84 84),(R (R Z7747 u64 64) u104 104),(R Z193 u84 84)⟩,⟨Z1136,(R Z4948 u84 84),Z1136,Z1136⟩,⟨(R Z1870 u104 104),(R (R Z6328 u16 16) u80 80),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R Z2890 u104 104),(R Z7216 u92 92),(R Z2890 u104 104),(R Z2890 u104 104)⟩⟩,⟨⟨(R Z400 u80 80),Z4150,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R u93 Z1281 93),Z5122,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2237,(R Z6604 u104 104),Z2237,Z2237⟩,⟨(R (R Z3314 u126 126) u127 127),(R (R Z7408 u16 16) u80 80),(R (R Z3314 u126 126) u127 127),(R (R Z3314 u126 126) u127 127)⟩⟩,⟨⟨Z567,Z4446,Z567,Z567⟩,⟨Z1419,Z5449,Z1419,Z1419⟩,⟨(R u113 Z2509 113),(R Z6806 u24 24),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3525,(R (R Z7477 u16 16) u80 80),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3764,(R (R (R Z7642 u24 24) u64 64) u92 92),(R u65 Z69 65)⟩,⟨Z960,Z4802,Z960,Z960⟩,⟨Z1789,(R Z6000 u104 104),Z1789,Z1789⟩,⟨(R u62 Z2743 62),(R Z7057 u92 92),(R u62 Z2743 62),(R u62 Z2743 62)⟩⟩,⟨⟨Z264,Z4025,(R Z7790 u64 64),Z264⟩,⟨(R (R Z1169 u24 24) u31 31),Z4979,(R (R Z1169 u24 24) u31 31),(R (R Z1169 u24 24) u31 31)⟩,⟨(R (R u103 (R Z2027 u101 101) 103) u104 104),Z6366,(R (R u103 (R Z2027 u101 101) 103) u104 104),(R (R u103 (R Z2027 u101 101) 103) u104 104)⟩,⟨(R u62 Z2964 62),(R (R Z7294 u16 16) u80 80),(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨Z459,(R Z4266 u84 84),Z459,Z459⟩,⟨Z1327,Z5183,Z1327,Z1327⟩,⟨(R Z2267 u60 60),(R (R Z6716 u16 16) u80 80),(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨Z3357,(R (R (R Z7428 u16 16) u24 24) u80 80),Z3357,Z3357⟩⟩,⟨⟨Z593,Z4498,Z593,Z593⟩,⟨(R u93 Z1487 93),Z5516,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u49 Z2526 49),(R Z6829 u92 92),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3572,(R Z7503 u24 24),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3816,(R (R Z7672 u24 24) u64 64),(R u65 Z116 65)⟩,⟨Z1004,Z4833,Z1004,Z1004⟩,⟨Z1823,Z6184,Z1823,Z1823⟩,⟨(R u63 Z2796 63),Z7088,(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨(R u102 Z291 102),Z4065,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1192,Z5016,Z1192,Z1192⟩,⟨(R u109 Z2128 109),Z6432,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u124 Z3035 124),Z7311,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z502,Z4326,Z502,Z502⟩,⟨(R Z1357 u92 92),(R Z5348 u84 84),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u109 Z2318 109),Z6758,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3427,(R (R Z7444 u16 16) u80 80),Z3427,Z3427⟩⟩,⟨⟨(R (R (R Z694 u13 13) u16 16) u46 46),Z4571,(R (R (R Z694 u13 13) u16 16) u46 46),(R (R (R Z694 u13 13) u16 16) u46 46)⟩,⟨(R u29 Z1503 29),Z5587,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2558 113),Z6851,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3616,Z7529,Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3668,(R Z7572 u24 24),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4739,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R (R Z1628 u24 24) u31 31) u64 64),Z5693,(R (R (R Z1628 u24 24) u31 31) u64 64),(R (R (R Z1628 u24 24) u31 31) u64 64)⟩,⟨(R u113 Z2615 113),Z6903,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z167,Z3875,(R Z7718 u92 92),Z167⟩,⟨Z1114,Z4910,Z1114,Z1114⟩,⟨Z1852,(R (R (R Z6304 u16 16) u24 24) u80 80),Z1852,Z1852⟩,⟨Z2867,(R (R (R Z7191 u16 16) u80 80) u92 92),Z2867,Z2867⟩⟩,⟨⟨Z354,(R Z4128 u84 84),Z354,Z354⟩,⟨(R Z1249 u84 84),Z5098,(R Z1249 u84 84),(R Z1249 u84 84)⟩,⟨(R Z2211 u47 47),(R Z6540 u104 104),(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),(R Z7382 u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩,⟨⟨Z546,Z4403,Z546,Z546⟩,⟨Z1403,Z5425,Z1403,Z1403⟩,⟨(R (R Z2483 u80 80) u104 104),(R (R Z6787 u16 16) u80 80),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,⟨Z3493,(R (R (R Z7465 u16 16) u80 80) u104 104),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3729,(R Z7622 u64 64),(R u1 Z41 1)⟩,⟨(R Z931 u84 84),(R Z4784 u84 84),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5970 u16 16) u80 80),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u124 Z2668 124),(R Z6948 u92 92),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R u1 Z207 1),Z3978,(R Z7765 u64 64),(R u1 Z207 1)⟩,⟨Z1140,Z4955,Z1140,Z1140⟩,⟨(R u102 Z1969 102),(R (R Z6336 u16 16) u80 80),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u49 Z2902 49),(R (R Z7240 u92 92) u104 104),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R (R Z404 u80 80) u104 104),Z4167,(R (R Z404 u80 80) u104 104),(R (R Z404 u80 80) u104 104)⟩,⟨(R u93 Z1293 93),Z5132,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2241,(R Z6620 u104 104),Z2241,Z2241⟩,⟨Z3320,(R (R (R Z7412 u16 16) u80 80) u92 92),Z3320,Z3320⟩⟩,⟨⟨Z574,Z4452,Z574,Z574⟩,⟨Z1427,Z5459,Z1427,Z1427⟩,⟨(R u113 Z2513 113),Z6812,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3531,(R (R Z7484 u16 16) u80 80),Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z88,Z3771,(R (R Z7651 u24 24) u64 64),Z88⟩,⟨(R Z983 u84 84),Z4809,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u103 Z1798 103),Z6012,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R Z2757 u38 38),(R (R (R Z7070 u16 16) u24 24) u80 80),(R Z2757 u38 38),(R Z2757 u38 38)⟩⟩,⟨⟨Z276,Z4029,(R (R Z7802 u64 64) u104 104),Z276⟩,⟨Z1175,Z4986,Z1175,Z1175⟩,⟨Z2049,Z6384,Z2049,Z2049⟩,⟨(R (R Z2997 u106 106) u126 126),(R (R Z7298 u16 16) u80 80),(R (R Z2997 u106 106) u126 126),(R (R Z2997 u106 106) u126 126)⟩⟩,⟨⟨Z471,(R Z4293 u84 84),Z471,Z471⟩,⟨Z1332,(R Z5321 u84 84),Z1332,Z1332⟩,⟨(R u124 Z2276 124),Z6734,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z3375,(R (R (R Z7432 u16 16) u24 24) u80 80),Z3375,Z3375⟩⟩,⟨⟨(R (R Z612 u80 80) u92 92),Z4529,(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨(R u93 Z1491 93),Z5527,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2530 49),(R Z6834 u92 92),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3582,(R Z7512 u92 92),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3821,(R Z7676 u24 24),(R u65 Z126 65)⟩,⟨(R Z1011 u24 24),Z4845,(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨Z1827,Z6200,Z1827,Z1827⟩,⟨(R u103 Z2816 103),Z7101,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z300,Z4074,Z300,Z300⟩,⟨Z1196,Z5047,Z1196,Z1196⟩,⟨(R u42 Z2150 42),Z6444,(R u42 Z2150 42),(R u42 Z2150 42)⟩,⟨(R u124 Z3080 124),(R Z7320 u24 24),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R Z509 u106 106),Z4349,(R Z509 u106 106),(R Z509 u106 106)⟩,⟨Z1362,(R Z5358 u84 84),Z1362,Z1362⟩,⟨(R u109 Z2324 109),Z6766,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3434,(R (R Z7448 u16 16) u80 80),Z3434,Z3434⟩⟩,⟨⟨(R Z719 u80 80),Z4673,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u62 (R u29 Z1507 29) 62),Z5602,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u49 Z2577 49),(R Z6856 u104 104),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3620,Z7536,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3691,(R (R Z7577 u24 24) u64 64),(R u65 Z28 65)⟩,⟨Z895,Z4746,Z895,Z895⟩,⟨Z1641,Z5712,Z1641,Z1641⟩,⟨Z2628,(R (R Z6932 u16 16) u80 80),Z2628,Z2628⟩⟩,⟨⟨Z178,Z3879,(R Z7730 u92 92),Z178⟩,⟨(R Z1119 u24 24),Z4917,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1859,(R (R Z6312 u16 16) u80 80),Z1859,Z1859⟩,⟨Z2873,(R (R Z7197 u16 16) u80 80),Z2873,Z2873⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z4133,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R Z1253 u84 84),Z5105,(R Z1253 u84 84),(R Z1253 u84 84)⟩,⟨Z2220,Z6554,Z2220,Z2220⟩,⟨(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R (R (R Z7400 u16 16) u80 80) u92 92),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨Z558,Z4423,Z558,Z558⟩,⟨(R Z1409 u92 92),Z5432,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R (R Z2487 u80 80) u104 104),(R (R (R Z6792 u16 16) u64 64) u80 80),(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,⟨Z3501,(R (R Z7469 u16 16) u80 80),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3739,(R (R Z7633 u24 24) u92 92),(R u1 Z45 1)⟩,⟨Z936,(R Z4788 u84 84),Z936,Z936⟩,⟨(R Z1735 u38 38),Z5978,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u49 Z2687 49),Z6969,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R Z244 u101 101),Z3990,(R Z7771 u104 104),(R Z244 u101 101)⟩,⟨Z1145,Z4962,Z1145,Z1145⟩,⟨(R (R u102 (R Z1974 u101 101) 102) u104 104),(R (R (R Z6346 u16 16) u64 64) u80 80),(R (R u102 (R Z1974 u101 101) 102) u104 104),(R (R u102 (R Z1974 u101 101) 102) u104 104)⟩,⟨(R u113 Z2928 113),(R Z7257 u104 104),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u1 Z414 1),Z4171,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1309,Z5142,Z1309,Z1309⟩,⟨(R u42 Z2246 42),Z6638,(R u42 Z2246 42),(R u42 Z2246 42)⟩,⟨Z3327,(R (R Z7419 u16 16) u80 80),Z3327,Z3327⟩⟩,⟨⟨Z581,Z4469,Z581,Z581⟩,⟨(R Z1439 u60 60),Z5469,(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨(R u113 Z2517 113),(R (R Z6818 u24 24) u92 92),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3540,(R (R (R Z7488 u16 16) u64 64) u80 80),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3794,(R (R Z7659 u24 24) u64 64),(R u1 Z92 1)⟩,⟨Z988,Z4816,Z988,Z988⟩,⟨(R u103 Z1809 103),Z6036,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u102 Z2772 102),(R (R Z7076 u16 16) u80 80),(R u102 Z2772 102),(R u102 Z2772 102)⟩⟩,⟨⟨(R u102 Z283 102),Z4034,(R (R Z7817 u64 64) u104 104),(R u102 Z283 102)⟩,⟨Z1180,Z4996,Z1180,Z1180⟩,⟨(R (R Z2053 u38 38) u39 39),Z6396,(R (R Z2053 u38 38) u39 39),(R (R Z2053 u38 38) u39 39)⟩,⟨(R u63 Z3016 63),(R (R Z7302 u16 16) u80 80),(R u63 Z3016 63),(R u63 Z3016 63)⟩⟩,⟨⟨(R u42 Z477 42),Z4313,(R u42 Z477 42),(R u42 Z477 42)⟩,⟨Z1343,(R Z5330 u84 84),Z1343,Z1343⟩,⟨(R u124 Z2287 124),Z6742,(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨Z3385,(R (R (R (R Z7436 u16 16) u80 80) u92 92) u104 104),Z3385,Z3385⟩⟩,⟨⟨(R (R Z616 u80 80) u92 92),Z4534,(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨(R u93 Z1495 93),Z5537,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2550 113),(R Z6840 u104 104),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3591,(R Z7519 u92 92),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3829,(R (R Z7681 u24 24) u64 64),(R u65 Z130 65)⟩,⟨Z1042,Z4855,Z1042,Z1042⟩,⟨Z1831,Z6224,Z1831,Z1831⟩,⟨(R u103 Z2823 103),(R Z7122 u92 92),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R u15 Z314 15),Z4083,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1200,(R Z5076 u84 84),Z1200,Z1200⟩,⟨(R (R u42 Z2157 42) u46 46),(R (R Z6464 u24 24) u104 104),(R (R u42 Z2157 42) u46 46),(R (R u42 Z2157 42) u46 46)⟩,⟨(R u124 Z3089 124),(R Z7336 u24 24),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R u15 Z513 15),Z4354,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1369,(R Z5368 u84 84),Z1369,Z1369⟩,⟨(R u109 (R u102 Z2364 102) 109),Z6770,(R u109 (R u102 Z2364 102) 109),(R u109 (R u102 Z2364 102) 109)⟩,⟨Z3455,(R (R (R Z7452 u16 16) u64 64) u80 80),Z3455,Z3455⟩⟩,⟨⟨(R (R (R u15 (R Z745 u13 13) 15) u16 16) u31 31),Z4678,(R (R (R u15 (R Z745 u13 13) 15) u16 16) u31 31),(R (R (R u15 (R Z745 u13 13) 15) u16 16) u31 31)⟩,⟨(R u93 Z1527 93),Z5612,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2587 49),(R (R Z6862 u64 64) u104 104),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3639,Z7552,Z3639,Z3639⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3647,(R Z7563 u64 64),(R u1 Z15 1)⟩,⟨Z830,Z4695,Z830,Z830⟩,⟨(R u93 Z1534 93),Z5653,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2602 113),Z6872,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z159,Z3855,(R Z7691 u92 92),Z159⟩,⟨(R u93 Z1076 93),Z4890,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1836,Z6260,Z1836,Z1836⟩,⟨Z2841,(R Z7169 u64 64),Z2841,Z2841⟩⟩,⟨⟨Z332,Z4101,Z332,Z332⟩,⟨Z1236,Z5088,Z1236,Z1236⟩,⟨Z2191,(R Z6510 u92 92),Z2191,Z2191⟩,⟨(R u124 (R Z3101 u92 92) 124),(R (R Z7345 u92 92) u104 104),(R u124 (R Z3101 u92 92) 124),(R u124 (R Z3101 u92 92) 124)⟩⟩,⟨⟨(R u15 Z525 15),Z4378,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1380,(R Z5403 u84 84),Z1380,Z1380⟩,⟨(R (R (R Z2456 u46 46) u47 47) u64 64),(R (R Z6780 u16 16) u80 80),(R (R (R Z2456 u46 46) u47 47) u64 64),(R (R (R Z2456 u46 46) u47 47) u64 64)⟩,⟨Z3463,(R (R Z7458 u16 16) u80 80),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3708,(R (R Z7587 u64 64) u92 92),(R u65 Z34 65)⟩,⟨Z906,Z4755,Z906,Z906⟩,⟨(R Z1656 u80 80),Z5774,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2651,(R (R Z6939 u16 16) u80 80),Z2651,Z2651⟩⟩,⟨⟨(R Z190 u84 84),Z3884,(R Z7740 u64 64),(R Z190 u84 84)⟩,⟨Z1133,(R Z4941 u84 84),Z1133,Z1133⟩,⟨(R Z1867 u104 104),(R (R Z6322 u16 16) u80 80),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2884,Z7205,Z2884,Z2884⟩⟩,⟨⟨Z382,Z4142,Z382,Z382⟩,⟨(R u29 Z1266 29),Z5116,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2231,Z6592,Z2231,Z2231⟩,⟨(R u124 Z3308 124),(R (R Z7405 u16 16) u80 80),(R u124 Z3308 124),(R u124 Z3308 124)⟩⟩,⟨⟨(R Z563 u79 79),Z4430,(R Z563 u79 79),(R Z563 u79 79)⟩,⟨Z1415,Z5443,Z1415,Z1415⟩,⟨(R u113 Z2506 113),Z6802,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3512,(R (R Z7474 u16 16) u80 80),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3761,(R (R Z7638 u24 24) u92 92),(R u65 Z66 65)⟩,⟨Z954,Z4799,Z954,Z954⟩,⟨Z1765,Z5992,Z1765,Z1765⟩,⟨(R Z2731 u101 101),(R (R Z7053 u16 16) u80 80),(R Z2731 u101 101),(R Z2731 u101 101)⟩⟩,⟨⟨Z258,Z4006,(R Z7781 u64 64),Z258⟩,⟨Z1161,Z4973,Z1161,Z1161⟩,⟨(R (R u103 (R Z2024 u101 101) 103) u104 104),(R Z6358 u92 92),(R (R u103 (R Z2024 u101 101) 103) u104 104),(R (R u103 (R Z2024 u101 101) 103) u104 104)⟩,⟨(R u62 (R u42 Z2952 42) 62),Z7280,(R u62 (R u42 Z2952 42) 62),(R u62 (R u42 Z2952 42) 62)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4254 u84 84),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1321,Z5153,Z1321,Z1321⟩,⟨(R u42 Z2255 42),Z6692,(R u42 Z2255 42),(R u42 Z2255 42)⟩,⟨Z3339,(R (R (R Z7424 u16 16) u24 24) u80 80),Z3339,Z3339⟩⟩,⟨⟨Z589,Z4493,Z589,Z589⟩,⟨(R u93 Z1484 93),Z5510,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u49 Z2523 49),(R Z6823 u24 24),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3563,Z7496,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3810,(R (R (R Z7666 u24 24) u64 64) u104 104),(R u1 Z103 1)⟩,⟨Z998,Z4827,Z998,Z998⟩,⟨Z1820,(R (R Z6174 u16 16) u80 80),Z1820,Z1820⟩,⟨Z2787,(R Z7084 u92 92),Z2787,Z2787⟩⟩,⟨⟨(R u102 Z288 102),(R Z4059 u84 84),(R Z7831 u64 64),(R u102 Z288 102)⟩,⟨Z1186,Z5007,Z1186,Z1186⟩,⟨(R u45 (R u42 Z2089 42) 45),(R Z6420 u104 104),(R u45 (R u42 Z2089 42) 45),(R u45 (R u42 Z2089 42) 45)⟩,⟨(R u124 Z3029 124),(R Z7308 u24 24),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z496,Z4320,Z496,Z496⟩,⟨(R Z1354 u92 92),(R Z5342 u84 84),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u109 Z2314 109),Z6754,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3408,(R (R (R Z7441 u16 16) u80 80) u92 92),Z3408,Z3408⟩⟩,⟨⟨Z671,Z4567,Z671,Z671⟩,⟨Z1500,Z5572,Z1500,Z1500⟩,⟨(R u113 Z2555 113),(R Z6848 u104 104),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3613,Z7525,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3661,(R Z7569 u24 24),(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4736,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R Z1604 u79 79) u127 127),Z5666,(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨(R u113 Z2612 113),(R (R Z6886 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z164,Z3868,(R (R (R Z7711 u64 64) u92 92) u104 104),Z164⟩,⟨Z1095,Z4907,Z1095,Z1095⟩,⟨Z1846,(R (R Z6298 u16 16) u80 80),Z1846,Z1846⟩,⟨(R (R Z2862 u24 24) u64 64),(R (R Z7188 u16 16) u80 80),(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨(R u103 Z345 103),Z4105,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1243,Z5092,Z1243,Z1243⟩,⟨Z2205,(R Z6524 u92 92),Z2205,Z2205⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7361 u64 64),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z536,Z4398,Z536,Z536⟩,⟨(R Z1386 u31 31),Z5419,(R Z1386 u31 31),(R Z1386 u31 31)⟩,⟨Z2467,(R (R Z6784 u16 16) u80 80),Z2467,Z2467⟩,⟨Z3488,(R (R (R Z7462 u16 16) u80 80) u104 104),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3718,Z7612,(R u1 Z38 1)⟩,⟨Z927,Z4762,Z927,Z927⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5962,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u124 Z2659 124),(R (R Z6944 u16 16) u80 80),(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨Z194,Z3959,Z7748,Z194⟩,⟨Z1137,Z4952,Z1137,Z1137⟩,⟨(R (R Z1894 u38 38) u39 39),(R (R Z6330 u16 16) u80 80),(R (R Z1894 u38 38) u39 39),(R (R Z1894 u38 38) u39 39)⟩,⟨(R Z2891 u104 104),(R (R Z7227 u24 24) u92 92),(R Z2891 u104 104),(R Z2891 u104 104)⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z4151,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨(R u93 Z1286 93),Z5123,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2238,(R Z6606 u104 104),Z2238,Z2238⟩,⟨Z3317,(R (R Z7409 u16 16) u80 80),Z3317,Z3317⟩⟩,⟨⟨Z568,Z4449,Z568,Z568⟩,⟨Z1421,Z5450,Z1421,Z1421⟩,⟨(R u113 Z2510 113),(R Z6807 u92 92),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3527,(R (R (R Z7478 u16 16) u64 64) u80 80),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3765,(R (R Z7644 u24 24) u104 104),(R u65 Z70 65)⟩,⟨Z962,Z4803,Z962,Z962⟩,⟨(R Z1791 u39 39),Z6002,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u62 Z2745 62),Z7062,(R u62 Z2745 62),(R u62 Z2745 62)⟩⟩,⟨⟨(R Z269 u38 38),Z4026,(R Z7795 u64 64),(R Z269 u38 38)⟩,⟨(R (R Z1170 u24 24) u31 31),Z4980,(R (R Z1170 u24 24) u31 31),(R (R Z1170 u24 24) u31 31)⟩,⟨(R u103 (R Z2029 u101 101) 103),Z6368,(R u103 (R Z2029 u101 101) 103),(R u103 (R Z2029 u101 101) 103)⟩,⟨(R u62 (R u42 Z2965 42) 62),(R (R (R Z7295 u16 16) u24 24) u80 80),(R u62 (R u42 Z2965 42) 62),(R u62 (R u42 Z2965 42) 62)⟩⟩,⟨⟨Z460,(R Z4270 u84 84),Z460,Z460⟩,⟨Z1328,(R Z5314 u84 84),Z1328,Z1328⟩,⟨Z2273,Z6729,Z2273,Z2273⟩,⟨Z3359,(R (R (R Z7429 u16 16) u24 24) u80 80),Z3359,Z3359⟩⟩,⟨⟨Z595,Z4514,Z595,Z595⟩,⟨(R u93 Z1488 93),Z5517,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u49 Z2527 49),(R Z6830 u92 92),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3574,(R Z7507 u24 24),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3817,(R Z7673 u24 24),(R u65 Z117 65)⟩,⟨Z1005,Z4834,Z1005,Z1005⟩,⟨Z1824,(R Z6188 u24 24),Z1824,Z1824⟩,⟨(R u63 Z2802 63),Z7089,(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨(R u102 Z292 102),Z4066,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1193,Z5017,Z1193,Z1193⟩,⟨(R Z2133 u106 106),Z6434,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3041,Z7314,Z3041,Z3041⟩⟩,⟨⟨Z506,Z4345,Z506,Z506⟩,⟨Z1358,(R Z5352 u84 84),Z1358,Z1358⟩,⟨(R u109 Z2320 109),Z6761,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3430,(R (R (R Z7445 u16 16) u80 80) u104 104),Z3430,Z3430⟩⟩,⟨⟨(R (R (R Z695 u13 13) u16 16) u46 46),Z4572,(R (R (R Z695 u13 13) u16 16) u46 46),(R (R (R Z695 u13 13) u16 16) u46 46)⟩,⟨(R u62 (R u29 Z1504 29) 62),Z5593,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨Z2574,Z6853,Z2574,Z2574⟩,⟨Z3617,(R Z7530 u64 64),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3670,(R Z7573 u24 24),(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4740,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R (R Z1629 u16 16) u31 31) u64 64),Z5694,(R (R (R Z1629 u16 16) u31 31) u64 64),(R (R (R Z1629 u16 16) u31 31) u64 64)⟩,⟨(R u113 Z2616 113),(R Z6906 u92 92),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z172,Z3876,(R (R Z7722 u64 64) u92 92),Z172⟩,⟨(R Z1116 u24 24),Z4911,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1853,(R (R (R Z6306 u16 16) u80 80) u92 92),Z1853,Z1853⟩,⟨Z2868,(R (R Z7192 u16 16) u80 80),Z2868,Z2868⟩⟩,⟨⟨Z357,Z4129,Z357,Z357⟩,⟨(R Z1250 u84 84),Z5102,(R Z1250 u84 84),(R Z1250 u84 84)⟩,⟨(R Z2212 u47 47),Z6544,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64),(R Z7391 u64 64),(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨Z547,Z4404,Z547,Z547⟩,⟨Z1406,Z5426,Z1406,Z1406⟩,⟨(R Z2484 u80 80),(R (R Z6788 u16 16) u80 80),(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3495,(R (R (R Z7466 u16 16) u80 80) u104 104),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3733,(R Z7626 u64 64),(R u1 Z42 1)⟩,⟨(R Z932 u84 84),(R Z4785 u84 84),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5972 u16 16) u80 80),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u124 Z2671 124),Z6949,(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨(R u65 Z221 65),Z3980,(R Z7767 u64 64),(R u65 Z221 65)⟩,⟨Z1142,Z4956,Z1142,Z1142⟩,⟨(R (R u102 (R Z1971 u101 101) 102) u104 104),(R (R Z6340 u16 16) u80 80),(R (R u102 (R Z1971 u101 101) 102) u104 104),(R (R u102 (R Z1971 u101 101) 102) u104 104)⟩,⟨(R u49 Z2908 49),(R Z7245 u92 92),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R (R Z405 u80 80) u104 104),Z4168,(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,⟨(R u93 Z1299 93),Z5133,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2242,(R Z6624 u104 104),Z2242,Z2242⟩,⟨Z3321,(R (R (R Z7415 u16 16) u80 80) u104 104),Z3321,Z3321⟩⟩,⟨⟨Z575,Z4453,Z575,Z575⟩,⟨Z1430,Z5460,Z1430,Z1430⟩,⟨(R u113 Z2514 113),Z6813,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3533,(R (R (R Z7485 u16 16) u64 64) u80 80),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3773,(R Z7653 u24 24),(R u1 Z89 1)⟩,⟨(R Z984 u84 84),Z4813,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1799,Z6020,Z1799,Z1799⟩,⟨(R u102 Z2763 102),(R (R (R Z7071 u16 16) u80 80) u92 92),(R u102 Z2763 102),(R u102 Z2763 102)⟩⟩,⟨⟨(R u102 Z277 102),Z4031,(R Z7803 u104 104),(R u102 Z277 102)⟩,⟨Z1177,Z4987,Z1177,Z1177⟩,⟨Z2050,Z6386,Z2050,Z2050⟩,⟨Z2999,(R (R (R Z7299 u16 16) u80 80) u104 104),Z2999,Z2999⟩⟩,⟨⟨(R u42 Z472 42),(R Z4294 u84 84),(R u42 Z472 42),(R u42 Z472 42)⟩,⟨Z1333,(R Z5322 u84 84),Z1333,Z1333⟩,⟨Z2277,Z6735,Z2277,Z2277⟩,⟨Z3378,(R (R (R (R Z7433 u16 16) u24 24) u64 64) u80 80),Z3378,Z3378⟩⟩,⟨⟨(R Z613 u80 80),Z4530,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1492 93),Z5528,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2531 49),(R Z6836 u92 92),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3585,(R Z7515 u92 92),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3822,(R (R Z7677 u24 24) u64 64),(R u65 Z127 65)⟩,⟨(R Z1012 u24 24),Z4849,(R Z1012 u24 24),(R Z1012 u24 24)⟩,⟨Z1828,(R Z6204 u104 104),Z1828,Z1828⟩,⟨Z2817,(R (R Z7107 u24 24) u92 92),Z2817,Z2817⟩⟩,⟨⟨(R u15 Z302 15),Z4078,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1197,(R Z5073 u84 84),Z1197,Z1197⟩,⟨(R u42 Z2151 42),(R Z6448 u64 64),(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R u124 Z3083 124),Z7323,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R Z510 u106 106),Z4350,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1363,(R Z5359 u84 84),Z1363,Z1363⟩,⟨(R u109 (R Z2328 u101 101) 109),(R Z6767 u24 24),(R u109 (R Z2328 u101 101) 109),(R u109 (R Z2328 u101 101) 109)⟩,⟨Z3451,(R (R Z7449 u16 16) u80 80),Z3451,Z3451⟩⟩,⟨⟨(R Z720 u80 80),Z4675,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1508 29),Z5603,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2578 49),(R Z6857 u104 104),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3632,(R Z7538 u64 64),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3692,(R Z7578 u92 92),(R u65 Z29 65)⟩,⟨Z896,Z4747,Z896,Z896⟩,⟨Z1647,Z5713,Z1647,Z1647⟩,⟨Z2635,(R (R Z6933 u16 16) u80 80),Z2635,Z2635⟩⟩,⟨⟨Z182,Z3880,(R (R Z7731 u64 64) u92 92),Z182⟩,⟨(R Z1121 u24 24),(R Z4937 u84 84),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1860,(R (R Z6314 u16 16) u80 80),Z1860,Z1860⟩,⟨Z2875,(R (R Z7199 u16 16) u80 80),Z2875,Z2875⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4134,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1254,Z5109,Z1254,Z1254⟩,⟨Z2223,Z6564,Z2223,Z2223⟩,⟨(R (R u63 (R (R (R Z3234 u31 31) u47 47) u61 61) 63) u64 64),(R (R Z7401 u16 16) u80 80),(R (R u63 (R (R (R Z3234 u31 31) u47 47) u61 61) 63) u64 64),(R (R u63 (R (R (R Z3234 u31 31) u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z559 u79 79),Z4425,(R Z559 u79 79),(R Z559 u79 79)⟩,⟨(R Z1410 u92 92),Z5433,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u49 Z2490 49),Z6793,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3503,(R (R Z7470 u16 16) u80 80),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3741,(R (R Z7634 u24 24) u92 92),(R u65 Z62 65)⟩,⟨Z941,(R Z4789 u84 84),Z941,Z941⟩,⟨(R u102 Z1750 102),Z5980,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u49 Z2688 49),Z6999,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z247,Z3992,(R Z7774 u104 104),Z247⟩,⟨Z1146,Z4966,Z1146,Z1146⟩,⟨(R u102 (R Z1975 u101 101) 102),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u102 (R Z1975 u101 101) 102),(R u102 (R Z1975 u101 101) 102)⟩,⟨(R u113 Z2933 113),Z7259,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u1 Z420 1),Z4172,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1310,Z5143,Z1310,Z1310⟩,⟨Z2247,Z6644,Z2247,Z2247⟩,⟨Z3331,(R (R Z7420 u16 16) u80 80),Z3331,Z3331⟩⟩,⟨⟨Z585,Z4470,Z585,Z585⟩,⟨(R u29 Z1469 29),Z5494,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u113 Z2518 113),(R Z6819 u24 24),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3542,(R Z7490 u92 92),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3795,(R (R Z7660 u24 24) u104 104),(R u1 Z99 1)⟩,⟨Z991,Z4820,Z991,Z991⟩,⟨Z1811,(R (R Z6042 u16 16) u80 80),Z1811,Z1811⟩,⟨Z2773,(R (R Z7080 u16 16) u80 80),Z2773,Z2773⟩⟩,⟨⟨Z284,Z4036,Z7818,Z284⟩,⟨Z1181,Z4997,Z1181,Z1181⟩,⟨(R (R Z2054 u38 38) u39 39),(R Z6400 u64 64),(R (R Z2054 u38 38) u39 39),(R (R Z2054 u38 38) u39 39)⟩,⟨(R u63 Z3017 63),(R (R Z7304 u16 16) u80 80),(R u63 Z3017 63),(R u63 Z3017 63)⟩⟩,⟨⟨(R u42 Z478 42),Z4314,(R u42 Z478 42),(R u42 Z478 42)⟩,⟨Z1350,(R Z5334 u84 84),Z1350,Z1350⟩,⟨(R u124 Z2288 124),(R Z6747 u64 64),(R u124 Z2288 124),(R u124 Z2288 124)⟩,⟨Z3392,(R (R (R Z7437 u16 16) u80 80) u92 92),Z3392,Z3392⟩⟩,⟨⟨(R (R Z617 u80 80) u92 92),Z4535,(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨(R u93 Z1496 93),Z5538,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2551 113),Z6841,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3593,(R Z7520 u92 92),Z3593,Z3593⟩⟩⟩,⟨⟨⟨Z139,Z3830,(R Z7682 u24 24),Z139⟩,⟨(R u29 Z1044 29),Z4862,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1832,(R (R Z6234 u16 16) u80 80),Z1832,Z1832⟩,⟨(R u103 Z2829 103),(R (R Z7127 u64 64) u92 92),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u15 Z317 15),Z4097,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1229,(R Z5077 u84 84),Z1229,Z1229⟩,⟨(R (R u42 Z2158 42) u46 46),(R Z6468 u24 24),(R (R u42 Z2158 42) u46 46),(R (R u42 Z2158 42) u46 46)⟩,⟨(R u124 Z3090 124),(R Z7337 u24 24),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨(R u15 Z518 15),Z4369,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1370,(R Z5369 u84 84),Z1370,Z1370⟩,⟨(R u109 Z2409 109),(R Z6771 u104 104),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3456,(R (R (R Z7453 u16 16) u80 80) u104 104),Z3456,Z3456⟩⟩,⟨⟨(R (R (R u15 (R Z746 u13 13) 15) u16 16) u47 47),Z4679,(R (R (R u15 (R Z746 u13 13) 15) u16 16) u47 47),(R (R (R u15 (R Z746 u13 13) 15) u16 16) u47 47)⟩,⟨(R u93 Z1528 93),Z5613,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2588 49),Z6863,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3641,Z7553,Z3641,Z3641⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42196 ok42196)
