import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1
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
private def s32616 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408241) (lf 8560181070686570725444) (lf 57349)) (node (lf 97318390292645) (lf 7896071238244798824472) (lf 97318390292645) (lf 97318390292645)) (node (lf 14027399367) (lf 9371954895824997842998) (lf 14027399367) (lf 14027399367)) (node (lf 139104127590573) (lf 6051171644292049518604) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1006739467) (lf 13087506460) (lf 1006739467) (lf 1006739467)) (node (lf 64324987412517) (lf 7527136358968959959068) (lf 64324987412517) (lf 64324987412517)) (node (lf 14430134419) (lf 936833944040112140) (lf 14430134419) (lf 14430134419)) (node (lf 69826975260727) (lf 9076861011850404134926) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 83418980840614172431630340) (lf 1008913530458210348) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12416622745) (lf 139650862661696) (lf 12416622745) (lf 12416622745)) (node (lf 2056415) (lf 1130517865746268182) (lf 2056415) (lf 2056415)) (node (lf 9445881521099733975230) (lf 8707754997987748134934) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 846763051944411276) (lf 1144037461594194016) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1581121) (lf 8264952088618760306734) (lf 1581121) (lf 1581121)) (node (lf 7315726437) (lf 882806692436803640) (lf 7315726437) (lf 7315726437)) (node (lf 3506479) (lf 8560181054193896308774) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1204363) (lf 3416479) (lf 9076870048736472842308) (lf 1204363)) (node (lf 8707709976289488437388) (lf 9298122867041077215256) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 59928551661581) (lf 8265105220901695832128) (lf 59928551661581) (lf 59928551661581)) (node (lf 140203773452463) (lf 7305793435686459179020) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10537246859) (lf 954852741669879836) (lf 10537246859) (lf 10537246859)) (node (lf 9002857885867424759972) (lf 7896161312436369653788) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1098999269653364932) (lf 1130494775464869902) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 135805995245751) (lf 8707691946493453205524) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 6641530511650192507012) (lf 1008906383028650038) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 2056383) (lf 123159664394326) (lf 2056383) (lf 2056383)) (node (lf 6241755165) (lf 936838892849070116) (lf 6241755165) (lf 6241755165)) (node (lf 3260675) (lf 7231916400593078714404) (lf 3260675) (lf 3260675))) (node (node (lf 6510092313) (lf 94568200896536) (lf 6510092313) (lf 6510092313)) (node (lf 680003) (lf 8265060175009817395246) (lf 680003) (lf 680003)) (node (lf 16443547845) (lf 1062957274601717828) (lf 16443547845) (lf 16443547845)) (node (lf 3522875) (lf 8707746005082144538672) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1613957) (lf 10939990040) (lf 1153052359779008582) (lf 1613957)) (node (lf 131404458746023) (lf 139648446742556) (lf 131404458746023) (lf 131404458746023)) (node (lf 8707854109071898132620) (lf 9371909869724328706120) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7047094321) (lf 6493992582353198022670) (lf 7047094321) (lf 7047094321))) (node (node (lf 1171471) (lf 12215148598) (lf 1171471) (lf 1171471)) (node (lf 105015777091735) (lf 116559775957036) (lf 105015777091735) (lf 105015777091735)) (node (lf 135804116066455) (lf 140754333843470) (lf 135804116066455) (lf 135804116066455)) (node (lf 140753999134904) (lf 9076861015148939018260) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 118207768879239) (lf 1135012667535679552) (lf 118207768879239) (lf 118207768879239)) (node (lf 4094009373) (lf 9371756731943835041836) (lf 4094009373) (lf 4094009373)) (node (lf 794717) (lf 1130512369261789222) (lf 794717) (lf 794717)) (node (lf 3326229) (lf 1153029267752779812) (lf 3326229) (lf 3326229))) (node (node (lf 810742502000967812) (lf 7527046284777389129752) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 125908377247941) (lf 7896071253637961613364) (lf 125908377247941) (lf 125908377247941)) (node (lf 15638257863) (lf 1130534361642156102) (lf 15638257863) (lf 15638257863)) (node (lf 3342663) (lf 8781713125362212110384) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1630343) (lf 918841536568459288) (lf 9076897092324469669996) (lf 1630343)) (node (lf 11879702701) (lf 7895990175650529263644) (lf 11879702701) (lf 11879702701)) (node (lf 663629) (lf 9371954912317672259668) (lf 663629) (lf 663629)) (node (lf 13724904574675183108148) (lf 8560117990604973473806) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 1204243) (lf 15033983072) (lf 1204243) (lf 1204243)) (node (lf 35737953558581) (lf 109963242962996) (lf 35737953558581) (lf 35737953558581)) (node (lf 6510157849) (lf 1130533258775068692) (lf 6510157849) (lf 6510157849)) (node (lf 114852565098911132447113276) (lf 9076590800270807924758) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 3825410069) (lf 1135019269370642508) (lf 3825410069) (lf 3825410069)) (node (lf 4362592303) (lf 9371846803936382615596) (lf 4362592303) (lf 4362592303)) (node (lf 1892581) (lf 891809493645049904) (lf 1892581) (lf 1892581)) (node (lf 3260709) (lf 9003074047650059616292) (lf 3260709) (lf 3260709))) (node (node (lf 3154485291) (lf 7084360455804573614104) (lf 3154485291) (lf 3154485291)) (node (lf 8486466154191170060422) (lf 9298167918430513791028) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15906726059) (lf 1130534363923857512) (lf 15906726059) (lf 15906726059)) (node (lf 3391835) (lf 8781541992974418231352) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 548871) (lf 3277173) (lf 1153030369411907652) (lf 548871)) (node (lf 103915728511141) (lf 7822320290746845429784) (lf 103915728511141) (lf 103915728511141)) (node (lf 15638012101) (lf 8265042170506912530496) (lf 15638012101) (lf 15638012101)) (node (lf 1135037413930598572) (lf 7305649320498383061004) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 11476787339) (lf 783715955829489692) (lf 11476787339) (lf 11476787339)) (node (lf 64324987297813) (lf 9298023790048298139676) (lf 64324987297813) (lf 64324987297813)) (node (lf 7852433491) (lf 1062934733606715404) (lf 7852433491) (lf 7852433491)) (node (lf 13798732086116386258998) (lf 7305649324896429572116) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 99516339626131) (lf 1144021519279570988) (lf 99516339626131) (lf 99516339626131)) (node (lf 516139) (lf 123158724870216) (lf 516139) (lf 516139)) (node (lf 1728667) (lf 1130537656955863062) (lf 1728667) (lf 1728667)) (node (lf 141304359002337) (lf 9076734915458884042774) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 8117414155484147122316) (lf 6346382606463792283672) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 141300197744817) (lf 7379562416274619760686) (lf 141300197744817) (lf 141300197744817)) (node (lf 7315693637) (lf 1130531062167699512) (lf 7315693637) (lf 7315693637)) (node (lf 3391797) (lf 9076861025044543668262) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1597587) (lf 3539325) (lf 8707800060372300988486) (lf 1597587)) (node (lf 61026184060943) (lf 9372080980121890029592) (lf 61026184060943) (lf 61026184060943)) (node (lf 100344827939109294114947084) (lf 9371954901322555981888) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 139654017663150) (lf 8707800028486463782924) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 112710479093899) (lf 1008895937198424092) (lf 112710479093899) (lf 112710479093899)) (node (lf 9002857885867424645268) (lf 8265105201110486532124) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9003002017000365523092) (lf 882790748645785614) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17249001717) (lf 8707745989688981749780) (lf 17249001717) (lf 17249001717))) (node (node (lf 7822230220957683957892) (lf 900827140743299136) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1400987) (lf 7379481350381815316524) (lf 1400987) (lf 1400987)) (node (lf 16980386013) (lf 1062939682415673380) (lf 16980386013) (lf 16980386013)) (node (lf 3416479) (lf 8707655926492527198244) (lf 3416479) (lf 3416479))) (node (node (lf 1351843) (lf 105563317338136) (lf 1351843) (lf 1351843)) (node (lf 1728707) (lf 9298113871936450363438) (lf 1728707) (lf 1728707)) (node (lf 1892455) (lf 1098986071620747332) (lf 1892455) (lf 1892455)) (node (lf 3522881) (lf 8560181059691454447664) (lf 3522881) (lf 3522881)))) (node (node (node (lf 11074183301) (lf 774702703288090648) (lf 8781713142954398154832) (lf 11074183301)) (node (lf 8781505959783715651750) (lf 7084324429206577840156) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 7449747527) (lf 7896161338824648720460) (lf 7449747527) (lf 7449747527)) (node (lf 1657384043480219696) (lf 7674584203072756809742) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 95667109314694) (lf 13423370312) (lf 95667109314694) (lf 95667109314694)) (node (lf 135802102669463) (lf 139649520484396) (lf 135802102669463) (lf 135802102669463)) (node (lf 1108003719927611542) (lf 792718756500865044) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2056315) (lf 8560027923010472411158) (lf 2056315) (lf 2056315))) (node (node (lf 819738705199775878) (lf 918844288233209928) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 12953559213) (lf 7379562415175108132908) (lf 12953559213) (lf 12953559213)) (node (lf 1153045214564942032) (lf 1130531060959739942) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3391773) (lf 8781541981979301953572) (lf 3391773) (lf 3391773))) (node (node (lf 10847144912193109418018) (lf 9297933715856727310360) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 8412634141899923931268) (lf 7822320306140008218676) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16040911015) (lf 1044949473161969744) (lf 16040911015) (lf 16040911015)) (node (lf 3490125) (lf 9003083061446384140336) (lf 3490125) (lf 3490125)))) (node (node (node (lf 11208417415) (lf 963859940656201752) (lf 11208417415) (lf 11208417415)) (node (lf 1466419) (lf 7084360458003596869660) (lf 1466419) (lf 1466419)) (node (lf 6510223437) (lf 698136016963354636) (lf 6510223437) (lf 6510223437)) (node (lf 16443662517) (lf 8560172033800502018062) (lf 16443662517) (lf 16443662517))) (node (node (lf 14161191059) (lf 17046986878) (lf 14161191059) (lf 14161191059)) (node (lf 11511056563710617616408) (lf 123157382692916) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 1549291054145536024) (lf 1130538756333289492) (lf 1549291054145536024) (lf 1549291054145536024)) (node (lf 9445872513900345131196) (lf 8560117995003019984918) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 10268893333) (lf 963886874261880899) (lf 10268893333) (lf 10268893333)) (node (lf 516151) (lf 9298077842039919706156) (lf 516151) (lf 516151)) (node (lf 1876131) (lf 1044931880975925296) (lf 1876131) (lf 1876131)) (node (lf 3211559) (lf 1153052357497307172) (lf 3211559) (lf 3211559))) (node (node (lf 11745452171) (lf 7896017195049270280216) (lf 11745452171) (lf 11745452171)) (node (lf 4899528773) (lf 7822284278442500816950) (lf 4899528773) (lf 4899528773)) (node (lf 9224444023324234301610) (lf 1071986464089030764) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3318163) (lf 8707800052675719594040) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1138821) (lf 3277175) (lf 9002947964452679057476) (lf 1138821)) (node (lf 130304007577741) (lf 7896125281440327368728) (lf 130304007577741) (lf 130304007577741)) (node (lf 15772262603) (lf 7896125303430559924288) (lf 15772262603) (lf 15772262603)) (node (lf 1135037413527748780) (lf 7231916387398939181068) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 1155085) (lf 864780749122306076) (lf 1155085) (lf 1155085)) (node (lf 101716973740181) (lf 7896107269240841109532) (lf 101716973740181) (lf 101716973740181)) (node (lf 5704818709) (lf 1098963530625744908) (lf 5704818709) (lf 5704818709)) (node (lf 16577880279) (lf 7305703368091958116372) (lf 16577880279) (lf 16577880279))) (node (node (lf 99516339658901) (lf 1144009971319988270) (lf 99516339658901) (lf 99516339658901)) (node (lf 1564861) (lf 117661435084876) (lf 1564861) (lf 1564861)) (node (lf 1810525) (lf 1130494776941264932) (lf 1810525) (lf 1810525)) (node (lf 141304358772929) (lf 9076861016248450646038) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 532509) (lf 7084252369413516525592) (lf 532509) (lf 532509)) (node (lf 9445602264933595545776) (lf 8265006131814288850990) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 6778560549) (lf 1130538758749208632) (lf 6778560549) (lf 6778560549)) (node (lf 3424567) (lf 8560118009296671146032) (lf 3424567) (lf 3424567)))) (node (node (node (lf 2483134469) (lf 3441023) (lf 1153035867104346182) (lf 2483134469)) (node (lf 91277957880799342247591950) (lf 100066027552796) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 114912724033677) (lf 8265060189303468556360) (lf 114912724033677) (lf 114912724033677)) (node (lf 7449976913) (lf 9076861010750892507148) (lf 7449976913) (lf 7449976913))) (node (node (lf 13758472325) (lf 1144003926019784732) (lf 13758472325) (lf 13758472325)) (node (lf 65424767508519) (lf 9371954881531346681884) (lf 65424767508519) (lf 65424767508519)) (node (lf 7986667603) (lf 936833944174329870) (lf 7986667603) (lf 7986667603)) (node (lf 17249001657) (lf 8707754996888236507156) (lf 17249001657) (lf 17249001657))) (node (node (lf 3691192343) (lf 954868679756505152) (lf 3691192343) (lf 3691192343)) (node (lf 1548349) (lf 9297942734051098345516) (lf 1548349) (lf 1548349)) (node (lf 14832803997) (lf 1130537657895387172) (lf 14832803997) (lf 14832803997)) (node (lf 3383707) (lf 7305739405685070168100) (lf 3383707) (lf 3383707))) (node (node (lf 1351717) (lf 117657945423896) (lf 1351717) (lf 1351717)) (node (lf 97926090784102505085681668) (lf 9298167915131978907694) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7047274535) (lf 140754334285892) (lf 7047274535) (lf 7047274535)) (node (lf 3227973) (lf 9076689893756261417008) (lf 3227973) (lf 3227973)))) (node (node (node (lf 2617368583) (lf 819738699561877528) (lf 9003083079038570184784) (lf 2617368583)) (node (lf 8781505959233624260750) (lf 7895981168451274506268) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 7449665551) (lf 9298122895628379537484) (lf 7449665551) (lf 7449665551)) (node (lf 16577896691) (lf 9076536752677232869390) (lf 16577896691) (lf 16577896691))) (node (node (lf 1450127) (lf 14227767331) (lf 1450127) (lf 1450127)) (node (lf 135801968320663) (lf 109962840309806) (lf 135801968320663) (lf 135801968320663)) (node (lf 5839167561) (lf 1130511268542185492) (lf 5839167561) (lf 5839167561)) (node (lf 2089211) (lf 6494001593950499291158) (lf 2089211) (lf 2089211))) (node (node (lf 963870386017198214) (lf 1135017065582231619) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 12685058205) (lf 8265006130714777223212) (lf 12685058205) (lf 12685058205)) (node (lf 140752589668560) (lf 1130534359494672422) (lf 140752589668560) (lf 140752589668560)) (node (lf 3359007) (lf 8560226089090658467876) (lf 3359007) (lf 3359007))) (node (node (lf 100617059360903) (lf 7084333434206809341976) (lf 100617059360903) (lf 100617059360903)) (node (lf 5839069255) (lf 9371846808334429126708) (lf 5839069255) (lf 5839069255)) (node (lf 9076870068535266164902) (lf 1071971070926241872) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3457359) (lf 7674728341350577111096) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1646727) (lf 1008889885857701912) (lf 1646727) (lf 1646727)) (node (lf 16308936883) (lf 7896017197248293535772) (lf 16308936883) (lf 16308936883)) (node (lf 15101206733) (lf 1130493675819008012) (lf 15101206733) (lf 15101206733)) (node (lf 16980549813) (lf 8560181040999756775438) (lf 16980549813) (lf 16980549813))) (node (node (lf 1220629) (lf 810742501865848876) (lf 1220629) (lf 1220629)) (node (lf 106115288719541) (lf 117659958689846) (lf 106115288719541) (lf 106115288719541)) (node (lf 1558312547454173258) (lf 1130494776001740822) (lf 1558312547454173258) (lf 1558312547454173258)) (node (lf 2089087) (lf 1153022669743390742) (lf 2089087) (lf 2089087))) (node (node (lf 101165338640532) (lf 1144030864524427348) (lf 101165338640532) (lf 101165338640532)) (node (lf 1040447) (lf 9371900847131911159852) (lf 1040447) (lf 1040447)) (node (lf 1892515) (lf 1071953478740197424) (lf 1892515) (lf 1892515)) (node (lf 3375405) (lf 9076590809066900946982) (lf 3375405) (lf 3375405))) (node (node (lf 1417261) (lf 7527091320773662916632) (lf 1417261) (lf 1417261)) (node (lf 7047028807) (lf 7896107283534492270646) (lf 7047028807) (lf 7047028807)) (node (lf 8389501005) (lf 1130538762238869612) (lf 8389501005) (lf 8389501005)) (node (lf 3309923) (lf 8781695115361749106744) (lf 3309923) (lf 3309923))))) (node (node (node (node (lf 1138823) (lf 3187075) (lf 1153049061109858372) (lf 1138823)) (node (lf 8707709976289488486564) (lf 8265096191712208519192) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1679437) (lf 7896161332227578953792) (lf 1679437) (lf 1679437)) (node (lf 8523735087) (lf 1153018271025725452) (lf 8523735087) (lf 8523735087))) (node (node (lf 42334217805837) (lf 900805692213452828) (lf 42334217805837) (lf 42334217805837)) (node (lf 134702591025317) (lf 7822338307344378200092) (lf 134702591025317) (lf 134702591025317)) (node (lf 117112149942421) (lf 698140415144149006) (lf 117112149942421) (lf 117112149942421)) (node (lf 17114783927) (lf 1153018271562596372) (lf 17114783927) (lf 17114783927))) (node (node (lf 117110136316053) (lf 1135006073083625524) (lf 117110136316053) (lf 117110136316053)) (node (lf 2056381) (lf 117661971955796) (lf 2056381) (lf 2056381)) (node (lf 6510321693) (lf 882795697320525860) (lf 6510321693) (lf 6510321693)) (node (lf 17248821441) (lf 7305658340891777351716) (lf 17248821441) (lf 17248821441))) (node (node (lf 794689) (lf 7895909108658213191704) (lf 794689) (lf 794689)) (node (lf 1153027620096901296) (lf 8265042160611307880494) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 15638241445) (lf 936856485035114564) (lf 15638241445) (lf 15638241445)) (node (lf 3309881) (lf 1153022671488221232) (lf 3309881) (lf 3309881)))) (node (node (node (lf 4630814725) (lf 109962102112323) (lf 8781713137456840015942) (lf 4630814725)) (node (lf 105015240155303) (lf 116558702215196) (lf 105015240155303) (lf 105015240155303)) (node (lf 130305886822541) (lf 8265096218100487585864) (lf 130305886822541) (lf 130305886822541)) (node (lf 7449747505) (lf 6051207674188580175886) (lf 7449747505) (lf 7449747505))) (node (node (lf 95118293049477) (lf 13087637548) (lf 95118293049477) (lf 95118293049477)) (node (lf 93696104730988573316399126) (lf 100067101294636) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 65426781003847) (lf 1062934733740933134) (lf 65426781003847) (lf 65426781003847)) (node (lf 16443580601) (lf 9076734914359372414996) (lf 16443580601) (lf 16443580601))) (node (node (lf 84023517546404981246148614) (lf 963877535526600768) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 8389140541) (lf 7822230229749414133804) (lf 8389140541) (lf 8389140541)) (node (lf 15101321431) (lf 1130500274633703462) (lf 15101321431) (lf 15101321431)) (node (lf 3260685) (lf 1153022670682914852) (lf 3260685) (lf 3260685))) (node (node (lf 10773348927598900822020) (lf 6420241640352802766872) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 117111747322053) (lf 9371765743541136310324) (lf 117111747322053) (lf 117111747322053)) (node (lf 7986798631) (lf 1130531063107223622) (lf 7986798631) (lf 7986798631)) (node (lf 3162439) (lf 8781587024572645507120) (lf 3162439) (lf 3162439)))) (node (node (node (lf 4765048839) (lf 900809545872900120) (lf 1153051262549065832) (lf 4765048839)) (node (lf 4362477615) (lf 7084333436405832597532) (lf 4362477615) (lf 4362477615)) (node (lf 1504262754050555918) (lf 9372081008709192351820) (lf 1504262754050555918) (lf 1504262754050555918)) (node (lf 2007157) (lf 8560081961807954444302) (lf 2007157) (lf 2007157))) (node (node (lf 1712269) (lf 14362894422) (lf 1712269) (lf 1712269)) (node (lf 9076626847213796245654) (lf 138550143057966) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 5839069209) (lf 1130517865612050452) (lf 5839069209) (lf 5839069209)) (node (lf 14020088513050675347548) (lf 7674638250666331865110) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1677910037) (lf 963882476215304259) (lf 1677910037) (lf 1677910037)) (node (lf 16980091037) (lf 7822320301741961707564) (lf 16980091037) (lf 16980091037)) (node (lf 827459) (lf 828759098861748272) (lf 827459) (lf 827459)) (node (lf 3211553) (lf 9076734923155465437220) (lf 3211553) (lf 3211553))) (node (node (lf 1035923583015338118) (lf 8264925054926368129048) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 127008023044231) (lf 7896161325630509187124) (lf 127008023044231) (lf 127008023044231)) (node (lf 15638241481) (lf 140754334384208) (lf 15638241481) (lf 15638241481)) (node (lf 3277145) (lf 1153029269094957112) (lf 3277145) (lf 3277145)))) (node (node (node (lf 13490135173) (lf 1135014318682636312) (lf 13490135173) (lf 13490135173)) (node (lf 8929043885775664726162) (lf 7379517370382741323804) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 5839167571) (lf 882790748511567884) (lf 5839167571) (lf 5839167571)) (node (lf 139104664461493) (lf 8707908115977032499214) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 46731190542357) (lf 900814494413422636) (lf 46731190542357) (lf 46731190542357)) (node (lf 12953526455) (lf 116561118134336) (lf 12953526455) (lf 12953526455)) (node (lf 2056413) (lf 882790749182656534) (lf 2056413) (lf 2056413)) (node (lf 14093884496544902529086) (lf 8707745990788493377558) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1286173) (lf 1135024762163740739) (lf 1286173) (lf 1286173)) (node (lf 12819292335) (lf 9298167914032467279916) (lf 12819292335) (lf 12819292335)) (node (lf 1990851) (lf 1107982275759226928) (lf 1990851) (lf 1990851)) (node (lf 3506477) (lf 8560172046994641551398) (lf 3506477) (lf 3506477))) (node (node (lf 59926672416781) (lf 9371765728147973521432) (lf 59926672416781) (lf 59926672416781)) (node (lf 7047094345) (lf 8265060179407863906358) (lf 7047094345) (lf 7047094345)) (node (lf 139104127639757) (lf 140754334629998) (lf 139104127639757) (lf 139104127639757)) (node (lf 3309929) (lf 1153051259327840312) (lf 3309929) (lf 3309929)))))) (node (node (node (node (node (lf 155653) (lf 3457393) (lf 8707755023276515573828) (lf 155653)) (node (lf 130304007577771) (lf 8265006119719660945432) (lf 130304007577771) (lf 130304007577771)) (node (lf 15638012103) (lf 7527172407557188288576) (lf 15638012103) (lf 15638012103)) (node (lf 130307497500845) (lf 6493920523659648335884) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 9597722763) (lf 774708756574732316) (lf 9597722763) (lf 9597722763)) (node (lf 31339638464533) (lf 7822284264148849655836) (lf 31339638464533) (lf 31339638464533)) (node (lf 16309182611) (lf 1130517865075179532) (lf 16309182611) (lf 16309182611)) (node (lf 65428660084791) (lf 1153051256509267982) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 86321931657363) (lf 1135001675037114412) (lf 86321931657363) (lf 86321931657363)) (node (lf 12953526425) (lf 112163608428616) (lf 12953526425) (lf 12953526425)) (node (lf 1826971) (lf 1044920335768289302) (lf 1826971) (lf 1826971)) (node (lf 9445881521099197104318) (lf 1153030366324899862) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 990878240020267148) (lf 1144052852273938499) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4362575929) (lf 7379517380278345973806) (lf 4362575929) (lf 4362575929)) (node (lf 7852597349) (lf 1130511270958104632) (lf 7852597349) (lf 7852597349)) (node (lf 3522863) (lf 8781541983078813581350) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1335435) (lf 3441021) (lf 1153052359644790852) (lf 1335435)) (node (lf 1433647) (lf 9371909843336049639448) (lf 1433647) (lf 1433647)) (node (lf 100344827939109294114947140) (lf 9298122889031309770816) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 139654017663206) (lf 8781532961585907662860) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 11610988683) (lf 954870333855924252) (lf 11610988683) (lf 11610988683)) (node (lf 9002857885867424759956) (lf 8265096193911231774748) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 990909030104334484) (lf 792718756098211854) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 140204310323415) (lf 7305793440084505690132) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 7822122132367603810436) (lf 1135007172595253302) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1466539) (lf 138552827412566) (lf 1466539) (lf 1466539)) (node (lf 8389369885) (lf 1130517866685792292) (lf 8389369885) (lf 8389369885)) (node (lf 3285391) (lf 7305703376888051138596) (lf 3285391) (lf 3285391))) (node (node (lf 1297089473536032792) (lf 95667712540696) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 1614019) (lf 9371864819434403758126) (lf 1614019) (lf 1614019)) (node (lf 16443547813) (lf 1130533261996294212) (lf 16443547813) (lf 16443547813)) (node (lf 3350935) (lf 8781532981377116962864) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10000375941) (lf 10201096216) (lf 1153055658313941062) (lf 10000375941)) (node (lf 131403384938639) (lf 6420241642551826022428) (lf 131403384938639) (lf 131403384938639)) (node (lf 8707854107422429315212) (lf 9298167929425630068808) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1657385143260479568) (lf 6789140487533087719438) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 385039) (lf 12886237248) (lf 385039) (lf 385039)) (node (lf 135802505339063) (lf 117659287601196) (lf 135802505339063) (lf 135802505339063)) (node (lf 1108007568553951430) (lf 1130485979774369812) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 135256306679992) (lf 6493992586751244533782) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 118209782161559) (lf 1135014321366990912) (lf 118209782161559) (lf 118209782161559)) (node (lf 8389107757) (lf 7084369473998944649260) (lf 8389107757) (lf 8389107757)) (node (lf 794705) (lf 936839992360697894) (lf 794705) (lf 794705)) (node (lf 3162391) (lf 7674737337554715590692) (lf 3162391) (lf 3162391))) (node (node (lf 1026915284114751620) (lf 7822194189957278826520) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 117111747289221) (lf 8265006135112823734324) (lf 117111747289221) (lf 117111747289221)) (node (lf 15638257831) (lf 1130537660177088582) (lf 15638257831) (lf 15638257831)) (node (lf 3375437) (lf 9003074054247129382960) (lf 3375437) (lf 3375437)))) (node (node (node (lf 10134610055) (lf 954852741401444376) (lf 1153055660864077932) (lf 10134610055)) (node (lf 12953460911) (lf 8264925057125391384604) (lf 12953460911) (lf 12953460911)) (node (lf 663625) (lf 9372081013107238862932) (lf 663625) (lf 663625)) (node (lf 13724936101521842143284) (lf 8707691943194918322190) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 1543675923) (lf 16912769148) (lf 1543675923) (lf 1543675923)) (node (lf 31339772813337) (lf 112162266251316) (lf 31339772813337) (lf 31339772813337)) (node (lf 1549291054145634376) (lf 1071941933398343700) (lf 1549291054145634376) (lf 1549291054145634376)) (node (lf 141304224719085) (lf 1153018271696814102) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 204821) (lf 1144026466477916236) (lf 204821) (lf 204821)) (node (lf 532543) (lf 7822338316140471222316) (lf 532543) (lf 532543)) (node (lf 1925349) (lf 1130512369932877872) (lf 1925349) (lf 1925349)) (node (lf 3309861) (lf 9076861023945032040484) (lf 3309861) (lf 3309861))) (node (node (lf 11745468587) (lf 7379508360984463310872) (lf 11745468587) (lf 11745468587)) (node (lf 1035945575395639430) (lf 9371954894725486215220) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040943819) (lf 1130537662458789992) (lf 16040943819) (lf 16040943819)) (node (lf 3473755) (lf 9076689898154307928120) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 155659) (lf 3162487) (lf 8560226106682844512324) (lf 155659)) (node (lf 97318390243469) (lf 7896107267041817853976) (lf 97318390243469) (lf 97318390243469)) (node (lf 15638077641) (lf 9298059838636526469184) (lf 15638077641) (lf 15638077641)) (node (lf 1067481769849749676) (lf 7674584201973245181964) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 13624270987) (lf 783712101566103580) (lf 13624270987) (lf 13624270987)) (node (lf 93091568025198314593337364) (lf 9371810766343270563868) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 64327135158341) (lf 1130533258238197772) (lf 64327135158341) (lf 64327135158341)) (node (lf 13798700558169410289718) (lf 7674584206371291693076) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 117108525670547) (lf 918829992434565166) (lf 117108525670547) (lf 117108525670547)) (node (lf 417835) (lf 138551887888456) (lf 417835) (lf 417835)) (node (lf 2056395) (lf 1130538756467507222) (lf 2056395) (lf 2056395)) (node (lf 141304359002305) (lf 1153035863883120662) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 188431) (lf 6420169582758764707864) (lf 188431) (lf 188431)) (node (lf 141300197728433) (lf 7527136368864564609070) (lf 141300197728433) (lf 141300197728433)) (node (lf 7315693605) (lf 1130533261190987832) (lf 7315693605) (lf 7315693605)) (node (lf 3424565) (lf 7231952435987167510576) (lf 3424565) (lf 3424565)))) (node (node (node (lf 7158066364012550996100) (lf 3359103) (lf 8781587036667273412678) (lf 7158066364012550996100)) (node (lf 25841409253391) (lf 94568469331996) (lf 25841409253391) (lf 25841409253391)) (node (lf 100344827939107644646129676) (lf 9372081002112122585152) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 139654017630382) (lf 1153035863212032012) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 112711552835723) (lf 1008913529384468508) (lf 112711552835723) (lf 112711552835723)) (node (lf 1499191) (lf 9298122869240100470812) (lf 1499191) (lf 1499191)) (node (lf 1098999269653250196) (lf 1130511268139532302) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 16577896681) (lf 8781532965983954173972) (lf 16577896681) (lf 16577896681))) (node (node (lf 7822230220957885309060) (lf 918839888039215168) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 2056363) (lf 7527055302971760164908) (lf 2056363) (lf 2056363)) (node (lf 15101304989) (lf 1130533259848810532) (lf 15101304989) (lf 15101304989)) (node (lf 3482023) (lf 8781442902787499622436) (lf 3482023) (lf 3482023))) (node (node (lf 1368227) (lf 109961363914776) (lf 1368227) (lf 1368227)) (node (lf 1613893) (lf 9371900848231422787630) (lf 1613893) (lf 1613893)) (node (lf 7449944167) (lf 1130537660042870852) (lf 7449944167) (lf 7449944167)) (node (lf 3547567) (lf 8707755012281399296048) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221666949) (lf 783715955561054232) (lf 9003074071839315427408) (lf 13221666949)) (node (lf 8781442908838841073806) (lf 7379472334386467536924) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 5436399631) (lf 8265096220299510841420) (lf 5436399631) (lf 5436399631)) (node (lf 7986913395) (lf 8560027918612425900046) (lf 7986913395) (lf 7986913395))) (node (node (lf 1171597) (lf 13690830883) (lf 1171597) (lf 1171597)) (node (lf 100617327796375) (lf 98967723868206) (lf 100617327796375) (lf 100617327796375)) (node (lf 1108007568553853078) (lf 1130500273425743892) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1024123) (lf 8781388851895389683734) (lf 1024123) (lf 1024123))) (node (node (lf 963853893275631750) (lf 963880282359513160) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 12953559197) (lf 7527136367765052981292) (lf 12953559197) (lf 12953559197)) (node (lf 123709958095056) (lf 1062940781927301158) (lf 123709958095056) (lf 123709958095056)) (node (lf 3473693) (lf 9002902910864219226148) (lf 3473693) (lf 3473693))) (node (node (lf 10847144907794593103878) (lf 9371720692151699734552) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8412670170696942895236) (lf 7896107282434980642868) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16577781959) (lf 1130531063778312272) (lf 16577781959) (lf 16577781959)) (node (lf 3539277) (lf 1153052358302613552) (lf 3539277) (lf 3539277)))) (node (node (node (lf 13355901063) (lf 963853888912908312) (lf 13355901063) (lf 13355901063)) (node (lf 3691421747) (lf 7379508363183486566428) (lf 3691421747) (lf 3691421747)) (node (lf 6510223433) (lf 698139315498287116) (lf 6510223433) (lf 6510223433)) (node (lf 139104664576181) (lf 8707745986390446866446) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 12013723795) (lf 17047249022) (lf 12013723795) (lf 12013723795)) (node (lf 1405154423445291032) (lf 105565330604086) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 1549291054011318296) (lf 140754333892628) (lf 1549291054011318296) (lf 1549291054011318296)) (node (lf 9445872513900345000124) (lf 8707691947592964833302) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 101715094462613) (lf 963886881576763476) (lf 101715094462613) (lf 101715094462613)) (node (lf 8523341879) (lf 9371864818334892130348) (lf 8523341879) (lf 8523341879)) (node (lf 1925351) (lf 1130531061630828592) (lf 1925351) (lf 1925351)) (node (lf 3260711) (lf 6789194543922755797030) (lf 3260711) (lf 3260711))) (node (node (lf 15772016811) (lf 8264952076524132401176) (lf 15772016811) (lf 15772016811)) (node (lf 57729259987013) (lf 7896071254737473241142) (lf 57729259987013) (lf 57729259987013)) (node (lf 1941613) (lf 1130534364192292972) (lf 1941613) (lf 1941613)) (node (lf 3514795) (lf 8781587028970692018232) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1204357) (lf 3309943) (lf 1153035866970128452) (lf 1204357)) (node (lf 130304812884133) (lf 9298077831044803428376) (lf 130304812884133) (lf 130304812884133)) (node (lf 13758980235) (lf 8265060184905422045248) (lf 13758980235) (lf 13758980235)) (node (lf 1957999) (lf 7305703363693911605260) (lf 1957999) (lf 1957999))) (node (node (lf 24740957888523) (lf 864776894858919964) (lf 24740957888523) (lf 24740957888523)) (node (lf 103916265447589) (lf 8265042150715703230492) (lf 103916265447589) (lf 103916265447589)) (node (lf 7852433429) (lf 1130537656284774412) (lf 7852433429) (lf 7852433429)) (node (lf 16577880247) (lf 8560081965106489327636) (lf 16577880247) (lf 16577880247))) (node (node (lf 117108525703317) (lf 864790088998453300) (lf 117108525703317) (lf 117108525703317)) (node (lf 1548467) (lf 123158993305676) (lf 1548467) (lf 1548467)) (node (lf 6510321749) (lf 792723704772952100) (lf 6510321749) (lf 6510321749)) (node (lf 17249050849) (lf 1153051257046138902) (lf 17249050849) (lf 17249050849))) (node (node (lf 794653) (lf 7379400274593406222360) (lf 794653) (lf 794653)) (node (lf 1153027620231151800) (lf 9298023799943902789678) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15906709733) (lf 140754334187576) (lf 15906709733) (lf 15906709733)) (node (lf 3178809) (lf 8707691961886615994416) (lf 3178809) (lf 3178809)))) (node (node (node (lf 4630618117) (lf 3473791) (lf 8707908146763358076998) (lf 4630618117)) (node (lf 91277957943850287122169870) (lf 105563585773596) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 130306960662733) (lf 9298077857433082495048) (lf 130306960662733) (lf 130306960662733)) (node (lf 7449976881) (lf 1153051256375050252) (lf 7449976881) (lf 7449976881))) (node (node (lf 11611119757) (lf 1144000075715338268) (lf 11611119757) (lf 11611119757)) (node (lf 65424767508503) (lf 9372080982320913285148) (lf 65424767508503) (lf 65424767508503)) (node (lf 7986667591) (lf 1130517865209397262) (lf 7986667591) (lf 7986667591)) (node (lf 16577798329) (lf 8560226080294565445652) (lf 16577798329) (lf 16577798329))) (node (node (lf 5838675991) (lf 954870336271843392) (lf 5838675991) (lf 5838675991)) (node (lf 4362575925) (lf 7084360466799689891884) (lf 4362575925) (lf 4362575925)) (node (lf 16980353229) (lf 1130538757407031332) (lf 16980353229) (lf 16980353229)) (node (lf 3178765) (lf 7674674287159932289060) (lf 3178765) (lf 3178765))) (node (node (lf 10773132750418740527108) (lf 123155503644696) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 97926681079912863791333380) (lf 9371954891426951331886) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7449927751) (lf 936857584546742342) (lf 7449927751) (lf 7449927751)) (node (lf 3260741) (lf 1153030368069730352) (lf 3260741) (lf 3260741)))) (node (node (node (lf 4764852231) (lf 864780748853870616) (lf 1153055658985029712) (lf 4764852231)) (node (lf 1450033) (lf 8264916049926136627228) (lf 1450033) (lf 1450033)) (node (lf 1504262754050588742) (lf 9371909871923351961676) (lf 1504262754050588742) (lf 1504262754050588742)) (node (lf 16443662515) (lf 1153011674090078222) (lf 16443662515) (lf 16443662515))) (node (node (lf 1712271) (lf 14228414548) (lf 1712271) (lf 1712271)) (node (lf 7010591510958326464662) (lf 112161863598126) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 5839167513) (lf 891797948303196180) (lf 5839167513) (lf 5839167513)) (node (lf 2056435) (lf 8707610882799672016918) (lf 2056435) (lf 2056435))) (node (node (lf 963870385950048390) (lf 1144024264971190339) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 16980091061) (lf 9298023798844391161900) (lf 16980091061) (lf 16980091061)) (node (lf 140752589652176) (lf 1130537658029604902) (lf 140752589652176) (lf 140752589652176)) (node (lf 3473695) (lf 8707800041680603316260) (lf 3473695) (lf 3473695))) (node (node (lf 127005875364007) (lf 7527055291976643887128) (lf 127005875364007) (lf 127005875364007)) (node (lf 5839052807) (lf 7822338320538517733428) (lf 5839052807) (lf 5839052807)) (node (lf 1908841) (lf 1130534362313244752) (lf 1908841) (lf 1908841)) (node (lf 3539279) (lf 8560172056890246201400) (lf 3539279) (lf 3539279)))) (node (node (node (lf 13490135175) (lf 1008913529116033048) (lf 13490135175) (lf 13490135175)) (node (lf 12282388627) (lf 8264952078723155656732) (lf 12282388627) (lf 12282388627)) (node (lf 15101206729) (lf 747682759690207244) (lf 15101206729) (lf 15101206729)) (node (lf 16443547861) (lf 8707754993589701623822) (lf 16443547861) (lf 16443547861))) (node (node (lf 15944596496403) (lf 864785697394393132) (lf 15944596496403) (lf 15944596496403)) (node (lf 101717107974297) (lf 123157516910646) (lf 101717107974297) (lf 101717107974297)) (node (lf 1827037) (lf 792718756635082774) (lf 1827037) (lf 1827037)) (node (lf 1720444884832141422) (lf 7305793441184017317910) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 1286299) (lf 1144030862041055299) (lf 1286299) (lf 1286299)) (node (lf 12953575607) (lf 8265105209906579554348) (lf 12953575607) (lf 12953575607)) (node (lf 1990891) (lf 1130534360165761072) (lf 1990891) (lf 1990891)) (node (lf 3391789) (lf 8707691956389057855526) (lf 3391789) (lf 3391789))) (node (node (lf 24741897609229) (lf 7896026202248525037592) (lf 24741897609229) (lf 24741897609229)) (node (lf 5436416069) (lf 8265042165009354391606) (lf 5436416069) (lf 5436416069)) (node (lf 8389500973) (lf 140754334613612) (lf 8389500973) (lf 8389500973)) (node (lf 3178857) (lf 8781713129760258621496) (lf 3178857) (lf 3178857))))) (node (node (node (node (lf 1204359) (lf 3219847) (lf 8781713136357328388164) (lf 1204359)) (node (lf 8707655931444491223180) (lf 9298113859841822457880) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 59928820162629) (lf 8265096213702441074752) (lf 59928820162629) (lf 59928820162629)) (node (lf 909359) (lf 8560117989505461846028) (lf 909359) (lf 909359))) (node (node (lf 9887652997285959254020) (lf 918823944650850332) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 134702591025301) (lf 7896125283639350624284) (lf 134702591025301) (lf 134702591025301)) (node (lf 134705007206597) (lf 738675560569667598) (lf 134705007206597) (lf 134705007206597)) (node (lf 16577781975) (lf 7231952420594004721684) (lf 16577781975) (lf 16577781975))) (node (node (lf 99516339626117) (lf 1144013272338382900) (lf 99516339626117) (lf 99516339626117)) (node (lf 1564851) (lf 123159530176596) (lf 1564851) (lf 1564851)) (node (lf 6241820749) (lf 1130511269615927332) (lf 6241820749) (lf 6241820749)) (node (lf 1157564759124213952) (lf 7674593222366639472676) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 4362313753) (lf 8264843990133075312664) (lf 4362313753) (lf 4362313753)) (node (lf 565315) (lf 9298059828740921819182) (lf 565315) (lf 565315)) (node (lf 16443613413) (lf 1130517868833275972) (lf 16443613413) (lf 16443613413)) (node (lf 3359035) (lf 7305793455477668479024) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1155205) (lf 734172511369134104) (lf 9076861042636729712710) (lf 1155205)) (node (lf 97318524477583) (lf 117658213859356) (lf 97318524477583) (lf 97318524477583)) (node (lf 8707854109071898132676) (lf 9371900862525073948744) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7315726417) (lf 8707538820807587446798) (lf 7315726417) (lf 7315726417))) (node (node (lf 112710479093893) (lf 11678277678) (lf 112710479093893) (lf 112710479093893)) (node (lf 101717107957927) (lf 105564659515436) (lf 101717107957927) (lf 101717107957927)) (node (lf 65426781003799) (lf 1071941932995690510) (lf 65426781003799) (lf 65426781003799)) (node (lf 17248886969) (lf 8707908119275567382548) (lf 17248886969) (lf 17248886969))) (node (node (lf 100615582834835) (lf 1008911880586788928) (lf 100615582834835) (lf 100615582834835)) (node (lf 4094074925) (lf 7896017206044386557996) (lf 4094074925) (lf 4094074925)) (node (lf 17114603743) (lf 1130504672680280102) (lf 17114603743) (lf 17114603743)) (node (lf 3293453) (lf 7305793448880598712356) (lf 3293453) (lf 3293453))) (node (node (lf 88255274414894044026257412) (lf 6641602569237720039448) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 125907840344261) (lf 7379562419573154644020) (lf 125907840344261) (lf 125907840344261)) (node (lf 6912794663) (lf 1062958374113345606) (lf 6912794663) (lf 6912794663)) (node (lf 3211591) (lf 8707908134668730171440) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1171591) (lf 900803493190197272) (lf 1153052362060709992) (lf 1171591)) (node (lf 4362477613) (lf 7379481341585722294300) (lf 4362477613) (lf 4362477613)) (node (lf 1712209) (lf 9298122900026426048596) (lf 1712209) (lf 1712209)) (node (lf 68727329415221) (lf 8707655914397899292686) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 14027202701) (lf 15033172003) (lf 14027202701) (lf 14027202701)) (node (lf 9076653869361651826838) (lf 139649654702126) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510256201) (lf 1044920335634071572) (lf 6510256201) (lf 6510256201)) (node (lf 14020088513050675347516) (lf 8560081966206000955414) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 3825410071) (lf 1008918477656555596) (lf 3825410071) (lf 3825410071)) (node (lf 9298023808193998979228) (lf 7896107278036934131756) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 827427) (lf 1130504673351368752) (lf 827427) (lf 827427)) (node (lf 3178789) (lf 1153035864822644772) (lf 3178789) (lf 3178789))) (node (node (lf 1035927981061849222) (lf 9297942723055982067736) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1035945575462789314) (lf 8265096207105371308084) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 128108541542600) (lf 1062977065811017832) (lf 128108541542600) (lf 128108541542600)) (node (lf 3293529) (lf 7674737348549831868472) (lf 3293529) (lf 3293529)))) (node (node (node (lf 1646745) (lf 1144003925751349272) (lf 1646745) (lf 1646745)) (node (lf 1482805) (lf 7527091322972686172188) (lf 1482805) (lf 1482805)) (node (lf 14430150867) (lf 1130511268005314572) (lf 14430150867) (lf 14430150867)) (node (lf 134705544077493) (lf 8781695092272004923406) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 46732801155093) (lf 918828892922937388) (lf 46732801155093) (lf 46732801155093)) (node (lf 12416639129) (lf 117660629778496) (lf 12416639129) (lf 12416639129)) (node (lf 1810587) (lf 1130511268676403222) (lf 1810587) (lf 1810587)) (node (lf 141304358953199) (lf 1153029266813255702) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 1946329101) (lf 1144031961552699459) (lf 1946329101) (lf 1946329101)) (node (lf 17114325175) (lf 9371954890327439704108) (lf 17114325175) (lf 17114325175)) (node (lf 1990819) (lf 1130538758212337712) (lf 1990819) (lf 1990819)) (node (lf 3359023) (lf 8781532975879558823974) (lf 3359023) (lf 3359023))) (node (node (lf 59926403915789) (lf 7379562404179991855128) (lf 59926403915789) (lf 59926403915789)) (node (lf 114912455614661) (lf 8265105215404137693238) (lf 114912455614661) (lf 114912455614661)) (node (lf 139104127639725) (lf 1130538762775740532) (lf 139104127639725) (lf 139104127639725)) (node (lf 3342697) (lf 1153052358839484472) (lf 3342697) (lf 3342697)))))) (node (node (node (node (node (lf 90119) (lf 3482023) (lf 8781541999571487998020) (lf 90119)) (node (lf 130303739125925) (lf 9298023787849274884120) (lf 130303739125925) (lf 130303739125925)) (node (lf 128107132035269) (lf 7822320312737077985344) (lf 128107132035269) (lf 128107132035269)) (node (lf 139104127393965) (lf 6493992581253686394892) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 11476770955) (lf 774704902311346204) (lf 11476770955) (lf 11476770955)) (node (lf 64325255864357) (lf 7896071240443822080028) (lf 64325255864357) (lf 64325255864357)) (node (lf 1744981) (lf 1044920335097200652) (lf 1744981) (lf 1744981)) (node (lf 69826975031351) (lf 1153003977911222292) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 99516071190675) (lf 1135014320024813612) (lf 99516071190675) (lf 99516071190675)) (node (lf 864792845495992472) (lf 116561655005256) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1728715) (lf 1130531059885998102) (lf 1728715) (lf 1728715)) (node (lf 9408965512754617893054) (lf 8560226081394077073430) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 990895282651873428) (lf 1144052856904466556) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 4362543153) (lf 7896026214343152943150) (lf 4362543153) (lf 4362543153)) (node (lf 7047258181) (lf 1130512370469748792) (lf 7047258181) (lf 7047258181)) (node (lf 3244337) (lf 8707800042780114944038) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1597579) (lf 3473789) (lf 1153055658179723332) (lf 1597579)) (node (lf 26941189316623) (lf 9298167903037351002136) (lf 26941189316623) (lf 26941189316623)) (node (lf 100344237589254090412032012) (lf 9371909865326282195008) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1144045712696983726) (lf 8560181039900245147660) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 13758472331) (lf 963859940924637212) (lf 13758472331) (lf 13758472331)) (node (lf 9002839869819446395028) (lf 9298113862040845713436) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1098999269653364884) (lf 1130500273023090702) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 140204310192311) (lf 7674728321559367811092) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 7822230220957885309074) (lf 900825489529700416) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1466523) (lf 138553498501216) (lf 1466523) (lf 1466523)) (node (lf 15101305045) (lf 1044925283906158628) (lf 15101305045) (lf 15101305045)) (node (lf 3293443) (lf 7674638258362913259556) (lf 3293443) (lf 3293443))) (node (node (lf 303139) (lf 98966247473176) (lf 303139) (lf 303139)) (node (lf 1630403) (lf 7896161322331974303790) (lf 1630403) (lf 1630403)) (node (lf 15369543845) (lf 1071964473856475204) (lf 15369543845) (lf 15369543845)) (node (lf 3375425) (lf 1153029268558086192) (lf 3375425) (lf 3375425)))) (node (node (node (lf 11074117765) (lf 13087473688) (lf 8707908152260916215888) (lf 11074117765)) (node (lf 131404458745999) (lf 6641602571436743295004) (lf 131404458745999) (lf 131404458745999)) (node (lf 8707854109071898083468) (lf 9371954905720602493000) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1657385143260479536) (lf 7231862345302922264590) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 11745222795) (lf 13087801408) (lf 11745222795) (lf 11745222795)) (node (lf 101717107859607) (lf 123156845821996) (lf 101717107859607) (lf 101717107859607)) (node (lf 999917328870719638) (lf 1130493676355878932) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 140753999036600) (lf 7305649325995941199894) (lf 140753999036600) (lf 140753999036600))) (node (node (lf 118209782145171) (lf 1144019869408149568) (lf 118209782145171) (lf 118209782145171)) (node (lf 8389107741) (lf 7379517379178834346028) (lf 8389107741) (lf 8389107741)) (node (lf 141302345490641) (lf 1130517866820010022) (lf 141302345490641) (lf 141302345490641)) (node (lf 3277079) (lf 8560181053094384680996) (lf 3277079) (lf 3277079))) (node (node (lf 1026919682161262724) (lf 7895981166252251250712) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 8412670172896167502018) (lf 9298023803242437673012) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16577847527) (lf 1130538759688732742) (lf 16577847527) (lf 16577847527)) (node (lf 3391821) (lf 9076861030542101807152) (lf 3391821) (lf 3391821)))) (node (node (node (lf 11208351879) (lf 954846689523949592) (lf 11208351879) (lf 11208351879)) (node (lf 12953460909) (lf 9297942725255005323292) (lf 12953460909) (lf 12953460909)) (node (lf 794705) (lf 9372081014206750490710) (lf 794705) (lf 794705)) (node (lf 16980549875) (lf 1153022669206519822) (lf 16980549875) (lf 16980549875))) (node (node (lf 10134659219) (lf 16912449603) (lf 10134659219) (lf 10134659219)) (node (lf 35737953558553) (lf 116560312827956) (lf 35737953558553) (lf 35737953558553)) (node (lf 1549291054145634328) (lf 1130534358286712852) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 141304224653533) (lf 7305739397988488773654) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 3825410069) (lf 1144026463994478659) (lf 3825410069) (lf 3825410069)) (node (lf 8523358271) (lf 7896125292435443646508) (lf 8523358271) (lf 8523358271)) (node (lf 1990885) (lf 936845489918836784) (lf 1990885) (lf 1990885)) (node (lf 3326245) (lf 1153051257985663012) (lf 3326245) (lf 3326245))) (node (node (lf 11611234443) (lf 7527082313574408159256) (lf 11611234443) (lf 11611234443)) (node (lf 1646665) (lf 7379562420672666271798) (lf 1646665) (lf 1646665)) (node (lf 16040943787) (lf 1130538761970434152) (lf 16040943787) (lf 16040943787)) (node (lf 3490139) (lf 1153030368606601272) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211639) (lf 8707800059272789360708) (lf 77978150488493595035746308)) (node (lf 130304007577765) (lf 8265042148516679974936) (lf 130304007577765) (lf 130304007577765)) (node (lf 1044949476249747652) (lf 9371846814931498893376) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1135037413930401964) (lf 8781388846397831544844) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 13624500363) (lf 810737553593761820) (lf 13624500363) (lf 13624500363)) (node (lf 93091568025196665124454420) (lf 7527172387765978988572) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 46734814781461) (lf 1071941932861472780) (lf 46734814781461) (lf 46734814781461)) (node (lf 13798732086115580952630) (lf 8781388850795878055956) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 117110136283283) (lf 1008901984982138926) (lf 117110136283283) (lf 117110136283283)) (node (lf 1007659) (lf 139651399532616) (lf 1007659) (lf 1007659)) (node (lf 1663131) (lf 140754333909014) (lf 1663131) (lf 1663131)) (node (lf 17249067233) (lf 8707908120375079010326) (lf 17249067233) (lf 17249067233))) (node (node (lf 157234323701774) (lf 6641530511643681980440) (lf 157234323701774) (lf 157234323701774)) (node (lf 141300197695665) (lf 7822284274044454305838) (lf 141300197695665) (lf 141300197695665)) (node (lf 7852564549) (lf 1130534360702631992) (lf 7852564549) (lf 7852564549)) (node (lf 3506485) (lf 7305739412282139934768) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1089541) (lf 3383707) (lf 9002947965552190685254) (lf 1089541)) (node (lf 61026049777679) (lf 95667980976156) (lf 61026049777679) (lf 61026049777679)) (node (lf 100344827939109294114897932) (lf 7822338331533634011208) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1144045712696983726) (lf 1153049057351761932) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 10537246853) (lf 1134992876326379548) (lf 10537246853) (lf 10537246853)) (node (lf 31339772796967) (lf 9371909845535072895004) (lf 31339772796967) (lf 31339772796967)) (node (lf 1761367) (lf 891797947900542990) (lf 1761367) (lf 1761367)) (node (lf 16577896633) (lf 7674737328758622568468) (lf 16577896633) (lf 16577896633))) (node (node (lf 1237015) (lf 918839882200670272) (lf 1237015) (lf 1237015)) (node (lf 2056347) (lf 7822203208151649861676) (lf 2056347) (lf 2056347)) (node (lf 14832804045) (lf 1071946881670430756) (lf 14832804045) (lf 14832804045)) (node (lf 3514795) (lf 9076590807967389319204) (lf 3514795) (lf 3514795))) (node (node (lf 1400995) (lf 112160387203096) (lf 1400995) (lf 1400995)) (node (lf 46734412161093) (lf 9298122879135705120814) (lf 46734412161093) (lf 46734412161093)) (node (lf 7986815079) (lf 1130538759554515012) (lf 7986815079) (lf 7986815079)) (node (lf 3178821) (lf 8781541988576371720240) (lf 3178821) (lf 3178821)))) (node (node (node (lf 13221798021) (lf 810737553325326360) (lf 9076861048134287851600) (lf 13221798021)) (node (lf 8781505959783715651726) (lf 7527046286976412385308) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 7449747471) (lf 9298113888429124780108) (lf 7449747471) (lf 7449747471)) (node (lf 7852679219) (lf 8781388847497343172622) (lf 7852679219) (lf 7852679219))) (node (node (lf 11879440525) (lf 13691543628) (lf 11879440525) (lf 11879440525)) (node (lf 135801968418983) (lf 100067235512366) (lf 135801968418983) (lf 135801968418983)) (node (lf 9076798001593970114710) (lf 1130504671472320532) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1040507) (lf 9076536757075279380502) (lf 1040507) (lf 1040507))) (node (node (lf 963870386017198226) (lf 963880277192015939) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 16980123837) (lf 7822284272944942678060) (lf 16980123837) (lf 16980123837)) (node (lf 140752589668572) (lf 1130533259983028262) (lf 140752589668572) (lf 140752589668572)) (node (lf 3490077) (lf 9076689887159191650340) (lf 3490077) (lf 3490077))) (node (node (lf 10847144912192639614982) (lf 6641611576436974796824) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 8412670172895966150788) (lf 8265042163909842763828) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16577781927) (lf 1062963871671484496) (lf 16577781927) (lf 16577781927)) (node (lf 3359055) (lf 1153056756349190192) (lf 3359055) (lf 3359055)))) (node (node (node (lf 13356032135) (lf 963877532842246168) (lf 13356032135) (lf 13356032135)) (node (lf 12282405043) (lf 7527082315773431414812) (lf 12282405043) (lf 12282405043)) (node (lf 123709085556937) (lf 1130484879725854732) (lf 123709085556937) (lf 123709085556937)) (node (lf 16980549861) (lf 8781532962685419290638) (lf 16980549861) (lf 16980549861))) (node (node (lf 14161207443) (lf 783720904101576748) (lf 14161207443) (lf 14161207443)) (node (lf 1405158271937331224) (lf 109963377180726) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 761931) (lf 1130493676490096662) (lf 761931) (lf 761931)) (node (lf 9445872513899808129212) (lf 8781478923887937257494) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 12416393367) (lf 1008922877850550356) (lf 12416393367) (lf 12416393367)) (node (lf 516143) (lf 8265096202707324796972) (lf 516143) (lf 516143)) (node (lf 1990887) (lf 1062946279485440048) (lf 1990887) (lf 1990887)) (node (lf 3309863) (lf 8560081975002093977638) (lf 3309863) (lf 3309863))) (node (node (lf 15771984011) (lf 9297969744653746339864) (lf 15771984011) (lf 15771984011)) (node (lf 5436416071) (lf 8265006136212335362102) (lf 5436416071) (lf 5436416071)) (node (lf 8389501035) (lf 1130537662727225452) (lf 8389501035) (lf 8389501035)) (node (lf 3162467) (lf 1153035866164822072) (lf 3162467) (lf 3162467))))) (node (node (node (node (lf 1335429) (lf 3342711) (lf 8707908145663846449220) (lf 1335429)) (node (lf 130303739076749) (lf 9371864807339775852568) (lf 130303739076749) (lf 130303739076749)) (node (lf 15772246155) (lf 9298077853035035983936) (lf 15772246155) (lf 15772246155)) (node (lf 909419) (lf 7674638245168773726220) (lf 909419) (lf 909419))) (node (node (lf 42333143932939) (lf 878307490923020316) (lf 42333143932939) (lf 42333143932939)) (node (lf 103916265447573) (lf 9298059818845317169180) (lf 103916265447573) (lf 103916265447573)) (node (lf 64327135043605) (lf 140747891376140) (lf 64327135043605) (lf 64327135043605)) (node (lf 17114783975) (lf 8707655917696434176020) (lf 17114783975) (lf 17114783975))) (node (node (lf 99516071190661) (lf 900818892459933748) (lf 99516071190661) (lf 99516071190661)) (node (lf 1548459) (lf 138552156323916) (lf 1548459) (lf 1548459)) (node (lf 6510321741) (lf 1130500274499485732) (lf 6510321741) (lf 6510321741)) (node (lf 17249050817) (lf 1153055655092715542) (lf 17249050817) (lf 17249050817))) (node (node (lf 532505) (lf 7526974227183351070744) (lf 532505) (lf 532505)) (node (lf 1153027620231151792) (lf 7527172397661583638574) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 16443580645) (lf 891820488761327684) (lf 16443580645) (lf 16443580645)) (node (lf 3211577) (lf 8781478938181588418608) (lf 3211577) (lf 3211577)))) (node (node (node (lf 2483200005) (lf 3506559) (lf 8781695123058330501190) (lf 2483200005)) (node (lf 91277957943850287122137102) (lf 109961632350236) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 130306155323533) (lf 9371864833728054919240) (lf 130306155323533) (lf 130306155323533)) (node (lf 7449944145) (lf 6051198666989325418510) (lf 7449944145) (lf 7449944145))) (node (node (lf 13758603405) (lf 1144021518205829148) (lf 13758603405) (lf 13758603405)) (node (lf 65424633159703) (lf 95669054717996) (lf 65424633159703) (lf 65424633159703)) (node (lf 5839052823) (lf 1044920335231418382) (lf 5839052823) (lf 5839052823)) (node (lf 17248985321) (lf 8707800032884510294036) (lf 17248985321) (lf 17248985321))) (node (node (lf 47832447000599) (lf 963875884313002048) (lf 47832447000599) (lf 47832447000599)) (node (lf 4362575917) (lf 7379508371979579588652) (lf 4362575917) (lf 4362575917)) (node (lf 14832738461) (lf 140754334023716) (lf 14832738461) (lf 14832738461)) (node (lf 3195149) (lf 8707691955289546227748) (lf 3195149) (lf 3195149))) (node (node (lf 10773348927599370608674) (lf 138548666662936) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 97926681115941660810297348) (lf 7896026217641687826484) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7449927719) (lf 1130517868967493702) (lf 7449927719) (lf 7449927719)) (node (lf 3293509) (lf 8560226095687728234544) (lf 3293509) (lf 3293509)))) (node (node (node (lf 2617434119) (lf 864774695835664408) (lf 8781713156148537688168) (lf 2617434119)) (node (lf 35737416622125) (lf 9297933718055750565916) (lf 35737416622125) (lf 35737416622125)) (node (lf 1504246260973486094) (lf 9298167931624653324364) (lf 1504246260973486094) (lf 1504246260973486094)) (node (lf 16577880243) (lf 7231916388498450808846) (lf 16577880243) (lf 16577880243))) (node (node (lf 14027202703) (lf 14227767363) (lf 14027202703) (lf 14027202703)) (node (lf 9076653869361651925158) (lf 117659421818926) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510272585) (lf 1130512368053829652) (lf 6510272585) (lf 6510272585)) (node (lf 2056427) (lf 6789194535126662774806) (lf 2056427) (lf 2056427))) (node (node (lf 1253401) (lf 954875276826345539) (lf 1253401) (lf 1253401)) (node (lf 12684992669) (lf 9371810775139363586092) (lf 12684992669) (lf 12684992669)) (node (lf 843877) (lf 1130538757541249062) (lf 843877) (lf 843877)) (node (lf 3490079) (lf 8781587017975575740452) (lf 3490079) (lf 3490079))) (node (node (lf 819750800901554310) (lf 7822203197156533583896) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 98531217821732469624815622) (lf 8265060178308352278580) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1621353597059760200) (lf 1130537660848177232) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3178841) (lf 8707746009480191049784) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1253509) (lf 1134996726496591896) (lf 1253509) (lf 1253509)) (node (lf 16308953267) (lf 9297969746852769595420) (lf 16308953267) (lf 16308953267)) (node (lf 123159329734856) (lf 792718755963994124) (lf 123159329734856) (lf 123159329734856)) (node (lf 16443547829) (lf 8560226076996030562318) (lf 16443547829) (lf 16443547829))) (node (node (lf 29138736029715) (lf 864785690951942188) (lf 29138736029715) (lf 29138736029715)) (node (lf 12416639157) (lf 109964048269376) (lf 12416639157) (lf 12416639157)) (node (lf 1810643) (lf 1130500273559961622) (lf 1810643) (lf 1810643)) (node (lf 1720444884832141374) (lf 7674728322658879438870) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 1269907) (lf 1144030866671910996) (lf 1269907) (lf 1269907)) (node (lf 12953575599) (lf 9298122878036193493036) (lf 12953575599) (lf 12953575599)) (node (lf 1925315) (lf 1098975076504469552) (lf 1925315) (lf 1925315)) (node (lf 3440941) (lf 1153022670817132582) (lf 3440941) (lf 3440941))) (node (node (lf 26941055082509) (lf 8264961083723387158552) (lf 26941055082509) (lf 26941055082509)) (node (lf 57729796874309) (lf 9298059833138968330294) (lf 57729796874309) (lf 57729796874309)) (node (lf 7315497005) (lf 1130537662861443182) (lf 7315497005) (lf 7315497005)) (node (lf 3211625) (lf 9003074058645175894072) (lf 3211625) (lf 3211625))))) (node (node (node (node (lf 1335431) (lf 3375485) (lf 9076861041537218084932) (lf 1335431)) (node (lf 8707709976289488486540) (lf 9371900836136794882072) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 44535388872717) (lf 9298113881832055013440) (lf 44535388872717) (lf 44535388872717)) (node (lf 8523735087) (lf 8707691942095406694412) (lf 8523735087) (lf 8523735087))) (node (node (lf 9887797112474035109892) (lf 918820090991370268) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 134702322458773) (lf 8265060165114212745244) (lf 134702322458773) (lf 134702322458773)) (node (lf 121510330671253) (lf 1130493675953225742) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577781943) (lf 7674674278363839266836) (lf 16577781943) (lf 16577781943))) (node (node (lf 117108525670533) (lf 864791194952532022) (lf 117108525670533) (lf 117108525670533)) (node (lf 1564843) (lf 138552693194836) (lf 1564843) (lf 1564843)) (node (lf 8389369941) (lf 891802896575283236) (lf 8389369941) (lf 8389369941)) (node (lf 3162371) (lf 8781397866791225835556) (lf 3162371) (lf 3162371))) (node (node (lf 6509797401) (lf 9297861658262689251352) (lf 6509797401) (lf 6509797401)) (node (lf 581699) (lf 9371846805035894243374) (lf 581699) (lf 581699)) (node (lf 15906676933) (lf 1044942876092203076) (lf 15906676933) (lf 15906676933)) (node (lf 3391803) (lf 7674728336952530599984) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1220741) (lf 702645109250031640) (lf 1153051260267364422) (lf 1220741)) (node (lf 131403519221927) (lf 123155772080156) (lf 131403519221927) (lf 131403519221927)) (node (lf 8117504253868195217548) (lf 8265105225299742343240) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7315726385) (lf 8781325797102559870990) (lf 7315726385) (lf 7315726385))) (node (node (lf 112711552966797) (lf 13087653934) (lf 112711552966797) (lf 112711552966797)) (node (lf 135802102669491) (lf 109962706092076) (lf 135802102669491) (lf 135802102669491)) (node (lf 65426780905495) (lf 1130534357884059662) (lf 65426780905495) (lf 65426780905495)) (node (lf 140753999134952) (lf 8781695095570539806740) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 118207768879251) (lf 1008913531800387648) (lf 118207768879251) (lf 118207768879251)) (node (lf 4094074909) (lf 8264952087519248678956) (lf 4094074909) (lf 4094074909)) (node (lf 17114587351) (lf 882796796832153638) (lf 17114587351) (lf 17114587351)) (node (lf 3195157) (lf 7674728330355460833316) (lf 3195157) (lf 3195157))) (node (node (lf 99517413499013) (lf 6715389545532692463640) (lf 99517413499013) (lf 99517413499013)) (node (lf 117111478853765) (lf 7527136372163099492404) (lf 117111478853765) (lf 117111478853765)) (node (lf 16040927463) (lf 1130533262130511942) (lf 16040927463) (lf 16040927463)) (node (lf 3260743) (lf 8781695110963702595632) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1237127) (lf 918823944382414872) (lf 9076870070726705397868) (lf 1237127)) (node (lf 1369129474381430828) (lf 7527055294175667142684) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 5436448841) (lf 9371909876321398472788) (lf 5436448841) (lf 5436448841)) (node (lf 68727329169461) (lf 8781442890692871716878) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1712305) (lf 15033720928) (lf 1712305) (lf 1712305)) (node (lf 9076653868811560468630) (lf 100067638165556) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510256153) (lf 1130531059751780372) (lf 6510256153) (lf 6510256153)) (node (lf 14020088513050675216444) (lf 8707655918795945803798) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 204823) (lf 1135019267223158860) (lf 204823) (lf 204823)) (node (lf 1564735) (lf 8265042159511796252716) (lf 1564735) (lf 1564735)) (node (lf 942183) (lf 882802294390292528) (lf 942183) (lf 942183)) (node (lf 3195173) (lf 8781695104366632828964) (lf 3195173) (lf 3195173))) (node (node (lf 8486322024707295297670) (lf 9371729699350954491928) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 963880284776317062) (lf 9371900851529957670964) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16040960235) (lf 1130533264412213352) (lf 16040960235) (lf 16040960235)) (node (lf 3342681) (lf 8560181064089500958776) (lf 3342681) (lf 3342681)))) (node (node (node (lf 109961364422788) (lf 1143997876692082712) (lf 109961364422788) (lf 109961364422788)) (node (lf 31339638579237) (lf 8264961085922410414108) (lf 31339638579237) (lf 31339638579237)) (node (lf 14295916691) (lf 891797947766325260) (lf 14295916691) (lf 14295916691)) (node (lf 9298262528114529304756) (lf 1153049057485979662) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 46732801187861) (lf 918841537910636588) (lf 46732801187861) (lf 46732801187861)) (node (lf 106115288703129) (lf 123158187999296) (lf 106115288703129) (lf 106115288703129)) (node (lf 1827027) (lf 1130512368188047382) (lf 1827027) (lf 1827027)) (node (lf 9445881521099734106334) (lf 7674737329858134196246) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 10478164998020038557708) (lf 1144031966183538774) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 17114325167) (lf 9372080991117006307372) (lf 17114325167) (lf 17114325167)) (node (lf 8929278100447367282850) (lf 140749300785200) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3408175) (lf 1153029267886997542) (lf 3408175) (lf 3408175))) (node (node (lf 90673421238059478307651620) (lf 7527136356769936703512) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 13490512069) (lf 9298122883533751631926) (lf 13490512069) (lf 13490512069)) (node (lf 130307900154029) (lf 140754334679156) (lf 130307900154029) (lf 130307900154029)) (node (lf 3285391) (lf 1153055657374416952) (lf 3285391) (lf 3285391)))))) (node (node (node (node (node (lf 155655) (lf 3195253) (lf 9002902928456405270596) (lf 155655)) (node (lf 130303739125901) (lf 9371810764144247308312) (lf 130303739125901) (lf 130303739125901)) (node (lf 14027399365) (lf 7896107289032050409536) (lf 14027399365) (lf 14027399365)) (node (lf 1135037413930598604) (lf 6789140486433576091660) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 13624254603) (lf 878296495806578716) (lf 13624254603) (lf 13624254603)) (node (lf 64325255864341) (lf 8265006121918684200988) (lf 64325255864341) (lf 64325255864341)) (node (lf 5704933445) (lf 1130531059214909452) (lf 5704933445) (lf 5704933445)) (node (lf 13798732086116386390102) (lf 6493992585651732906004) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 117108257235091) (lf 1144008871808360492) (lf 117108257235091) (lf 117108257235091)) (node (lf 516147) (lf 117661166649416) (lf 516147) (lf 516147)) (node (lf 2056403) (lf 1062934734277804054) (lf 2056403) (lf 2056403)) (node (lf 17249067261) (lf 8707800033984021921814) (lf 17249067261) (lf 17249067261))) (node (node (lf 990895282651873420) (lf 85772107743256) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 11806208975238779568176) (lf 8264961095818015064110) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7047258149) (lf 1130517868027969592) (lf 7047258149) (lf 7047258149)) (node (lf 3375413) (lf 8781587019075087368230) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1335443) (lf 3506557) (lf 8560226107782356140102) (lf 1335443)) (node (lf 61026184060967) (lf 9371954879332323426328) (lf 61026184060967) (lf 61026184060967)) (node (lf 100344827885064449117683724) (lf 9298167925027583557696) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 131407344877742) (lf 8707754992490189996044) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 95118293049483) (lf 963877533110681628) (lf 95118293049483) (lf 95118293049483)) (node (lf 9002857884217955877012) (lf 9371900838335818137628) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1098995421161226388) (lf 1130504671069667342) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 9372058511608756486326) (lf 8560172037099036901396) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 7822230218758660702340) (lf 900825483422752832) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 2056371) (lf 139653010145376) (lf 2056371) (lf 2056371)) (node (lf 15101305037) (lf 1130531060825522212) (lf 15101305037) (lf 15101305037)) (node (lf 3350935) (lf 8560081973902582349860) (lf 3350935) (lf 3350935))) (node (node (lf 319523) (lf 100065759117336) (lf 319523) (lf 319523)) (node (lf 1663171) (lf 8265096203806836424750) (lf 1663171) (lf 1663171)) (node (lf 9003074085041038983332) (lf 1130534361507938372) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3408193) (lf 7674737344151785357360) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13221601413) (lf 774708756306296856) (lf 8781695128555888640080) (lf 13221601413)) (node (lf 7010555477762724118670) (lf 6715389547731715719196) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 5436432399) (lf 9372081006510169096264) (lf 5436432399) (lf 5436432399)) (node (lf 1657385143260282928) (lf 7305649321597894688782) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 11745222791) (lf 13423108168) (lf 11745222791) (lf 11745222791)) (node (lf 135802102669479) (lf 138550008840236) (lf 135802102669479) (lf 135802102669479)) (node (lf 1108007568553951382) (lf 1130494775867523092) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 140753864818872) (lf 7674584207470803320854) (lf 140753864818872) (lf 140753864818872))) (node (node (lf 118209782145159) (lf 1144019866924638272) (lf 118209782145159) (lf 118209782145159)) (node (lf 12953559221) (lf 8264961094718503436332) (lf 12953559221) (lf 12953559221)) (node (lf 141302345474257) (lf 1044926383417786406) (lf 141302345474257) (lf 141302345474257)) (node (lf 3326231) (lf 8707755005684329529380) (lf 3326231) (lf 3326231))) (node (node (lf 1368103) (lf 8264916047727113371672) (lf 1368103) (lf 1368103)) (node (lf 7822338331541218279556) (lf 7527172400960118521908) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16040911047) (lf 140754334302278) (lf 16040911047) (lf 16040911047)) (node (lf 3457357) (lf 1153051258790969392) (lf 3457357) (lf 3457357)))) (node (node (node (lf 13355835527) (lf 954870333587488792) (lf 13355835527) (lf 13355835527)) (node (lf 105564995961004) (lf 9371729701549977747484) (lf 105564995961004) (lf 105564995961004)) (node (lf 5436448841) (lf 9372081019704308629600) (lf 5436448841) (lf 5436448841)) (node (lf 16443662549) (lf 7305793436785970806798) (lf 16443662549) (lf 16443662549))) (node (node (lf 12013707411) (lf 16913031292) (lf 12013707411) (lf 12013707411)) (node (lf 35737953542169) (lf 117659824472116) (lf 35737953542169) (lf 35737953542169)) (node (lf 1549285556453179416) (lf 1130537656821645332) (lf 1549285556453179416) (lf 1549285556453179416)) (node (lf 9445872513900345131228) (lf 7674674279463350894614) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 466969) (lf 1144026468625399884) (lf 466969) (lf 466969)) (node (lf 4228309039) (lf 8265060173910305767468) (lf 4228309039) (lf 4228309039)) (node (lf 1876163) (lf 1130517867491098672) (lf 1876163) (lf 1876163)) (node (lf 3162407) (lf 9076870031144286797860) (lf 3162407) (lf 3162407))) (node (node (lf 15772000427) (lf 7822230218754297856024) (lf 15772000427) (lf 15772000427)) (node (lf 44535120453701) (lf 7527136373262611120182) (lf 44535120453701) (lf 44535120453701)) (node (lf 15772246187) (lf 140754334580840) (lf 15772246187) (lf 15772246187)) (node (lf 3539291) (lf 8560226100085774745656) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 1106053) (lf 3252619) (lf 8781587035567761784900) (lf 1106053)) (node (lf 130304812916909) (lf 7822338305145354944536) (lf 130304812916909) (lf 130304812916909)) (node (lf 630859) (lf 7822338327135587500096) (lf 630859) (lf 630859)) (node (lf 9298226494919463764140) (lf 6789194529629104635916) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 7453250302387237781643) (lf 819744752848519196) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 101716973740197) (lf 7822320292945868685340) (lf 101716973740197) (lf 101716973740197)) (node (lf 7852433477) (lf 1130534357749841932) (lf 7852433477) (lf 7852433477)) (node (lf 17114783987) (lf 8707610881700160389140) (lf 17114783987) (lf 17114783987))) (node (node (lf 86321931657349) (lf 1135002774548742190) (lf 86321931657349) (lf 86321931657349)) (node (lf 11585104751533025017898) (lf 116561923440716) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 9224371956932425629850) (lf 747687708499165220) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 17249067201) (lf 8781695096670051434518) (lf 17249067201) (lf 17249067201))) (node (node (lf 237593) (lf 6715317487938654404632) (lf 237593) (lf 237593)) (node (lf 869299194305118384) (lf 7896071250339426730030) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 7852564517) (lf 1130537659237564472) (lf 7852564517) (lf 7852564517)) (node (lf 3359031) (lf 7674674293757002055728) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1409392645) (lf 3408255) (lf 9076734941847163109446) (lf 1409392645)) (node (lf 91277957943850287122169894) (lf 98966515908636) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 130306155323589) (lf 7896125307828606435400) (lf 130306155323589) (lf 130306155323589)) (node (lf 7449976937) (lf 8781713105571002810380) (lf 7449976937) (lf 7449976937))) (node (node (lf 11610988677) (lf 1135014318951071772) (lf 11610988677) (lf 11610988677)) (node (lf 31339772698647) (lf 9298167905236374257692) (lf 31339772698647) (lf 31339772698647)) (node (lf 5839151175) (lf 1130512367651176462) (lf 5839151175) (lf 5839151175)) (node (lf 17249001705) (lf 8560181044298291658772) (lf 17249001705) (lf 17249001705))) (node (node (lf 1677910035) (lf 918841539252813888) (lf 1677910035) (lf 1677910035)) (node (lf 9224227824150015983770) (lf 8264925065921484406828) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 16980353237) (lf 1130534359360454692) (lf 16980353237) (lf 16980353237)) (node (lf 3547567) (lf 1153018272636338212) (lf 3547567) (lf 3547567))) (node (node (lf 1466531) (lf 116558433779736) (lf 1466531) (lf 1466531)) (node (lf 97926681115943860034904130) (lf 9371909855430677545006) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7047274567) (lf 140750642962500) (lf 7047274567) (lf 7047274567)) (node (lf 3195205) (lf 9002902917461288992816) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1543626759) (lf 819744752580083736) (lf 1153051260938453072) (lf 1543626759)) (node (lf 8781505959783715618958) (lf 7822194192156302082076) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 7449698319) (lf 9371900864724097204300) (lf 7449698319) (lf 7449698319)) (node (lf 7986896979) (lf 9002749776382260445198) (lf 7986896979) (lf 7986896979))) (node (node (lf 14026924173) (lf 13691805772) (lf 14026924173) (lf 14026924173)) (node (lf 135802505322647) (lf 105564793733166) (lf 135802505322647) (lf 135802505322647)) (node (lf 6510272597) (lf 882790749048438804) (lf 6510272597) (lf 6510272597)) (node (lf 2072827) (lf 1153011674626949142) (lf 2072827) (lf 2072827))) (node (node (lf 7896026202252887867526) (lf 963880284506996808) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12685058221) (lf 7896071249239915102252) (lf 12685058221) (lf 12685058221)) (node (lf 1153045214564942032) (lf 1071947981182058534) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3522845) (lf 1153030367264423972) (lf 3522845) (lf 3522845))) (node (node (lf 88859811120685952352403462) (lf 6715398552731947221016) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1630279) (lf 9298059832039456702516) (lf 1630279) (lf 1630279)) (node (lf 15503777959) (lf 1130533262801600592) (lf 15503777959) (lf 15503777959)) (node (lf 3408207) (lf 7305793459875714990136) (lf 3408207) (lf 3408207)))) (node (node (node (lf 1253511) (lf 1008895936929988632) (lf 1253511) (lf 1253511)) (node (lf 12148170899) (lf 7822230220953321111580) (lf 12148170899) (lf 12148170899)) (node (lf 14027432137) (lf 738675560435449868) (lf 14027432137) (lf 14027432137)) (node (lf 16980549845) (lf 7674737325460087685134) (lf 16980549845) (lf 16980549845))) (node (node (lf 7748434236364146507923) (lf 878297596391964716) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1405158271937314840) (lf 112162400469046) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 680011) (lf 747682760361295894) (lf 680011) (lf 680011)) (node (lf 9335178535360133824700) (lf 9076626829067826954262) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 12416393365) (lf 1135023662652096579) (lf 12416393365) (lf 12416393365)) (node (lf 8523341871) (lf 9298113870836938735660) (lf 8523341871) (lf 8523341871)) (node (lf 1892547) (lf 1130533260654116912) (lf 1892547) (lf 1892547)) (node (lf 3326247) (lf 8707655927592038826022) (lf 3326247) (lf 3326247))) (node (node (lf 8633859947400709554314) (lf 9371756720948718764056) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57729796874311) (lf 7527172402059630149686) (lf 57729796874311) (lf 57729796874311)) (node (lf 68726792478797) (lf 1108015261108060268) (lf 68726792478797) (lf 68726792478797)) (node (lf 3195235) (lf 8707908139066776682552) (lf 3195235) (lf 3195235))))) (node (node (node (node (lf 1597573) (lf 3449251) (lf 8781695121958818873412) (lf 1597573)) (node (lf 6936768500368374268044) (lf 7896161310237346398232) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1053954476615417994) (lf 9371864829330008408128) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1040495) (lf 8560081960708442816524) (lf 1040495) (lf 1040495))) (node (node (lf 42333143932933) (lf 900809546141335580) (lf 42333143932933) (lf 42333143932933)) (node (lf 101716973625493) (lf 9371846795140289593372) (lf 101716973625493) (lf 101716973625493)) (node (lf 134704470319301) (lf 140754333827084) (lf 134704470319301) (lf 134704470319301)) (node (lf 17114783959) (lf 8781442893991406600212) (lf 17114783959) (lf 17114783959))) (node (node (lf 117108257235077) (lf 1008905283517022260) (lf 117108257235077) (lf 117108257235077)) (node (lf 1548443) (lf 139651667968076) (lf 1548443) (lf 1548443)) (node (lf 8389402717) (lf 1130504672546062372) (lf 8389402717) (lf 8389402717)) (node (lf 141304224555201) (lf 6494001601647080685604) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 794649) (lf 7822122132363240767512) (lf 794649) (lf 794649)) (node (lf 1153027620231119024) (lf 7822320302841473335342) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15638241477) (lf 1130512371275055172) (lf 15638241477) (lf 15638241477)) (node (lf 3277113) (lf 9076626843361478115376) (lf 3277113) (lf 3277113)))) (node (node (node (lf 4630683653) (lf 3539327) (lf 1153049061244076102) (lf 4630683653)) (node (lf 97318524510375) (lf 112160655638556) (lf 97318524510375) (lf 97318524510375)) (node (lf 130306960629957) (lf 7896161336625625464904) (lf 130306960629957) (lf 130306960629957)) (node (lf 7449944113) (lf 8707529813608332689422) (lf 7449944113) (lf 7449944113))) (node (node (lf 13758734477) (lf 11544059948) (lf 13758734477) (lf 13758734477)) (node (lf 93696104730989123407855638) (lf 98967589650476) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 7986667543) (lf 1130531059349127182) (lf 7986667543) (lf 7986667543)) (node (lf 17248985273) (lf 8781587009179482718228) (lf 17248985273) (lf 17248985273))) (node (node (lf 5838921751) (lf 963875879145463872) (lf 5838921751) (lf 5838921751)) (node (lf 4362575901) (lf 7527082324569524437036) (lf 4362575901) (lf 4362575901)) (node (lf 16980353181) (lf 792724804284579878) (lf 16980353181) (lf 16980353181)) (node (lf 3244301) (lf 8781478931584518651940) (lf 3244301) (lf 3244301))) (node (node (lf 10773348923200854310916) (lf 139648178307096) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 97926681115943859833552900) (lf 8264961099116549947444) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7986798663) (lf 1044943975603830854) (lf 7986798663) (lf 7986798663)) (node (lf 3342661) (lf 8707800048277673082928) (lf 3342661) (lf 3342661)))) (node (node (node (lf 4764917767) (lf 878307490654584856) (lf 9076861061328427384936) (lf 4764917767)) (node (lf 3288719405) (lf 9371720694350722990108) (lf 3288719405) (lf 3288719405)) (node (lf 1504262754050588686) (lf 9371954907919625748556) (lf 1504262754050588686) (lf 1504262754050588686)) (node (lf 9224480056519836713138) (lf 7305703364793423233038) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1450125) (lf 14228676692) (lf 1450125) (lf 1450125)) (node (lf 9076653869361651925142) (lf 123156980039726) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510272537) (lf 936833944576983060) (lf 6510272537) (lf 6510272537)) (node (lf 2072701) (lf 7305703369191469744150) (lf 2072701) (lf 2072701))) (node (node (lf 31337759301653) (lf 954875284275494988) (lf 31337759301653) (lf 31337759301653)) (node (lf 16980091053) (lf 7527172396562072010796) (lf 16980091053) (lf 16980091053)) (node (lf 942181) (lf 140754334040102) (lf 942181) (lf 942181)) (node (lf 3522847) (lf 9002947946860493013028) (lf 3522847) (lf 3522847))) (node (node (lf 1035927981531652258) (lf 7895990173451506008088) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 118210990497927) (lf 9298077846437966217268) (lf 118210990497927) (lf 118210990497927)) (node (lf 15638257865) (lf 1130538760359821392) (lf 15638257865) (lf 15638257865)) (node (lf 3211609) (lf 8781532985775163473976) (lf 3211609) (lf 3211609)))) (node (node (node (lf 1646725) (lf 1134990677303123992) (lf 1646725) (lf 1646725)) (node (lf 16308920467) (lf 9371756723147742019612) (lf 16308920467) (lf 16308920467)) (node (lf 1728595) (lf 1130500272888872972) (lf 1728595) (lf 1728595)) (node (lf 16443416757) (lf 8781587005880947834894) (lf 16443416757) (lf 16443416757))) (node (node (lf 29139004497941) (lf 878307491996762156) (lf 29139004497941) (lf 29139004497941)) (node (lf 106115288719513) (lf 112163071557696) (lf 106115288719513) (lf 106115288719513)) (node (lf 1810635) (lf 1130504671606538262) (lf 1810635) (lf 1810635)) (node (lf 1720444884832075838) (lf 8560172038198548529174) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 1269899) (lf 1008923977362178134) (lf 1269899) (lf 1269899)) (node (lf 17114341567) (lf 9371909854331165917228) (lf 17114341567) (lf 17114341567)) (node (lf 1925283) (lf 1130537658700693552) (lf 1925283) (lf 1925283)) (node (lf 3457325) (lf 7305793449980110340134) (lf 3457325) (lf 3457325))) (node (node (lf 59926672416805) (lf 9297978751853001097240) (lf 59926672416805) (lf 59926672416805)) (node (lf 7047028805) (lf 9371846809433940754486) (lf 7047028805) (lf 7047028805)) (node (lf 68726792233005) (lf 1130538762373087342) (lf 68726792233005) (lf 68726792233005)) (node (lf 3260777) (lf 9076861034940148318264) (lf 3260777) (lf 3260777))))) (node (node (node (node (lf 1597575) (lf 3391869) (lf 1153051260133146692) (lf 1597575)) (node (lf 8707709974640019669132) (lf 8265105198911463276568) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 59928820162573) (lf 9371900858127027437632) (lf 59928820162573) (lf 59928820162573)) (node (lf 140203773485231) (lf 1153022669072302092) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 9887797121270128132100) (lf 918841536836894748) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 6936804533563976614036) (lf 9298077833243826683932) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 134704470204565) (lf 747682759824424974) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577650871) (lf 8560117993903508357140) (lf 16577650871) (lf 16577650871))) (node (node (lf 117110136348821) (lf 900819991971561526) (lf 117110136348821) (lf 117110136348821)) (node (lf 1564827) (lf 139652204838996) (lf 1564827) (lf 1564827)) (node (lf 8389369933) (lf 1130512369127571492) (lf 8389369933) (lf 8389369933)) (node (lf 3187075) (lf 6789194542823244169252) (lf 3187075) (lf 3187075))) (node (node (lf 6510092317) (lf 9371648634557661675544) (lf 6510092317) (lf 6510092317)) (node (lf 614467) (lf 7822338317239982850094) (lf 614467) (lf 614467)) (node (lf 15906676901) (lf 1130531062973005892) (lf 15906676901) (lf 15906676901)) (node (lf 3473723) (lf 8560172052492199690288) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1351813) (lf 878287699444989976) (lf 9076870049835984470086) (lf 1351813)) (node (lf 131403384971431) (lf 138548935098396) (lf 131403384971431) (lf 131403384971431)) (node (lf 8707800064226900869260) (lf 9298122893429356281928) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7315529777) (lf 6125057700878335901710) (lf 7315529777) (lf 7315529777))) (node (node (lf 7527046286980775231620) (lf 12080930868) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 105015777091751) (lf 112161729380396) (lf 105015777091751) (lf 105015777091751)) (node (lf 122609976533143) (lf 1130538755930636302) (lf 122609976533143) (lf 122609976533143)) (node (lf 1153056760913526968) (lf 9003074038853966594068) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 100615582834823) (lf 1135012670153392192) (lf 100615582834823) (lf 100615582834823)) (node (lf 8389107765) (lf 9297969755648862617644) (lf 8389107765) (lf 8389107765)) (node (lf 1843297) (lf 1130511269750145062) (lf 1843297) (lf 1843297)) (node (lf 3277077) (lf 8781532974780047196196) (lf 3277077) (lf 3277077))) (node (node (lf 125906229502117) (lf 7084324427007554584600) (lf 125906229502117) (lf 125906229502117)) (node (lf 125907571875973) (lf 7822284277342989189172) (lf 125907571875973) (lf 125907571875973)) (node (lf 16577798375) (lf 1071965573368102982) (lf 16577798375) (lf 16577798375)) (node (lf 3293511) (lf 1153049059767681072) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1368199) (lf 918817891968114712) (lf 1153052362329145452) (lf 1368199)) (node (lf 106114751783085) (lf 7822203199355556839452) (lf 106114751783085) (lf 106114751783085)) (node (lf 6510223437) (lf 9298167936022699835476) (lf 6510223437) (lf 6510223437)) (node (lf 13724936101522781667380) (lf 7231952417295469838350) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 114361021612172) (lf 15033172035) (lf 114361021612172) (lf 114361021612172)) (node (lf 1515577) (lf 105565196386356) (lf 1515577) (lf 1515577)) (node (lf 5704851481) (lf 1062934734143586324) (lf 5704851481) (lf 5704851481)) (node (lf 14020088513050138345532) (lf 8781442895090918227990) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 3825410071) (lf 1135019264605519939) (lf 3825410071) (lf 3825410071)) (node (lf 4362592311) (lf 9298059827641410191404) (lf 4362592311) (lf 4362592311)) (node (lf 106994141370981130044981282) (lf 1130511270421233712) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3227941) (lf 8781713118765142343716) (lf 3227941) (lf 3227941))) (node (node (lf 1400875) (lf 6715425574329711493144) (lf 1400875) (lf 1400875)) (node (lf 1035937878814244998) (lf 9298122882434240004148) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15906726091) (lf 1071984265065775208) (lf 15906726091) (lf 15906726091)) (node (lf 3359067) (lf 8707755016679445807160) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1138699) (lf 10940022812) (lf 1138699) (lf 1138699)) (node (lf 64325255864371) (lf 7379562406379015110684) (lf 64325255864371) (lf 64325255864371)) (node (lf 16309215443) (lf 1130512367516958732) (lf 16309215443) (lf 16309215443)) (node (lf 2023543) (lf 8781713106670514438158) (lf 2023543) (lf 2023543))) (node (node (lf 83418980732527781374738436) (lf 1008900885470511148) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12953526453) (lf 138551351017536) (lf 12953526453) (lf 12953526453)) (node (lf 1827019) (lf 936833944711200790) (lf 1827019) (lf 1827019)) (node (lf 9445881521099734106302) (lf 8560181045397803286550) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 103914386137229) (lf 1135030262339436640) (lf 103914386137229) (lf 103914386137229)) (node (lf 1144019871287656622) (lf 7379508373079091216430) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 1876069) (lf 140754334122032) (lf 1876069) (lf 1876069)) (node (lf 3457327) (lf 7674737338654227218470) (lf 3457327) (lf 3457327))) (node (node (lf 90673421238059478307651596) (lf 7822284261949826400280) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 128107132035271) (lf 9298167919530025418806) (lf 128107132035271) (lf 128107132035271)) (node (lf 139104127590605) (lf 140754334695542) (lf 139104127590605) (lf 139104127590605)) (node (lf 3375473) (lf 7674737355146901635140) (lf 3375473) (lf 3375473)))))))
set_option maxRecDepth 524288 in
private def p32616 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x16dc25e83d4a35f017403e42db8b9601841f042d985b20c6c16d513f834a44fa8d6c1a7234946ae37882230c5146a6009800f0291469e007814aa34b16c402a81cc87b70e941ed4157834e038c0ab82af039a04e48d1c76b05531ff43a242a585520c4c15251a18a4a467e29c854aa18b01b4862480d822614c425247ef88da1842343c55f0d0e1fbc40d880ca33b466c5e283431665466e19c8333066a2cfa0a8c4f909e60dec380414d82a2006c0a6511b8d32446a8ccc1a9008a07028cbc0e502411846292854a8c1b18442b1860ca32b20943bbc8050eed464e2d785d4a3233d6c3548f56a31f1aa47ad518d8d5212928c5c1e10465207e0fd8b3889331264287477d84660b0e40f88210ef90af616182bd065d46261bc82d2a30f03940a551858ac2158c31251838b3a10e4308517d8f8a20843e7507b84661b3483d4e9d82ce058c74e4773a2fa1dca8c0c59d21593dfe2d785b11efd06de0d2803103f606da8bfc0e5024d3ee630b8fca9f6b3edc7dc862f1f6945661879159103945f6410882ea2f7042c8bd48378e321542216c3750859154e1d185250a4e0f322a8c55309e61542418c8370f430c3c3d587a08f2320c440b8790a2f714c48325179859213120c3c173030d45de1ba8624a2eb1eec403c81b100d1bee37d8622a2e706b40f2802aa2e30ac40e6516f86ea0e3a8b6c2230c4d45ae00e857ca2d308f43135167873a01641ea48098ec21ff4404516584da0cba8b1c1ab0b9215f2407c5c900be07623c2c80f0f09458631587f2a2bf078c123515d9b1e0a0c673506f8d9641ba8adc04107954566416879aa2af069485e81baa2ab0d841c3515386721b6a8a8c5170db10ece1cd83b2a29f20643dc514d89f6143421e514b85622bb28a4c1a5036d451e53f819513251b6e36586da8db31b2c36c51458d960cfc36d5143873616141fa83b2a28305ec4cb513f8506161c01a81b8a27b16141fb85d4a2770bac3b388190f2544e60728122a26f14b41dc843ca26b0d0c2fb86dea25f14ec897442d83c6097c1264427884e13b421651338d9e14bc33786eea263147c2f8906ea25f1b4438883770e051bb629986ec82571b3c37586ed0ca2166c2be4125824a004c095512d8016000c20e809c873306a401f85a3053207121cbc39906220e5a895c04b078d178e2f18416a25301ac89450ff84be4282004c009000243fa894c3a50982172c1f1512786fa1c12892c5990bb5448e2c381b6a243268c30e89b6a23f06ac16281daa23b0bec362511b86f61bfa24dc4970936143a391c1ab0b86076238fc7930f2e1c7c391880b0fee446634585570ba9445e13a832ea22b19dc361511384da0b52888c04b024d443e3ae8794a21b20643f9473d8e461f642734007800e000439e82eaa1f705cc87d510b81ca053a382c6d10e0944263fe8796a20f0e8c0d4804d0055441623d850e8e7b040439e8794a207121427344378b3a10dc1e64765800e00043b2473d90361cf265dccbd1976143a880c5a5009a0f2285ac7e90f691d9608090b509cd1d7640d875c87ff0ffc3a0c5c121ed1c9e073832e84731c9c3b240ff8fba03fc3938740811f05dc0474237847208dc19750ff89ce42dc1da50fd8ffa1f6287dc50f0632062287cc3a507b943de1d283dea1db0e9487650f588aa43ce3958752a0f300840a446f78d9a185c22c86f70fa341e43e850f18bba188a877c7cd103943b62e783dea1d717340ed50e981ca0522873c62f1f594396236854aa1c70d540c250e1823a042c0154117820e045c01541858a62061286fc52d094543068608986a1bb0e941f150db874a173c1f150d982e643020eec1ab0b9e077286bc34b07294356386870f0e0e309a869c7b10e6f203c39b50d1869a0e52867c5850b121922866c303136d42fe0b990be8f9b20b43e6473f8ffa1cfa865c527087942d685a873ca1931b3c37650c790361eba862c5cf03b51cae39587d0a18720843b950af82e642ba860c535217f0d2c0c350bd8f6a1fa43b150bb8692426a85cc4e7216f1ebc85ac81b0fad02f629a80bca15f14dc85746ff8da21bfa859c009000216141d985d521631ebc40d87f4a15f0d640c350ad8bba18223ffc7ff0c8d42ae3c58817104542a62e28622a14f078c124482b8ada15cc31148018ac2158c3114729903e17cc39488010c911ffe415882d0ffd429684785f3104a191c401c72b1005423e1a0908ea14741a440e46f38d9a185c37950a186920e3a84fc2fd0e9942760d681af065d426e0f1821ca1331b3c1ab86050ddd42063659080a1070d7c841474990421d2284bd089070d425619c833516bd1e264108788a1270e942e3806b07bd42462f981fea11f148c2f986dea11b09b4845c1e3069e0cba844d06d0f4d421e1a8811120c942160c3818306a2049a841c26b056d420629186dca0ff16841e547a98eb618ae40c87668c5318a42b5862a8e5f1cbc3d447838e5e1e0a83ec6cd0ded1fb638f87ed0abd41ee83b86f6a0f32014419507790661dfe402877ea0eb17cc5b0477b905a1dea839c0e5005541c623d84a4a0df191c36f880120db208440f4751905a1d42835c8350eab1fac3aa5069905a20aa833c31305a91cc641588330e621cac40e87d10dbe13b422b474d868e0e3a05ec173017a0d540c3472d8e5a1d320c2c17302260612832c1730309) (ReplayFast.packedGroup 6 0x38c74589e3231f3d643588f5a93c7056c1f884b323ae1ee440c87d509ce124c91b47998a7a449a071cf4301c63c6c3cc815b1e660fc474589e31eae0a94143807b15c1278e0ad83f123fa463c7ac40e39e86056c79983f11d1616bc1ce81ab00be464476380e3096a278c1ea8f590f7a17348fc519180be3d0c3cc815b07e23a2c8758f590966475c3dc88190faa139c242849309223d5c79e85a10746010403d83ca8f333ccc745815b0b5e1e6478d91911d8e12d40ab519182b60fc479987991e3647f47ac91d310321fcc9159190a3a7069c0ad85af073a1d9c3dc81cd23a60f523ccc15b1e660fc474585af073a06ac02f87991eb217349258ec7096a0f543de91f98ffa1d148fc9224a4973a2c79987991eb247ee02f90ea8df71bec79250c1806e44f485891b88f33056c1f884b323ae1eec3df87b910361fa440c87350ff21e643ea84e7090a124c2488f571e7a16841d18041079a10648608f2501ae03447058e49005e05ec040809ca1831214690838523f60bbc4d480fd218149268b89247a2c21752875c1ab05a243aa4f1c39d13c549162d782b3097a1c7c176524380da173c763924303b147a60d591e8a3730e6c2c291b8a48708ec8e8524189662c1a108c2110dc63d6a91ac2b52475348e2c18f590d5a3d5a24dc39d2469001e6918d21090a001c143849b1ead08461089182893b01b486d4499893a1262919c15b2466175288cc5ad223148fe1cd83b4a47b069c0e65209834e16c490451fb808e0e8c0ad85af2326471c2bf91fb1ea548ee2d881a7039a1dbc3d191198ff6205488c52398e3e4792917c1ab245d48de7ab86b71eb548d625a83d4a467160c8c851bf834e46fa918c6371ea948be16290c4a45b16c48ea522b8b06464a8f4c5cd23d11bee0ad863d0c6e3d4c7ad8f550bba1bea914c5df0a1d489e8589192a44b038c0ac8138a3b705bc8ed52238b820f9487b5221874a01ac26083e0a40f01540ab51c38a5a12927a8c5c123d9056e8e18f510b82056c1f291ed874a01841ef51e18b7a176a8e1cf4323c2016c7248f512386481c7a151e19ea247847a1815b07ca3d441f48f3d0b2e47b40688e490bb6470e2de91c2a3db3d440ad83e91e7a0f940208f331e4a481c2e185bf1e363d6403e8059056245c40aa91eca40f056c1f48f3d1ea20f942cb85daa2770ac489d9170a3db1d9c40c879323c9476e01e807ca39707a4123479b905a1e6c187415ba396056a8eac1a723b504d609a83d4a3a712b4155814ca36b164c8f54a0b8ae6189a4f1c4bd056646d24a7c2af23bd056e7a8815b10270e942e0840307bd1f6e0d590c48b6f1a7c16c44ab82d201f20adcf5123c23d0c0ad89e30bae102479e85b71e36475479944a7894e13d425545b79e66059c0d581db05a23d6425985b7055607644a7839d0fb63a2c072803d23a60f540298e49018a211401547db892200dc27387d70fb6206c3f487af10260ed42ab868a93c73d0c0ad894f1e66282c78d807d007a3a2c0b289e30d5647b47ac51fd80b2481a505cf430356170c0ed807d05a2010401e8f591e7a3a2c259849102ca2824505847b094613cc261494f9e66253c78d91d5a3aa47b62dd805909660ac48e991d6929f0e740d585c303b6076415582d10276050c7ac85b70966474c1ea80531c9201ec4a78075018a00aa8e9c7bf0fd2204c345864b23d9056e7998f43073a3b1c02b84b502b63c6c2dd82af23f9056e8e98f431d8e056c25a8f3302be175c0d581db243626c290fc349042d474e03d815a8e8f038c248813909ce1d1c3d187dc82b73b1c799815b1d8e3d0c8e98f1b1e66487615785bb00ae0e7425a91fda3fa0f52901c0d123a1474e7638f430356170c0ed91d3243646ca4f1ce8b1e663d5c152828713c5474e2e181ab03b63d0c90d8ec7096a253c2e181ab03b607641bc8f3300ea05c48e99203018a3c94015838501ce301c16b86af072d486e34f84c8a433058c74551c1895a12cc8e0814ea42f0e8c1e551c9a3920f5290ac5310305484e2b18626a423141427f84c2a41f0d2c0c0520d8646091a905c38f0e870c54123455b806e124407183b502721eb440c87428aab156c2aa9209855e07328fdc439079947ce1d1804723f515662ac85570aaa12f48d882b30f7e47cc3454291852a0a441975207a3ae47248b8c1a722e1478e15882af23c63d62902c7af0922206c3eb84eaa40708ec39152018ade15c401551ff873a0ad48d891fda3be47268e487bea3f710e41e451f98556076a8fbc68f0af947d625683e2a3e71fa440951f18356076a405c819101547be34f83e2a3db3d5c35a8f5aa2e316e48b851eb8bba182a8f4c2c703b5479e2ee8626a21705ac88551e5870a0bb28f1c4c11d8d478635d8f5a8d1b07ac19746898d1a157434451df834e16ec0e651dd8b86447a8edc2250395476611180c8a3ab47547ac51d7873a16dc25983d4a3ab1abc7ad51d39d8e47460c58e48a39f44ec8d651cd8536049a8e5c05b1c9201740c58ec6a3931fa43b651c78b0217528e2d14f0fe5470e2288f54a3830b247ac51bf844e072a2afc1a70b62157a8adc39b0b1a123c1da44cb874a0ff48ad44c9899213f426551bd80da43b28ddc47b098d194632885a10af946e624883b4a36b46c48da8138a0ff0e8c83f51b7856a46b28dac2a90f7946ce25a8a0aa363)) (q (ReplayFast.packedGroup 6 0x3ccc0b091871d150ed6015856f03b108ee1e989b08443086c0038f4301c6014c724800300ba34840ad807d0196010401e8e0b1e7a3a2c0bd83eb146a26ac90a8181160a0d4407d8ae0843701ec0ad80071e86038c02c8f1b000605a474585af07e2430479e8041074606ac0298e4900ba086c09e8143005603140ea421b87a62c1a003c0070006086c91791c88437056c10d83fd1e7a0f9478d85b1034e001c0aa90c1227a3a2c3fa87f3103620643d7876704423ccc1da80010066072c70580d71e4a08940658e488443059c003421b800e000c02e81671e66476c90c40078442000c02e90ed0442001c3da8f32800f000c110805d02b63c6c2d8868304763c6c11083a5000601741ee91e302b6086c00181691d1608841d2805d07ba04f41ef85610ae212fc02084cb079200ac209800684773c6c11083a5000601741ee91e302b60f7c2b084ad22523d642d8917124761dbc3b383f70f46206479e87dd102a1e4c265868b0d120bb4242864b0de20e042728f571eb614fc11d47b5800605b402e8d2102b601f48ed804100763a2c79e8e0b09220fdc0bd8a09242a264a341c07d008200f479e8e8b07c70fdc860421b9e7a0fdc10d423b8cde1c6a110c00304423c6c9178f330d0605a4072803d0b9e08ec0ad83fd1e7a16141f283a500ba44a41f18f59095a16b42ea871f0fee0bac3fe827b0fb2440c093468384423c6c2e7815b07fa3cf41f283a50006017474584911a461ebc40d87d71ea508860ad85b104760ff479e858507ca000c10d91291eb2088401e80e50f6a1a0c2568009090a123c0938f5704f60a6c799871f05d51ed60ad86fb8b0a07321dac00301ca00f40ad858507360ed2341c00300ba461a0e6c5b1034e491c0e6422187ca0ff479e82211d1508ee155823b0fb63c6a11dc3e507fa3cf410d823b1d160aac001855f80ba43a211dc00322523d641f283fd1e7a056c2c2839b074a01742488d230f6a1ebc3f4881b0fe21f5c27384ad0d060f8c2af85c70c2a3d52110c15b0b62430210dc15b0b62000c0b490c11d15013e10d83150441000e0ad8ec70df6013c72480030356017c02b8f430b9e08ec0ec46fb9d8e000c0d580e300be173c0ec91d10006056c11dc23b048648c4792400b87fa43da001cec702ba3b1c78d8003001647422add15b216e13aa005c15b00aa038c00583e500c20e940688f250c6e3d542ad85c707c63d6425692348ab701542ad80e2876b0ed48ad8485239a3d5a2adc5cb01a21bea005c05501c601840ad908d001605bc745855b0e8b01540d3922523464692005c05501c60184005855b856a3d640abc5cb21ed002e02a80e3211a01840ad91db00fa3a2c0208f3d073616141fb855a80073b1c78d805501c601841d2815b0b623ccc3fd82af07ca46b43b4876f0ece1dac40d87a310321ff439a87dd0f261d140af83f705da0bac79e827b008242340ab81391d160384001800b033206442728485078e132c09484190ad2027401580a91c1542361d290c48ff73b1c07183a502b63ccc0af908d1e36069c2d882af234a1dbc3d187dd0ff644f42ea8f3d0afe0ff4265848509ce431625684b705b63d62846d08d0356490c071508d82b63ccc79280e30b9e06ac763815f218a0aac8468f590b5a12dc91c508d80c20e948f74f53a3ea139a691c03723711fe603085818b8e43da21bc5ad248e46da120c5dd0c0d038e07192190ff23b1c0ad80e302aa348401e80e5048215fc2c185810b0a3d5c7a98f3d093e0e8c09183cd086e10e484242418ff23b1c072805d02b63d0c1f8824101c60554407c5af222244348c947f982b63d0c1f8824101c6057c09a91ff1a463cca3dcc59d23e504d60d385af073a464c3f988190ece1ee409a81cc8ab30de484642419e36038c3fc8e8b23a6017c0aa815d0ab23b1a0edc05f0356203c2e4823f0482076a8e9c0e32393059c79951c18b92188a8c7c27b024d1fe60b180e285a3017c8f442118f461dba071c0e304223d0c0b48ec7096a056c1f885af073a0f547ad87bf0fd21fe40b78f33231e0b44792518f81c608440b492031d8d0b460ad83f1070a48ac9228f570d523d62108c2d102b63d0c1f885af073a08448e08ec7096a0f543df87e90eda056c8db918ea38308440ad8f4307e2038c01e85af073a017407291c107aa1ee440c87d509ce121409382f521d11e5e27a84c284230b440ad8f4307e216bc1ce8f3304223b1c25a91c9241108467a1815b07e20b44071803d0b5e348402e80e50f2e3c9488888190fe644f491591c71e7a3d5c7a983a30422127c21b9085227144460d3839d0ece1ee488881cc8f2f038c072805d1e663d0c0ad83f105a247f47ac85af073a1e5c919511187aa0aac256814e85a33c6c02f8f4301c60b448f48f590966156426489b08ab30b1487442d19e86038c79982d11d8e056c2d7839d07e212d41ea87bf0fd21fe48c9855924663d62168c05f007a3d0c0ad85d31a42039416887bf0fd21fe48888f2500fa43ac20686c301ae0e8c2d0849f22720f3429a9084a223056c1f885af227a464c91591c70c6e3cf42bf8f571ea63d541d1849f0bba4444334916285a3017c0ad83f10b5e0e741ea91d7095a3d64168814ea323104c22041db83b60aee15d832e8f2f1fcc3fb88190ffa1ee43cb83d5095a053c15591e493c705ec04e40e39e86) (ReplayFast.packedGroup 6 0x150c8608e8902c600bc4388051034e030c0a5814d01c20aac392876d039d3a3618a81869c9b01ec40b40f3800601840798f1d1c7d03ce030800301e6392c31a91d11c991d1e02a920881e73cdc40b806107ca000c8d2874701e6113486e85c703163b2a079c061230e03ca706c29b094103ce03080d7073601440d3844d1eba43742e38e8d1c1a00dc3d580810f5a1ec438e8737225a03cc23291d28e8f205c03083e5000605b40b78051089a43742e585c71d1a3b2c7b382b5096e1d1a438c83d1c9221c207fc0ff09d5469640b83fd00c2469400151d3a40a1eaa8e8c5c721b9473615a84b70e893cde40b83fd00c20f9400187f180a211347ae90dd0b96171c7b38f3f0fe23cda8e4c525094510de3208f210b0a10dc79686b11e5d46e63208f210b6201442c2913d07c607343f982ab0c563d64761910b1d0d27ce0af82b3096e27ca8d9c5850ba946c6293843a9e3b113486e85c71e393d7622690dd0b8e3d728d6d0c70fea44f28d2c44d21ba171c79f50eb8b0617524a7c033129d3c962258002987b163491f4817a1d6205c71c8f25187a4294723815d236638e28d1c9ab02662c1a8a1c041226b165c1e4513188963c62895c5b10b763d1287fc34b20c930f685290eb1c8e205c71c84b521fe3c940018543187a15447a18e0aa1ff42947928155102e000c8758e3921fe392a894c3d522471ef487e84e8a23f06ac2e491f10056444613980eea21b13fc2a5510380be2822880c4b5096e3d323f8c5850fe143fe7238057096a16bc1ea87bd21fa150c27450ed87920f1c2d084a4a1d7429440b8003089643160c58ec4a18338240bd8e889e9311342258f48893f127c83f50a580c243e284cc061102142462e185daa11f104c047508d9a3a347c2874ec983163b22766c2af05623b32842d23d21071c943b650818b26176a7adc05d0295205e40b801300ba3d6c0a55067961211a45814f5b80ea205e02e90f9102e000c03e816d1c86112c7984f5980a248b27abc6410c723d72691d0670721253e20e9142904316741e4481780ba000c87c88171042253c41685511a463d0e2de85db0e1a20024a7cf43000520b62a18b089043017487c807d02d2205c00180d7104220b42a88e490d6a1c344a78e0b1eab20048f0494f85be0a947448e09129e3d2a416c82d1c16112c8f08e350b2e16542a18e45094e124461c482d9c8e3a24704844d0a8605ec7a48a9323c21e8c2ca8c3909263d2a410d0f900063d54410844b1c0238d40bd882c9eab3a24704854302f63d4e584882d9c9228d240bc003102e20b42cb91e11a453d0e40d844b1c823cf63208e4a9e6702840154f2588c6000a78dc719072d3b1e2de90f09d171c342a84e498a56060a691cd231c17112c2248e4c9a47391c2268f489a4313f42524a09847a264e2e481d8929f05ec1438a6a905b0fcc1f68f3a9043150c40b8b0890373c8c3208f44801b1cfc0064819940606444cd481787f20fb47a243e18b9e0f82408c5c107c1058602c81608e631b2c398474782b21d1a402c6cb22611ff60b990848ff71b2c85247f18b62492237bc4650ded1fae1a1909081c70e8c07147e987e248aa2aac0550aa919461d186508fcf0e748d847e580b2253a3f1c1a522451f8636591348dc31b2c37041b5834a06d20ddc1a5037506ce0d281b2837306940dc43af87360eba1d8c39b07610ede1cd83b68fbf0b8484141cf834e073a1eac39d07a9072e0d381ca8393069c0e446f98d9a1be237ac6cd0de91f76365908e8dbb1b2c36e46df8d961b7a3d5c3f71a451d5e3d587568e9f1eac3a7479f8fd61e7a3e4c7eb0f911c963f487248f7f1fa43df473b8fd21cea3e3c8050f8d1e2e40b878a8f3b20843ce472190421c823e2c8210f891ebe41687ae8f1f20b43c747d98ffa204239ac81b0e691c7640c871c89e31f9c27847b58fc613c23d7c7df09e11e7e3f284f08f3b1f84278430f8f3e0c3a390c79d061d0036390800c8e3b1c7400647258e4a00323d1c17324291dbe02c91de85b70e9416d41b78b1606da2f1c3a70bc51bb636786ec8ecf0e8c895471f86ea43fa381c069223d1c062e1912481df05d407746578da6195a0f7c1ad03dd1bf636886fc8ddf1b4438046eb8da21c0a0ecc1ab03b1075e0d581d6882f0e9c20b418182e606020c1c173030506260b98188838b06a40e241c38352070a0eac1ab03a90f1e1d183c6879b0e8c1e645e98daa17a2374c6cf0dd51b9e36786e88d071b3c37343e1874a0f8213cc1af04f107060d481c087bf1b3c37743dd868a42021e4c3a307910f161d183c48797172c910423b80d247720eec06d03b908861d19100843714cc84c416187460fc48ef81cd0ede15fc3d183cb0fba1214275415b80a6016471f40e388620f22003c323063a0b52001c21b000e3d0c07180591e36000c02e815b1e660b148748e8b02c6001c7a180e300a639240658e0b0436000c02c8f1b02b63ccc162805d21d23a2c0bd814901da08ec8758d21130e130c279818282b7086c001805d02c203940ad82ab0291056e00180071e86038c0298e4901a23c941c280591e3608ec256822107ca01748758f5902b616bc38f83d382ce0bb20b0c0071e86038c0298e4901a23c941c280cb1c16086c6908e8b02f605844d4920f130d08ee0038f4301c6086c02c8f1b0006017411d814d058a))) (q (q (ReplayFast.packedGroup 6 0x112c74080cb1c62076c0b3841d13591f8e0d9901d00f6068c7b18399052e418476084a7092a112c74080cb030238c43acc163228106ce2048f4d20ad068e1548fc5034606cc069904d0eb2102432090568eb306cc069904d0346032c15481b1009e3f1471881f50eb240ec1f68abc8eb3016c15483fd0b023f14826863920b906ce0d182a91f8a38d4788805d0eb2413420381b320763cf4203874083673a043ac904d01b238c404082a91f8a07d401881a3080e38d4788805d00821f8c82b91430832027c39d876303663d4c03e47e38b0e1f8c1f8875d0fea464a3acce351e223a040d1805d0eb2112c2268e4720751d661fe8992834740740d1806f102e40743ac8ec10922068c03d803905523f1479881f51c6203648268f6710591d660d1816f0eb13d9e80e8ec109222c1429284a305d313f42a541a383463c447b3904d02ba0ba27b3c1a31e2206c41548fc501b238c402781f502ba26823acc1a31e221d6482680d31c691d660d18f111fee057c80e82a91f8a0fcc174807b070a150c57a8f1b16110ba60d18f1105520ba40658e3485d3116c80e81b11f8a38c402781db03ea10744e041a3a03a0aa47e2805d1ece42f471880cb01b23a0482683f30a8643047fb838502ce43143ac8795034605e486d8ec102d20ba286dc0390b223d7414190d38f6e08e40dc42e9a32e43a413d82ab05d1431601c8591218e1d747ae923f03723b04242827b1ea645fa860c16d209a01741548fc50c82112c82b903b080601f20d1c38502ce068a85ec2a91f8a3d9c02e80390b2207d48a4875f0ec61cdc85a88171eba48fc1d98ec1090a10740b49139209a05e4069809b01023a027b3c1b105523f1401e803b00ea3b04718804f03ea058c4d04f5d892248fa7a9c16902da3fdc1418ec09e9b0aa47e284071e393cf679e90569e970a0c89f910f05dd3d2671a8f109e7b18dc7234f37896a0fb41ea4f318b22452485e923e9e4b415c78ec64120993c662e185991d9347c40ec81c50ab2070a762c5a503893a261a4838f1ca70c7410e4e3990621be240dc5a503850aa60688e811c72037482680d71c62206c760817b0a86112c81d82a91ea5394610581c29c9f056c25a873d8e7a1ef2726c03f038138e671c80dd2099391e2c0905c9c730f941fc83ed20ae3d4481d481b81a23a0401e8e391e2205a440d903b01ba390e225904c9037017406e807d055341340688e8107ca0ff420190570552206a71cc0d11c6b062c740481380c2204a4c9c44b2075206e7c49103089a417240bc3f720ae0fcc1f4904d07fe40ea39fc73f0ec11f9e16f82d9055e2bc224dc111088b0d4421fc53520c90aa6826901d0c823f142c285b10baa1fd4863894f01ae38c214ac039247e06e4242918e83b710fc27b844482ff090c4c9415b80ae126a09cc6650af903ce0ad80f3102e0f94001881b1c8e39347278e3900ae12d472182d11ca21f9c3de82a91c16327464d805f0b92440c0ed91f10556489471a803d052a037c0ae817f027203840904e4382b6206c7238e4f1c7212d47268e4302be26c2727ce4d02b6206c72380f3000647ec72884b300be382c2e491f1058a390c0b389b0886f0bdc1c74207840e178421b4e4b8c8218d47954e458b9a076271fc1eb0af938062cd86c6941303bc015415b9e4a056a4f9c56b0c0d10de04281ee82b703cc0ad881b1e8a27cc21b8f3093e708ec8624437903643140ad8003102e150c40d81671c9a03cc7a2805f081210dc79d415b80061904079805f02b6000c079805f14123d2440dc49d01e5056e86d8f2281e7000c40b83e502b638fc0798e411036391c3208e4b1ca61aec3578e4323fa394240dce4108063cf20adcf2502b51fc62de91e682b7000c0ad8f1900c23c72392c4fd0945056e40b815b0806431440b8e4d02b6100c02e87f102c61c923f8c05d102e100c2048f3b0006150c21bc3e5086e1c968c38e88886f124401b84611d89056e0ad80f3102e0f94001881b00c20ff43928ec9086e46e2392c05d01e6205c1f283fd025a000c8dc8f5c82b703cc40b83e50006206c03083fd0fe103ce40b80f308061c9471f8e4702b616ec4f944e78922056427349f3902e100c72383e50006380471c84b513e63b2c1ea4e018006205c2a184091c8a100c72383e500ba393c06b8e01006610747b3805d1d8a124479b4ec589d642dc1d84e4f82aa05a471a8037092213ac3eb87d5218e453c8ad91d71c9e1aac7284725902e03cc20187251e4a3c62392cf250e4927ce2a1815d09d11c9602881a7102e03cc204840307ca000c79d807700f601c406b85431c120204019841d0e4a461c762815d1e9a43048ad89f30d723d2a7a6c03307361eb43d887b30e3a1cdc87e84eb01c244b42428179024527ce7988ec51e9a0b644f950c1a2b61aac7a547259c1200cc74490c10922027486983b081ff0dec19740f381e61c9471f8e472256056c40b83e50006150c07f8e3902ba12d48944ecba1fa1ef207fc05d0006150c40b83e51d96390c0b680d71c0203fc7b3c1631e6f461c71a40ff81fe39448eb84b3224503fe164910b029e1ab471a80e11c9e00bc0bd849301fd3b2e02e80030a86205c0b3807b01ae26cc70091871c6a39240bd89868e4b03cc001913101e644ac39248718a521a0a392ce4d0006112c862805d01ae461c2258e090102) (ReplayFast.packedGroup 6 0xbdc1c7831d06e6085c5fb81b104d60a3217bc2df05ee0a2c1358bf6970730c410b4b7f84ca2dfc622819325022a5a5bfc71724c9296e1bb853b07261ab437746d9a4be49e494382650e3e0d241cb838f0e2a0c741b986d917062e645cd81930a2e296c0c280bd01662e5c5ca8181042e17c4078811103622dfc135833f0cba49fc36f46d9872e1c541b8861920fa20bc83686d9032628d493e85eb01663a2293ec349072e1c5436c838f063a4a2493e928ca5130d241c7831d0636454432c9289251b02cc0c08e892517085c0878c318b3e071236cc349071e0c6c62186d9186202f405b8a931d120d1429185eb0dbd1b6628f85f10dbe1b641a2833f0cb22a4c5e6928982220a8a943c30324bd489e1a4825f244d4a1623d84c4a507310c0c98a94a50302cc857527f90461e2c146527d9886064c54a927b822202cc0c05279a4be49de38c9275860609941cb52738a52483a938c40f08ad49be8868440a4db0464151526b80ca00aa934c6190ffd49961818396a4c31b6c36e85f10a3a30b292fd25713551cc6398907ca4b3016c064525782aa06540c7819724ae496492f80bd1469497e9308a8d24be30c2930d26124ca0dc493491e3146949a613285110a5614a454a85f10c2e41f4417906d0dbe0cfc91b8a6aa4cb2a4c8f180b30a2214c429b81811872310c07885f124ca0dc4132838f0e3e0dcc5cc8bf30c3204c483e88350eaa499e061818ca4cb0b7c17c82ff17e62f34135833f0cba179c36f5259a28e49642958c08a4c309949308c4524c70ddc3878394a4c3099491d8a9724bf02cc8c947ff8ffe41f292ec37324b70be41c75259a4ae478c8a3525786920d548a3d1470322063c4fd52558326064460452538be2300a928c5f30fba493e8ca81fca49b1b34342826b1c71492e1b982f9072549261a6922a8977030c366861d08ae1f3c3e9872b0f3a1d5c419818d09761be2923c7d108a5480e2078416a1eb04dc1e890f5031942ae90184568bcf42ac1454417a0fa1f4422b408d843a02342f38416a48b11ec2505243863a0862212c3ab084a17ac2114425875608842128091009d48ee1bb8711072948de38c9236a473047c832523785fe0e5a91ac7c9106948ce33886e8a4631e7c41a474b81321d2a916c66f0dd148ae131922786ea0e52912c3750499488634286f4a4331c64902521589fa1282907c5390a991d2e1d692090e96109a904c33b0a36026407e817ca40b14942a65203a1e606328ffc5c303ad47e63c187d28e971f1c3a551f58b9647b28f9c7c9104d47be20b850ea3cb20943e38428a3c702cc0c351df842e47760f38606a3a7129425091bf809620823a6c37305e21d328dcc0490381469617c8f1aa32714ac85f518f8a56061a8b6c06b21f14586181914181ba0e5a898c37305ee0e4a896c5911c8544ae0b49186a2531664891c03f0385426620190989e3b3cc41428f1ca0e7018c839510f8b76072a885c0e704f10c3e119877f061d436e29d86eea18b019c2c04c3d892a30f20bfc06502fd43062d885d4a17b1e6c3b881fea0c345b40e54a0b8ada282a82ec04503850976112825c9f8b16947e242958b220a52329c65304f1415e02485a3053a0712826c047078d12fe25f90dca077161c72145e38b4a01341e64087810e178a80ec5ab0ba93fde14c81c49f8b013490b4f89a29e056a39fc73f03713d9e2cb840501c5127e025849e81c7011c0714f6388f23d4e21487c70f693d362da91be9e930a5c0e24f31850a3cc279ec06b0e813cc62c781b89e4b10442f44f1da21e0baa39fc73f02013c662e182f503ad3c462e085da9d83173c0ec4e8187ca176a723c08102f6026a721c03103ea45226f7c037050606e23acc055055e48f2154c5a30389068e0d18def08020aa47e287591e4938c627984c69be3158487b4def85523f140d180610eb23cf24c9c34f21351d6640981a2836704f407741a3834640ec06580d91c863a020d1c75903463d8c01f8e31036607141a78dee836740ec4c9905707e216bc0d981a31ec600fc2d285a3203a4184361803322b61eb48a7815b1c6a3c426f7c7590552426c10e903b1326415c1f881b303463d8c01f8fc51be23e246f78e8101a63c726f8c31d0646017c0ea807d03b20bcc16b856f027645ca6f7c22515a1264e0d9903b03463d8c2cc899307da41340698e810bb616f4228905c9327068c7b18759007e16640e2834f03660aa47e289931d02016c065807d043a0c7484f8def1fee0e1457a4def9c621d641a781b32076068c7b1829702da3b040c08f11099205ec25a8a90932737bc6f881a31ec620b47c48759007e16640e2834f03660aa47e282251326413406c909b15a138d602e816d00f920b601f805f1e31205e2cc81c28eb306cc0d18f63007e07040e185990b461d6403e83010d851f8e8ea916122791d6602e805b1e9106ce81d81a31ec600fc1f2807b036640743f1904d01a603642058e811c62415c01980810b0a1d640e185a320c2489c8ad47598b5e4074718803303463d8c01f81f10eb207142d1906122b61eb43d8914f0e6e056c04d8f1102f205ec8cb8ec08eb338c480e81a31ec60aa41a7821d063a205c1cc829720c23b042538181092a1d6240bcfc51fee0e3c0b3838513511f8e81d81b3203a01ec0d18f63007e116c2068599038a070c1a787e31fee)) (q (ReplayFast.packedGroup 6 0x2c3261dcc41186b49f495d47918a520b7c5dd82fb0f121c4c5f28c0d241e0da41358791180d08ce30e823294ff0bec584828d14fe2bd48cd852b05be1e2461a836324fa4ae483a8c46986b466c1b18c35188e49f495c4c358a5649f41c387a50f4e41a48368b970dbe147428f8c3b186a044c959c0b5030549f612d8abc94ff0b7c95992e316922eec6058be514fe0d042f983690a461e2493e8c0d254e1b82971c19106c6466c525825b070e1e948348789257e2a5a959c5270a4a4acc5a48bbb181629fc60192f718094b7629492f483af17340eb52d58cba0a2a941c48101dd44c618190bd8e2a0e4a52dc711069a14a452d86e8a1570d3438b9130a0fb0c0c96a507b869a4322833c37120f53d861b8868525b939e62958711173130e612b81e10bea02640ff4bef83c2030c1194bcd9e1a062c73c4b9d8c322e6e1b8907c973314ec2a64b9588e215425a2c3770e160e4a594c2831ec12c26855828d25f22d1438a870f16122ca45e68bef20ce4afc417906d250617cc36f87dd0a2e2a4a398c6170e612ca6181834b25a62d745cc8b9d17362e5428b8b290db21f825aec37504c60e3a584cb450e1e1c54584834b030a4b4c55e8b0d04ae0db45ae90bd0a2e147461c506786860d0454a4b4586062d141bb839306962c225a2c303072e098c5a28ad096c304440c04b45968a1444181839704a62c2496985370c1a2d745b08c4525c630d25aec36d0c32419c5ae8b5f16ae17c497dc4690ffd419e30c90bd0be60d0c833906ea17b310c6198bf78bea4bea5f9c59f03852d16181839704c6094c5688b4516112fbe5ae819314952f3654b819318892c26584819314692d161b6834b25a6061c832913102222f345f98bf7168a2fbc97392fa979b061c55e809106da07849738bcd067609ac85e86cd16192f361b68bcd17a22f1c97dc46924d14be685591618e3245842a851f986da078430d840f0186115e11991f908ad4b3e1ba92cea5ef0d04904865d0e9e20a496552f58e2e4322979c25307294bc628f86dea5df078485e4b6196c24b4c2fa8c34a4d3095c93446558caa442a96ec1370df241ae835818ca15742ac38c92dc8f371e6c3b881fca5db0d0c28b92df8be64ade1b892b6a5bb26ac0cb8b08a1574b7c14689ab032e42ac1a5924b24562bb456883690262078412b80c30c364b72855c34b24962d145ae83690262464c91580b5165242ac5ab52eb86da42ae061861b081e118485552e985fe0e4a973c5eb0be617d486480b518654b9603481d4a5c711a423a904ea5bb4b7411952e18d321bba96fc9ab031e28d296ec18d0f031d543c052db8a4a483a96cc7dd103a41a496bc36b172d4b561a58392a5a702d486c52d1869a1c5491552cf84c6427a966c1e104ae07fa965c5f70a3e1b82964c713258f0d6486452c58be64aea3c4c53b0e1a15323bac51f0fc10c2e1ac8184860f0cd418587a7070e0c2418381ff05161e2c3ba430ba1861e2418552c3881e10a2960c5390a9d0c2e0ff830b051548ce3899232a57b166c8f552bb86ca4a7295bc6df254f4adc40e527b83a2462221bc373086d49e61818f1aa4af0cfc32e86dc884b1864402428da4ae0a3495389fb124a24a4212927924f64a661aa80b30302040c08791e309ee01bc015917305ee0344047527996fe109236cc81d09df41a495f442594fe1b64212929918161b2c1a285230dba20743e69069257e4aec606870d09de14ec902927889df11dc95f8c0d0a7213bc34b83cf09854aee83492bf0f5e3034207853b18064ad623885270a954ac605792b489df4afc60684ef08b611842a58527180513be277845508a6030406186131712078c130837d04994a6629492b1251a300c6068521081e1b3495f882f0f3a14a494c87130cde483c93ccc0508f2301a212c42518160d1429192530bd617c495d8c02a4a71b2c36f881d104a41a43e392bf181a14ec92985270a4a300c6028461081e1ebc2458422a4a71b7c41287c7103a1b2c929854b257a49e295fc371172d4af632c8461081e1ebc21183ab2579109632c83570a524ac494683df180630342f5852108c2103c36683710c2e1ffc83e8253105e1f143ce8423084a11dc95ec48b0942301295dc4710a4e02dc93752b9870e1e9495bd069172d4ad6051802aa567064451a52b188e202dc302926ea54f06449538a34a55f1104956c43d2557167490b52a98f3e209a953cb7f254b066458452a3825a0b62948c26b25214a862f8929f870e422436f529d8c2e1ffa94dc5f10db54a661ab87130a521ba293ec33d0cb209ac32e8523180a149492984a1075649f422d8471180617c420792978dbe4a568f98422a4fb14941b4854b234214ec6038c0d0f2304dc15bc685056e1bd63c886f4a4a71b2c27e927d0a96207423892530dbd4a4e2078422a52319742f3528f8232129293dc34f24f61b62946c53b0e121532945c5f10845179e19f85e70db94a262d083c8a50f14ac8324b7f86aa2dfa93fd06920f949f623b84fd0f5e152c207927988e2300a93bc4710a95497e29d854aa4ab11f40774b978c2e41f25bfc52b23c51b6692a8a7f03322a4a146c34924be0994146837706060e3a17bc0b303024a2c10e428d8db2497c146927718890a365bf8c4704ca0d240c98517152e06140598c3b030203c40888bd1067e197436e88230f16) (q (ReplayFast.packedGroup 6 0x2d844438b5924a60ed412481ab005623bc5e3863319192f1e2108c9e91df32245e38d28876b2d640ba817711de32ec6f482271a9606ac1da4cbb91de05dc064817502ee30340d5802b074636ba64fc3a30c6636925accc9f16b23222443cb61033e0c5c194821d0a1a05d418f84fb02ee110c1d1802b035609246028c0d11de327c4438c88993f07d40fc8d28981b303411482251a9d3036286850309f6142464f8c0b844e32ea602c17701912d860cf8317065208742868175063e13ec0bb8d6d18ea35c46898c0503f6110c1d1802b0356092469b88ef045a0324651419f862e0ca410e850d02ea13ec0bb819f1ada31d45b08d1303f630146058442980b344c0fd817502ee494c2108c0b1ab92d8618b8329043a220a47bcd3d044a32a2443cc7318d231bc11281f711dd220e0ba81771105067e5b08317065208740ba8177033e07dc0fc8c6f1107070c0d485670055067e18b8329043a2d8460684fb0a1a110c9298175062e05cc27d8177110600ac2b78575110e188c2f8890521921c2c38488f7033e2402441c31702e613ec2b885771106188c2f8890321921c2c3848c0511e5494e0ba817711f623f40155231a462107c20d8c78a46332042108d98a28f05d40bb9095916e22e40154daf91fa030c654842118d1303618b8329043a05d40bb8c0b874622dc0154c078d2e130a602c19f11fd2d8618b8329043a05d40bb8c8916c200ac0d48d2903ea22da5e5c6b50ddd2d8618b8329043a2d846a58c8902ee0e8c1d28da11b7600cc2dd8059180a34a40fa859122922f2c3ad4c058ace070a5e5c62b23aa072c8ec8cb896c305d40bb81ab0056159c5b08c89178e070c6944bc783ea22e25b0c4fb0a1a0e8c2218bc703ee23f46028b6109f614341d1844303ee23f460283170be22f2c64a4c0583ee0e8c18b84fb084218f46ce85f11b5e2f2e48286b507bd2f1e2b383a3178e07e447e8421038634625e3c1c318dd2d8631e8c8491df05d40bb88ef11da00aa5acc1f718dd1cf6259873d23ad2d261d483a509892c262ce859b094128360d681ab048d27ee85780430f1d26ae0f4824c92530e8c1d3843a8cf31454961466b8cd619e42be49258b42127c90b80bb03111f8628284ff098d10ae29887e084a310ac128819513551f86389866f185d0a363658b5884a32c242158b61141a1f8460184710aa22c2421589fb16c228348a3852b0fc2300c238828d178e467c6038133016a463c7248315062242bc49489250e1a30341b884d3180a042c08e8bcb0a9620d427e84ff0eaa1284220818d078203040618609011e2e242ee802b00be09423f0cb09051a10ac5b08a0d228e14ac5e387e1185e2d2460585f70a3e0d0c20c860d24a6418a3f0cb09212a10ac1468b4916c228343898c0d06e2302c28f92a70fc14256584842b16c228343868b0908562d84506853b228e41ae295854c985f0d6437444ef89de1f0a5e3cb090856451c617835116c22834295918f016a300c32c828d169219c46058343178e4b2a617c659161210ac4fd828d1692451c5b08a0d0a562eec19d8c2f08e2300c84a8c0509a6301c90787890e2641aa84ac6590cde1e24835cc0b181a1b649654c2f961210ac4fd914716c22834295919f180e30bc605866f09a63012617cb0908562d8450691470a560a345a48bbb0cb217cc6179144987f0dc48354b61832e06644fd4a0d98120654506442b961210ac5b04c338a6e4b1a3c7c5370f1d2d869528af494ff14dc53f4b5f86fa093e34b853d0ddd092e127831d04951e1e08987a28e5b14f434b84c6891b0d445b0442b96120a343c3819116922d7c2888527180614a46058525180a17dc365809906821f7440e8825104e1f1c396817d081e1ebc246842a96bf06445a48c330a42026420785f508c210a45af87c298670644601847118661e446054c33832211c45a487dd185f20748348bcb8a9614ec95f8c0c8f0f2c243c38af4978f20745afd069257e1e246064a3588f21eba3c3ca350f0e14ac3c48b0c96b34aa436f47878f0e0a345ac4b5b8226128a5accb590a56152c27f8b5f06c62e5c8518b5a96bf14ac05a92af1c912d6e2a887130a56152c27e8c350c1a2d6c5ab8bc7186617cc8a286590cba20346164b5b8c2e42542308bcb16be20142f883851fd12d665ad852b0d9a0d8c23892f5022630bc5ac8b5708f22e5c28d840f246130be238845b179714ac12d92c5257617ac2fa92c918652d6e2958bcb215e1c4c05a8551241e30bc22d92f916b52f2e2958363186a49845e58b5b187e17cc12d8b97258a20bc22d906d0a96451427e86590cba203461b5261a12a14ac1b18c35233e116c23892f502264b9c59a8b5916be19749539260a5cf4bf49738c32890f121c3d752fd8be64be612d92baa5eb03640c152e784b617d495d52af821e044c95752e384b64ae62fa927d88c24aea83ac53b0e1a30ee1be86ea8f0f0c043c34c358a56421a53fc1110f1d1e1e584828d0f0e29fa617cb5b0bea30ba3efc0b5215d1e1e3c387918e2615423c7c35920c91e1e22d8791032214a43898787166a29ac1ac90af04b61e2497392bb17a11e1e22d8363032214a416f82fb0f12483c238878706b2292c54b8a8d24fa185c2fa87fe8f0f432437485eb0cb230ec57681370f0e03c48328c35152d1e1e135833305161e1c3c787df0d0a) (ReplayFast.packedGroup 6 0x1dc568845d15a50a9e66b82a71a520c7c19482a7048e14345ac83171292085c66b809309f635d46d0843d1a6e10746c08d7903ea01dc5ab4d819b02494a6d0c31f0652091c0ba817700821ccc01585771176189c6064d8183ea35e62258c9a9aeb05d40bb83e71a6e0104399802b0aee189c60688ed03ea382a153cb5919ae219c1538d791aea0fbc1f38d9c9aeb35d403b82509aeb05d40bb8d75005535e60ba8177008200ac1f68d7584a235b60b9807b1ab321040c7887e854f00b418b83291292085c2c982a7236a453420485da90cf0ca418f88669a9f19046424b59862e0ca44a48217005a143427d83a30ace15d45ac4d1983ea346269bc44b195134a62258c689293335c0bb8175220e143427d843d035200fc0158cdf012600b44a48c7907ce094403d81730a0613ec2a58543199f21cc0c788aa929305dc0ba81a9007e00ac883859f129200fc0b984fb0a1234a41cc8da9038a0a5c66784a902f6124c4514d29862e0c7c1c78d81070a23124a4c173083a0f9c44f894919c701ec0c7886099bf0e9418b8173063e31f46ca841d113e05ec0c7819119a62184497816f071d335e016817502e60c7c0bb8cc90352167c01f802b038a22040c78191108a427c4624cc99902024c1948175062e05dc10b800303ea42540b9803d19ae328e0bd8a2a993f0fac1284c75850a2ada635cc7d08923232602c4491b492d2633286e891f3199432b4887842e1832433c249180920e65a8819314911cee311870725c106ee2de8622834b17748b141358b5e44f2049c1bb1ad231d40168329062e069404981a90356085c6898d370062161c2d88839118e175445b87f50fe60264863873b076635841fe8d5c8127024c4338d59062e0c7c1c7813490cf06ec6b4802d04a206961fb81a51a9d04d60b3817502ee01ec0978077005504be0b9883f0322215a049cc7502ea05cc0bb8093025e05b4679813502de33240bd883900560e9445384b51ac120e60b9887e826b06ec6b48093005a04bc6a7816d02ea140c28481771692131401581a9062e0ca410b85770ad200b412883fd0802221a097c1bb1ad2140c2848ce31a6e47a46bc812f098e04d41f283f107c23582097c1750a0614241628153245e130a049c1bb1ad200b40ba80930296052415582c5059234dc6bc812f1a5204d66358c9f186d04be284850309860e946bc85b1095a05d40bb8d4f005606a46898587039a44640288211194647640e4409382ea05dc6798cdf025e0e8c049802b035634da097c17509f614240bb8d5d025e3324251849102b2219c431802a825f05d40b984fb0a12048c7068120812733cc02a81bb1ad216c40168cdf1a9e31d41948175062e05dc1d191070056085c68980310b0e024c42083fd026a3582049c055034e05cc42c8839112e23e4049812f026242126a7c3e507ee0fe46ae8d651a9716744ab4cdf837635a466f8d3719c7338c694c3f70349338e2d88c6b0baa327e64f87f499bf337c6b085cf0a0614248f484c721b9337e6798d690b5e0fc40ad87bb193f431c020803d1aba1eac6644c958ad6182a635c5850b0e35740268d12986f16b42ea4c2d837a085a4abc42f0791221e28684fb16b106ee63a802d0a1a05d427d81770376221c01583a31aba30b46b2843d083a0e8c6ae85750b2613ec2848d7d0c0e1b8c6ba84a1091e255a616c1bb0e6600b45e5c593033d2f1e205825096c312cc4b54b59887a182a56ec1911275221e0dd8733005a164c7408c7503520c5c19482170a1a05cc27d88b710fe231c04c8409081610f4466473b835634dc02c85bb02ea18ac8a7815b07aa33cc256815305561dba399c17502ee480238ec68f1796195a2c5c45119450a9e194831f02ee16f42e18249019106ee020802d1aba00f46648c7509f6142424884a3037635948a6841d07e601dc61641bb8b26140c284840b0bb617042df8d611af2130c1f484b3186d067e20585da81eb0ac456e402d833e00b407a81a58082357207ac02d18ea35b40cf80f503f600fc68940f589f614341d58443005a31d46b68317065208745e3404b87560f946719157076500b60cf83170652087428684fb0096322402084431b4200fc5ac82a700ee36ec0168cb901a6373420e83e716ad00b66dd803f1a5216440d2803d19be0e6c01681730102014c0bd809b00ea1ccc39d89890e3a1d8c07a81ba854f067c15380770b010ed603b90c4854f012c6f483b5009637a491186371bb6100c128404b833e0c5c194821d009601dc27d8041007a143422182a703f2162c210888718d61604669458b8a1213ec020803d094607e40168b61199e162c9188b5716c6137c03a89c08b17162c0fc8e430ebe1cdc0698e4719513246040809e98d7143427d83ab07d2110c5ab488782e6221a153c041007e00f45ac863d190a0a9c35a8c94854f31ac6378c79062e13ec192850919220a9c2548c9e99c705cc52684fb0a1203f42518b62997719a41514c9f892a0a2459c4b61808200fc68c48ef858a46a2025c19f062e0ca410e88ef0c662d64646850d02e613ec5158b6119c6012c2218da5178f108455f4b6182f63232477c19f062e0ca410e850d02ea05cc27d8177220e012422186331b4a3234671842103f2221e0bd8a4c833f0c5c194821d1106067a1dac6371bb5067e0cf8317065208740ba831f02ee))))) (q (q (q (ReplayFast.packedGroup 6 0x146c2784cb189e613f4656c677251d32a633886e681070924126808324d5328e29a8186993318143764c6f8d2a47da606c59f0426070a14ad0c70eba0a5247bc4091ea122ae02e80e502d2053a39dc5c70c451cce14481b88b17188c34b82da8a130abc0e64325885e181a18fc191182500ee455802d065205cc18f873b0076018402f806f048e14241d583b5064a162c60689a3031e28b2284c31f065200b439d803b00be091c037805d00c214240978d5d195234f467c822502ba268a284c5030a12131418f8329048e1ccc6d98c6f19fe12d456a4733805a0fb41fc8cad1b6e0c942268dbe80770f9401d800b0e6603643dc90f711ee36cc1f98d9491ef0fa41f68d988e77140c27d8c99001603642a58251007605d40b9817700f623dc015873b110132661948503063e1424030807100be01740378247098a2b448d18cf319de089464c458b80c2162a61ec591007230f264dc0b70c0d00ee007803b001530f661e828921a531be6378d64991b16ec02c862b20c1322601c85912291162e6b08d7100b6162a38ec01f22d50c9600e801f0b2617742de857d0c46140c18f83250a121c72202c4051a9532160c98990990316446f74c7d8b0a0eca63cc42f044131ce2e3862698df350c1128cb0912b011444a48ed809a23b2455c05b18dd22562cf8215038522264448191033222aa444c889112931be06580d1001531ae1f8825098d300fc4764c058b263c425f9c5c50c4d2d6625292aa92af0fa412848ed841a2fca016c02d11da016c65c473f8b1e0a2439f48ed805a062c02e8d06805b23b46e680d901ba00b2476c95711da32e24abc957019632224abc8ed1972024402d80d1005923b60ba8177089a112c6f48dbb074a171c03090f700ee00ac47688f6929301a416281d492173fdc0e28297094923b603a807b0e6643da466c00f019123260c88a3690cf2bf4422c1911479143629183450dbd04060368ec081270ad45c2400d801a0402005c02d001604bc04943b58a1a0fdc1da450d9b2a0fc46ce43b587d236da097c59d0082101c4ab4093825e002c0498329062e14340d48217116e0ed442281f501a606ac639831f141a31a411288ba908b05cc43f8571035231bc04c88cd08de43dc42288c68a1b04bc0498329062e143401f821710ce0ed403b888387ee0942433c1731456063c03a89a08a1b05dc0ba850d005521161f58d1c8a1b159c0058173063e220428681c5108a01f484f8191118921160b9888108e61cee0c988e08a1b0e94097800b012600b41948317042e451c1da88ed07d623242ba856708de182a097c50d025e32140498329062e06a400a82171a4a07d48a3450d8a1a04bc642800b01a632d4016832902ea0c7c0bb873b02f6336c01e87330056479c123818b031e47c46818845028644aa39dc12f190a024c1948175062e05cc0bb8881005600fc10b8d2503ea28aa286c12f190a024c286886706520c7c126873a90cf034c005473b825e377c00580d31d8232d42288db68a1b377c194831f1a8e0924113817502e605dc51688bd005600f40bd8cda825f002c049802d06520c5c281831f0b26102c2ed85bd0b8616fc39982490e0a00fc0698217181a2b6c55a8617191a07d4696404b8e2a0e52005c02d0a1a13ec00581ab1a6e10f409785c90096219c6e4873b23e1219e00581ab1a6e012c6cc817502ee174c433803f00560e946d983eb074a103446448679992012e0498641005a002c28684fb035634dc21e812f0b9247c439d817f0126219c1948175062e05dc6ce841d0066220c1d2802b007e00f410b8d2519b607d42c8804b07e62d5a441ccb5089636da39dc5c90bba140c18f873a90cf002c09785c9005a177428684fb035634dc21e8503063e47c44338c850e77164c39d860690cf1904049412f825e024c4338dd10c6e3722433c00b035634dc016817502ee219c2cf803f038a1ccc01591f1074a1d34441890b083a31aa485c3a51215220e28684fb087a05cc44f8191125d219e049800b025e219c28684fb035634dc21e802d06520c5c10b88831292173c03b90f69293143427d843d18d6242c20e807716ae0f9c1fa8db6921730146ca488382ea05dc01585670aea182a433c1f11106242c4334883807e220a485cd4f03ea3d5a433cc8103ea000a1dacd1918f10a9e2e19080825f002c2e191f109f606ac0ba850302ee0a9c03b807b0056152c43383b51216066c097490b876a22260c9893c90cf0c5c18f925a876b05cc455819911290a9e00585c3210200b2005c00b10ce002c15383170652252410b8093076a2224476890a91130ff486243b58016024c66b8949062e0ca410b82a70a1a13ec21e8cdf02ea05dc44488ed076a43146b6802a91ef05cc6ac48ed8a1a140c27d850918fa07d4846488982e6451c01e83b519a6328c63e400b862e0ca44a4821719ae024c016831f048e34a40058c0d0fe222240fa88ed20761d8c85a890b129e23da485c041228d23b665a82251a8d222668782251935002e0498d29063e0ca412382a7062e252410b817316b215c4476888903ea026468e890b001645325acccd7063e0ca412382a70a1a05d427d81771a6e10f466f8b59005534de0ba8177074601040154d29863e0ca412382a719ae024c63e8c7318d208941d2817502ee2d6445d802a96b3143427d8041087a) (ReplayFast.packedGroup 6 0x64c4484aa58a2e14642898aa4a6d30c4438253678332064c5405365832628ca642c199032e32129b1c59d078937462ce8dd09d0300f4740807ca6c304ec8ab4dbf88422d5a52ac337066a0ce452a4293852636fa07fc6d104da03fa9afc26f020a03ba9aec06300ca455a9adc5170a2a3052706d09d1c1a0cba651c0b519454d660cb8852a6af145c28a851318994c362988d1ca5eb04dc0c646678cce4bd23b9c77317393a7e297930c99730ddc65c4e1b9c3605ec74f4cb9869232e2322c64510654af661792bd18654d562cd860aa6a7099486b4c31843a01246185351831e271a9a7cb9d269b428c6d2534b944e063c5585349a1461b7a8ccc26b26513b0609f81d105b10b368cc91b9030108de16682368d7f164c2cd86be9ca33b047284d4f8a62353a9a3c531030d3b060988ec0a68b2bcc57482e115f9043e08781808d1f1a3c637871d004e053a909c5bd24254d0e13c832e8dcf180433686e6a6830dfc197533f905e11e43ce533d8b3619f299bc535021e4cda936c67724d94cee4178b9ca61304dc15b4d9986d636620f9c33b03e60a1413e9308a45b0dcc9165313869a0dcc9895339869a420a99bc0bb03054cd65c082e1170d4cce3d29331a0d24b9a997c3390dbd4cb624080ef064e143a995c36906e23002994c1e106761c82370c33f0dc14c9e3c789fb024d4c9683686db2647430c390828103f94c8640082409c7f38fc62a85f516f138fe2f88e3e99330d5c64c4b4986ae2d2298fc2170bba4c762cf8606a6371a5c8dd44838906195a98cc4a3094a19cc1e453178ae215dc31145e78cba147407d85e6a62b0cfc6d253138e2a48b617c8390a10714bc91646ed8c2e186c5d946a584e60b5a2ffc39d210517e633786c08a670dec35241398a661bb437485f90bfe04e2988c5c10af94c3e18982d6a61b19bc341530ba0d22e72841c059210634da691c3730e1e1a64691436786ce1864926422f838e08ba15bc36b056d4c263d088290db54c1e10b93058b3e08d2981c1d1048d4c06139832e861316640e24235807e0712118c235061208c2080c69f028616dc08084c8a5ff166402752d581fa4b5297cc6950bb53b160268ec4a5eb19cc2be52f189fe10f28f1c3a90746128285ec04500860a7a331c35323c60e4a32fc35305fe42f22abc6630aae197a973c365172d36ce30f8db2a5c3003c09152dda4461b9a965c35120b94b2694c803f053d4176088905d0919446688c8afca58f07a4054908ea58b16642ca82a4a55f100c7f250df8772437a953c59b0c114a960d681ab049119164018644a53b465436d4e0f9f263c7c0fd8e0ea5330a7c92881c2a51f167c3044d998d0a1be233ac26d0cea19a46cc468d8daa1a32946c47b24f714b41dc84a0a4d715ac3045269849a091c930c5c923e144162969104a3c7478c617525b8ce21c1c61752578902143a82ed25120ba0a7a929c37b25c1494614f85a3054548e61a181ff232a1b82918c2a1065e06c40ef81fca4470a842cf8e42a443396c0fd8e40a40300f4091423386de08ca8fbd1571c8a0b5a8f4c50709f2128a8f1c29b0f1d476602d805f048d475609f927aa29b08540c4428f869e0a3c8a651a38ade15d4311516b8b921892723c47f0d2219a4723515784da0b4a8a6c205065d38e640e90691a790ab61568e38a2930c8c10b4e3986ce0ac41158e38a28f09b434c82d4a28b01740a75143849a091c2e4913180be47c2895c3e50ba9382e1be8e0aa24f123c7ec411f8a62047a0ebc1d703ba075403484c8a20f09b483085590da6441a88cc9b305ca2bca887c8090cc11a963528704a20f09b42ac83790daa366287ac67721a704641524d95869e365414f50958c42449a705c6210c3e382a848c1af1c19421636a81e7065d41861a781bf0cea0a827fbc5f303c207f27aec47b10193d460ba826f21153cde2ec8f258cea1b0a08dc06903b10426084811b005537262968dc89e2315849094ec1826e287a740c105005539464fa813317f5391e13886569c870a8415180490385240647f89010af938fe2f98b668f331a5c3cc4e0d84de00aa1ddc603037e176433a83ba9c170d3c845909d04e215f26f4c2491bd209326f7d09d1c7e0cba6edc3611bb537a603291f09bb70d7c5c34dd1808e0f326e6c05f03a937261dc843a9b7f0a3c1974dbb8a3a17cc36f411f823e06226dbc3391b4936ce310857c9b5f079c7924da9808a394268cc3511a3136962f892f09b43046425343bb8776169a6cec3b9094d36662be8d8103a60b526cac323043d3606349869d0af935e62148d758f921de26b8c36921e935b61b792689acb0d149284d6199b64a623f1c5b10fc5357620590908df70fdc37d49258b422492399c58f0e6535661a691309a9f11ec5ad467988be19e26a5c0571e6d351e01b8f5c9a8701448ea4d3d86d64882654c353195134de02c910e9a5b147492b4b45869a2d1225fc5c7097d34a602e912a9a4b0d0c9654d1d86aa478a68cc5312471343e294928c9a0f425c8a24d038696061240dc04d103533fe1a692dc985f14dc61743e18812450a036c06d07c133e6232929c99e708843dc821699df14ec1bd86ee924b0f1429a892499bf19dc2524cdb8166123266bc0b50f0d334e34c82d699930d440c2400d810200bc0064cb984ca0e5265ac3650c3209643ff44f1881e)) (q (ReplayFast.packedGroup 6 0x7040e2859f04393df61f28df120a63f641f28df120a63b3c2e391271ef9414e821832b0632367c40d8ecf0442171c05b8de1246635ac10e812f20a548ce06e92298a1613e4476855b088137c61fb83e500c237c482183e500c200fc1d281a9236607146a491c707e6372a8e3c1a704f601f40aa839b0656142c06980d9196e321c047805100563a040708cdd001b124400650438352166482151c18c7a373a8d9c6d50da60e949ca51a39bca1aa46f351678daa1b448e043258daa1b3c8e3912722ce18dc6e983251bd5459e36a86cf1ade0c946b351278c8218d46b945ef8bde0eba85ac6411aed42c631e8dbc8c5b1b54368862ca0c742c486050538c72372a821c6d50da60e949884df79bee18bc0d150318da2468a6c6cffd0c5e3632812c42107652e1636a86cf17093ff636a8ffb8da21cea5c2c20d251d12f615a84bd17093fe63428d911aaa0abc68547e380a21f8a7f6c3f11b093f661fb83f91b352e161138b849033321440c8195031e2a1a732ce651abd3df66b38f758c6e374a7b4c69b09853d3e7a783ef07ea365a7a7cdb507d6366a7a0c3f107ee365a79ccd4500b236d278ac40104a118b62e3862c9de317143164ecf8daa1b4c0d483a30b4a15f270cc3a50daa1b4c0d48e190afa16a42e391b31ccb18dc6d34e1f8c6e37aa70cc59f0b4638642d8863d1a99386631e90eb1bd9382e31b8dc09b17362c0978d86991316142c18daa8f5316ec6a187a919111f5e1a6938a8f6f16849144795869606023c9c48f0b1a19823acc6d11c1515761a98529246512ae02e803d0955155615782eb0f26157431585548abb1e543c988070c561572347c38505dd138e1f2858b09c508e611c858b0812138a2adc20b1035138e2df85da8473386435786ab0d66449c7ec8ffd0b1616fc11c8f9909c6067c7f644e389c612b484c8fe50896034473244e38ab6150c271455b8b1a1f5c86383af22b6106c20e80391ff2387c44a8f3884731acc3578ecf1fda150c11c44c18b76459a11cc6af0d561acc8938ffd1fb2163470c8ecf1fda08e470f841d075e1ecc87e80330b1616fc2ad84e302aa12b431f863921323fe47fd8fe50bba12d43118ef10d321a3c014914484731abc3598ecf1fda38643558fd91e2a3fe47fe88951e7200e48ad87b704721eb431585bf1e823dd47a78ffb08923d347f28055213213043ac4f4f8bba420464692ae9e8347ec778854302ba156a78ac6af0d663b3c31f8fec9d9f162c2df819e9c331acc3578fd90b7e0f949db458ba77a155c9d585970d5e386406e858a9c330fcc1f690088b17404c1f490308aaf165c2c985990d661aac35785570f2a1d742c58ff91eca407c9dd90628b1716fc35786ab0d6615fc2ec85990b26165c9d585570f2a1d7476785630b1638647a0458b87e6162a767c7631e9e38641f480391fca3cc48214e199fb240947d2828503ee06d22abd3ab0b2e164c35793bd0aae1d8e80f83e92079155e9de93ab0b2e16642bf86b30d5616fc3578f4f1c320fa401c8fe520863cc42ab848f0ec617c485a4e19a0123f648128fa5050a07dc0da875b0c56059c17782eb04b20aac69b91311ef9162e70c8f2f0b1618cc7b44e19807232240db81b903ee414c70c47599e2a3bc49dd8ece8abb19842ae8758a77b16fc2ec91eca77700e479845578072123c14285571e61202640481b8a0a7036482953b98a4e1e22893d1271ff94ede1f491ed1fc94ed62288fd6a767149425053b186964d1a9d7c50509ee12829d6c5392509152627e8548a097412c247900ca16b42d41db53ab8bb209429d4c52d0941414e0019053050a3fb29d3c05f03b1156e247855aa5c3006c97053a589b609429d1c52524894e7e292939ea74317d456345579012155a9cfc4a109fa15327a7cf4f07d23d02683c33304b617cc683539d8e2630ba9c5c7170dd148a6292907096132c2430386d524514e0e1a68717072941ee38a907aa67319c49c552f584b60e1a952c715267145361be86fe9063175c20647238d9a07844188b9c80cb0194391514786e20632147c173051e13e48a64b5b85ea451a399c53116b50cde19b93828dcf0d5c37344bf86d24bd2241c0350e6509de13b8482865301ac25f4317865200ec2f583170439203e02c880e81074a94041527f86d649fa146c339051949361b5924c89770dc425d42f786aa0bda3f3c12d0fcd4db60319186907f064c0cb883e877b19dc1de936d09494e6e0c98197130d4e66150849f053d4d660cc9358a72f050c90d48898a7e22229c1c34127054dae0cc936aa1eb0c0487a496b89aa136c4b541b3820a06ca9cac5cf0af92eb65d484cf17594e4e60e9391899e308a6e8c047079110e621c8dd0a71f47ec261514d869e0a5c8a6538d8a0a13dc252538b86a60f7a9c4c31b06220a82091c0e902454e060d49380a70f14dc1ef53858a2e145458a516f868e45ba9c1c34516a50436009826f021a4a6208fc351023d4e060d68218a6ff0f2c361537d8b3e183a0d9c48103654dee0fb81f51c514de611083c50ece168415253778b2a166415046f58b2e485a15cc36b0dea0ae29bad37313fe135c60c537389ba133c5004c5ba6e6286c26b8c5aa6e713742678a208cd70d4c33583de816302c401553718b3e448a0d9c26f03654dbe11084a3053a12829b6c10d00554d960cc9364a6d7) (q (ReplayFast.packedGroup 6 0x91a0e0c6d50d9e167c106860e826b366c3208d9e806f070401b843b0daa1b3c09a931d1b4504d60e080371b3604d431d8d9e826b16640e080371b361b5436981a90c62369c2de90310af900de0e0843b001a1b5436981a9095e00dc2cc8135083613345814135806e1664257829701e2070421d800d035204d48f486d30d9e19f435586b904f6375c6c384910b1904d607886d50da613e43678507095237544188495099a17c458e4037895e0a5c07881c1087613e43678507006e168c25481350c76375424a87e8826b372c6f1841b092a2c3a01bc4af0b120a5c01b81c108760e7400686d50da61b3c36881a9026a372c20d8b15119e232c58b83b30bda15f43d686310b5218ac6f087ed22c617146a48de50d021dba09ac4af0c7612bc2c481c1001a139c6d48c83026a1d92273c4af038218f46b344af838210ec36a86cf095e12f698e8dce895f0a5c07881c1079e003436a86d3035247a425e85a309222c1446b84ae897b0a5c07891e903820f3c00684bd0ba610342488b04897b0a5c07891e9038210ec1e7800d097a234424a8b05081a17bc32d44bd81e20c6427c8091083a06245878a37092a03f407c8de315c626b418084e6826b431c3fa8134852f13e4283829720ae128425e48d19bda225464944cd919e1332418c48f160912f625e8297038210ec2f78dcf20ae3754367848f0fd32c742f88b0e8ecb00cc81245ef8daa1b3c98e44bd852e415c0e0843b0daa1b3c25e841b0bde1664303865b8b321b5436981a91bda196c2be85bd0d9311246f5465b891e235a2f7cc7b03820f3c20644e79b1e233c36a86d306420c9c0d485990afa170c2df82d51aa637ec1588aee897b070421d88cf001a2c0c1e786d50da606a4206859909990a5e0e0843b19b212f48f48297161e123c1cc8ce6897b106c20e8ce1112a31b214bc1c1079e003418c86cf064e06a48f482970b4616649288ce7081a37d214bc3cf0daa1b4c2808507052e130c67484b311b22c1c257c8310af90a5e66c86d50da211248548ce4838307042d186d30d9e415c8f4867d05320c9c18c800d2592094436a86cf08de181c25e41c1838216bc00684f90a0e128464482971b5617543f9914f02b633ec257849309ce3342257cdab0a0e13e42508319064e139c66884af1e9e360a257c16d075f058c4d74297838216bc00683af052e12bc3f487f507c6431c8ad803301b231b2257c5af0bdd0ebe0e0850709f212842d7800d075e123c2488ce709ce44f46848f890fe50ebe0e08c890a0e13e425085af001a0c64367832711a22c7401f83af09ce0a8c0e28ae50b3e12bc2f7c3e319cd12be2d7839d0fd2196c3fa87f307c61fb486385ef19c10ebe3688b1f0d9e2c742d783cf0d92140428384c5163212cc25a84af1a1243ac3fa90c7075e147c207879d105e1bca0e0cbc7079e140427c85071b3e1d942508de3091e07048a584e7098a341425a8b18a29736246f18319064e33747a7c2a3050e2b923b2cbc7001a1b4c36785a320ae47a433e827b05321d926a3cce10c5e33923b2cd9f19ba362424891a30b1b059425987650e79139e01f831909f205a489c80d9030d07062c6800d052e33746a387ad0f66453c87e81c11a0a12d427341c1807e00341958319064213e402e8f4902da352403e80d901ba13042398187038212b40a682f110310a5e65982970b3e12f48dc40098966002439e4f4980be0b1406980dd24d23732727c15f1c9d37d65858b050cba2b826f8c2d52295354636a86d1047a45aa659c0491e9132ae6fa905719c92b46586861915a131ee0068250978f00345e34c69a25212f61958319097913362eb857c8877142c27c843d112a10ea25ec0d907cf037410e400d801a016c6f883e5097a13346348cbd18f616648f08cab07ce32cc2288dd2995732ac2288da6997b48a41104c7b9e9e31ea634c4bd1be231a42cc85a51e9e36e2634cdf1099a31a46de84bd1b6a00fc1f2850b09f2070c105844104423d3c6dc91e10c623702266cdf1001a12f4190832b00b6017c12386d10c5213346da8caf089a3702266c3210656091c3688629099a32cc652c44919791336368862908a2112c6e944bd801a016c02e8df124660fc46f8800d00b6017c02e80d901ba48cc195801f063212f46829129043a04bc1f48cfa897b48cc36a86d3035212f46a48ca10b3215f42de84511aa112f691983210656091c36a86d30a020c9c28381a9031632dc65285990afa16fc2de82dd099a32fc25e8cbca46732bc0c58cfc9efb062c682400d9be20f9400683a30ace15bc7a085db1b720fa46cf4c7b9b3e0f9c6e5400d8656142c00681a71ef917fe157838515d5069e06c80d3011d003601f83e500fa05546f8832b06320c841938507035200ac07092331efa036406981c104f63a04077816d02764b24934821d1b9a04bc006402f834e17fa006c02f1a8231fc6578d9719aa069c028839b001900be1f48c7b195634fc6af8cd1005e4abe04081a7044a17fa7bec3e5007e01f46f884f90a0e3df47628cad1f894a3e1fc83ed1b7148ce6f883e50a1613e463480dd01ae11041108f7d9efa0fcc1f48db49efb365c1f68d9a9be30f9428584f91be2414c7be8c6901ba035c22082211fb13df61f2803f00c201f41d2832b0a1606a47be80d901a6023c01581c1036642920e0c32b0632) (ReplayFast.packedGroup 6 0x24e232dc83f199d18b61f285ef8ade159c2ed45ed92d625dc268896c89cf14f427345e3874624f442b84d509b624e44998d4f1111178629486068b9b0e941d484c316c2068a2d2c3a3074a1034014801700f6032c3fe86b523c5168e29389288b1b0e9c1d485450a8e143a2c2c523252a14322adc8030c8513c630b904889cf0e941d48c06897311e425c86f312e9132e1a3839488770e8c1d493b2857f1d3c27842bb857e0aea203c5dd0bc209321f3c56119290ef6158822703910ede2c7803910121e4a192c05f23b50bbe1a185f30a2e1b7a14cc16505d50a3e39b87b1076d06ee0dd83ed07f23bfc0c58e70837706ec0c58e7507e239ba0ddcf0507e23bf2071d36510cd013601c923e806f14a43eb400d8da61b54006803707461694767804d01c606ec6c3828f090a178c9148d670532372c17791631ee90bbe2658d451b6a47f431b8dd70b8a374a14cc0e3009a00dc0dd8d871d9e003482185bf0b8636d46eb91fd1a890a3e071804d0376361c01b8ecf0b523b1413d800d0a020c841938507051e372c82185bf0b8636d46eb84c305aa393c2c68d0111563362147c0e3009a06ec6c380371d9e0034147905719b2059414c8dd30b8e17242e28db51e721cf46eb4299809a038c0dd8d87051e415c66c8165006e3b3c2d48ec504f6169400686cf0da2184c14c83250fee442487e82ef09d60e0429f871b1bb10a6602680e3006e23b43178dce851f038c02680371d9e16a40068dd521d60134071800d006e3b3c762827b1baa160c18c81bb064e0a8c6c385a90fea1fcc403914f0cc2192c6eb85cb0b9a36d46a28f391c9e07342608d01055612b445541bb809a038c01b8ec504f63b3c2d2800d09f2141c14c8cb31baa129466c85e3092648a46b3828f1b96160c7ba85c70b9217146da8f390376375a147c0371d8a0a642d28cb309f2141c2528fc50bae3b3a071c037080e00dc18c85a510360cac63c80e307cd082e3178df2809b013401b820b1d9e17142e583bd051e23b4893428f8d9236f2105c20b051e01342e9843b006d082e105828e895f0ff4852428f809a116c01b85a507461b5436985e324520a3c8b191268953152c38d42979ac612cc6bd428f88b600dc2f19229009a449c01b85a51d9e171422d85e3245201342e9828f09520a5c82b8cb30d85106e34281a2851f00dc2d284cb1d9e171422d85e324520134762827b001a106c14744a9806e1694265845b0bc648a4026800d092642d420dc3990c82358c6ad8d3923fa35ea14bc64119950a3e85a85830c82358c69c8d7b00b206ee32591d722ea1982026c3bd006e3b3c76285a51036140419084f90a0e139c02684091bba36e444a88ed190e06ec1cc8cb3051e378c2528cdd09260a5c2e28de5098612cc0bd8aa0852f35ac31c8de0837700dc026840909ce36e476785a50746003436a86d31b12156c6a4916303750136273845b006e3b3c762804d1f8a32f420d84af0b0a046403e805b052e12a22c2c319064e19dc151455ba3fa11246f285c51bc1106e01b8fc50442169428383990835139e01b83ab07fa414a257cdb91ac616f431c8dc0877b00dc40d85eb06560c641de821d095e13360658296895f00dc40d85eb06560c641de821d095e032c25444af806e206c2f5832b06320ef410e84af099a3702257c03710360ff425744cd877a17ac01b881b06560c6410e8037099a0ff422680cb195d133601b84bd903612be05b82208953112c65243bd806e116c91485e30ab632f476283a30656142c27c850703520344038808f077910ee88a8ec4883732cc8e1420b806e169402684f90a0e242a0e0cdb9037711246f040458c5e370201bc0370416410c0dd8d63008a116c21d863f0bde36f20ddc20b006e410c022845b08761b5436881c11b7a18c40dd420b808a00dc1058db9095e18ec6de420b8416106c25484af0daa3fec6f544af808a116c21d85ee895318d4022441b84160e94022845b08761b5419586d3064206a46ee8d9f112a167c0e08c87236615f46b5841d1a92171c6f08249044e2b4a105c3a5008a116c21d86d50da613e428381a9041612a46cf8de10836171c2be85a31bc61284247845b0a0213e42a58543189512a631d8044892b088c316420b8c62011601b8045041617ac2548c69092a36e2254c045092a082c31e803701ba358a24ac00d1e29082e01b820b1b2e36f45c28d63092a36e4705937103e2225463f8033092a36e42c2800d0bde106463e87b1218e1cdc3fa8c91195e05fc8608d40892b2e142cf8494837706ec6e04495801a0cac19086d1081635748f08dc107670924568420b83520e94821820b1b3e37742cf91b31a9200fc0308401238e0712105c6d50da21cec06e820a847b46b48ad420b9cca00340d4820b047a387c2cf91b31c3108f62c2800d203a35ca105c00d0fea431c1058d6f112a31dc0198c7d083217ba105c7f5218e003431b8deb112a323c01987ab22b632aa022c6d50d9e10ec25e80371b6a410c6e583b3006e36d48218dcb008a366c2c2800d0daa1b442e3863d0c4a359c105823d190635148318764808b366c21d86cf008a320c24a8dcf08422c542f98abe892b1b54367937c808b01140e185a3112a373c21d8dd51b3613e436785070942123c5878ac10bee2c721d9c62f1ba50a5e36a832b06421b4431186290b92)))) (q (q (ReplayFast.packedGroup 6 0x181c02740cf8e2a3262014c2f1222500961ba825f214d007e0598216801300240cf83a70cb5005e38a8ca8801315d42b380090a6e4b4c2f040098726052c1da819f001200a400f8017004a033c3ca812705fe45bc064414b869649741d388e10296002422d87850ade007c8f8824b07450ed6004853101b242fa1d2c36f0e450e4e131800908b60e4c1d1c8b911ce23ac45e85f31ad909761bb86fe817f05b4264400984ba01ec00483a711c24b4c41f400984ba0e8c1d2840d0aea159c305886107ca0e941d19129000602fc1da88672052403435d86b50d5e16447f4904b0346059c00440bf90c244a400185750ace182c38a80be896307ec0fa8fb6817f005c1d180251866413c05f84b110ae38aa433c5750ace182c1da904e90c30e9c23288e090af07ec47e4831801a000c0fb8d668f5b0cac3d64809816e10f20c4c5370cde049c0c4480786861fb69a48b9a8fd31c2c86843b5876a24142fa89608faf064c44047b184ca0d2491d47ad801a08623c9c48b0f391e162ba856f0726188a364c25f0d911d9638a924a8af30d2c1c74393874e23840a5c19f029607be0cb819910ad052e387819f06ee093c014801f02961d943688575005215e4012883f02e60d2c86b922b0726099417f81ef26851d961bb869905f20b5c189870f0aea15bc34c911b05f248b48b482d8833f067c3b1c07b04a11d7e1bb870f20f91cf61e8845286f70dec17c8699261e48b239bc461081e4792340c00d1d91198633b8da08b47328c94085a28bdf4a0430545ed8122178e23092c28bc3182c83d45cd8a1a428c5cd45a583c2095c6b245a38c1630ca2c6c5352565109e6d285f1104a1f1c213452f84da0dec66944f1867e425c69644b98a5e128a258d013084238aa219c37b16b50e9e1d38713086615421d3c3a708663a2a21dc25f21750e9e1d38433833e11cc12843a78aea159c1d383a30866149c25c44338866261430b825d0aa215d42b786230ace181c4b08461209210ec457807b10f2066c38c8942887717d45bf8904886709742a885750ade188c2198567087614ac2a585390d5e1694278860716fe0e941da81a30b46185c2c684b11039168e8249039089639fa2c6c9670eea2422258c6cb20d24afc4b3897d0a3e103c25887ae89e315d42b385a3017a182221dc5750ace0e9c1d1858d087612e62d1843d016e182221dc25d0aea15bc31185670c0e17342f8843b09e222d221dc58d0a9614e4219855104ba0e9403d85cd0a3e17c42ba85670c0e1b2c286881d20d21c6435a86610876103c23087af097240a22e6cce3113d163612e8551086615d42b384f30a4a149c303807b0e321abc35a858d0b9a24bc0cd88608b9b17c423083a5074640a482585cc8b1b0e8c44f88a30be2118482544f188c213c2273c539098510ce1d283a304ba11cc20643b58be217cc47e43a98a72131212ec251033f007c00b83e500fa1a042b78567033e0ea4219825d07e20fa434083a507460ed46cf858d01a64504734816d0ec910ce2f084d5086617b427383a91a06064c45345e188661d7c4bb44e789ce21cc26c897689cf1354270886c8867139c1d4868107ca15d42b784750c464b4c32d868101a6037412e83f107d20f942b78567074a007c1d193970bb647c47cf90171ef2092c11388bc875317bc2f1825d0bde17842f783a508661a041d183a90a8e14a42938943125e17c43b143a987520e942f7825d0e7a130c1f883e907461cdc27183b48e6f0e9c1d183a90a1e138c6cf443384ba0fc41f486810bde0e941d383a307521cdc219873d0ebe24e426184e3076a367c287475f87a2097239ec5390bc30f4449c44338aea159c21985e08e6f17bc2f1c93d09c2178a316cfab1e4607ec709425d8c5a1a042f783a507460ed412e83a3074a40046cb83e50ade159c00f801701ba034c06c8f9b1cce388403e87371e7607147648f77044a231445e873b85fa45ba39bc3a3074a3e6c2b7801f207607d4462875b117218ac1a48f59086e47c47bb425d87ca007c00b807d074a0fdc6dc83a3076a1a042f7856f0ace007c00b825d1e8a03740698fa91ce223140e28ec9259e3e0411288bc8d930dd48af425d874a0fdc364825d1f0217bc340856f074a007c06e80d91f52389446281d903ea1c7c45c46c987ee1a041f283a501a61cf212ec3f70d0217bc1d286c90ebe1e1439b8fa901b2034c7128e7103ea097239bc0dd0d011b261d283f70d021b2406e8fa88d930e9489680d91c491a061d2862d0d020fa41fb83f3204d17be39b85ef0e760fc439b83e50ade159c1d180dd0d92176c1c28f9e8d930f942b785670f26176c3644793802e0f94069873b07e21cdc1d1862d1c6a39a43b2c18b1ded1cee39b83e5074a005c1d1873b01a61d947338fcf1c6a062c7794765874a0e8c06e83851f351cee39b85ef87ca17bc34047378e6e0fcc1fb83e907ca0e942f780dd204d1cde1f483f707ca15bc2b383a50e6e0e142ed8fa88e6f0fcc1fb83e90e6e0e9439d90270d763f6a39dc0d307ee0fa41f283a50e7618b439ece71074a005c71a818b1dfd1cee1fb83e907ca15bc2b383a50bb63f7239bc62d07461cdc1f483f120311cde1d283a320120fdc81b46c987461b241f483f11fa51b261d283a31fba0fdc7e74681874a0e8c340900107f23ffa340c3f107da402a330c86d032a) (ReplayFast.packedGroup 6 0x36463f406d80da018a114c06300860a6c1148d3900db01b40b688ef1c6901b60d3806d04a1069e004832500be06ac195850b06420c9c28380411e92069c50442298b6208a41c685d50fe60e448a786d51ffa358c64684c10b8a0a5a1c8c38d038e0cac19086d1076635ca1c6c3f107ee358c6af8ffd025e35cc3178d6e85370374031406d80da3d02114c6b70529018e128804300b6018c14d82291ad50a6e021806304520fe46b34295801a161c2c18d30847b43042ea85ad1aa908a628084f90d9e1b441c684a8844f35ac6b383ef1ac5070611481c11941082e6a48d4107de35120dbd28f036d072627c850721d901b6280850705a2131c03641c18a16140427c8507044a302a0b5c1c11b95018e02d816b00c506de4188dce82d705ac0db8dcb0c7e37720dbc16b0c82470202bc00d036e015c69541b783ee07d4645416b84a6056c36a86cf0b3a18220adc00d06560c6410b87b90f59018e02d80631b3e372c09ac3f304a1018e03182530c823dd4266800d0656142c18c84f90d9e10f4443406380b604d402d804300c618f431f8dca80c7373c6ee83f50d6e00246ee800d0daa1b4c2d38ded00c616a42d8857d03563532031c00d1a5600e411e405b8d76010a02bc1f918e101365668ab9044e003469781f71bd5010e0318de70086371c02d85010a0e013435980570986056c1f483d31b61056e6868dff06420c9c0e48d5705ba0ad4578404d80c6379c0218dc700b6013402bc6b3096637fa026c0631bce010c6e3805b160e01346fc85b300ae1f04108815b1aae01640e586d10c3a2c320adc5010a0e08ec262405789820f546ab805704763432026c00900c6379c0218dc700b6003469a86d50da61b3c2de88c716161ae42be8dfd0afe165c6d88c3d19d601343dd84c1064a355a026c039218e1d74026865d0371018e0218dc70a021b4428383f1036e37e40318dff098612cc30b8c4080c706dc6fc80431b8e016c1f885af001a34d42c386ad0baa37f43fa87f30eba453c241815b08a233ac6868cc102d60394031880f05a2355a0dbc0431b8e016c0db8d5705a2010c6e383f10a02141c6ff84c3248106de1f8800d1a6a161c02c81b71bfe30dc8e291d6836f01640068d3507e216bc2c390c1039a1fcc155914f0779010e8fa8dff0a020c841938507036e36c40218d0d098e12dc0368d5705ba0ad45f883f72132379a021c1b723ea37fc0218f3d1bcd010e0068d351b62164401c805b0da61b3c2d683f7047a0f8c89e8dfd19d61fd414d80e502d6431c14a804d0086121499e8784836f47d410585cf0b82107c6ff8de71aae343425b82b50e8a06dc35e420ba3ea37fc0068d350a02141c1c88de70b0e082c61b87f30c56107c68684c7236e01b46ab441f80b60f4e0208e3484170e446f383f91bb2018410543918daa1b4c2cb871d21ed06de24f8cea80b7364c1958321064e107c6bf81b700b6017c02e8cc1048e355c68682d3044a0abc56641b7836e355c8de8dc704a2072600481ab0daa1b4c1f883e91bce36c42e185970af906de6c9841f039234341c88dc70fca48743b4875d036d0e460048d0d00aa364c1578321064e071c16986d50da60e442e583d309c6155c48f857c87a71b546f386c70df623043288db0872334340e38d930a02141c6ff84c7096e1f9a0e4c1c71b26107c6bf831906420e4419381c90ed61f641e983cb1bfe0b542dc82b10d8a002436a86d310221704256868b0c9637f42ca857d070a24721e9cd93083e35fc0e4876d0f7e1dac88487690eba071c18c832107220cac6e3849507a637e41248227036e0e145c441b7801a34d41f683f107d237646f38db11ece04bc64b81b71be512560e38d93001a34d42808321064e141c6ff82d509860ac44558ceb05060a621e9c0590b7635fc1de82ab070a0f4a1dec5c50da61b4435384ad07aa0fc42718de683931b5436881c91b8e016469b8f4d22e2088c6fc8ef11bfd07261e58dff0b720ac41de81c9092a37e2105c581025e082c6fc441f81ba364c3eb841f1bce1b146ec88391aae440c31a8df89073003469a85870b6217543fa87f30eba18ac89f874719d63434072805d079605a44078dc6883f00243eb8d930daa1b4c18c84f90d9e0c9c283841f1aae231c41c8dff0b7e15f42ca93770b2e37f42508df490730c84193867f1be1107e06b82a7083d1f5e6ec87d707e636c23ebcdd90fae142c27c83e107da371c602844181ae11023ebc3f91bcd1e166d88df3001a34d4195850b063213e464b821f088607ec6df441f9be637640068d350656142c18c84f90882325c10f841f03f62d5a2acc00906f2078c13685591ea205dc18b90bd00564d74981472386460c5414f43a3874620e40c88a528163002405280b08dff00240568f328cb7002401e802b014204822f0c9a90322261a2bac5750bc22c6c26b8b188bc313742698b208aeb26bc4d984cf13610ed69ba83b48adf00242cf81a48acf004c8d343b5983630842698a02863f4d9c18f8a9c874f17d452943a383260664524419f8326065c4c44009833e0022178c1e304c209320f7c53b0df9002600483a703de2382004c3a711c2002417887d680130e9c470883f001209942ba856701664b4c94087950c0e3a24659804e85e30bc400443938e2a4992178c2650aea159c05992d32502181c1818e888297)) (q (ReplayFast.packedGroup 6 0x1d8488482eb0d52026a028c00500a233dc02a8ccd0d5247346c84161999a0f8c6c14055893e220c6c1405180a20154661849f110633ea02ad13f02ca0a0c3b0910905d61aa41588d0a80a3161c280850700aa1d1c284876907e21d7489f86a9098e014424f90a519a9014606e8fd8800b003468885b11a2e142c28084f90d9e1b4428381c119da12ac662816507c6346c02081c90b42106490b84850d5234cc15881610ed61ce43b7923d211a00040028051193a4314697862f1a561ee44f18c7082c3442487e82ed07021c6c29f816109ca42340e5c4ad22d907062d8800d055e015437d8d1b093e331490386a9096e34ca0dac06300b60034285850109f2141c14a81b51a2e34440e081a7095633b415780550df6142468d83f907e2000c8468ffd025e34bc3178d2a8383003468b8d11038233b40af82af239d07060068d31064e0c6415085d30a16140427c850709561294662849317920fc436183cb211906d602d80630ba6070425581a703961b0c1e581b51aa6124c66341cb89f2141c19384ab094a069c00683190542174c5e4937f051106d603185b100b6070414a800d064e0c6415086cf0da20a248608bd1179e1fd43f9875d0c5606e40da8031068617cc00081cb039a4b3430c927f0ee10a26006832706320a8419584f90a0e3d041fc83f1008236d46e191af025e05a46de84a503923354218849318fe087c40f41c180b6018c0e080610ba6055e0ab86c28383016c031825100db140428384c506420c9c169800d06320a847f6806d07e2059c6e18d4119fa155415784d1176901b61f8829880c7016c02185010a0e018c03686b50d5e0a240d384ab098e426414b829904a20fb406e81c08533370c1428d84852f003468f825107da0374001428980c601b4021850b09f20a241f0829701ba110214bc50109f2165c02086d50d9e1b4430484050a96099438d4289864e018c021806d0d5e016c35a8289001a0c6415084f90a0e128457280f5864e0c8416a800d06320a8414b848f1b1e354c07a8dfa852f0c9c19082d51b0634fc07a8dac85130034193831905420cac2858501064213e436785070b86035c89882a70bb6087c16b85970956128422181a721f60a1c6d18c8b0512123c6f64289967229bc04c8bd2850f0a1c2f985f1166d0a1e5eb85f5167d07066c382851ba901b6031805b0086003418c832700da1ad4150406d8086016c03181c10d6a0c6427c850700da165c02083e1242e12940b48ca3232d01b6357805d0d6a01b428384f909420a1c1448299052e0e146c74299870a360a14bc48f17920fa43a083851b090a260068d151aee35ec6af864b076d0a1e1908319071e2b7a0e0c6cf00861ad402d806d06420c641c7850109f21b4428386af098e1c6c2a58287094207041448bbb178213445df4289a1320a5c14441c18a0e1404263832706420b5c6ad8cf5038235ea144c00d06560c64238825b0512086459d42978a0e1ad427c84a1001a0cac18c829708e20a2410c825b166a134459c42898daa1b3c2c98606850f11c41f0406d84f61ad40d3803d063213e428386af00da05a40729197024e328c1f084a080db1b3c35a832106320e3c28084f90da20c9c28382d7098e426438d854b02d6141c28084c7064e0c8416b822906320e3c006806d050e33b46889101070a3b345f5406d8a0e1404263832706420b5c67b80d300d90a1e2838501098e0a146848d531bf60e1415784b717d508a60068d5b1a2a0a146bb41c1856612dc5da41a7801a069c68b8d31050e33120d3d15d050a0a246664057801a015c68a8c7703f635ba0b5c5c32261026e1598d5481270034699828319d101b61958321048e36446538d5b1a7612dc112809280c7016c021806300da367c04d825080db00346c48319064e05ac9cc806c82d7003469382850506378c24f8cdc8137026c1f48db8813700346938d891ad60c64190832702d6026c1418cdd095634148de838f1a920b4c2ff416b80c200346c48d6b06320c84193829f007a12ac03e8d05213e46f46a491570bfd026e03691bd01361aa46cf84f90a0e378c250848f15c9026e6a48d8906420c9c6f282d501e901b66b5800d1a4e056c55b81f703ea08a2031c05b00da018c04d800d1a4e36246a491af002600f40208cdd1b3e0a0c640875b0ec218ac8a7910902d645140d38de505620a620d3c4ad079636e41f484c082d73524190832705560b543b783cb1b71026e88180dd237a05aa036c05b01ba372c0068d271b120c6428084f9064e018c0b4829f19ba41942a582830a8629cc0bd80d7190d018e682818b01a232da02dc05b00c601b404d80dd01a635ac6dc800d1a4e0cac18c832109f21b3c3688cb701b2321c10b818703ea09440e0832508e218341f48ddd1b3e069c12386330c5237820e0c16d1ef9026e03180dd00da016c03180d3196e3ff46f0845b06560c846b591bd049207046a480d91ad616d46a187690eba1cd40068d2706560c643678c87042e00c404081f5192218cc896840f013616145984229990e1ee46ee406d8452018c036829b04a10c960cf935114a50a6e7fe823d8c6e18f46f583f7025e369a036c22900c601b47a0812f07e242c2036c22900da018c02186b70d620a5411e87f30c560a6c6aa8f5901a632fa14dc5070a02130c006823d0fea1d749208d1f2076) (q (ReplayFast.packedGroup 6 0x15264bf85f311fd13e69b58add1151067627c81a1033a224227cc8a9033624ea21ac01d09f210d400a850900f9142e1e484a28a1311cc41b4507a702326c10b44f989f2065446144f9886a214c283870d10f613e41b28435025221d442685770ad20054013857b035214ac5bf88470c12120c12d85090cfa049c431865d09e22ca475f4509a5fa116c23184610a96216442e84ff1b91141e21a812910ea141c5bf884720d614ec43d855108b64bf2283c43509f3064441d44e38a4e49ba21ac43522c2230a21ac4350252238a21ac4350322138c43f8b7f09f2246c47892fd08c601ec48a44f98322138c474819109c621fc98b85770ad204a45bf8609067206a445b92e70c2e17cc4178f5f20da0a1436d44e38e1a0a6c1c8888d05c2223a21ac19106c60ce427c83870f4e41b46d284350e1a14ec1c88295113510d619c83870f4e41b43d29069086a13c497384e289f3094c0d6825b10fe0bdc45b44e3916225c466b8da512c510d6973891a859f14e495a41538a4a1e22094c7130a5204a41ac8c330aa2061c21a8713186615dc2b485ee8253005401381290242054c16784e3031e218a271c7130a52138c26f84d3241e1544239894a89c71c4c294920f0aa221a423984d110b10b3e0138015025204840a987130a5220ec16788a082a71c4c294866f094a054c2a442cf89be134c44b88a508e64b020a9c713059e1c4c0a942cf9d3e19bc21784a682a715dc2b490831d3e0d5c30541298a521c4c0a9812905f642ac167801d241e15c486e855109c63f92167c7130a52483c27c41298a521e24389920f02520c0c16784f9914a064449a44e388e611061e88250859f1c4c2a8847108e6094422084d111a5054e16784e2825315c400a801d004e15ec0a986a702e217e409444e39ab2230c266c19110fd0b3e16f87130a5215c400a801d004e0c4484190c90252127c2a8817102a60b3c5e586c48287050c2db44c1881e3d4a254c835172d127e3899272892b14f498d44838be621d205cc37903c609340b98355065e09cc13a83cb014e02e4015445988c249c20d2c24d034a091a221c661044243d2220c5250cde1c4c3418289237e4e7a20fc6cb0a3a1e72202c3d108b10fd61e7847709850fce12a915487df1c341c843e38e261532022c0451a590f2e0f183ca87a7078c17882610797091c84d856f042d0ef629d871106ee1bba1dbc537186630bc1759354876717ac83d42a78a7614a437782a70dd50e462958b98871b11cc2a8423b847648bc2064213840a084c197432b9e62192c3ad880b0d150c9e29d862885670acc1578f7086433b841588ed080f31184402407380f201cc01542ed86a619c496e42eb86ae2d2437390c90bf6018a153c5c521921774036429b8d3233ba14cc5dd0b8e018a14bc69922390a5629384710a9d012e1a6804a851334849024249827604fc0584009801241ca11ec0090cd508a60049090844f0024706420b80123a02084c0090211073600486668273002409c41cb801219d20e4c0091b6507060048758836f00246f741b58012441a041c0090105069e0048c6e834b00240d241618012360208bc009022d056e00490e082af0024958412b8012358207ac009223d026e0049172812700248b1406d801204aa031c0090af900ae004802a80b714f434b86fc80ab01041e340519c8a0b5c0ea4045a6162072002c251000a018c0288063000a0fc41fc91bd1b6a04bc6de80451aa218f46b14051a37a3d02026c42f237d010e85186f2800b018c02d8043001a0c641908327000a014402a815b009a026c55e86a905422b84114825b071e2bd2026c321064e014416985010a0e024c354804d00af47d4262404d801a0c9c18c82a10082056c19082d30daa1b4c36786d105b61a9c2b085c507921824026843100ae2adc11e8228809b0cac19082491fda0c9c169800d0ba6082c113804d055e01b467640938ba61b0c2838501098e01040ad85d3001a1b5418c86cf064e127c953829f039242947f6809300ae10c40db40938da22ae45648ac3156e1a14049405580b6010c031800500a20154354809b1e823ff41fb8e6481371b445868321064e0b4c57685010a0e131c7fc8b0680ab016c19083270086018c002805105a6003418c84f90d9e141c15084a100aa2bb46fa8d8f1aa60abc684405580b6018c2e98f4100c2055a028c00d063213e4193850709560a7c02884a300aa069c5708ae51e820f2c07a4055801a0cac18c86cf0da60c9c255829f0a0e13e402884a30cfa166c10c856100ba140419086d1071e1c6c2a580d921ee015c7a08abc80a312ac18c8501064213e436786d1008207241c792770e350016031805b00861b3c36881b5000a161c02884ab0d5201546aa8d3b198e16b489f816507c61d843ae8f4b1a7e43f43fa8381008216842ea871b242e0fc429f84851a82072c272405580a212ac2d8805502c209441fc8fed1b1a362a02ac32706420144255800d06320a7c35482d5000a015404d81c104a20fe41f88cd919aa04bc7fe8d46838316c436984f90d9e141c66884a307ee1bec859867d17ea166c2f88ce081370ac43548ce880ab16c42c3913f02ca0a0c1f187610eba44243fa82eb21820ac41fc83f10d5237146eb8dad025e3ff46fb4051800a014469d8cf102be0154663849f110634fa02ad13f0506) (ReplayFast.packedGroup 6 0xac0908127014e4d1a21ad2810fbe0f9c61943b78ab620921d9c70d03dd0e2e30b905e839b3b942598eee8373443c0dc4015802a07321c4c0150eb90bae00a875a81eb005407a4073802a01ca124c01504910a6600a8298854f0054175423d802a0eda105c015054d072e00a85588393005437f41b5802a196a058c0150161002600a8008835f005411e41ad802a082a084c015021104e600a8138835300540e541a7802a07220cec0150369062600a81a682c300540b04117802a045a0adc01502b5055e00a815682570054095406d802a01b2031c01500c500ae00a802a8253149c2a584ff19ae02d406dd2ad0b0d03367d089571f5500560668015118606543f28840802b005409485ef0a0d033600a87ad0a9e04a40598015035a06a490f8128804f0dfc113402386a2328a00ac0230aee15c400a82630c4e09942b488b71176186c2d186090efa238a011c5770ae20054131862704ca15a41c583890b46182447188b7117617cc30d802d1bd6427200ac015118500762f9801c802b00543f287ac803b119428b906e802b06540c4819d0da215dc2b88015035a00740138023099a05cc29584351a320d4411387fd19460df406d80cd10ba189c2e5884a833b4d64437418984a61efc0d7818906ca06742e283b3108e13e42a48cf90bea120c3ef885c89f3171442382530b9e10d42418351194617521d9c189035e067400a80270342152421a852b1a32035c3fe419d899a06260d787bf04a6214c30b92bf105e20cc8368803076624ec2328647033a17ac3b788f30be617d449f892b06b214dc34080b503110ece2e78435127e0ecc27c8890876706b40d483450a1a1f746d285eb11e60ecc49544f98b8a0d444798ca30eea24aa0d7c7bf09f24afc417857b035e24ea2bdc7bf09f20dc4129936b19f2171447985f30bea24fc3ef892a835f173c21a88e3060230d44488345035d13e62bd87e509f115ee3f281990a9317143df931704a615dc2b885690af6240430b85490fbe4ae44ad45498aee15a4304871b0a92417a3dfc9450fae1f943df45c58b8a1dba3f2c435186a13323ebc945032a21ea3dfc199130108ce06181e104650bb618082ec8f5b230c0cc88dc8edf06b40d480b30edd1e961a187750bee493a3c2c26b0e411df62f9905e8edf0d5410f41cd839a14c40ad90708edb1f6c9c747698e2621c20dec1bd04511d8613992828ebb00f4255802b01d2131a340c359270d0f4e2ca85930d0503d60ba8157062d02e61bc8261141a078c12381d107a61d7407a8317065e0d2405c82f103a6038c2f080750d02013c203829b0c451a06340829b100103d61bc8261141a078c12381d107a61d740ab8175065e0d2419880af014602dc04880b90eb60bc42f0813b0ec22bfc57b8a33081e1184365851f0be23d4c21484770f9603d43a7817d81e205f23b0c191146e28fc39bc51f0be21cdc36f45e18bc2063c0ca8a328ebb0de413081e3048e459c17843d386f20c4c139827502ae0f4a3adc37903c6091c0e886cf06ae1d6c0ab817526011d6e1ab86cf06f2078c18b911707a51d6629e86970e0e0df437744b1896238520e5c2f503950bde66d82f684270034109437b8e1e0dea37ec2570df9050e17d814280530dcc014452f85ea14ba3a4c00d10590a6e386829a8e8f166411a47458bfa36ba3a0c4010ff11ce60068d148e3b0cec99141f383f607ca156c22d0559072e1bc81ca8e130d1496a46fd86863fda0dac2f503690a4e00682928df70c0493646f385f2348a32bc2750cad19d63839082849f0ddc387824e8cd7145c9c28519147e4b4c333c19915fd198623e84a28ca343d440d86608c8b09cc09d9188854f1c2415345078692141a315c37d065d007e1aa801e8bff0ddc8bb45078aee15a40d681a90a0d17be2d185ef118517e613593088bdf06642f745a38e2a0d342d1887f032617be2e788dc8b4715dc2b485a28bcf19c410d4189a67206222eac87b24fa21722e7c55d0869172e061861b08c239da080c2fb020117162bb8569250202f430345b58c8a2e6a2d8c1e10c361df43ee456f81ba15420d7c523035e06a43a4906d0dba143432c85eb054a0a84078834f02fa02442c3856f1b4a23ea2c3c47109c50ece05b834f043d0c86308852524290c6613585e6856b08b479541ab9d0e380c0fd8e94831300540138188825304a418c8375116e095c45d412986320dcc0948311035e06a417f82a1053e0ad41d981ab05661aa41cb42b5803a009c0a492790222153a159c58705660c8476a42b3856a0acc7b545879f2e0acc7704129916e0c641bb88e906320dd445d83b3025222fa1d9c31906e62302094c12907660c62094c31906ee23a418c83750b0e243c1c983751096065c094890c8b0f4cec36685868b5318742c8c0c31ec1161e18c837306ba10d42c8858724ca1c5448191991245161e2d491990b0d164621a8919122e1c542c845878b0e23fa2d4c921032e213a2c8d265032e21322c3c197108d15fe13583a48afb07848ac43b384d61b2c1ae932926750c6618c83030afa10d446e819710810c661d98319071d15f61d983190aab0bfc1c743b3835a06bc2aa834d065e13ec1d9803a8a9f153c43f456f8be617d44ae45558aaa238c2f988b68aab00ec84e834b068e15522abcf351f2607d470e455590fe10d42a7c19311b9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x177411e439d8e0e02ea1cdc7330a8502ee619839b073a42bc21c9008815302a405d802a871b260c4b784cf03321efa0d0c185071a06844c183fb10ee340c2bb43fb89ae06543df41a186b219d49528947061606821c6c485030a0fec95284e1071a173a270c4d709c20d64899866f254a14c485787ad0ff24a342c247ad8f7249144a6475b877211bc9d7843c8b0b1eb41c6892c87f71fd4681838d128106162c2818507f5150e2a184dd09ae25cc12789688a8721f4432824f099e21aa254c2e109e10fee254834b07360e742a1819710fa093c387886b249613541288851029a04dc77d8f0307f63c2a254c197095106162c285170d960e841cf92a91022145c3ad8d03030a044c19886dd0cb23d740cc892d126e367426a89268eb720440cc87330eb6145c36583a1073e093c498892d017a126c47a89130f5e0d0c32e881d0db91d6e4b2894712e614d486c84db21fe02a44a9810300e51cce407875f12f6133c4b94585901620c441c883b099e135c28b85430e660e342c247338e661d6a2c2c931125a438c2c288f49077135c28b885f0a861cca41cc831099e135c96980b5033224c43c38854906320444ac92d3033224da408c5431021203e49b84cf1261202e40585170d960e841cf880f030a3d74198865925521b72407c80b103e203a416c1b3091a01bc0e4481f89b61d8a407c5170d960e6c1d0839f0a86066449887af0f864b4c94589549017065c40545858bee1612405c80f1016217c408c5170e671b2c1cd839f0e660e841cf87ae901f202c22f885e90174b4c25447f9871a24da3fac19710ed0a6614c88de8f7f25e412789408efb0e741cf84528cb71c5438389468343068443e457b873a0e7c232845288ab0e741cf8454827f04ec09f81c88aef06644a044a9833221521c6c4650cb50a661c684a905321df44bd8a5b12f244bc30985770af60e841ce839f083e1f3c229438d8af60e343aec4d104a115de14c87190aed0a662bd84a9053224dc1c684d1124d15ee2bd82990efa251c0a989308af71df43df875d0fea22cc3fc887d0e324a9493c89830d96148c2ad857b04c624423fcc38d12a612a426c897a8feb14ec90c475d8efa25cc52d896f0d961c4429d883708b61534293875d12a91efe3be87bf0fea39e44b947f58e32340c1c6839110fa13644a947bf8efa12a473c897a8efb1df414c838d0f7e249a3bec7190aa2116c1ce839f0ef91fce38b8c988f7f0e741cf84630ef91d6e4aa8d0310bd12a629c84a90a56153438c8539095214ac2a5845b0a9a0b3c14c892d16fe23d42fa85850e2625022c2c39b073e147c94a8774895314e416784a905320e341cd83a1073e1efc2c28927125a251c2338d0f12821b2c3ad45858a720b3c3df824f12ca22cc2c287e5130516161c6858512a51efe29c82cf0f7d1f9629487170a991efe254838d0f7d12a628884a90a991efe30b86cd073a0e7c2ad87cf08a6191e231825089530a6425487171126148449644a98c8e22b4290895e8787045c01583c309450a6614c838d0fea12a429587890f7e09443f28129a66e04a2254c4a90e1a1fcc2a847e58fca2592254c7bf0aa21c4c1c6880b09521f9444c44a986ca1fe429184a89017064445947f5832a1fd23f9c4710fe51fe63f289508feb0a6442f84710a4e0e3442d925f08c6196c43e47e588c6196a3dfc29908b611c44b2865b873a0e7c3df429986c6196c23087e50532260c1f787f485331fd41ac87f9071a0e6c1ce871308564e743328c33124a166c8048299101607bc02d82da901714ac4b984d1241e25ea3fcc38d04a11f961cd839f0fc91fd620c87f28cb70e741cf84610cb62e5a254c6cd07420e7c25445858be216123f9c7f30fea064445687ad1a1e22ca3fac1911139082e1be820a8fe7191c19c838d07360e7c0c88899113a36942f88467252916161cd839f08ce16123f7cda5266220723f3c2590672118430d88048fcb0ce428f85f1252d1f5e23084168b4711cc74542eb84c20baa1c6c38d0e26168a3dfc65b25cd1eb61ce839f08c21df695f865b8c2e491a2e7c85512620c2c44945a3871a168c2e78719032a25022e7c7190b461c340ca818f1126251c295847316fe152c47a84ff0b9e0e841cf906d083e1dd4498865b1259173e41792be8b9714ac2a545a391ca168c2e7846d106e23942d185cf0b8a14ec20c86cb07420e7c42a894706e22e5c417841f0ab624c429185ca8b9f1b2c1d0839f08e63a2c284892d128e147c2e7476f883e1f3a3aec39b07420e7c28f875b8f5e1cce3e1928a8b47168c1c646ff8be20a322e2c52721c9168e0c8870d11ca0e841cf85a311662dfc48385f3051a147c28e85c48b47064447283a1073e01ec2d1883d09fe15145bf92e7109220bc2f9825b083e49f4432885f0cb702d489b45c590fa22cc4b285c512e5191e291851f113917be2f8850c8bab17c42c245a38322168c41e45cf86e212a63cf84a88b97172c44e8d031259172e23687ef077220dc27e87331125171608987ef09fa437a2d1c52b08e6152a2bdc0c3073a0e7c3e784550aef116c2a84571868e45922b4ca53155e1dd454e455b873e0e843ce45598a520f7a2a7d38922ad15260e48e8d011d12c69bd84b08a0f040c0e444f980c2100c8ed442f885e4d8a266c33525e9120e25b84b31dc904860f4808e814f) (ReplayFast.packedGroup 6 0x1b643ba487f939627244dd878d867e17f636c8da48127098c0c9853f10fe26741b884690be2024c9768324812700ec1a4843924ba2634049833f0bf9084e3e4878c814f0d5405982612136181c1aa81e30166167a00fc1e3003d01261bc817306aa078c0598261033a007c1098181001a012406386c9014d047608e810b11170314063802a84270de40b9835503c602cc130821305e1072e17a81ca9113098c0f1887c910f0d2c9d8917b0391097e059825e8bfb0304398405b80b6093c2fe401d8c360072442c0c320cd17f60cb89ad0bfa22140cb89dc910b17f40cb8193131622148579281012226e42fa8679a57e48d433c48858bfa065c4ed888525da26e2442c1970bfa276c0c9898b261a2754245c5f108d21b3428a840f257e20bc3e2906d091517f60cb845508d24e6c2fe92811396220612b91f88bfb065c22a8469145222042fe89ca9103065c22a8a2927364c3450e85f108d2145406186e70f9e1f148369293091e45422fec61b0bf921fe0c9899e90fb0d2c059801f18621e5243dc34910f3099492e48778cf6129a3c9c09127611d6e2e4811a8e7f17c42fa89c88e4f0c6c91146e7a242116234dc70b19711a4e19a833916d10f6634d83d88ceb05d4996463f8a5a1d6a087c013021d08ce12b82328b6318fc39345718e0e1b9a1efc3730ae10a4e34983de84eb0d1c13a425f8e3e078c1ba825f062e0d24149446584ae16c20f9c6cb03e50ab636682ac851314941444035806a1cfa0e5c34f0395016e232805a88bf117c4fe448ba5261e4c8a8411f8166047a211c98b0bde276a20fd1510846122c20f405b8332016a1f9c33507e517f61a182571009016e02d8c85032e17f200ec257003917f69ad89d1140a030c4fe840f0be2186c22c87cf0f8a41b4211877522a226fc247930d13fd021e1a2934c80b7016c0cb887680b71b3c383853d00b6321429b90af0f1e27ec04385fd0ce921de4fe89d108aa281a43ac5f116f90fae815904707d6403a42bca5510ae4672439c6b1099121be358921090db1ac426341d78202075a435c041079921a61108cf304311b9604d82168bf71b942fd91ee85270a4c10b44b988f612e2433c59325fd219619180ef0135213e8f3884e8a6714f4299486383ca023a425c6e310952186020803d0945213e42786268caf0174030928488ff11fc32b485f843a167c3034761a37a47d416c46a1828a1d8232bc6a10cad21762e38f6890b715844f94859a30a4782415cfb50e4e411431b90488e4f18cc31e90468d9305d4393450ba3be013a216c6730a1509e628b85151425024e1ba8349085a1b2413c882b10021a34049427986ea078c934842d003609e21ecc3d900ba13222cfc21d0b3e085a2dbc1d1028e16da42bc33f067a2a2242ac4db188d214e5f48be7075a2f921e0c67b078101ae23d84c300d646ea428c5190a262a0a2fec17524ad17462e885fc87370d5c336839a907320e4055802a909f079c10e462b8da2078c315484d8be24cba425c21d009e012404d4849a72e46f40a148439086353a423c4f51c61210e9448f5c8bfb180c2fe8062907320e401548418d521ac4151483f8136023a41ec83d13f20b844f745d78bae1764031483d85ca0b9c5dc483b9d8a0aa425043c187824ea241cc09b211d20c6010848123dd1fe60a087f8904f30546078d2d1779083617e865f0ce2005c1c9820d2711204623d852d1959203e36585f11a5a202e40e88250f8e121e207848708451fe609e802a88ab0db4061845482731a5c09c84c88feb085c027859323b90c6617183188fd3006c00781268f7f288c26e8c5c8f5b0d5c84146e78dce06223cfc7070dce0a9c5a481a70d2a453233ac35924b619d4093479d8c36462a3bec61b08b109e641582788ecf147428f8c488e770c0c38f4733a32a1faa38ed0a31a59082612f873a84030804104832e8dc317c42f98b648d23147499746878c2641d232dc0ef005502ee05d86868bbb03dc07c8bd88b9f147432e86e08b0b0d0c6dd457ba09a1d9c7244577a0da1b2c38e9152803b0d0c00e43cb8696498a13ac3770e1e4ba2109d09b042e0f2c13a821286cb1f7484484cc830b0d940c2455b86ee1fa22a1c70f24c9150632e8d068a0f17dc3ba91f30cf113861ba804a88ab187422f920285971c64913414f859603ac034814e8873097c1fdc2ff22dd043e0e4810e853301ec87b40bb8176064c14c43df84ea23e21ebc69b0d22018a1d0c263069249721cfcd7525990e6e30083de8343186c1b68bee817702ec14c4185a666133205dc541017611940d0857b0f9e0e6c459818511160e7c0cc8892873f02ec1bb83a1073e0db4061879d0d960c3445684570e160d349794185817606842bd87cf073622cc1d0839f0332224c3ce86cb030a22b21cdc6cd0ab5068605d86130c2e186c459888b0332224c0d088ad0d96119405d83a1073e1e743cf87cf104e115417780c1085a22120d0c0bb0332224c0c2c70b249102ee05d86cd034206141cd896f0a26156c3e783d712be4b4c2bb43d788be185c3be439b83420e3442184dd11a90e36857878f00de141a05dc1a1030a0e341cd897309ba136c267887d12a625ec1eb80bb0332196a1ebc3d7073b1e3c28390ae873706140d0838d073a0e6c09cc70700b630cc2e38138873706641cd880e82730d64383805b0272)) (q (ReplayFast.packedGroup 6 0xfaa119c42314264afc419877f105e41b411987dd13a6265438c82bc87170b2c4d982db02fa0e2c5bf842307d71c6491383ea871714e4211873f07160dd413187190a124864265920f057a094433c83d10a224ada1c5c4230c1a1bc4314871907150ef61a287ec85970b6c0be89b3077a2dfc3d8899f142a108c51484890f9e0b2c4ee80c30dcd122683685ee884714e43f243bd877a093c50a43bd8a72108c1de837504c61c6490c824f09960af43f743bd849e0ef2211c72714b60ef624489ca85b705f44d982db077a09945bf83490e32142443d9227084609421f5c3eb1359108e38c839506ba154430b845b1362108c4e985a913e1108e20788970e5620cc37c887910fe148425d43eb8c2e0dc45cd882f20da224421143d1867e0d144c643bd85b605f41de89b287171cfc1c543bd8a1209444d68719077a183439f83d124560cc44da83db8a3e4ada1e8c73f0de218a41c543bd8a121bc41a6872719fe4a943b2855d0c5217ac1f3908126c60f6c30b846707d60ef41e889c5137216444de43d188ce22044c589cd0e9627521dec0d923250b6e0be89b305b61ec44db42db82fa26cc28482510982284450a89c107a2296c29d83bd1cf209d43068a1324320b6c4ca89e5024a17cc50780fd1d6113064db850904a2296c897853b077a39e413a860d0c26486416d81250cf21b2c28f883708b61cfc34387370ede1d3c26089c48edf285c2f1917d112d1d3e28f86cb25ee27a4260c47909811cde04c817b138a0f4475846879332265c44b8479081e1dba33cc99d1392286c4f684610e7e1d2a244c46111022772146ce390ee905f64d9828d02f9105e20786170fad0c1e19c8736851b2dfc183828d13fa264428f85f1068a105c95b8a06882f0c1c5bf828d13220d144fe85f10a3e1b2c29d870d240a27fc20784611d1611cc12883ad25261f0c3e387af104a122494d428d860e2dfc3a7833916fe369440e9069051a0644973899e851b2dfc29d870d240a17c428f8191132e103c3f38679051a2d7c23c8998860f0c1c4fe8a051a1e281c1b8852916fe264420784610c2e105c060818b0186274417587130aba483c3d689e1024a05344ff80fd1d090c1e5bf83070d0e1d3e0c889948d0f343c2948b7f0e26483c3d68191133e26644cb86cd081e4b9c28d933e8cf306444c54307832226720bec17d13590a6e30c87ec82fb26cc0be851f0dae1cfc14d89bf060e223c4c84307937e14ac3ba881d20d24afc3c48a06853705f44d9829b060e147c426881d20d20ce40c8898b1312096c23092e7100a1a1c4cf430782fa147c426881d20d226cc973852b0dae1cfc14d83070f12272a183c51f109a20943e3833904b60c1c22d8473100a0944309867920ea26da33cc9dd0a761c3494992050cf10c1e295925f136d0a6e14d851f0dae1cfc30c8307100e26fa183c339269d0a6e28f86d70e7e1f9c4df8a07068622643bc899082fb26cc44d817d13fa27044e98a1304b61b3c0c8899502e60d64857878f012203c4389855d08564e74619843513ca4c9c32c866d0cca17ac0738307036e0b841bc89f082fb26cc14d817d140a272439f820b84b649f20bec9b30a520a6c366889b107a26fc4e885f5081e1184389855d0416483c4f0899114020cec2908099057e3d4c21489ff08ee1f2c337874f02fa129241ec52905361b340c8883d13120d6485780910e2610ac90790c9138627142f5851b08f2103c2308f52907b4b8c14dc89b107a183451489db0e7e1c3414d8b5f029a27dc51081371e2520f641e8d0f140d20f641e8d0f139520f60c8883d1a1e267a41ec5f504b61b3c0b98359215e1e3c04880f11a1e2774389855d08564e7421a89ef264e1964336866501ce0c1c0db83791079226e450889b1382284c0f08d0f110a285244dc89f1135228612c8257137d227e1b786191123103c2308890913b0784442c61d1109226e44d88891395226e6878a05139206444ce88998a56497c22d8880912f103c22e873c9127053477142bfa41211e415f48918186105a447c099111b178c3e388250a191f2638782bc8ef3026496687790f92178a444c4611101081e385820690ff273c34289d690f3263c34289988fdf272c51489ef133e4bdc50e47858a4a12923acc26121351c9e38b92488cf30eb44ea420b8e2614a41ac842b041627fc857920f140e146c0488a01081e11843668f6287af0f5c26446638b8e46f41254655867e1e12313c17306aa18aa2f2c6970765177619c87ee810f021c95f448b953e17cc52640298bca00a2103c3770cc6081a15ec34b2455097688d84330eb614ba00bc727002d00a65f986270b9200a2103c34b06ee05cc368870b18661e3c8579249168a10d48f3820704ba0cbc15e865481f7177453880fb1541117e1a4926288a70d24132870f24590fd61a5925c865b0d343b2425f84be22220e5c34b10f106760ce832d0395024e02581971359016e96b8b428097016c025875900b6012c29e8199032e14540498c8508be2814365840f0f321a5c309861f014e26fc177881d0f9a1ebc1fa84528127093c025c199032e024c0258c85140e4a0485789bf0bea024433c404b80b60dd404982630095024e0cc8197012632145038a0510fe2814986848b13fd21fe97689be8127016c1ba819704c6024c2bc82ff111221fc4da90cd0db3) (ReplayFast.packedGroup 6 0x28f45928ac509960db423242ed83fa098c56b41fd83fa2bf2161c33f0d964c9213fd21323c109f609d86a483b70ee40ed913683fb09f405d81fd032202f453941fd84fe09f40a88be1067202ec59e85f3032229cc0fe8be305da27ac66b8bdb0a3a4ada0fec27d032229cc13f82df017607f41be934505da1a644f585e71d824cdc09d85fc83fb02ec13e815117c22cf40c88a730be60d8c19c8253170211742c689eb02262f6c28e86df058607f213fc27d017609fc59e80bd04fa0644539427f84a609f41b1815117c20ce405d85f306ca4a7c539851d17b6335c22e89ea84fb054413f8b2483fb030c3ce41db8822076c953863e83e707842f986cb03fa09f40f9848884ff16ac1ac833304fe15dc5628b270a3a4b7a13fc0e306c609fa2bbc57701750d662d583588463186c0618231031a071c95145ab8b5602ea1acc36306b21a6413380bb0bf60b7c17680e3136602d429a8183266e3b0408185fd8056031496345fb81c609fe05d825309e209fa2bbc2ed01c615dc58d45e785f60b5c1898ca28b5702f4071435984a60d8c9a284f10176038c13fcb1b19ae0d644d941fd8d961e6c13f81fc8aef335c4d941fda53a07f2270c33b269d13062bb87a6817702ec1328263158a2c4c4448ad685db0bb457e40bb81760d660ca8afc85b7282c788867c847b0044466421380ee01c4015415182a2084c0678358845f0144169421b85b62bf2109c15106b20994270815106b24a041328213262605542ad934b0982063c53e8a9d0c3204c4061845921e6451a046c50f0bf60232109c1510b56179c05b8605043619b44d98213043f17f40274213842616ac4d9815106ae02dc30287590de218a410d8c990d6a1c5435b85e7043e4d1430b8ff31fe218ec06e8fea843f094c0a892810436326435487150cda1adc1ab80b70c0a1d642f385fd043e08f430b822e847b08f45c8422f86de2e7483b822e8bfb01d40e245ab82a205f42f780ba842716ac1098151144e30a42f7c265072516ae10981510dae435464c869b017516461328436842716440bc838102a216ac64c8707042516ae1c080ba8b230e040a8859115621c1c64c80ba8b234a040a84213842630a22b8c66321ed15a606289aa899b09cc083925488bb06545e14435953a1174549430f84aa2b5a176c2e715d105461ac8151086a05441ac82ed02a20d64181815106b20e4c1ac8b4502a20d3426687651ab20d745628ad70dda1b3412981e115d214dc061833b061d14de574826b15e513361ac8b45164d05460a88359002f0bfc1a6865f0ce2005a0a8c35902a24b4c25dc4bb136513060c78a6282a30d6496881508977063c51e4151958a26cc0c78151147a1bb426089b306b21e3c85789fb01424a9438a917f0fd24af425d80c9026238f4265c0c315ad1306196835889772e1c4448bf882a326cc1ac8207031e298c0a88a9c86830d0461c448984ae4bba1acc35915f90bb638a865f06360bb222bc46f03b510d6131839288530e041d1442384520454151440588c610121acc35907d70e040714359832a0d641c08ca301750b7690682dc874f36641cfc7d1112d0c3618d8293864609c40d2428b84c2078c17b420b85e60a2a05dcb130176082c1498c2702fa17f419f834506862f0c5438cdb16a10a4e05d820b02fa0e7c1868e3f052649f21cfc0bb04162c9419c934f15ad0e2e2f892b684172bf405d817d04164a04422420b871a082a149c25b1589086613582e12611082e0c883a70416294a0e0c61904b23f2a0dfc77d21de4c5205dc0bb15f9020e1ab81e30432426c1be86d11ea206fc04186210c3e070427d81ae81e31e1c089813f02e102ee0be80f1052602ea117c1df045e001a149c293061b078c13082f701c50a4e592819102561f9c53140bb964e2b141b1817d01e238fc19a80bb0526064418687a7099a4d14592851f265e20943e385e30122123451e430d8f8a41b46d2856917c21234843840f08c202442888428852f01bc0154293866a09ec9a284cd0f4e41b46d28b248177096c19a817d01e238fc306869903460644592851f265e207441287c7100602ea145c26d259502ee28f86cb147a236c20784612526178c3d788050c92433c048864f0b56185405d8787146a2c6a0a8c88914a503c607881512502084e0c88ab082a305441be870707150546940817d02a2084c11ec19114c5084e12c8ddb0e0e1eb40c88aa314fa146c20784610c36030c3be84570fa61cac18687570f6a063425f8477025a1cb455441518e0e0d5c34c911b02a243243f882968273030c3be40f182fa03c4593870705260df407181730a6e1e3c8438359086a30bc11e8103084503c6230840f01e22ecc5bd83350bea04e4558852101320e7c21441398bea42bc185809118c24b3428d8d7881e30644230840f01e2294c597830b06c6186c12c80c316da1df422b851b0fa61cac18687570f6a063423c812d02722dca078c3350bea1c1c4448a630a6e42bc3c7908706160fac617809101e22e045d38b87266a196428d826b0516084c2f144238ca61a3208ac105022a00aa1f5c4351866479c88d438b8f3e13cc61d86ef0c3e15c2149d2530d32446c17d84fd09e6188430f829300c619b435f868285b7096456b42cb96a202645434233826e1834789417d85960b6c0be89b30716108c11989c116fe))) (q (q (ReplayFast.packedGroup 6 0x2ce4039829916de0cfc0f992d316c60d2c181875f16ba2dc49a78b2c8533074c02281930616293a022c1d303e60a64177807306060d2c5ae830b25a60114289835d07170cfc1c5435d88aa2cc2022cb69008a2caa14cc1d303e60c2c03992d305de1d7c2898b7d16d61afc36582991a590c2e039830306962d74969875f0e2a30cc6ac83930bd60d741298ac9156a2afc30c92fa85df005c039875f16820d2c18192d316ba2cdc22a84dc85030c5491241f383a6064c51541d786764b7a0e9c07b00e6074c3af92d306960c0c5ae81d7274a18349ab830b067609440f9837125be31345fb8ba883e711ac19d83cf189e2eac36585f305de078412b836d10521e8433881f30f4a0a041fb8ff5124a3f52185c017050e2f4c5ee84dd08d235b20ebc0730726035c85741d383ae074c039824f0616064c52092ed147d0c2e0398143049e0c0c1a68b5d03260cec5208a310afe28b20ebc19303ae2a8426a807b151d075e26d84cf00f62a420e9c017032628ba039c19903a64d9437781d7008e2d345a5807316a6005c5998d2d104a1f1c40e86cb0a2a17c4234848683af074c0cc807316a61bbc5a58515002e2ccc9b285f1262a20943e386a5022617b43d1407383a606649b2830b0f1e42bc5a681030142136c039825083a74d9437781d7008e066438381d315f217d43ba88250f8e207436584690a2a121a0e9c1d30ccd075e0cc81d715f50a66234880a83af13543b141d3871a4d920a1c143272e017c0eb81d305311c1e377819915ed011e0898d4f0f46011c03d88428def17cc62c40f185f603c2377c19926ca335c03d825109b62be2266c13b0999143e0bb850e8343095c0d046e7972e29da34dc2fb1d820de413e802a8a1f14b4287841306b114c60898531101a128c3398dd08cf32d2c2f88b528c0b3b6425a8fa68bf73c2425a902e8a7f1c6c7dc451984b2181200bc1a70a32144c28a80170cf2008c00b853f103209ec24d83470bf519e60cb89951a32283a00bc1990ca2069c2889087154a005c428405b80b62d522fdc2ff16b9141e0f48212841b19e491841a78326065c0cc86f7034e26440118d190d35069e37b8199034e346440f882d00f61be460c41a78332064c37b865115060c0428384db04a208340d386ee841b06640c986f70dce09ec2fd820c8def09d4283c1990dee1c1c0118d190a0e1a6e04993748a0f1c1c68c86f700461b9c0cc8727041620b42838b4d181e30745f4828d1831141e38386e70dee20b42468091004606649c8869b099e141c60847279a32066460f882d099e30921ebc1e907ae031c03a802a8e0f06640c986f70a7e0e8c3738a8906864b7c54546f784f60d1c17f86f704f64b3c03d804b0df3135412846f796ba126a377c4cf15091b9e0cc8197002e1b9c0118a7f1a32024c9b989fe8dcf005c9b2436b86d6105a36bc6e116e91afe43a8b6a8d4b2d3434dc4cf169d069e72386970f323cdc0d3462b9dc612dc7e642938da20df47a8834f04c202dc14983170c550a4e1a781e304c202dc0f48575043a167c149802a8d0f135c3df468386e20da44fc41e983d2031420980a5011d0a4e06382928d0344c41254679801a0a822f1c5f10bc50ee61dc846f081917f69bb8e428b57185c60f457584c2078c1a78c2c8acb07a4847449b8096064c0cb8987095a14fc68c8574821304240c044198aca158435343bb832e064c4cc404b809616ac26e819703260eec4d88cdb14750eee0cb81930776005c20c801d94a20074555441985fa0d1c20c831b20b9106624680d7213d0eee4e2899925a62224508404b8b5613741dd824f0832012c416819308aa29021ddc3bb0326126c4168a368937064c24d881100f6094426d8a3887af037c03780b0879f215463143c18be61fb21ddc5ab09ba064c04992d3032e0eec4cb847b049e267c5ce88350eaa20cc3bf836d0c52030c2fe83650dee067c09683cf0e8a0f041eb43bb81264b4c12781970326267c5ce88350eaa20cc3bf809306da18a406185fd06ca1bdc26d819f025a0f3c12883bb0e8a0f5a338c72905dd0a5e03a82968cbf078412b873305dd194e0cb8a108c93496406f45ab8ca6137433c85ab0c92066432f4649833230443248c2326b611a466d848d199217c45a780911832078412b8343084e123c91c45ab8332197c3388a7f24b61a040cb8649144617ac2d58a108cf3194c0cc80230cbf064c54246538ca6024c41693648cb70454152465380464d9214dc5f306860a6a327c0b7009d19260cb8a0089bb2b2c106c4dd041a336c0c98649068e099484f831b0df6207c52f420d8c9209d40c9820d0a2e193c5218a6706864b7a327c651105a01ec12884d509b62e92106c20d0c92064c5328d03105a2eb2106c649041a005a324c19903262964664882d171a133c5c744dd89ba065c4e644dd8c92065c32780930326262c68c84dc8c9f065c0c992d3131519260cb819913a1185612d89b88c0b096c52145fd84ae1e722fdca89003a292226bc4d70bcf133c50e44dd8bce135c26e8ba48bcf275426789d68b5711a465a457783ca423a265c03d232d12263068f2888cb4cdc2c68ca302060c4c8ea85fc88bb14f43cc86970c4201ac00a43c3826e1a1415c436586da499a1acc52d07850bb612484cd016107f603a816f0cb502ee17681fd04c602ec969826502a2) (ReplayFast.packedGroup 6 0x186c202807b181108c600b8b9101860db434c82fb0c3601ec60484050fa61d5c3c1821b04610f7600b8255172230845438151184e148c5e1833d185218645ce934f053620bc4198c1316a241b439580b707ba34b432c8c1b0c7e3024061840487af005c51e425583a60faa10cc25525dd074e0c881d30e1a1e24292855108e6149c10c8413153508660e98d0f0f121494386855108e6144451c8a3b081e11e437f84d11529074e0b083d70a521c4c2a8854d08e211cc27e81d30322106c5568219152d106e20d92e31535106e9718413951a134454c43d782c206445208a3f25fa118c3b1439f81b24c1a0b0c19102c10e6e29192b683a719bc8e98e9e82c328ec0b087130aa211c423983d703a6295c54b87ad0433134455341d38e26154423984710432074c5268a4b073e4b9a0e9c7130aa211cc238845b0a520d5c12f839b219215ac2f592e70c2e20cc39588030c86174c0e98a7b112e29e21ebca7714da29ac95f839f8c2e0e7a0b0c413083628fc0b08a41043228ac23885270a9613fc05b841104c2161c1eb807b00264aac2668a3082c318a452084710aa2149c2a584fd06c608640b08a430a32291c30c80c3173a0bec4178833106a41b43bf872b0eaa34b42028231149e0944354927a82c302dc3a28587146217ac19992bf0c2e20bc83686db0cb2180c2f582fb02c21b0c2e985b504b228b220dc363148a29dc53a86e7016e0ce430b882f1066161c836872b0bd64cbc36d84ed0a3a1964537863f14d6118c39e4413947e28dc6db881d20d24b9c520406780ce4742208c5271011064e00b8b3d16f234b45b640a98a6a02a40158193030d0f4600b8b3d16f213c45b643c3802e2bf21ddcb831d110e36787818b1cf50e2e5f484d117c90cb68e184a709fa10c42a542a786be1502143c1bb04a109e600b8af3164e0a34589425f8e260a9a119ce390db908ae00b8af2840f17cc2f88b4a833302dc21d419786aa1d62049d105082231cc90840178332005a00ac6970a7a05cc368847b220a130c208841300d600540ad85c726d210fa00bc093032e005c4d44193862a423a049c09325a6064a0edc46f03b5074e17d81610d89069e65188188097030c025419f8276444206ac5310f0d024e00b8093032e26c40d3842d01aa1f240c9c017273503560c9842d034e0ddc0cf80170126065c0e980d513ca27b44c685f106961c3c9259353029a08cc4ef40d5832e005c4d6842d002e067c0d3820706960ddc04981970e1e492c9a990d7029a18344da84690be2413c78980d503163a0a103c193032e262c4ce84951329069e00b8093032e26c40cf842d032e005c0d3834b040e098c15e830b24ba1ac417f825f0c1a08ac4f789df050e106a115c42d05be065c00b90cd032e17e44d34207834e005c0cb81d3040e27944f784dd06e22fdc4dd930d099e279a103c017032e067c13c842d040e274c50a8a13067e0a6c11589c110f627c2103c1a7033e10b40cb8017040e0cb451489dd1396135c3c9865e865b005c0cb819f06e20cb419f934f032e268a196c9db17ee2722103c1a7033e065c00b930d083e179a0d3c193002e065c0cf8279085a26744cf8995040e0e2c4c68439034d081e0e9898b07a24d3a0cfc42d065a1c2c1038017032e064c924855b132a262c1328889033d0cb621692d1085a005c0498197065a0e3495283bb0786121c341868717ee2682243c4cf13a90eee00b928127350e3600b8197065a1a0c04989d7071a0eec511928117ee2712196c32d085b005c0cb81991351107e0498c5b067e065c20f84cf269e275220fc1970787133c507439382e201bc08b40178326005a09cc50509ee10b49c6404b981e2fa460c840f1ae1005e09c801700960d9e1328cdb060615e418e839280970d9c02583c3092a107c00b813904ca150c1e1889f15650f0e00b813904ca150c28a804b090e107c532838b14cd0d9e00b8139083e012c18182650a8612c451f8517067e290430c87ed0bd63a2405b8a36845718641358367078608ac7b044b1802e04e413283030a86012c243841f14ca299c52e8517067e02dc744849b8bd64ada025c48700f628bc37c804a890f005c39d8138883f005c2f781398dde121c0cc80172502336c14590e31a3a144420f84f309ea126c258801721c6125444f813918561f4c3ab8365025a4e4c34b8846896311a45c9880f1719126e4138b8b181e2074267875120d230445ce8c170d2e131c0968364883f2ef45e28bbf09ba17c4234840f02721f3c3e2906d083d125698a881d0f9a04e2243c19914650c3619c92a081071b44130837d06ba3d44041888b0bd61804186803b211511ae202825082831b4429e847b092a04f40a083598a1e0d6222ad39b09750f3e28e929080930a2c024439384ca21f2039c01900e5011e66b8046871b024c3294201801a0802105ccdb04150d76057857486170d2c5ae42ef8692164200fc261003d09e613c817c853313745c041d384f6126a025c27b009502ae0558576837305d441841298b1e06e2039c0210a9101162388128802f064c00b8073008a340c515401780f6005a00ec4b10005005e0c9801703a60944039854304c6093c0228d030532135400e429989aa298200bc19303a601cc0228d03002e28bc19d8a410cd64b7c51f41f381a6450a0e9c073254a01160e98045002e)) (q (ReplayFast.packedGroup 6 0x15e41a681e90e32115413e8296869b1c641a643f787ee4e8458a43f78be617c455f434d86f2098c5ae8349069a15e42ad857507ae1b24287423f847e001a16ec37905b90fc61f88ea307ee3aba1f8c3f107d23a9a0accee302b23a62000c5b900011cb63cb854c85cb0b94173872c8983199c35286f906321c9a14cc74505321bba21ac6cd0d96133a1f9ce171c063844248843486c30d840f084c107e5070638d86ed0c520702143c51f050d1b262918099050d0ede1db850c8ce703a485044678186185c56d4265832a1372074c46701760d3c0748265034e05f42acc195078513ee2d192f9076510462388410890f121c23081951501134626381950fe1131e0b3815d1dd90ba627a82e889074aac2c3446796fe03a413285e0884b120c7f1441f88ce09421d3c195031e2a021c5c19502f90dfe0c88a3e850f17c4446426189ba083e0c884ec840716842ac42018c2e186c5d141bb86c60db426e410595ee2c0444f8ace81d72c043428aea81d31f3c07487130fa103a63e987cf01a2035c06e807b00ea01bc2a8880710c60a5c07481170a4a11f425284a30d6e19cc0b883c909f6161a074c0d701a203743e7880710c60a5c3e9807b000a01d4130826501d605bc07280e92556080c10787d70d9216c41bf8761050d03a63e780d101ae03744038863052e03ac08287d300f604ac130826504a6161c074810104aa2bfc0ba825103760cfc1a28a68837706ec2688c1f269e2e320ddcb8f184a119c21241759806303c2688c1081d301ec06b87cf01a203744038863052e03ac07280e9020a1f4c09581f102ea06ec0b0417581ae034406e87cf100e218c14b80eb01ca098413287d300f603a40828b0102ea06ee29c8057098d05d62c3880515ea185c20f83a7071503ae06b80d101ba1f3c4038863052e05d43e9812b04c209943f281bb02e204ec075837f0402365406887cf01ba01ec13282610256035c3e987e50b0e06ec0b88075100e218c3fc8297027609544018afe900f13dc8864803900a200c1284805982e2e2c60885a917cd200e31485f108c641243f8cb010c322b3a0ddc55100f60c0435886bb02da1fbc12a90a503751fbe423919e8fcb1f3c06e85510fa6034406b807b025601d4037826525561f5c42d85b121ee13ec0b8887303760c0412a41bb83762bd227dc20f040601ec00280d101ae098413287ef09ee13ec3f247ef841e080c03d80050f9e034406b80dd04c209942a584ff0a061f964318297027603ac9a047d78a4e4bc495a47d38f9e037474547d18ade1f3e13287cb8256038a013c13b004d10560f280a3011e105442f47c980de01d406c80d3107e0a5a3e2cc35004605f23e1c71321051efe23d8481024d1ed60ab88668f6309643a54555868e15520e0cfcb0f621d2c25881c10b891ec612b825b09b91eb696b87268f5740e431e90348f4b095c2ba47a38dda18a410d8fca8f434ee40be479fa0a219047e441ab84ae06aa167c2cf02f919ae0a885ec8c8b147428b45858cbe1614335423782ea191411b827c8f3b098c2bb459b8b360a823cdc27501751e4e37687ec8f1b14743f647838ac249aa37bc5f50ded1df672e818b1dbd0dae28a850f06d608aa14cc73f0e6e0c6414c471f8632144a13cc58f04f215d221fc71f0c521bb47f5432f86fa078c05e80b306aa10fc6f4422784aa0c120dec3c304b615d2057c34f065e089c0de80af09291de6352876f83221cea2d8c85b210115062d8882b0c72190482a414b838a052a24ac313229107f60b681fc877b136c2a083bd09291a2e13883011975192e03781d886571024020921680030ac4325832b0d16000440a821122e100d62498034886b0fdc85c87aa802f005c21a46ed802e1bb229bc0170a6d086e00b821a861f005c18740bb802e02ea0a8c01702a105f600b817c8597005c1654765802e39423b1c01726891d7e00b932a8eb3005c71f4757802e44623a9c01717f51d3e00b89c68e97005c5974745802e276239fc01717611cf600b8c548e77005c55744e5802e1392274c01709d113ae00b84ea8e6f005c5c34733802e29f2396c017176d1ca600b8bf88e4f005c5f64715802e2ffa385c01718011c1e00b8c4a8dff005c50c46f9802e306a377c017174d1b9e00b8c5e8dab005c63046d3802e2dca362c01718411afe00b8a028d4b005c61346a3802e304a343c01716791a0e00b8bd48ce3005c4f5466b802e2f6a333c0171785197e00b8be08ca7005c5f14643802e287a31fc01713e9180e00b8a268c03005c4cd45f9802e28922f7c017168d17b600b8b788bcf005c5b345c5802e2d422dac01716d9164600b89b28b1f005c590457f802e2ba22bbc01715ad15d600b8ac48ab7005c5924557802e2a1a2a4c0171561150600b8a928a63005c5394517802e2a8a28ac017164d144e00b8b1a8a1f005c58944f1802e2e82276c01714c5137600b8b9089b7005c62144d7802e30a226ac01718ad133e00b8c668977005c5d944b1802e2dea24ac01718890cb62928587022e0cb2243c017031e05f2234c19515fd10fe0f1931f213510ee202914288731a8c84a44318a721712216c5930481107e6088c230f1a2f0220dc6d30daa018a12fc52904bd104e1be90da880b0c4472943dd84a6155c0fb81f91c0d08c612a83dd002e2e4461080c304622fb425f87530e56) (q (ReplayFast.packedGroup 6 0x11c0d3813d0282011c127831e834f1f9c130413d849e02bc00a80939032065405e817c802b02bc14180bb0a7a093c34b86d109ba199c09e86bf002a14cc30980930df234b440e87cd031e155c1aa84dd018611640d386a28127137403580f50126030c0df86a2802b093c35f81510506093c26086670186063c0df8557002a1a8a09ec66709ba030c0df86a3027a1be469688230f1602f403d8557046221243b1826b0e1102be0a88283049e0d94080876303760d5c187919b052a1cfc057874b0be64a7a14ac28302a20d5c8cd830f049e0d9408081bb0ec614f434b86d1070e1e9c8368399052a197c1a6813d0b090a56127810105061d8c0a882950ab50e660a883d1008e10a21b2c24f06c315642c843598f020d92187c30f0f610b4e6db87590d221c1a141c359024a0b4c127828310310d660928357849e0f0a175c3450d9615f43ee42d3824a093c41680e285070d440d3838a84cf03a4133421784b6096455a41258bca1c3434b920f024a168c84988468407137c128413d88f601ac8dd813d06b107c625a84b31dc1075676b84b71f61058607281490d3e461a092c5390e5903ee30b851481cf464c05a817c811b08849bc90d3092e19ec43083c880a711e40ea40519142185201bc541105600dc318404b8aa6467a01bc82b0c6a18ec7e0401b82a20dec239801b093e429200dc15106ae1f0c00d80531a5205441bd8d0f06ae11c4239820301a6036401b825108b62dfc29480e903e2085c27f854510c64324374808d00de05bc3e4811520ae0384073839f02c20c740f187f100a20c9c169880500960eb47118fa31cda3dec8028f3f00624aba046c15100362dfc2ae812480a7006c01e837b01a603640a8847316fe14e4029808d25c201f2046c03d00de05a41b084c480a705441bd85290a7215341ab847108e6080c06c80e90cae4e8c046884a8037054424f839902a20dec687835708e211cc10180d3006e094422d8b7f0a5207c41f190c90dd2153427e84ff01f605543e4801b02da04ec17581e3040a1c8c1938dcd02c21fc440283f10d560fa402583ad1fae39b47bd90051e7e3aac14180532275012e0258b8c87e30fc407ecaf9146603f456f42eb86f6054429483e306ae4324074855d073d006e037807502e2219400d40fb82a20dec29483e306ae1ba48648d0f01a600dc23880e902fa111417580fb02d61ae421f8ec7049503ee0a8837b08e205f41ab839908e6080c1288b7f01f50bae222815106f611c40be852907c60d5c37483991a1e11cc10180d3006e09445bf82eb087e1ae407dc55d01f511160a8837b08e6111207dc3f109b203ea222c05d0acd10fe31484d0873305441bd8d0f06ae11c4239820301b200dc29480e9087e129c251866109721b8c28287c92136013c0be8f5b0c520e6426842038082080a21fd0c90a9a04bc39243e9a07e0fa481043e38e26054210bc1510a520f8a01bc15106f603a41ab803707764e0c18e801b81d203641cc82168027004c00d807c882f3fc47f386391f210c5e0ab86e4811b03a418b852906ae1b3c010847d01190ef675b86411d790eee0a88717072d0e6e12c8ad3082e2b6a1bdc79102a10d9e1bd83671f1d0dee32086371fd50d9e31a8f948407208410183c886c314142408863005508d601f8061214a14e411a834f00fa4ad40d9802b0e26105211ad1ed0ac208d21aec719040d0cde38992bf0e3a2bfa17ecaff066e081c1cd8b5481f3010c88d86f30eb60dea07bc0f701f22ce20fbc62d05fa38240fb8e2685fb07d40fc8f4685df08ec2c842e78c7e0b8433842af88323c9214fc3ad04a10a562f983608527011406a42898a761c4414a428789fe153211dc3c305ce15fa10ac18f15090136389866f1d3e0a249cf804d0aa108261e487b7078d03b610482c500d205b4381856101da1db42798539235243a471a823b042a0bfc66f83cd088a206210ac30521fe1152076c2c500d205b4076814884130b140b6814c83ab1b2c20792a91a4902be29184ed0a3a147c3778cd709e1005e057820905de01bc0ea807b00ea03a484f8377063a0c6c17e9275069218a400b80d901a611d410e908f107204540d982a30d16210485286b50ba1005e03a80e9015e427c18d82fd24ea0ddc0a8906100f60d2437d921704121bb431482ef00de075418e8367042a087406f85eb018203240458017087e3e1c28a822b055e1b2200bc017087a144423183bc802f118c00b84db0a460ef210ac0e90146045414f82a3042a1ad414340af860619cc18e834902a203a41b380750776024405b80ae850f191c41540af87ae156c143850e81070d74368837d1ea2222c0f180e901060a4c1a7841523b203d405742cb85961a8a118c727020208c23f2c339068617123e9c311049912263ac8488817f01ec8f680be8cc7198c8f647d182ba3b7234cc71903e507f603781fc8cff059c2dc448b831e28aa131c3c9078e168414441f386ea098c1ca8315008607cc2a843f58bea122a1d0ce4b1e4d010e13191a5008506de20d81b6869b1a1c3ba86828087098c1fa83a10d321f3c1a6867f07ae15d402185148d331a641a6404380861f723e7c1510ab51e5e0c785f88c633eec3188fbc8a5314a40a84761a57e26da1a6c2f90699159e2b3807c8d9330fc95f434d84c60d341cb45b987ba383a1a6c26306f2) (ReplayFast.packedGroup 6 0x1f1c3ce86a3059604f2016c0e902de05443ac816d0a3a0d0c36f88250eee183401680bb018e09b412981a50f3a137440c837906a21a3417a81a904190696074816f02a21d640d5816c818f06941e181a501d205bc0a881bf02da02ec2ad8335090a0544063875701c6143c246807b0122107c14f8426837f03a42ba41b18ee21ddc8348825173a1dd426741a581d215d43ce816d01d205440b78759034a06ae28e8343035506963ce85ed11121cf20b7c0bb01d2094c0b781fb0f3a05442f681e104ea2214267416f81d205bc2f9857482df06940fe80e9037e05bc0b6851d0dbe207483481b10b8a2e743cd84b0836307f40df80e902de05b428e81ab83621b7a0d2c1bf01d206942f981fd070203a40df816f02da147436f881d03560e8a0fec79d03f706fc07141ed889e111c3fd41bf804602ea0d8c81d03571dec0d041a5832228aa0b7c345068628aa0b6c0bb01d205b4328851282db05bc0b680bb1a3220620b7c0bb04ea1e7405d82ff068e0544074836d034a346433b865102de06c415082690356133c25882eb0a9106ae0d587970e7506ae1928343074906960a886e70b6a1b541a1934f05361c1c96981be83131c3c12e416f82de28ac39d85490ee61bf20b7c7970b4a0c920b6c6ff032a1be209cc46d226d03f6181803481df010404c83c6817f02fc0d38957202102fe8038135205902662929318806b060c03d8035013214a41f1801b017e1ae41e9876907ce176a05fc183006a02fc07782fb0132006c07e852907c6153427e855101a6036406e8287049e0c040e986bd0cda1994082812103fa0c4c18d8323034a432207ec4190d5a1da41f3860b0ae61a9a04cc18305f6093c18080bf03a605bc16f8aff0132154417486b70f0a03f204cc18305f603bc1278301017e074c03a807b006a05bc06c80d302da04e40c482970f92048440287f10c52026451941898a4a11f433084a50d6e098a0b6caff05be03f607e8adf15d60f3c57c409995fe17c430682fd013238ba077c30100f6060c687870d02a605b407786b30766104c13f416d8e1a1ab41d9841305b503be03a816f00f600d40c1870d04c61e2427b84f502a602fc0fd80d301b20374127830103a6343c29d816d0d7a0b4434a818901de0c4c18d83230dd6091c42791e71c9a03f455d81ab159d062606980d9052e1f240478e4d0c1a07b42d3818883f73a2c0c140bf802a01ec0c1816d00ae07ec03d818302de14e4037816d07fe47d43f088470cea02fa0fdc1830a7205b426284f510e6483a00ec01d034e07da0e1c34f043902fe0b6818300f6015c06980d901ba0a5c01a816f00ea0824256806f049e05543f084c9017e1f2411385810ac20f9c0e181fb020a064428c41fb84320fcc3be87f1032228ac91081fb03163b7202bc53905d2015c3f7428789ee0a1a113c88b024100d60c184710aa24ad429c853b09fa01bc03a807b0a4e093c0b6816f02aa0bec18086bb0d6e089c25280350507120c0a04035816e02c406580d71c9a038407780f306360c8c8a186290fe20e343be879f006a0ef2139c4710aa24ad427e85270282161c3718b5884c33e7c4ab8fa884a331ac7cd424f830605bc29590650626392406c80a105d207f20c1c2fb0305090e074831684333b0c0c58e4101a6000c0cb81a7026a3c9c79188f71e41060e18180e302a2156c3658301017608ac18183c306be15fc199853702de04ac2c685750a1e17dc12184f520ca060c18883150122032c8a182190aed090e095857502a2156c0b7858d0a1e17dc28f807b060215fc06a8513053e173c41287c7083e4a4a11fc3e509d108c61f283b0841f0f9427541bb87ca0f520d7c4d904a1069e1f68250832f0fe4128418786ce105a07cc70f01f1051e7ab83a0828311c43eb40a78036029a09ec51f0bc5049607487b482130d44084410f81d2193a080c0b3032d003e007810e81eb14a40d740af8b2e0caa035c0e901e9018e2ae8150809314ac724803d0ff90056092824f01c61f3c00a87990c3e0df40a882830176093c024806300d60a2c05787630786031e3f2836305a620a439781bd070d02be99b858d1946040c18a888b228501ae0a8806b015e02f405340af832a024c338874f0dfe0a9c31f409385ca0b9a035c4c10d7d018e3cc861f0a7a1a5c02391bb00d641e422e40498d2e0a0c05d8015018e050c3cc861f0a7a10e41be8b5f0092024c35b847f00c6040435081c90302060c18a84f5015e130c062821321ed031e0a380c703a20b72080c10100d61fa2080d1b90d6e1aec0a880bb020221cc43690f709021efc28383bf0c1a169a080c145058a00f4015888b2395024e00a804902861e6429e837d02a20a0c05d86970b6e08fc0498145039202bc12182d50626328c166860d02fa19fc2ba40af8392037c3a092110986023c27a82130712060a049c37d05ae0c4c13981c9108e061a00ac151049e0054352876f002a093c05781510d4a04ac0494015815e0a0c05d853d0d2e0404382801506aa02cc68e884f09ea217200ac283028206ec00a8363041e09640c885310952145a080c283015e04f40a08101002a093c0d341bf8a3a148c28b41a7863a0ce41b180bb0ec6086c17b8387034e1e9c836831f016e10142f5932f0a1a19120ddc0af027a040400a87370fce064439480bd0e65050609e8015049e))))) (q (q (q (ReplayFast.packedGroup 6 0x6442868afe810b00b423888070a4e035c03d807501b5016e0748650805f00ac03d802d0a4e11c48cf804504aa1544174816f01d2034406b807500de099c27182830aca17ac14b8117099a1e141398aeb0cb2215c57f86db103a41a4042402b82fa00bc08380dd005a1544403802b02de03a417d871304ce0d6c06b80d106f2048403d8297000a08da015c02d01a2035c06e807500de463c02d880700560c540474107805e05f403780dd01ae034401680e905d2201c0838297022a067a083c2f304da023c090831d062a4b240b491f681d717d436b402f82fa03f401740e181d20862017c17d005e05bc13380dd041d025e1ff86af098500be06b80e902fa00b4127860d02de099c06880dd00f601bc74582e9100e048414b8227214a016c017816b042207f411e81970461016e0818e48805f03a401680dd1d1601ec03782e902de099c06888070242089c2a8824f005e472410880e9012a05bc57f81fd00b502567269129055e448a02dc60d00b60a9435480ea80b71b2c519850d103a41a402d8afb15ee2be415f8ade805f01ec852816f04ce034401680dd100e048414b80e100de03a43068223035a041c12a81fd146605d420f8e2920523e1404a8097005d08464648191042103ae0d180eb15f5093e01687130add08f68228c6b205108c609c9014844f015408b80ee8433082c0fe421194564b8c520420f805a201c06880d700f601d409087f900ad082e0c8820987ea28aa0fec16f01d2073e1038afe839b063c0ca8a82837f046443b41bb89e613d48bc84c2836b18343ac8fc68343076c323417f84461e741fd41399106255c81940e7831e0f5a067c57322164212045c08b019e039c0be8289136e185c5cd882f106641b43bf81a102521a644c587dd13b5022e067817d051226dc30b847102de039c2938b9b105e41b40458999138a1fcc34c80b71442192428685eb2321022e09480cf02fa0a244db8617173620bc836847102de149c09c817f0d3202dc06f8649047a022c8c884110a124aaa0bfc9c9138648dc69689ba8273033c0be8289136e185c0b786990c5204e44dc85a9234a26f209cc471016e037c324808b082204e425784410c8e40aa067c17f0c7e05442fc80cf0e9e05f4969860125b206920bfc1a5019e1d3c0a885f902fe20bc836817d25a61f74300417f973a010c3a240cf82fa05fc06785f882ff0d24321817f02de06d492e863e836b05f49698601068a02dc0b78603069234f4417906d0a1a17ac0cc821d080a1d140ef861d249a06ae2aa86708353148c14d4051914201444e841a5936e05fe3d0859082f309840a3c88304a105161888742825305443898b9502f9049e3ca93b1024d024e049872705c6199a079c5fb096e12cc77e40ed95060a7c540409d84e219a42fe40858e1a4b5c580407f80ce399c4418e7080cf255c6358e6880b3185c5804009813a019c155807f039a00241fe8f2308123c9c2d781bf0412000c07682c91e2e3cb402c81bb034a1ef43e087d904221a248d581ce80cf019c042820a813b07f4033408580ce07f403381550abd01fe03381671e3d019e0e6800907fa3c8c2048f270b5e06fc1048003047e1f548a7844b03763904224805902fd00261048003039a1ce468980091c0a01c403d80cb1c8203cc033816702ba058c78f8ec31d0e039410981b5010a04a4874406782fa02dc05a84310e9e054430085f90686113429180150782180a004c1cd1e4200cc1048003083a083c7438091037e037c0338f23081a06a40048ec31a9605740d54009839a06a403d803d0412000c20e8033037e0394004888b00fe019478b805903761eec86387350462027424281792401019e048820901be073403d80711e4200cc001841d041e3a1c01e81bf08063c9c4a787b3028e18ec87e80670b8e3ca411f91e702ba222c761814521d106fe1048003039a12b4079807b0196381410c8f21006610741078e8726da3b0c25a81be841f12440b1820f216e08c210cc209095a03cc0658e05039a01ec1fe8f23096a3b0c9b68e8702c605ec0be858d130d06fe7918403037d08261048f1f039a01ec237820d82ce05f2105c1631d0d08260e68473039a03f4200807102a211bc06980d902fa05740b18ec31d0e03947ad90e904260b249088863091107f60ae8ec2839b07347918c6b1e4e3cbc0fe86bb1e3d07f60e68f2318d63c9c4ab8f210b2e3cbc3578f2d034e000c6ae8f170b76016415881fd039e034c8f082b51c8107f60e68f2318d63c9c4ab8f211e5e1abc79684b3015e12143b590fd02ce13920fdc04103f507368f681cd00061d0479585c11e4e220c790812f0c5e3ca20fdc3c90ac247b20e6c135032e3c8447b8f26837f019c0a341ab9d9608fa0d4c5b30b7605fe795817f1e2d06962248f2a82530b04148408d80f60232018c1e10c322e6c417906d21860dbc366834305360b0c37e87eb0e421b6c28e80310c9a04a20c4c359034105be01680dd106d05b60e684b50849031e40d91b1112a432a05dd02912ae4032016c0bb018e05b410583eb005905b6016816f071500b6074857502de0544016873d15fe22243ce402d81d205bc0a887590176031c0b6851d06861b7c4128777005a082c0d28223259a0b2c14d818909aa0d042a441a58176031c016820b01d205bc0a8875902da14741a186df104a) (ReplayFast.packedGroup 6 0x2d42f3420f8962064414583d683b3054438d802b0f45011e3e7802b0e4e135c02383d7068a148c0ec86c5026e16a426e861725b2021c36487ed07461a8c06085eb03c602dc21d41d9808e135c1b087cf041e1be43e7804707ae148c1a284d70e4e00ac0a8871b03b2185c96c8087105e1fb42e286a320da17ac05b8d2d0cce264c3d1420f87ae148c1a2872708f6083c296881103b2185c96c882f0fda171483685eb021e1b7432c8ec50941083e1eb80870d45011e1b08215041e011c37c420f842a0d8426b87cf105a199c696820f103908561b084d70e4e1f3c36285a909ba0a2c3f285c5042a1be428e828d04661a8c32e80230ccd08561b0872709ae16a426e828b0b8a1f3c66b828d0d45083e83481d883fb00ac3b2889283e3147c18641ef9f1e065c7c841c781820cf413582b70d0a34f415c882f038e0ab483682470e7e1f743a541d9a5ce1eb20ebc795276245fa0eac59d10d506d638d81bd0369073601580d30d0107167d98c9f1f49026e1a7821d080a4d8404d41bb81b206020d9c02b02dd06b60d686b1024d06b67c684b51da9049e0f881d480a715fc28785130ab615d42c7851b0cba014a080cabb04ae2b3a07ccabf053e2b0205dc0bb026a069c80140298056034c06c8741005216f42059125009e06b406681b301f203f42ed81bd0ac6150c2ff920b10b103e6014802b01b2102c2de9125009e06b43a080cd0366040406985db037a162c07c84c901161d9409386bb1e2506ce0b580f9037906b6014840b025316f409441018052102c2de81010253176c7aa8f430b160372093c16702510406014815101b2102c2e9845b0c2612ac080879507ae0edc2ad40f9881600ac02180f910b1040601485bd081600ac06c9125009e1d040de80cc805300ac0d6805d036601ec239846f02fa00a42e4913103b21c0c021810100e7059c7c9402981b21d040d6805d036601ec239846f02fa034c0e2807b08de05f4239807700ba1d0406c80d30056049c0b381631f263a5407290e9230e084c16481bb242201cc090808f103200a42654127805604040e681631d1e0394874874d024e465a0e6c2250aee115402190e90f2907160158e5b02c6059c08084551c6e398c85f90e90376461a0d9c741027106b63a080d3038a07340d980d3035907362e4805f00f611cc237913103b205f4021802b02021f420e2c0d3035a071403d846f02fa075c0e6815d1e19075e0ae8e3a839b00ac0c58ed30fc63b720e2c1ad03672f3464f8e7303163c020d6ce6b03163be20d0c02b01a6431401b4185a3da15848528061005600fc89181c500fa08d40d982870f9104060de821b0202206209cc139046231ac80141758c6641044ab902282df3e944ab8fb2827b0c4492141299ee63f7c7ea8f351f26398c1ee87a881d73eb44ab8fa281d33e2c4ab8f8c81c339544ab8e5681bb07bc2098f1080c700ac2958d1d07de016c01790bf01220374070923700c503865bb8b6516ea13bc09e40dd8a5642fc38b80d90aa1018e06e805b00c61a6401740dd805e016c1f78c5311121a645d740d786864d3a031cb1115ce2c8c2708ad4805f00bc57d405b805e4b4c05a802b172a11c406f80c10a5634745a787df15fe17cc0118bc119460cc41f78c2506e20cdc3988c190252191a017c52b1a3a016c22d847308e2018c06b8b6504b64bf40178c510bd61c4c61940d780c6016c238845b0a56347406b80dd01d64aea06ec25b16ea1b5c19c83da81af035c02d406380b611c423983ef0a5634740158b7718a6096c2fa80630af6317414f8fa10c1a035e06c90ae80c70fbc02d847118a610ac6328307032a02443c381a480b714ac68e805b0856018c094819501a301ec0be40638a5634741f7805b1a3210ac308806309fa0a4c0ca80d680c731945ba8bdf030a0b8403180f117f9016e02d80b50b1a00f4068828281af06944e2864725f9034602d80b507de1f7c03d85870bd6018c068851d265e207483481950ec103460ca8a1680c70654510405b87de14ac68e802b0aa21c4c02d80630c1a2ddc37b825b08c23eda031c5510e2614ac68e85dd25c62dd202dcc5318a21a4c30b87670dc21fb2015c05b00c605bc0158afa805b065410a402b805605540b780e9005a034406b80dd0a4e14ac29285470c1a0384243817502ba058c7838eb5033f01dc89c40dd805a14e406e854a82eb00ac0b7810682170e9c2fa848a81a300b429c80d120d600b42a8802b02de00b423981078406073206bc49f0059034696d802c80c700ac0ca8063020e00b4295802b01a2035c06e8e49100e042c0398213035d04a605a81da820f05bc57c84d30055018e015815502de178202dc195005500be32392ba805700bc016802b00b64ee44db806308e202d427180e90f8a1f7c2f5825325ce4aec417864720da076c4d28085936a34b44d74063805a016c015816f08e21f7c2a880b509c600bc2f593b9136e1f14074825313c20dc430b83370ffe06844ff405b805e00ac0168085005e05bc02d8991020e2bfc29180e9137e018c0eb89e0820f00bc094405b8322016a031c175005e05bc074819f137e018c083419f805e05d40c880e9145617cc031899c82eb00bc4c38063032205bc0178aff0a1a20748348761005a4ee40154085a77226da02dc987005f00ac017805b0109041e2f98afe81b7)) (q (ReplayFast.packedGroup 6 0x5c35f8025003e1d3c12d81a50de214fa00fc01702fa02f400f4025802e05f400f80bd02a2005c2fc800f0d7e1d3c12d85f3034a1bc401581510e3620048568fc6802f007c00b858d0206328c1888313005601ec05e800f000206f40378183052e12ac01281e9045e00e40f740258b1a040c99b806f01a602a200bc017007e003c0de8024802f0004015801702a200fc30680370eb2007c00781bd036a3e4c00a806b0ec603c4029406b86a204440dd403f8256007a00bc01f0256054430687590c26003c0158017004a3e4c00781510786143c2ad838300f100960a882df0786143c2ad836303e1005e0de800f803e0544969834b02fa003c68180170eb218340128103007e007c96980d0807f000401583c7027201bc0d081c9043100961a5802b0a86003c3ca80a1004a1fe40b8402586964b4c00b802b086e09e43e7401f803e009407183d70056050c2a18515002e010c0a8803f0cd6085444e873e807f148c01584370662005c2a18043007e1d2c2f98792807f0a6c30c8b9d0da620cc395807b018611aa012c01f07ae05442fc81a50a4620641b9804305f21d1414d86730e9d007e00f8025034a022c3788046804b0f5c0158151004a01ac01f8543002e0dd49678b5d062a163c115855b0a2a00ac0a88d3d105e20d483687550fba064434381c7097d00fe01283d704461b2c291803f010619440de83eb0df21c9c36285c508f20da409b87dd103a1d443d781ed031901ae1818301007d0096012801701c500961eb802b01c6150c035401f804a007a035c1510ab615d42bb81a90a2900961eb8025002a03ea012c7cf0be6005402380170ae9007e00a804702a210d41eb802b0bf205f40d2863f068a148c3af806b0e9e0d2405b801f004a1fb45cd85eb105e087420281df0caa06aa012c6130c3200943a2406b82a24b642fc401f82a217e42918345034a126c0be80b7002a011c1a4802b033210140ee83950ce6252443940018002170c00f810f00864e9a00fc13f013a046c09282ef005601ac7cc81bd10321d1c00f413f824a02741778239023601ac00081510e36005424e813f037a163c0b6814f0c4e038a09fc001024a0274177823902a21c6c00a849d0de20694035802b1f2e3e3425981950d89046e00085c3274d027600085c3013a47fc08d852f03b102760008083013a1ad40b5806b04da038c1a885fc813b020c0de806b024a00042e1802b103235f47cc83510eae0274136837926ee06da041c02b033a020c023406b824a00042e186bb0e0601ac09f82f50d661f6c02384c9010606f40fe413f80d63c64000406b8002170c09f806b274d04fe0928001060a0b1c2e187030d7600ac0de862b0b22163c0ac84f9243501ae035812500021c0400f881880d70494182800103a201ac0f185c30bb2106c15d83551031049603d810f027e08cc0628125046b04ec14b42338002019409fc001027e170c325413f827e01ec092c001021e0bec0a1849d03a20de402185c30056176c2c5827d024a06f4093858e827f043c17d807b0002043c0a180430b8600ac2ed8169258a00fc09f8465043311d406f41918bde04dc369410f82d6000201fc255078500d619780e2800308643a3819104ea064410c8747005615541ba8001002e00fc17f803500fa44948d7885907b2043c0454035806a08643a3819105fe00ac2aa831b00020d3c1cb86b505461abc1ba874d002e204c205807121d2132404587650c52131c31c822582ce3b9a01ac2190e8e064417f802b0aaa0c6c000834f072e1ad415186af0e9a005c409822500e243a42648034844b064401582190e8e0bfc1cb86af0e9a000400b8813007e01f489291af07b200d20c8c00104321d1c0158225032210cc0ce81d88323000401580470eae020c10d8015032108963e580008433000410c8225002e1152112c00101c60866015815106aa02cc05e87f4821f1bb4263403580560acc0938752800300d41eb800104321c3c1eb810f01f705442ad851501f61732087d1290bd6043a10cc02b24ca086201ac00100560544969834b0eb2183492e803505be0e5c18586af034608947b782b1045508963d28576806b054400092d30c1a1d6401a87a5044a1aec15e8576844b0c2c2bb403580563f1c35d8f92800300ac0de8001008e00540718039006a06460fe8765029a1aec76a40358002038c01c8239008e005484c81bd005600d403d80e9044a0f8201cc7570ec601d4037848d01420642000c0e3007202d411980010d3a162c2ed840908ad000601c8233102644a401581bd00020022112c233037a0892119c535016a05442c987830c12176c2ef840b081210f2112d1290056002484c8001821e00ac7e38f6f03463eac35d86b51f263f0c259800080730aac894802b037a00240a887590c1a06d41f08fc708663e8435d86b500723e4c7e1823b1e39070601581510381088e0a887788433063c2c8421582a219ac12b873e841f008c071410f82a2156c2f885f30a1e043c2ba4193854a34a42a74171830605c20c8c30104524b2a023c1d902a21c6c3e7804706c2083c015815103220f5c14581930be63f1c3068783266e328c2c690f106220c54081888b0499064e0c984b0841f011c1b0825b041e011c12d83610f9e064e19c8151257e20bc8368da503220f5c1458215091a1e1c0c942158516) (q (ReplayFast.packedGroup 6 0x4e40fb8abb014e0fda01ac07b00560eac02a82210f0e03c402781f714562afc55d840f014e1754563400981b203f403d8075005605e47d48055025e08841e480350156013c00485a1011a31d47d74001825200020c2c1850001037606e8000831321c40004183844e0002017c02f0001018e031800083034eb400040c7818e00020bfc3a90001026604c800081df03bc000417788620002024c0490001015e02b800082e746c400041718f0a00020b6c28300010136026800082d71a64000415983e600020a9c153000105562e5800082830504000404b809600020a8c2e90001053e4038000829b168c000414984be00020a1c32d000104fe95a800082631044000412b8af60002092d06b000101160228000823f161c000411b86420002088c5090001043e1c8800082130c9c0004103a432000207fcc35000103ee8cf800081e3481400040e79a1e0002071d2790001035e5bf800081a33c6c00040cf9c920002066cf430001030e8d08000817f184400040bd906e0002059c539000102ae2928000815314ec00040a78e2e000204ec7110001026e2398000812711c400040918e1a0002042c5510001020e2a6800080f3152c00040738a8e0002035c545000101a6295800080bb000406c807500f6034c95a802b226a04a4023805d019a3eb47098f9b08423ecc38686af0402092c0b583790ad21a6a02ec00100f6011c094802b01fa3c6c06c807501a60e1402e920502a601342218aff0612013c0fb835d16aa185c81c405d800201ec023802b01fa3c6c03a805d102e07dc55d405d800201ec0238129005603f478d8075226a01bc0058867009e101410f85db09f61d24178809b0b7e1fc48028f83207e0ac442940538002014495a80fd00f600ac2a8861100aa014c09a88831f4e409c1c28f1b1e8640ac35a80bf1d16123c2d5405380aa191c7ff405180024ad407e807b00a2014c3088fdb00aa016e09a8fce80a700ac7c680531f9e04bc1f08fdf0c7a3f72029c00100563e344418fdd02523f8402386331fbd014600092b501fa01ec01581a718d6255c02880d301b2014c7e98e5f02524ed2029cc6b00aa04bc1f082210f0e16e4730804f1456386c0b4818b1dd1014600080fd00f6184402a8fd0808f00e4840403f800201ec03a8045256a0a0c65881d280730f9c00d885a806b0004238802b028e088406c81f680630004238802b0e8207ec7d0862f1f45008e01180310069008e000817d08e2149c8cf800102fa11c401580b50b1a00f406f92d316fe00e402d936d0282161c25780232556181408e8050807300e43238023800205f40d280b519460cc401187df25a62dfc0ed8587135217ac30b92e7007e279c3c689ec807f20bc836808480730004323817d086200d604585e080630b3c0004025800210240a0401f8e32000200cc0010a4a20ea00bc4e7000100463c48000801f4a1c000400d80c24742000c01f001a005c1a4800106ea010c018817301664b4c00887948003054400680170002007c0078155031e21ec1eb930d053100060008151004a133c00c889f0e79009601280198032005a012c0170002007c007802507ae072c9868035067e00e49a7870b06321b5201cc00f0e520c64383403580020034341889f0ca5004606780a68003007c00781550002114c0718015261a0172000c01f0056117c0078155002a05343b2800d003e00040158151012600441828ee91daa18dc77686210069004600a800f02aa0034049814d0eca00ac10d83051da900360078155005600e401f80110436014c0068757008e00543b28ed4801b014c006852f00d210ca029c03f00720762006c01f00a602cc0068108808f00fc0078155008e00540a6401180d60bd401f803904360044023406b803e014c08f803f001e05540a8871b002a01760ca83b480a7038c01fc2ff0056054413a855506361d3402e803f001a007c1a7800f000241840358053080a216c3038573031e0f5c08481811a3a0a7427a84f300c2131435386c280bb01ac007800d00ba0424073406b803e02cc0184053807e007c1a7802b02a2013c24a859b0a1500fe00c820e8023005401c800f02aa09740fe400d801a004400cd2d300610046107800d803e07941a7802b0146167c10e81770042006401c800f02aa0544120800d0436076407f8265029200543b2861b1dbd0036015801f069e0bfc1c780190042007c1a78011048600340bb81e507be00fc060837706d500fe00f802b02a202ac20a403982fe020c00fc03102a2156c00f801700864b4c01c82bd0e1e09e201cc0170056007c1ba80430aaa00e4007822b0e3e15fa01cc01f002e0af41ba802b0af2221c030805d10e5005e00b83c280630f5c012c18f001d007e00f8017001e009426e81c1002a1b140998188804b003c073801f00564b4c0128031079612ea018c4f102a21b6439f402580560544969860d0eb2007c12b8fc70e1e009439e803109a90096015815125a61d64306801f04ae3f1c387834b24ba009438a80d70e150096015815125a61d64306801f04ae3f1c387834b24ba003c0aa81b102623b748d4802504ae0784007815502a2075c04881ff0fd60cec32f40258056054496987590c1a003c17f8072803f005c0078155005617143a5832525a60d2c2f3925d0bde04c49754017832a003e0158151001e) (ReplayFast.packedGroup 6 0xa045ae4027804e007430980fd0032032c003806f00f6002405990f909e613f403a802b04aa00c425e8035011a02dc05280b1045204549af92c90e4609243e992e4806b01ec00c802b01fa01bc00480b321f2001c0138031097a095405480751962485c83f8193055d00c60bc83850061009e00c8007010a01ec03a806f004e0f843dc86f5014a1ad40a14027805603f4068801d001202a40138058806300c40d3805a80633f444ab8fda804f00240598019000e0214037807b21f213fc07e807504aa0f8c35a8027016e0294063865a804f011c01880ba803b00640038085001202cc27f80fd00560074068807b019a174c03790f900ea0f8c35a8027226a191c8158957201d00c612a820b01460d3c211402781fa01bc03d80b7014a031c013865b04a9009e57f8abb146617cc01a401d81fa00640658007010a01bc03d8009016643e405484ff00ea00ac01f80bd07c60424400803124c2051400e90ad004e05cc0589217021a09545758a3315fe2aec96c8b00803b00ac00c80cb00120424037803124c20514003808507c602f403d80b321f202a427e8075016e028c0f188692642007405d8119119217c41bf40318012042400c80cb017200240548801000e02141f180bd003201bc03d80b321f213fc03a90ad004e0bb490b8172804f0f2410881cf01750066018802b000e037c00c80c500de01ec00480b321f202a427984fd0212009c01f80bd195a09543f8403f807e065c635902a807f40d40d39046804f00c4015800701be006406280c1010a002405980a909e613f407e80d10d5e1ad40328cad02e209540b482d9004e2bec09b8aea806b191c1db40318056001c06f8019018a0224060808500de01ec00480b321f202a403a816d00aa02f41f18031008e02ec08280b3005609540e1820a806305e4082836307350066004806f0056001c06f80c9018201ec05980a901fa01d400c816d02d60e4c096803f004f1b245804019801213f403d807500de006400ec11701310066037807b001213f4015800701be032414b80b30032010c09d935f04aa046200cc06f00f6002427e81830056001c06f80c9052e02cc87c80a90a0203f403a801922de08a408a8027003a3d444c982450b62061c0bc83850231007604a860d017600741058678804f006c1a99298803300240598255014e01ec00480b30231001e004806b01fa006400385950b161b02003c02b00f601bc00480b321f201ac0498075003244d4000804702de03f48a080d901a613fc27e85db0ada15ac2e185bf0d82001c01380ff01aa30cc33e40278056092c013801b0061001e06c80d301fa001c16c808f0469009e054802b049602cc0138cb1029600c2013c0270fe22bfc57c8805053e17c480d402784b22b6c5698a2d010e2b6200cc0fd001201ac8a080d900ea01ec069809300de02cc87c80a90a06140427f84fd0056006401c812f21e205e401a804d00a2448c9828c0d040a1f24431802726bd014601580310036035c285834f04aa0412026c093007200ac0e68379080e0bc4305403581fa380200cc0fd001201ac03a807b012601bc05990f9005600640bc83c90b421b1a00cc0fd001201ac8a080d900ea01ec069809300de02cc87c80a909fe13cc27e800b00aa0f2404680ef03061e1c400825502d204843f8838d18d61eaa005c1390c7a40dc4ab9018801301ec03a806f005604fc00480a70016034c06c83ff23da15c40c285610072013c1e480190063085c08040198e8200ac8f6803901b206140278011002a3eec7de83f701ce119a00ac8830061004672c88831ca9002e004813f00f600ac00580df218a004401b807b002900464098008801700440058008802301e4294802b027e01ec004807500de204c8f680110ac215ac051860f006d005601c91ec802343e43fc8056801701ec0378580801304fc03d802b0012069c63589570016021405f805520163e74066900f027e015402386330175002e028813f01fa01ec0058055002245040418529002a0e140d94015824a0052008c02b01c6014403d813f0012034c06c800b00aa01cc00c838507c62bfc0088957006a0004023804d040e406c2288e6a809b0e1406b8014806b2bfc4ab8c6b0056019c22890170c5220049908231040e264c10f4019805605e4070800108a203aa005c0d900ea01ec0048957034e04fc3c3800b014e006412a8441150a304420785d5009a2bfa00cc07b0885002e0c0847b02d20262004c051027e01ec037802b00a6034c06c800b00ba00241c28019007204bc03f80350f0e03c406d816b013a479c23390351106401206dc13f00f628cc57b840f0a42013405585eb16122bfc06d84770d964aa201ac07b00a2014c02e813f00120064097838501fa00d400d80d7002a029e01580e2802b01ec57f8a3315ee04640438015160100d601c802b0c1a0eec0738af715f243c402c829f20090066028813f00a60174004838501b201ec069845b01fa00ac01a807f0272006407680f503ee029c8a08aba81eb393489185610ac603d41fb40ed870a03f403d802b01ae3a240c5863d1dfe05a48008e251d5e05ec076411995f21d7457d4019827e116c06c805d00120e1401a807b00ea00ac0788129009e04641548019275e11f43e44119815601ec08c936f0cc214143e44129814e39340df9122814f)))) (q (q (ReplayFast.packedGroup 6 0x6c0be8015236a00040888005003a021435786bb002601a40aa80fb007e018c00fc1a302ce05742598eeb06523f7a009c005010a1aec35a801b02fa0004088801f02ba004c775840900ee046c0b191391d41007e00d820c803b00141bd40118022005a00dc07b000100562de8149085a00040a68005005601dc00486af0d6a1aec00d86230c52079c0a880010806032c038802b002e00543a3813d017249a200ac0050002100c00c807102fa035c08880151a5200b40be848701e5006e2de804f003a1d1c00d8624803b013c4c983088037079c0e14015854a0054894826f02ad005615182a5069e44a2005c005010a002c00c8023035e018c00f804c800f057c77e40018002002c0038d290032008c0058005010a007c35786bb098e00bc0059099000a00ac0798639024d001e00380af07c2005427e91c3000a1ad40424015800e04fc1f0401188f6048a005c0070166002c09f8054801700140614009800a0212003c0070022002400c8023000a005475281650015005600380110012255c00c802302c600144098eac801300440038019004600140b180088023001c00c8005007a0044013806100f900460028813002a12ac77a89571df9001e09a81a70022001c409801509563bca00ac01902ba008a003c011007a065c09a8019000a009c011800702ba01a405591391ded00460cb81350032008c00881631d4d004600c802302ce04d4005c0190046002c0b18e9a8017001400e40099d4a220c7594007800a01e405990a4800b002c055809b000a42948fa8009016611ec8dd8861235d00160058093013600ac00383e1008204bc1e4800500ae0042002c00b0126001c1f08019004600ac097809b00d6001400a816702c60574014803b006631ac75d8f0d00363fba019c0351f5500a600a8007025e024c1f0802b005200d48738fa88053002c049800707c200640118015013605740b3800500d631ac0148ddf00a23fc400d8f0e8053026c003809307c200ac635800b0032008c0ae816302ce001403586331ad23e447498edb003712644378d28802b001c04d809300820f2402b800a800f0364049809b005600540038019004600a400d81388053005404d8033000200a2019c0190016026c02f86b500fa00f425340298016005401486bb0032008c03580d30056092c0a981030d6a129c018cd2909a100a6035847b0cae025a00ac09b0056005401880930136011c015809b002a00a40698033193e071431b9022806701bc82d4029a06e410431b8fb2802b00540058093005200e40a990f0802b034c00a80490136000200ac5eb0016121406c802b002a38b47df8e7d203202040fc842100661624147809e809317ac04d802b0061004602c806500b9002e04d800b00020042009c1cf03360822008c00b0136024c023800b10260044005809b0126004c1e280490032008c35d805300b618cc0b38fde80b7059c7f0405382ce014c31989571fa9014e4ab8fd68093002c04d809300260f1401586bb0032010c0744011802200ac04d809300260f14018c16f02ea40f44ab901e8023204c005c09b001646f401880670126004c1e280d9005601247dd8e171f3e014c7b684210b8e034c852800900223ef43318023045a080c5cf4049801600c4033809b01260364015874100b201ac039800500a642942b581b90012008c024920100a218cc0b18eba80a3058c75e400b8062026c0498013078a03640158139003205e4011800b0037016c0368051003642bc085406d813a05ac3144031812600e4029809b0126004c018800700ce01d482d40678136024c00983c50056005400380390062014c0e2863700cd00c60498241003647aa00ac015005218f404d802b0e82051a00ac09b00560054317863d11063e8a00ac09b027200c400a405da0be18dc7e3405980ca4162009c0591002004c02e856100da416c0298075a06e034c037c4511cf901b601580591002004c02e80650ac2026c03686371f8e10bc02981c480db00ac02c88010026017403285610136417c217805300cf408c64f904080cb0194317863d1f95019682d86331f7d017600980d90056164c2ca8867031201742c98013013600ac06c88670b32165c0498f65203e38cc7e381f501f1004e02c88010ac20364049809b0056001c029805500b6166443386bb07c6017400c80130046012433f920114564b1407b8eb112ae3aa202ec09307ed016e09c81790c6618f401a8957202d01662b185610152016404880dd0dd60c4402d852900d9016e02c809101ba036401580a90dd60c74188859f00ba026c2c580930c1a016a02ec56100a5016e02a800b02dd0166788809b0122043c0ac8019020e008a02bc1531001014e04d91ec80a3024c022c03f01ae0e9c2f88468805f00bc0164021804202840244007808a0f8c30680d7003e001c2f0404d835e00b2022c3e310b647b40268045004d01360208820808b0f8c2d8404382ce008a01fc195039d00d63d586370c6640ca018c8830c6e406a013c031032e009a018c031034e04d48004031a016255c813402798d6220c7ff40098166002200ec6bb01090066037807b001213f405990f9000e006406b8045073a183400e812b022603ba00ec3f70175006600480a900560074013801901c61fc200cc02701fa00640658009003a184c05480590056) (ReplayFast.packedGroup 4 0x34a432081670359004600e80050056460c01b40078052009c00184490006002c00c802b090e19041dc8011000d00a600c8023004e000c015816302ba190476b8d291d21009e001802b004e3ea431c9034804f002c08880190006008c0138d2908920142013c0190006008c017802708923c3a013c0190266008a00bc60702621822008c00b003200ac0ae819f1dbd001e0b18e968007001c002801700220894008800502a205fc0038003096a018c0c78a3a8023005c00380051d3a002c03b8071003200148c380b302aa05840084017800a00a40a88017001600140038003022200bc0798d2902c612cc75c401b80321782003c0190045000e0058005004e409c001902f0b5a001c816858322561fdc87e801902a2005c00d8f5b01ca3ab40b88493075d006e002800b1dfa03cc0ae823e800f0014013800b081a01dc004802b1f4e00642d0804b000e1adc7ed400782ce0e1400d89a88007001400480030d5240b2001c0050012000c3588fda80070014013800b081a00cc762800300320a1401689a523f6001a019c005003209ec0148fdb005a47ec77e815f004500b60028027204e160c0158fa700163dfc89587f72212059c34740298d620022013c0090d76001400c80431fb5006e053808a802b0ff4020801900f9004e00280bc8003)) (q (ReplayFast.packedGroup 3 0x7a008c00f00060014005800700d203ec006802b01be033c03b8155015204240008801023a0f34206400f8006001c06b80b50fbe047c8c08140800f004c00d40038016044400c80070006178400580d7001202d40124009803a1832001c0190046002c0038403000600140a78409001205cc243806902aa03ec05486bb0d6a1abc08d8021042609dc2eb85e9062a07ac018800e800f00740088007001601c486e856b0ac200140a780150056005c01b401180320014059815500261782003c00b000a00ac0038177018610340ea8036800f002c08880190046009c001800b00120014015802f000e035c2068011019e) (q (ReplayFast.packedGroup 1 0x200400880ad001e01a407d800d00260f34000840c8027002c0388005000e05540a8808500220284007806901f6018c001815b0f1e05c48c680450d6e) (ReplayFast.packedGroup 0 0x640118001001e001c06b80088003002c0888003000a001c00581550152)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32616 : (runProg 6 (evenMask 217) (s32616,get4 s32616 0) p32616).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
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
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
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
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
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
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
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
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3935 := (m.poolC true [35] [16, 32] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4285 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4287 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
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
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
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
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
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
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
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
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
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
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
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
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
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
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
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
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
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
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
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
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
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
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h15 h16 h20 h39 h44 h56 h64 h68 h72 h79 h80 h84 h103 h108 h120 h124
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u45 (R u39 (R u15 Z2397 15) 39) 45)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have good : Claims4 f s32616 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3827,Z7735,(R u1 Z3 1)⟩,⟨Z1122,Z5006,Z1122,Z1122⟩,⟨(R u68 Z1851 68),Z5701,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2778,Z6887,Z2778,Z2778⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4128 u20 20) u84 84),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1316,Z5139,Z1316,Z1316⟩,⟨(R u109 Z2122 109),Z6070,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3012,Z7165,Z3012,Z3012⟩⟩,⟨⟨Z483,Z4352,Z483,Z483⟩,⟨(R u124 Z1455 124),(R (R Z5372 u20 20) u84 84),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u109 Z2320 109),Z6264,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3260,Z7365,Z3260,Z3260⟩⟩,⟨⟨(R Z718 u80 80),Z4706,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1606,Z5516,Z1606,Z1606⟩,⟨(R u49 Z2523 49),Z6494,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3542,Z7599,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3875,Z7764,(R u65 Z28 65)⟩,⟨Z1147,Z5045,Z1147,Z1147⟩,⟨Z1943,Z5738,Z1943,Z1943⟩,⟨Z2831,Z6992,Z2831,Z2831⟩⟩,⟨⟨(R u72 Z275 72),Z4162,(R u72 Z275 72),(R u72 Z275 72)⟩,⟨Z1355,Z5172,Z1355,Z1355⟩,⟨(R Z2183 u108 108),Z6120,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3041,Z7243,Z3041,Z3041⟩⟩,⟨⟨Z506,Z4494,Z506,Z506⟩,⟨(R u93 Z1492 93),(R (R Z5403 u20 20) u84 84),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2338 45),Z6370,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3323,Z7502,Z3323,Z3323⟩⟩,⟨⟨(R u16 Z796 16),(R (R Z4937 u20 20) u84 84),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5554,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2556 113),Z6550,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3596,Z7647,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z4058 u20 20) u84 84),(R Z7793 u64 64),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1192,(R (R Z5087 u20 20) u84 84),Z1192,Z1192⟩,⟨Z1974,Z5778,Z1974,Z1974⟩,⟨(R u56 Z2859 56),Z7083,(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨Z300,(R (R Z4266 u20 20) u84 84),Z300,Z300⟩,⟨Z1392,(R (R Z5320 u20 20) u84 84),Z1392,Z1392⟩,⟨Z2235,(R Z6168 u64 64),Z2235,Z2235⟩,⟨(R u124 (R Z3101 u108 108) 124),Z7285,(R u124 (R Z3101 u108 108) 124),(R u124 (R Z3101 u108 108) 124)⟩⟩,⟨⟨Z547,Z4547,Z547,Z547⟩,⟨(R u29 Z1508 29),Z5442,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u44 (R u16 Z2448 16) 44),Z6416,(R u44 (R u16 Z2448 16) 44),(R u44 (R u16 Z2448 16) 44)⟩,⟨Z3420,(R Z7530 u64 64),Z3420,Z3420⟩⟩,⟨⟨(R Z930 u84 84),Z4957,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1755,Z5602,Z1755,Z1755⟩,⟨(R u113 Z2604 113),Z6588,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3651,Z7678,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4088,Z7846,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u72 Z1230 72),Z5109,(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨(R u56 (R u39 Z2033 39) 56),Z5846,(R u56 (R u39 Z2033 39) 56),(R u56 (R u39 Z2033 39) 56)⟩,⟨(R Z2970 u60 60),Z7122,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z406,(R (R Z4296 u20 20) u84 84),Z406,Z406⟩,⟨Z1414,(R (R Z5342 u20 20) u84 84),Z1414,Z1414⟩,⟨(R u44 Z2260 44),Z6216,(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨Z3183,Z7341,Z3183,Z3183⟩⟩,⟨⟨(R u16 Z577 16),Z4616,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u29 Z1555 29),Z5472,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2506 113),Z6458,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3493,Z7558,Z3493,Z3493⟩⟩,⟨⟨(R u29 Z1044 29),Z4980,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1815,Z5645,Z1815,Z1815⟩,⟨(R u113 Z2714 113),Z6660,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3735,Z7701,Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3847,(R Z7740 u64 64),(R u1 Z11 1)⟩,⟨Z1132,Z5014,Z1132,Z1132⟩,⟨(R u68 Z1860 68),Z5712,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R Z2782 u120 120),Z6950,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R u65 Z232 65),Z4134,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1327,Z5146,Z1327,Z1327⟩,⟨(R u44 Z2139 44),Z6082,(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R Z3022 u60 60),Z7206,(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨Z491,Z4368,Z491,Z491⟩,⟨(R u29 Z1474 29),(R (R Z5377 u20 20) u84 84),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2324 109),Z6284,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3293,Z7375,Z3293,Z3293⟩⟩,⟨⟨Z722,Z4906,Z722,Z722⟩,⟨Z1641,Z5532,Z1641,Z1641⟩,⟨(R u49 Z2528 49),Z6512,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3564,Z7625,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3879,Z7771,(R u65 Z32 65)⟩,⟨Z1158,Z5056,Z1158,Z1158⟩,⟨Z1948,Z5746,Z1948,Z1948⟩,⟨(R (R Z2837 u103 103) u120 120),Z7011,(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨Z282,Z4170,Z282,Z282⟩,⟨Z1359,Z5178,Z1359,Z1359⟩,⟨Z2187,Z6130,Z2187,Z2187⟩,⟨(R u124 Z3079 124),Z7252,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z510,Z4516,Z510,Z510⟩,⟨(R u93 Z1496 93),Z5421,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2358 109),Z6382,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3331,Z7507,Z3331,Z3331⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4941 u20 20) u84 84),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5570,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2575,Z6558,Z2575,Z2575⟩,⟨Z3619,Z7654,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4063,Z7808,(R u65 Z69 65)⟩,⟨Z1196,Z5091,Z1196,Z1196⟩,⟨(R u39 Z1983 39),Z5796,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R (R u56 Z2866 56) u64 64),Z7087,(R (R u56 Z2866 56) u64 64),(R (R u56 Z2866 56) u64 64)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R (R Z4276 u20 20) u84 84),(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨Z1396,(R (R Z5326 u20 20) u84 84),Z1396,Z1396⟩,⟨(R Z2239 u108 108),Z6186,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3105,Z7314,Z3105,Z3105⟩⟩,⟨⟨(R Z559 u79 79),Z4556,(R Z559 u79 79),(R Z559 u79 79)⟩,⟨(R u93 Z1528 93),Z5454,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R Z2482 u108 108),Z6428,(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3452,Z7535,Z3452,Z3452⟩⟩,⟨⟨(R Z958 u20 20),Z4964,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1761,Z5610,Z1761,Z1761⟩,⟨(R u113 Z2614 113),Z6606,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3677,Z7682,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4098,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1254,Z5116,Z1254,Z1254⟩,⟨(R u56 Z2044 56),Z6030,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u124 Z2976 124),Z7131,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4310 u20 20) u84 84),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1434 u20 20),(R (R Z5347 u20 20) u84 84),(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨(R (R u44 Z2267 44) u60 60),Z6228,(R (R u44 Z2267 44) u60 60),(R (R u44 Z2267 44) u60 60)⟩,⟨Z3206,Z7347,Z3206,Z3206⟩⟩,⟨⟨(R u68 Z593 68),Z4651,(R u68 Z593 68),(R u68 Z593 68)⟩,⟨(R u29 (R u15 Z1565 15) 29),Z5479,(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨(R u113 Z2510 113),Z6470,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3500,(R Z7563 u64 64),Z3500,Z3500⟩⟩,⟨⟨(R u93 Z1082 93),Z4985,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u44 Z1820 44),Z5656,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨Z2731,Z6674,Z2731,Z2731⟩,⟨Z3756,Z7707,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3855,Z7745,(R u65 Z20 65)⟩,⟨Z1137,Z5023,Z1137,Z1137⟩,⟨(R u109 Z1905 109),Z5719,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z2786 u120 120),Z6972,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z247,Z4146,Z247,Z247⟩,⟨Z1336,Z5151,Z1336,Z1336⟩,⟨(R u44 Z2151 44),Z6090,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u124 Z3028 124),Z7229,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z497,Z4419,Z497,Z497⟩,⟨(R u93 Z1484 93),(R (R Z5384 u20 20) u84 84),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2329,Z6352,Z2329,Z2329⟩,⟨Z3300,Z7390,Z3300,Z3300⟩⟩,⟨⟨(R u16 (R u15 Z780 15) 16),Z4910,(R u16 (R u15 Z780 15) 16),(R u16 (R u15 Z780 15) 16)⟩,⟨Z1654,Z5537,Z1654,Z1654⟩,⟨(R u49 Z2532 49),Z6528,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3575,Z7637,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3883,(R Z7775 u64 64),(R u1 Z41 1)⟩,⟨Z1171,(R (R Z5076 u20 20) u84 84),Z1171,Z1171⟩,⟨Z1963,Z5756,Z1963,Z1963⟩,⟨(R u56 Z2843 56),Z7029,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R u72 Z286 72),Z4186,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1369,Z5186,Z1369,Z1369⟩,⟨(R u44 Z2192 44),Z6138,(R u44 Z2192 44),(R u44 Z2192 44)⟩,⟨(R u124 Z3085 124),Z7260,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R u15 Z518 15),Z4527,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1500,Z5429,Z1500,Z1500⟩,⟨(R u109 Z2362 109),Z6392,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3341,Z7513,Z3341,Z3341⟩⟩,⟨⟨Z883,(R (R Z4946 u20 20) u84 84),Z883,Z883⟩,⟨Z1734,Z5579,Z1734,Z1734⟩,⟨(R u49 Z2579 49),(R Z6568 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3635,Z7658,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4075,Z7812,(R u1 Z100 1)⟩,⟨Z1200,Z5096,Z1200,Z1200⟩,⟨(R u39 Z1996 39),Z5805,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u113 Z2921 113),Z7093,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u72 (R u68 Z385 68) 72),(R (R Z4285 u20 20) u84 84),(R u72 (R u68 Z385 68) 72),(R u72 (R u68 Z385 68) 72)⟩,⟨Z1406,(R (R Z5330 u20 20) u84 84),Z1406,Z1406⟩,⟨(R u44 Z2244 44),Z6196,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7320,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R Z563 u79 79),Z4583,(R Z563 u79 79),(R Z563 u79 79)⟩,⟨(R u93 Z1532 93),Z5459,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R (R Z2486 u80 80) u108 108),Z6436,(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,⟨Z3460,Z7540,Z3460,Z3460⟩⟩,⟨⟨Z979,Z4968,Z979,Z979⟩,⟨(R u39 Z1770 39),Z5616,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨Z2626,Z6614,Z2626,Z2626⟩,⟨Z3684,Z7689,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u72 (R u68 Z174 68) 72),Z4103,(R u72 (R u68 Z174 68) 72),(R u72 (R u68 Z174 68) 72)⟩,⟨(R u93 Z1287 93),Z5121,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u72 Z2071 72),Z6048,(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨(R u124 Z2985 124),Z7139,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨Z459,Z4318,Z459,Z459⟩,⟨Z1440,(R (R Z5357 u20 20) u84 84),Z1440,Z1440⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u47 47),Z6244,(R (R u45 (R Z2312 u13 13) 45) u47 47),(R (R u45 (R Z2312 u13 13) 45) u47 47)⟩,⟨Z3211,(R Z7352 u64 64),Z3211,Z3211⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z4670,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u29 (R u15 Z1569 15) 29),Z5493,(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨(R u113 Z2514 113),Z6478,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3527,Z7576,Z3527,Z3527⟩⟩,⟨⟨Z1095,Z4993,Z1095,Z1095⟩,⟨(R u44 Z1826 44),Z5666,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u56 Z2748 56),Z6684,(R u56 Z2748 56),(R u56 Z2748 56)⟩,⟨Z3773,Z7719,Z3773,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3866,(R Z7758 u64 64),(R u65 Z24 65)⟩,⟨Z1143,Z5037,Z1143,Z1143⟩,⟨Z1924,Z5732,Z1924,Z1924⟩,⟨(R u56 Z2796 56),(R Z6981 u64 64),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨Z267,Z4151,Z267,Z267⟩,⟨Z1348,Z5158,Z1348,Z1348⟩,⟨Z2171,Z6106,Z2171,Z2171⟩,⟨(R u124 Z3032 124),(R Z7237 u64 64),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z501,Z4462,Z501,Z501⟩,⟨(R u93 Z1488 93),(R (R Z5397 u20 20) u84 84),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2333 45),Z6362,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u124 Z3309 124),Z7492,(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩,⟨⟨(R u16 (R u15 Z787 15) 16),Z4915,(R u16 (R u15 Z787 15) 16),(R u16 (R u15 Z787 15) 16)⟩,⟨(R Z1658 u80 80),Z5546,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u113 Z2552 113),Z6538,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3586,(R Z7642 u64 64),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3935,Z7787,(R u1 Z45 1)⟩,⟨Z1179,(R (R Z5081 u20 20) u84 84),Z1179,Z1179⟩,⟨Z1969,Z5769,Z1969,Z1969⟩,⟨(R u56 Z2850 56),Z7054,(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨Z290,(R (R Z4256 u20 20) u84 84),Z290,Z290⟩,⟨Z1386,(R (R Z5315 u20 20) u84 84),Z1386,Z1386⟩,⟨Z2203,Z6150,Z2203,Z2203⟩,⟨(R u124 Z3093 124),Z7270,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z536,Z4532,Z536,Z536⟩,⟨(R u29 Z1504 29),Z5436,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2409 109),Z6404,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3376,(R Z7521 u64 64),Z3376,Z3376⟩⟩,⟨⟨(R Z907 u20 20),Z4952,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1749,Z5597,Z1749,Z1749⟩,⟨(R u49 Z2590 49),Z6580,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3642,Z7663,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4082,(R Z7836 u64 64),(R u1 Z104 1)⟩,⟨(R u56 Z1210 56),Z5104,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R (R u39 Z2002 39) u47 47),Z5816,(R (R u39 Z2002 39) u47 47),(R (R u39 Z2002 39) u47 47)⟩,⟨Z2946,Z7112,Z2946,Z2946⟩⟩,⟨⟨(R u72 (R u68 Z392 68) 72),(R (R Z4292 u20 20) u84 84),(R u72 (R u68 Z392 68) 72),(R u72 (R u68 Z392 68) 72)⟩,⟨Z1410,(R (R Z5338 u20 20) u84 84),Z1410,Z1410⟩,⟨(R u44 Z2251 44),Z6204,(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨(R Z3179 u64 64),Z7335,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u44 Z569 44),Z4599,(R u44 Z569 44),(R u44 Z569 44)⟩,⟨(R u93 Z1536 93),Z5466,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 Z2493 49),Z6450,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3470,Z7544,Z3470,Z3470⟩⟩,⟨⟨(R Z985 u84 84),Z4974,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1811,Z5632,Z1811,Z1811⟩,⟨(R u124 Z2668 124),(R Z6628 u64 64),(R u124 Z2668 124),(R u124 Z2668 124)⟩,⟨Z3729,(R Z7696 u64 64),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u68 Z182 68),Z4116,(R u68 Z182 68),(R u68 Z182 68)⟩,⟨Z1304,Z5128,Z1304,Z1304⟩,⟨(R u45 Z2084 45),Z6062,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2990,Z7158,Z2990,Z2990⟩⟩,⟨⟨Z472,Z4330,Z472,Z472⟩,⟨(R u124 Z1446 124),(R (R Z5366 u20 20) u84 84),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u109 Z2316 109),Z6254,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3237 u47 47),Z7357,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨Z671,Z4687,Z671,Z671⟩,⟨(R u93 Z1590 93),Z5501,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2518 113),Z6486,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3533,Z7591,Z3533,Z3533⟩⟩,⟨⟨Z1111,Z5001,Z1111,Z1111⟩,⟨(R u44 Z1835 44),Z5675,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨Z2768,(R Z6700 u64 64),Z2768,Z2768⟩,⟨Z3799,(R Z7726 u64 64),Z3799,Z3799⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3829,Z7736,(R u1 Z5 1)⟩,⟨Z1125,Z5007,Z1125,Z1125⟩,⟨(R u68 Z1854 68),Z5708,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2779,Z6905,Z2779,Z2779⟩⟩,⟨⟨(R u65 Z221 65),Z4130,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1321,Z5141,Z1321,Z1321⟩,⟨(R u109 Z2128 109),Z6072,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z3015,(R Z7166 u64 64),Z3015,Z3015⟩⟩,⟨⟨Z486,Z4362,Z486,Z486⟩,⟨(R u124 Z1458 124),(R (R Z5373 u20 20) u84 84),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u109 Z2321 109),Z6270,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3261,(R Z7369 u64 64),Z3261,Z3261⟩⟩,⟨⟨(R Z719 u80 80),Z4731,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u16 Z1618 16),Z5522,(R u16 Z1618 16),(R u16 Z1618 16)⟩,⟨(R u49 Z2524 49),Z6496,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3543,Z7601,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3876,(R Z7765 u64 64),(R u65 Z29 65)⟩,⟨Z1148,Z5046,Z1148,Z1148⟩,⟨Z1945,Z5741,Z1945,Z1945⟩,⟨(R (R Z2834 u103 103) u120 120),Z6997,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨(R u72 Z276 72),Z4164,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1356,Z5173,Z1356,Z1356⟩,⟨(R Z2184 u108 108),Z6122,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3042,Z7248,Z3042,Z3042⟩⟩,⟨⟨Z507,Z4506,Z507,Z507⟩,⟨(R u93 Z1493 93),(R (R Z5406 u20 20) u84 84),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2339 45),Z6372,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3324,Z7503,Z3324,Z3324⟩⟩,⟨⟨(R u16 (R Z803 u8 8) 16),(R (R Z4938 u20 20) u84 84),(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5558,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2557 113),Z6552,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3613,Z7648,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4059 u20 20) u84 84),(R Z7795 u64 64),(R u65 Z66 65)⟩,⟨Z1193,Z5088,Z1193,Z1193⟩,⟨Z1975,Z5781,Z1975,Z1975⟩,⟨(R (R u56 Z2861 56) u64 64),Z7084,(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨(R u39 (R u15 Z320 15) 39),(R (R Z4270 u20 20) u84 84),(R u39 (R u15 Z320 15) 39),(R u39 (R u15 Z320 15) 39)⟩,⟨Z1393,(R (R Z5321 u20 20) u84 84),Z1393,Z1393⟩,⟨(R Z2236 u108 108),Z6172,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u124 (R Z3102 u108 108) 124),Z7308,(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩,⟨⟨Z548,Z4548,Z548,Z548⟩,⟨(R u29 Z1509 29),Z5443,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u44 (R u16 Z2453 16) 44),Z6418,(R u44 (R u16 Z2453 16) 44),(R u44 (R u16 Z2453 16) 44)⟩,⟨Z3422,Z7531,Z3422,Z3422⟩⟩,⟨⟨(R Z932 u84 84),Z4959,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1756,Z5603,Z1756,Z1756⟩,⟨(R u113 Z2605 113),Z6592,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3671,Z7679,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4094,(R Z7847 u64 64),(R u65 Z125 65)⟩,⟨(R u72 Z1235 72),Z5110,(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨(R u56 (R u39 Z2036 39) 56),Z5852,(R u56 (R u39 Z2036 39) 56),(R u56 (R u39 Z2036 39) 56)⟩,⟨(R Z2972 u60 60),Z7123,(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4306 u20 20) u84 84),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1416,(R (R Z5343 u20 20) u84 84),Z1416,Z1416⟩,⟨(R (R u44 Z2263 44) u60 60),Z6218,(R (R u44 Z2263 44) u60 60),(R (R u44 Z2263 44) u60 60)⟩,⟨Z3195,(R Z7342 u64 64),Z3195,Z3195⟩⟩,⟨⟨(R u44 (R u16 Z578 16) 44),Z4618,(R u44 (R u16 Z578 16) 44),(R u44 (R u16 Z578 16) 44)⟩,⟨(R u29 (R u15 Z1556 15) 29),Z5474,(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,⟨(R u113 Z2507 113),Z6460,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3495,Z7559,Z3495,Z3495⟩⟩,⟨⟨(R u93 Z1070 93),Z4981,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1817 u103 103),Z5646,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2719 113),Z6664,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3738,Z7703,Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3850,Z7742,(R u1 Z12 1)⟩,⟨Z1133,Z5015,Z1133,Z1133⟩,⟨(R u68 Z1863 68),Z5715,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R Z2783 u120 120),Z6951,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u65 Z233 65),Z4135,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1330,Z5147,Z1330,Z1330⟩,⟨Z2144,Z6084,Z2144,Z2144⟩,⟨(R Z3023 u60 60),Z7207,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z492,Z4386,Z492,Z492⟩,⟨(R u29 Z1477 29),(R (R Z5380 u20 20) u84 84),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2325 109),Z6288,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3294,(R Z7376 u64 64),Z3294,Z3294⟩⟩,⟨⟨(R u16 (R u15 Z729 15) 16),Z4907,(R u16 (R u15 Z729 15) 16),(R u16 (R u15 Z729 15) 16)⟩,⟨Z1647,Z5533,Z1647,Z1647⟩,⟨(R u49 Z2529 49),Z6516,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3566,Z7633,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3880,Z7772,(R u65 Z34 65)⟩,⟨Z1160,(R (R Z5073 u20 20) u84 84),Z1160,Z1160⟩,⟨Z1949,Z5752,Z1949,Z1949⟩,⟨(R (R Z2838 u103 103) u120 120),(R Z7015 u64 64),(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨Z283,Z4172,Z283,Z283⟩,⟨Z1360,Z5181,Z1360,Z1360⟩,⟨(R Z2188 u108 108),Z6132,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u124 Z3080 124),Z7253,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z511,Z4518,Z511,Z511⟩,⟨(R u93 Z1497 93),Z5422,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2359 109),Z6384,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3335,Z7508,Z3335,Z3335⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4942 u20 20) u84 84),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1712,Z5571,Z1712,Z1712⟩,⟨(R u49 Z2576 49),Z6560,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3620,Z7655,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4066,Z7809,(R u65 Z70 65)⟩,⟨Z1197,Z5092,Z1197,Z1197⟩,⟨(R u39 Z1984 39),Z5797,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u49 Z2895 49),Z7089,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u72 (R u68 Z380 68) 72),(R (R Z4277 u20 20) u84 84),(R u72 (R u68 Z380 68) 72),(R u72 (R u68 Z380 68) 72)⟩,⟨Z1400,(R (R Z5327 u20 20) u84 84),Z1400,Z1400⟩,⟨(R Z2240 u108 108),Z6188,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7316,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R Z560 u79 79),Z4566,(R Z560 u79 79),(R Z560 u79 79)⟩,⟨(R u93 Z1529 93),Z5455,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R (R Z2483 u80 80) u108 108),Z6430,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,⟨Z3455,Z7536,Z3455,Z3455⟩⟩,⟨⟨(R Z959 u20 20),Z4965,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1762,Z5611,Z1762,Z1762⟩,⟨(R u113 Z2615 113),Z6608,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3679,(R Z7684 u64 64),Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4099,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u29 Z1255 29),Z5117,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u56 Z2047 56),Z6034,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z2979,Z7132,Z2979,Z2979⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4312 u20 20) u84 84),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1437 u20 20) u60 60),(R (R Z5352 u20 20) u84 84),(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R (R u44 Z2268 44) u60 60),(R Z6232 u64 64),(R (R u44 Z2268 44) u60 60),(R (R u44 Z2268 44) u60 60)⟩,⟨Z3207,Z7348,Z3207,Z3207⟩⟩,⟨⟨Z594,Z4652,Z594,Z594⟩,⟨(R u29 Z1566 29),Z5480,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2511 113),Z6472,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3503,Z7567,Z3503,Z3503⟩⟩,⟨⟨(R u93 Z1083 93),Z4986,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1821,Z5657,Z1821,Z1821⟩,⟨Z2734,Z6676,Z2734,Z2734⟩,⟨Z3763,Z7708,Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3856,(R Z7747 u64 64),(R u65 Z21 65)⟩,⟨Z1139,Z5027,Z1139,Z1139⟩,⟨(R u109 Z1906 109),Z5720,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2787,Z6973,Z2787,Z2787⟩⟩,⟨⟨Z255,Z4147,Z255,Z255⟩,⟨Z1344,Z5152,Z1344,Z1344⟩,⟨(R u44 Z2152 44),Z6092,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u124 Z3029 124),Z7232,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z498,Z4427,Z498,Z498⟩,⟨(R u93 Z1485 93),(R (R Z5385 u20 20) u84 84),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2330 45),Z6354,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u124 Z3302 124),(R Z7391 u64 64),(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩,⟨⟨(R u16 (R u15 Z781 15) 16),Z4911,(R u16 (R u15 Z781 15) 16),(R u16 (R u15 Z781 15) 16)⟩,⟨(R Z1655 u80 80),Z5540,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2549 113),(R Z6532 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3581,Z7638,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3884,Z7782,(R u1 Z42 1)⟩,⟨Z1172,(R (R Z5077 u20 20) u84 84),Z1172,Z1172⟩,⟨Z1964,Z5759,Z1964,Z1964⟩,⟨(R u56 Z2844 56),(R Z7030 u64 64),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨(R u72 Z287 72),Z4187,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨Z1370,Z5192,Z1370,Z1370⟩,⟨(R u44 Z2197 44),Z6140,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u124 Z3087 124),Z7266,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R u15 Z519 15),Z4528,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u29 Z1501 29),Z5432,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2363 109),Z6396,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3372,Z7514,Z3372,Z3372⟩⟩,⟨⟨(R Z904 u20 20),(R (R Z4947 u20 20) u84 84),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1735,Z5580,Z1735,Z1735⟩,⟨(R u49 Z2587 49),Z6570,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3637,(R Z7659 u64 64),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4078,(R Z7816 u64 64),(R u1 Z101 1)⟩,⟨Z1201,Z5097,Z1201,Z1201⟩,⟨(R (R u39 Z1998 39) u47 47),Z5806,(R (R u39 Z1998 39) u47 47),(R (R u39 Z1998 39) u47 47)⟩,⟨(R u113 Z2928 113),(R Z7094 u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u72 (R u68 Z386 68) 72),(R (R Z4286 u20 20) u84 84),(R u72 (R u68 Z386 68) 72),(R u72 (R u68 Z386 68) 72)⟩,⟨Z1407,(R (R Z5331 u20 20) u84 84),Z1407,Z1407⟩,⟨(R u44 Z2246 44),Z6198,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7327,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z564 u79 79),Z4587,(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u93 Z1533 93),Z5462,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R (R Z2487 u80 80) u108 108),Z6440,(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,⟨Z3464,Z7541,Z3464,Z3464⟩⟩,⟨⟨Z980,Z4970,Z980,Z980⟩,⟨(R u39 Z1783 39),Z5618,(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨Z2628,Z6616,Z2628,Z2628⟩,⟨Z3688,Z7691,Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u68 Z176 68),Z4104,(R u68 Z176 68),(R u68 Z176 68)⟩,⟨(R u93 Z1292 93),Z5122,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u72 Z2074 72),Z6050,(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨(R u124 Z2986 124),Z7140,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z460,Z4326,Z460,Z460⟩,⟨Z1442,(R (R Z5358 u20 20) u84 84),Z1442,Z1442⟩,⟨(R u109 Z2313 109),Z6246,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R (R Z3232 u47 47) u64 64),Z7353,(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4671,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1580 93),Z5494,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2515 113),Z6480,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3528,Z7583,Z3528,Z3528⟩⟩,⟨⟨Z1101,Z4996,Z1101,Z1101⟩,⟨(R u44 Z1829 44),Z5667,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u56 Z2749 56),(R Z6688 u64 64),(R u56 Z2749 56),(R u56 Z2749 56)⟩,⟨Z3793,Z7723,Z3793,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3868,Z7759,(R u65 Z25 65)⟩,⟨Z1144,Z5040,Z1144,Z1144⟩,⟨Z1936,Z5733,Z1936,Z1936⟩,⟨(R u56 (R u39 Z2797 39) 56),Z6986,(R u56 (R u39 Z2797 39) 56),(R u56 (R u39 Z2797 39) 56)⟩⟩,⟨⟨(R Z268 u8 8),Z4154,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1349,Z5159,Z1349,Z1349⟩,⟨Z2179,Z6114,Z2179,Z2179⟩,⟨(R u124 Z3033 124),Z7238,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z502,Z4466,Z502,Z502⟩,⟨(R u93 Z1489 93),(R (R Z5398 u20 20) u84 84),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2334 45),Z6364,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R Z3314 u120 120),Z7493,(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩,⟨⟨(R u16 Z789 16),Z4916,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5549,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2553 113),Z6540,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3589,Z7643,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4050,Z7789,(R u68 (R u65 Z62 65) 68)⟩,⟨Z1180,(R (R Z5082 u20 20) u84 84),Z1180,Z1180⟩,⟨Z1971,Z5773,Z1971,Z1971⟩,⟨(R u56 Z2852 56),Z7063,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z291,(R (R Z4258 u20 20) u84 84),Z291,Z291⟩,⟨Z1388,(R (R Z5316 u20 20) u84 84),Z1388,Z1388⟩,⟨Z2205,Z6154,Z2205,Z2205⟩,⟨(R u124 Z3096 124),Z7278,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨Z541,Z4534,Z541,Z541⟩,⟨(R u29 Z1505 29),Z5437,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2411 109),Z6408,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3378,Z7522,Z3378,Z3378⟩⟩,⟨⟨Z908,Z4953,Z908,Z908⟩,⟨Z1750,Z5598,Z1750,Z1750⟩,⟨(R u49 Z2591 49),Z6582,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3644,Z7673,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4083,(R Z7839 u64 64),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u56 Z1216 56),Z5105,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z2030,Z5841,Z2030,Z2030⟩,⟨Z2953,Z7113,Z2953,Z2953⟩⟩,⟨⟨(R u72 Z395 72),(R (R Z4293 u20 20) u84 84),(R u72 Z395 72),(R u72 Z395 72)⟩,⟨Z1411,(R (R Z5339 u20 20) u84 84),Z1411,Z1411⟩,⟨(R u44 Z2253 44),Z6210,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨(R Z3180 u64 64),Z7337,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u16 Z571 16),Z4602,(R u16 Z571 16),(R u16 Z571 16)⟩,⟨Z1552,Z5467,Z1552,Z1552⟩,⟨(R u49 Z2494 49),Z6452,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3488,(R Z7545 u64 64),Z3488,Z3488⟩⟩,⟨⟨(R Z986 u84 84),Z4977,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R Z1812 u103 103),Z5633,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R (R Z2677 u84 84) u120 120),Z6654,(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩,⟨Z3730,Z7697,Z3730,Z3730⟩⟩⟩,⟨⟨⟨(R u72 (R u68 Z185 68) 72),Z4118,(R u72 (R u68 Z185 68) 72),(R u72 (R u68 Z185 68) 72)⟩,⟨Z1307,Z5129,Z1307,Z1307⟩,⟨(R u109 Z2110 109),Z6064,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2992,Z7159,Z2992,Z2992⟩⟩,⟨⟨Z475,Z4334,Z475,Z475⟩,⟨(R u124 Z1449 124),(R (R Z5367 u20 20) u84 84),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u109 Z2317 109),Z6256,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3242,(R Z7361 u64 64),Z3242,Z3242⟩⟩,⟨⟨(R u16 Z682 16),Z4691,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u93 Z1592 93),Z5502,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2519 113),Z6488,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3536,Z7593,Z3536,Z3536⟩⟩,⟨⟨Z1114,Z5002,Z1114,Z1114⟩,⟨Z1845,Z5693,Z1845,Z1845⟩,⟨Z2769,Z6704,Z2769,Z2769⟩,⟨Z3800,(R Z7729 u64 64),Z3800,Z3800⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3830,Z7737,(R u1 Z8 1)⟩,⟨Z1128,Z5010,Z1128,Z1128⟩,⟨Z1856,Z5710,Z1856,Z1856⟩,⟨Z2780,Z6947,Z2780,Z2780⟩⟩,⟨⟨(R u65 Z226 65),Z4131,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1322,Z5142,Z1322,Z1322⟩,⟨Z2136,Z6078,Z2136,Z2136⟩,⟨Z3018,(R Z7187 u64 64),Z3018,Z3018⟩⟩,⟨⟨Z488,Z4364,Z488,Z488⟩,⟨(R Z1460 u84 84),(R (R Z5375 u20 20) u84 84),(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u109 Z2322 109),Z6272,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3263,Z7371,Z3263,Z3263⟩⟩,⟨⟨(R Z720 u80 80),Z4732,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u16 Z1623 16),Z5526,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u49 Z2525 49),Z6500,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3547,Z7607,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3877,(R Z7767 u64 64),(R u65 Z30 65)⟩,⟨Z1154,Z5049,Z1154,Z1154⟩,⟨Z1946,Z5742,Z1946,Z1946⟩,⟨(R Z2835 u120 120),Z7003,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R u72 Z277 72),Z4166,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1357,Z5176,Z1357,Z1357⟩,⟨(R Z2185 u108 108),Z6124,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3044,Z7249,Z3044,Z3044⟩⟩,⟨⟨Z508,Z4514,Z508,Z508⟩,⟨(R u93 Z1494 93),(R (R Z5410 u20 20) u84 84),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2356 109),Z6378,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3325,Z7504,Z3325,Z3325⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4939 u20 20) u84 84),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5566,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2558 113),Z6554,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3614,(R Z7651 u64 64),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4060 u20 20) u84 84),Z7803,(R u65 Z67 65)⟩,⟨Z1194,Z5089,Z1194,Z1194⟩,⟨Z1976,Z5782,Z1976,Z1976⟩,⟨(R (R u56 Z2862 56) u64 64),Z7085,(R (R u56 Z2862 56) u64 64),(R (R u56 Z2862 56) u64 64)⟩⟩,⟨⟨(R u72 Z329 72),(R (R Z4272 u20 20) u84 84),(R u72 Z329 72),(R u72 Z329 72)⟩,⟨Z1394,(R (R Z5322 u20 20) u84 84),Z1394,Z1394⟩,⟨(R Z2237 u108 108),Z6180,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u124 (R Z3103 u108 108) 124),Z7311,(R u124 (R Z3103 u108 108) 124),(R u124 (R Z3103 u108 108) 124)⟩⟩,⟨⟨Z554,Z4550,Z554,Z554⟩,⟨(R u29 Z1510 29),Z5444,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨Z2469,Z6420,Z2469,Z2469⟩,⟨Z3427,Z7533,Z3427,Z3427⟩⟩,⟨⟨(R Z933 u84 84),Z4960,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1759,Z5606,Z1759,Z1759⟩,⟨(R u113 Z2612 113),Z6596,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3672,Z7680,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4095,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u72 Z1241 72),Z5113,(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨(R u56 (R u39 Z2038 39) 56),Z5862,(R u56 (R u39 Z2038 39) 56),(R u56 (R u39 Z2038 39) 56)⟩,⟨(R u124 Z2973 124),(R Z7127 u64 64),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4307 u20 20) u84 84),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1419,(R (R Z5345 u20 20) u84 84),Z1419,Z1419⟩,⟨(R (R u44 Z2265 44) u60 60),Z6220,(R (R u44 Z2265 44) u60 60),(R (R u44 Z2265 44) u60 60)⟩,⟨Z3198,Z7344,Z3198,Z3198⟩⟩,⟨⟨(R u44 Z581 44),Z4619,(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u29 Z1557 29),Z5475,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2508 113),Z6462,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3496,(R Z7560 u64 64),Z3496,Z3496⟩⟩,⟨⟨(R u93 Z1076 93),Z4982,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1818,Z5653,Z1818,Z1818⟩,⟨(R u113 Z2720 113),Z6668,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3739,(R Z7704 u64 64),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3852,Z7743,(R u1 Z18 1)⟩,⟨Z1134,Z5016,Z1134,Z1134⟩,⟨(R Z1865 u108 108),Z5716,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R Z2784 u120 120),Z6955,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R u65 Z239 65),Z4138,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1332,Z5148,Z1332,Z1332⟩,⟨Z2145,Z6086,Z2145,Z2145⟩,⟨(R Z3024 u60 60),Z7211,(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨Z495,Z4402,Z495,Z495⟩,⟨(R u29 Z1481 29),(R (R Z5381 u20 20) u84 84),(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨(R u109 Z2326 109),(R Z6292 u64 64),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u124 Z3296 124),Z7383,(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨(R (R u15 (R Z750 u13 13) 15) u47 47),Z4908,(R (R u15 (R Z750 u13 13) 15) u47 47),(R (R u15 (R Z750 u13 13) 15) u47 47)⟩,⟨Z1650,Z5535,Z1650,Z1650⟩,⟨(R u49 Z2530 49),Z6520,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3569,Z7634,Z3569,Z3569⟩⟩⟩,⟨⟨⟨Z35,Z3881,Z7773,Z35⟩,⟨Z1167,(R (R Z5074 u20 20) u84 84),Z1167,Z1167⟩,⟨Z1950,Z5754,Z1950,Z1950⟩,⟨(R Z2839 u103 103),(R Z7026 u64 64),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u72 Z284 72),Z4183,(R u72 Z284 72),(R u72 Z284 72)⟩,⟨Z1362,Z5182,Z1362,Z1362⟩,⟨Z2189,Z6134,Z2189,Z2189⟩,⟨(R u124 Z3082 124),Z7257,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨Z512,Z4519,Z512,Z512⟩,⟨(R u93 Z1498 93),Z5424,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2360 109),Z6386,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3337,Z7510,Z3337,Z3337⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4943 u20 20) u84 84),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1723,Z5575,Z1723,Z1723⟩,⟨(R u49 Z2577 49),Z6564,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3632,Z7656,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4070,Z7810,(R u65 Z71 65)⟩,⟨Z1198,Z5093,Z1198,Z1198⟩,⟨(R u39 Z1987 39),Z5800,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u49 Z2902 49),Z7091,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u72 Z382 72),(R (R Z4278 u20 20) u84 84),(R u72 Z382 72),(R u72 Z382 72)⟩,⟨Z1401,(R (R Z5328 u20 20) u84 84),Z1401,Z1401⟩,⟨Z2241,Z6192,Z2241,Z2241⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7318,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R Z561 u79 79),Z4567,(R Z561 u79 79),(R Z561 u79 79)⟩,⟨(R u93 Z1530 93),Z5457,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R (R Z2484 u80 80) u108 108),Z6432,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,⟨Z3456,Z7537,Z3456,Z3456⟩⟩,⟨⟨(R Z960 u20 20),Z4966,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1763,Z5612,Z1763,Z1763⟩,⟨(R u113 Z2616 113),Z6610,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3680,(R Z7687 u64 64),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4100,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u93 Z1281 93),Z5118,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2067,Z6036,Z2067,Z2067⟩,⟨(R u124 Z2983 124),Z7133,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R u65 Z447 65),Z4314,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R Z1438 u20 20) u60 60),(R (R Z5353 u20 20) u84 84),(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨(R u45 Z2299 45),Z6240,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3208,Z7349,Z3208,Z3208⟩⟩,⟨⟨(R u68 Z599 68),Z4656,(R u68 Z599 68),(R u68 Z599 68)⟩,⟨(R u29 (R u15 Z1567 15) 29),Z5489,(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨(R u113 Z2512 113),Z6474,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3505,Z7572,Z3505,Z3505⟩⟩,⟨⟨(R u93 Z1088 93),Z4989,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u44 Z1823 44),Z5658,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u56 Z2736 56),Z6680,(R u56 Z2736 56),(R u56 Z2736 56)⟩,⟨Z3765,(R Z7711 u64 64),Z3765,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3857,Z7754,(R u65 Z22 65)⟩,⟨Z1140,Z5028,Z1140,Z1140⟩,⟨(R u109 Z1917 109),Z5723,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u56 (R u39 Z2790 39) 56),Z6974,(R u56 (R u39 Z2790 39) 56),(R u56 (R u39 Z2790 39) 56)⟩⟩,⟨⟨Z256,Z4148,Z256,Z256⟩,⟨Z1345,Z5155,Z1345,Z1345⟩,⟨Z2156,(R Z6098 u64 64),Z2156,Z2156⟩,⟨(R u124 Z3030 124),Z7233,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z499,Z4430,Z499,Z499⟩,⟨(R u93 Z1486 93),(R (R Z5388 u20 20) u84 84),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2331 45),Z6356,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u124 Z3303 124),(R Z7396 u64 64),(R u124 Z3303 124),(R u124 Z3303 124)⟩⟩,⟨⟨(R u16 (R u15 Z783 15) 16),Z4912,(R u16 (R u15 Z783 15) 16),(R u16 (R u15 Z783 15) 16)⟩,⟨(R Z1656 u80 80),Z5542,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u113 Z2550 113),Z6534,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3582,Z7639,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3885,Z7783,(R u1 Z43 1)⟩,⟨Z1173,(R (R Z5078 u20 20) u84 84),Z1173,Z1173⟩,⟨Z1966,Z5760,Z1966,Z1966⟩,⟨(R u56 Z2846 56),Z7039,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R u72 Z288 72),Z4188,(R u72 Z288 72),(R u72 Z288 72)⟩,⟨Z1380,(R (R Z5313 u20 20) u84 84),Z1380,Z1380⟩,⟨(R u44 Z2198 44),Z6146,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u124 Z3089 124),Z7267,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z522,Z4530,Z522,Z522⟩,⟨(R u29 Z1502 29),Z5433,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2364 109),(R Z6400 u64 64),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3373,Z7517,Z3373,Z3373⟩⟩,⟨⟨(R Z905 u20 20),(R (R Z4950 u20 20) u84 84),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1736,Z5592,Z1736,Z1736⟩,⟨(R u49 Z2588 49),Z6572,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3639,Z7661,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4079,Z7833,(R u1 Z102 1)⟩,⟨Z1203,Z5100,Z1203,Z1203⟩,⟨(R (R u39 Z1999 39) u47 47),Z5809,(R (R u39 Z1999 39) u47 47),(R (R u39 Z1999 39) u47 47)⟩,⟨(R u113 Z2934 113),Z7108,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u72 Z389 72),(R (R Z4287 u20 20) u84 84),(R u72 Z389 72),(R u72 Z389 72)⟩,⟨Z1408,(R (R Z5334 u20 20) u84 84),Z1408,Z1408⟩,⟨(R u44 Z2247 44),Z6200,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7332,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z565,Z4595,Z565,Z565⟩,⟨(R u93 Z1534 93),Z5463,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2490 49),Z6444,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3465,Z7542,Z3465,Z3465⟩⟩,⟨⟨(R Z983 u84 84),Z4972,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1789,Z5620,Z1789,Z1789⟩,⟨(R (R Z2652 u20 20) u60 60),Z6620,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩,⟨Z3725,Z7692,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u72 (R u68 Z178 68) 72),Z4114,(R u72 (R u68 Z178 68) 72),(R u72 (R u68 Z178 68) 72)⟩,⟨(R u93 Z1293 93),Z5125,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R (R Z2077 u103 103) u120 120),Z6054,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R u124 Z2987 124),Z7146,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z462,Z4327,Z462,Z462⟩,⟨(R u124 Z1443 124),(R (R Z5363 u20 20) u84 84),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u109 Z2314 109),Z6248,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R (R Z3234 u47 47) u64 64),Z7354,(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4672,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1581 93),Z5497,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2516 113),Z6482,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3530,(R Z7587 u64 64),Z3530,Z3530⟩⟩,⟨⟨Z1107,Z4997,Z1107,Z1107⟩,⟨Z1830,Z5670,Z1830,Z1830⟩,⟨(R u56 Z2750 56),Z6692,(R u56 Z2750 56),(R u56 Z2750 56)⟩,⟨Z3794,Z7724,Z3794,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3873,Z7761,(R u65 Z26 65)⟩,⟨Z1145,Z5041,Z1145,Z1145⟩,⟨Z1937,Z5736,Z1937,Z1937⟩,⟨(R u39 Z2807 39),Z6987,(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨(R Z269 u8 8),Z4155,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1353,Z5160,Z1353,Z1353⟩,⟨Z2180,Z6116,Z2180,Z2180⟩,⟨(R u124 Z3034 124),Z7240,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z503,Z4470,Z503,Z503⟩,⟨(R u93 Z1490 93),(R (R Z5401 u20 20) u84 84),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2335 45),Z6366,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3317,Z7497,Z3317,Z3317⟩⟩,⟨⟨(R u16 Z790 16),Z4919,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5550,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2554 113),Z6546,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3591,Z7644,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4051,(R Z7790 u64 64),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1181,(R (R Z5083 u20 20) u84 84),Z1181,Z1181⟩,⟨Z1972,Z5774,Z1972,Z1972⟩,⟨(R u56 Z2853 56),Z7064,(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨Z293,(R (R Z4260 u20 20) u84 84),Z293,Z293⟩,⟨Z1390,(R (R Z5317 u20 20) u84 84),Z1390,Z1390⟩,⟨Z2209,Z6156,Z2209,Z2209⟩,⟨(R u124 (R Z3099 u108 108) 124),Z7279,(R u124 (R Z3099 u108 108) 124),(R u124 (R Z3099 u108 108) 124)⟩⟩,⟨⟨Z542,Z4536,Z542,Z542⟩,⟨(R u29 Z1506 29),Z5438,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2420 109),Z6410,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3413,Z7523,Z3413,Z3413⟩⟩,⟨⟨Z926,Z4954,Z926,Z926⟩,⟨Z1753,Z5599,Z1753,Z1753⟩,⟨(R u113 Z2602 113),Z6584,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3647,Z7674,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4086,Z7844,(R u68 (R u65 Z116 65) 68)⟩,⟨(R (R Z1222 u8 8) u20 20),Z5106,(R (R Z1222 u8 8) u20 20),(R (R Z1222 u8 8) u20 20)⟩,⟨(R u39 Z2031 39),Z5842,(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨Z2965,Z7114,Z2965,Z2965⟩⟩,⟨⟨(R u72 (R u68 Z398 68) 72),(R (R Z4294 u20 20) u84 84),(R u72 (R u68 Z398 68) 72),(R u72 (R u68 Z398 68) 72)⟩,⟨Z1412,(R (R Z5340 u20 20) u84 84),Z1412,Z1412⟩,⟨(R u44 Z2255 44),Z6212,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨(R Z3181 u64 64),Z7338,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u44 (R u16 Z572 16) 44),Z4614,(R u44 (R u16 Z572 16) 44),(R u44 (R u16 Z572 16) 44)⟩,⟨Z1553,Z5468,Z1553,Z1553⟩,⟨(R u49 Z2496 49),Z6454,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3489,Z7553,Z3489,Z3489⟩⟩,⟨⟨Z988,Z4978,Z988,Z988⟩,⟨(R Z1813 u103 103),Z5637,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2708 113),Z6656,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3732,Z7699,Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R (R u68 Z191 68) u84 84),Z4119,(R (R u68 Z191 68) u84 84),(R (R u68 Z191 68) u84 84)⟩,⟨Z1309,Z5133,Z1309,Z1309⟩,⟨(R u109 Z2116 109),Z6066,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2997,(R Z7162 u64 64),Z2997,Z2997⟩⟩,⟨⟨Z478,Z4336,Z478,Z478⟩,⟨Z1451,(R (R Z5368 u20 20) u84 84),Z1451,Z1451⟩,⟨(R u109 Z2318 109),Z6260,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3258,Z7362,Z3258,Z3258⟩⟩,⟨⟨(R Z696 u13 13),Z4692,(R Z696 u13 13),(R Z696 u13 13)⟩,⟨(R u93 Z1594 93),Z5508,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2521 113),(R Z6490 u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3538,(R Z7596 u64 64),Z3538,Z3538⟩⟩,⟨⟨Z1117,Z5003,Z1117,Z1117⟩,⟨(R u68 Z1848 68),Z5696,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2770,(R Z6708 u64 64),Z2770,Z2770⟩,⟨Z3823,(R Z7731 u64 64),Z3823,Z3823⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3843,Z7738,(R u1 Z9 1)⟩,⟨Z1131,Z5011,Z1131,Z1131⟩,⟨(R u68 Z1857 68),Z5711,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R Z2781 u120 120),Z6948,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R u65 Z227 65),Z4132,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1323,Z5143,Z1323,Z1323⟩,⟨(R u44 Z2138 44),Z6080,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R Z3020 u60 60),Z7203,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z489,Z4367,Z489,Z489⟩,⟨(R u29 Z1473 29),(R (R Z5376 u20 20) u84 84),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2323 109),Z6274,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u124 Z3291 124),Z7372,(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨(R Z721 u80 80),(R (R Z4905 u20 20) u84 84),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R Z1628 u64 64),Z5527,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u49 Z2526 49),Z6504,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3563,Z7608,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3878,Z7770,(R u65 Z31 65)⟩,⟨Z1155,Z5050,Z1155,Z1155⟩,⟨Z1947,Z5745,Z1947,Z1947⟩,⟨(R (R Z2836 u103 103) u120 120),Z7004,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z281,Z4168,Z281,Z281⟩,⟨Z1358,Z5177,Z1358,Z1358⟩,⟨(R Z2186 u108 108),Z6128,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3051,Z7251,Z3051,Z3051⟩⟩,⟨⟨Z509,Z4515,Z509,Z509⟩,⟨(R u93 Z1495 93),(R (R Z5411 u20 20) u84 84),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2357 109),Z6380,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3328,Z7506,Z3328,Z3328⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4940 u20 20) u84 84),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5567,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2574,Z6556,Z2574,Z2574⟩,⟨Z3615,Z7652,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4062,Z7804,(R u65 Z68 65)⟩,⟨Z1195,Z5090,Z1195,Z1195⟩,⟨(R u39 Z1981 39),Z5788,(R u39 Z1981 39),(R u39 Z1981 39)⟩,⟨(R (R u56 Z2864 56) u64 64),Z7086,(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩⟩,⟨⟨(R u72 Z332 72),(R (R Z4274 u20 20) u84 84),(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1395,(R (R Z5325 u20 20) u84 84),Z1395,Z1395⟩,⟨(R Z2238 u108 108),Z6184,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u124 (R Z3104 u108 108) 124),Z7312,(R u124 (R Z3104 u108 108) 124),(R u124 (R Z3104 u108 108) 124)⟩⟩,⟨⟨Z558,Z4551,Z558,Z558⟩,⟨(R u93 Z1527 93),Z5449,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2475,Z6426,Z2475,Z2475⟩,⟨Z3430,Z7534,Z3430,Z3430⟩⟩,⟨⟨Z936,Z4961,Z936,Z936⟩,⟨Z1760,Z5608,Z1760,Z1760⟩,⟨(R u113 Z2613 113),(R Z6600 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3675,(R Z7681 u64 64),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4096,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1249 u84 84) u120 120),Z5114,(R (R Z1249 u84 84) u120 120),(R (R Z1249 u84 84) u120 120)⟩,⟨(R u56 Z2042 56),Z5868,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u124 Z2975 124),Z7128,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4308 u20 20) u84 84),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1425,(R (R Z5346 u20 20) u84 84),Z1425,Z1425⟩,⟨(R (R u44 Z2266 44) u60 60),Z6224,(R (R u44 Z2266 44) u60 60),(R (R u44 Z2266 44) u60 60)⟩,⟨Z3205,Z7345,Z3205,Z3205⟩⟩,⟨⟨(R u44 (R u16 Z584 16) 44),Z4620,(R u44 (R u16 Z584 16) 44),(R u44 (R u16 Z584 16) 44)⟩,⟨(R u29 Z1564 29),Z5476,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2509 113),Z6464,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3498,Z7562,Z3498,Z3498⟩⟩,⟨⟨(R u93 Z1077 93),Z4984,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1819,Z5654,Z1819,Z1819⟩,⟨(R u113 Z2726 113),(R Z6672 u64 64),(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3741,Z7706,Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3854,Z7744,(R u65 Z19 65)⟩,⟨Z1136,Z5022,Z1136,Z1136⟩,⟨(R u45 (R u39 Z1873 39) 45),Z5718,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨Z2785,Z6971,Z2785,Z2785⟩⟩,⟨⟨Z244,Z4142,Z244,Z244⟩,⟨Z1335,Z5150,Z1335,Z1335⟩,⟨(R u44 Z2150 44),Z6088,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u124 Z3026 124),Z7222,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z496,Z4414,Z496,Z496⟩,⟨(R u29 (R Z1483 u13 13) 29),(R (R Z5383 u20 20) u84 84),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u109 Z2328 109),Z6350,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u124 Z3297 124),Z7384,(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩,⟨⟨(R u16 (R u15 Z778 15) 16),Z4909,(R u16 (R u15 Z778 15) 16),(R u16 (R u15 Z778 15) 16)⟩,⟨(R Z1653 u80 80),Z5536,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u49 Z2531 49),Z6524,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3572,Z7635,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3882,Z7774,(R u1 Z40 1)⟩,⟨Z1170,(R (R Z5075 u20 20) u84 84),Z1170,Z1170⟩,⟨Z1962,Z5755,Z1962,Z1962⟩,⟨(R u56 Z2841 56),Z7027,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R u72 Z285 72),Z4184,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1368,Z5185,Z1368,Z1368⟩,⟨(R u44 Z2191 44),Z6136,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u124 Z3083 124),Z7259,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R u15 Z513 15),Z4520,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u93 Z1499 93),Z5426,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2361 109),Z6388,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3339,(R Z7511 u64 64),Z3339,Z3339⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4945 u20 20) u84 84),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1733,Z5576,Z1733,Z1733⟩,⟨(R u49 Z2578 49),(R Z6566 u64 64),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3633,Z7657,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4074,(R Z7811 u64 64),(R u1 Z99 1)⟩,⟨Z1199,Z5095,Z1199,Z1199⟩,⟨(R u39 Z1993 39),Z5801,(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨(R u49 Z2907 49),Z7092,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R u72 Z383 72),(R (R Z4280 u20 20) u84 84),(R u72 Z383 72),(R u72 Z383 72)⟩,⟨Z1405,(R (R Z5329 u20 20) u84 84),Z1405,Z1405⟩,⟨(R u44 Z2243 44),Z6194,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7319 u64 64),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z562,Z4568,Z562,Z562⟩,⟨(R u93 Z1531 93),Z5458,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R Z2485 u80 80),Z6434,(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3458,(R Z7538 u64 64),Z3458,Z3458⟩⟩,⟨⟨Z962,Z4967,Z962,Z962⟩,⟨Z1765,Z5615,Z1765,Z1765⟩,⟨(R u113 Z2617 113),Z6612,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3682,Z7688,Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u72 (R u68 Z172 68) 72),Z4102,(R u72 (R u68 Z172 68) 72),(R u72 (R u68 Z172 68) 72)⟩,⟨(R u93 Z1286 93),Z5120,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u72 Z2069 72),Z6046,(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨(R u124 Z2984 124),Z7137,(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨Z455,Z4316,Z455,Z455⟩,⟨(R (R Z1439 u20 20) u60 60),(R (R Z5354 u20 20) u84 84),(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨(R u45 Z2306 45),Z6242,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3209,Z7351,Z3209,Z3209⟩⟩,⟨⟨(R u68 Z605 68),Z4667,(R u68 Z605 68),(R u68 Z605 68)⟩,⟨(R u29 Z1568 29),Z5492,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2513 113),Z6476,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3506,Z7573,Z3506,Z3506⟩⟩,⟨⟨Z1091,Z4990,Z1091,Z1091⟩,⟨Z1824,Z5663,Z1824,Z1824⟩,⟨Z2742,Z6682,Z2742,Z2742⟩,⟨Z3767,Z7718,Z3767,Z3767⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3861,Z7755,(R u65 Z23 65)⟩,⟨Z1142,Z5036,Z1142,Z1142⟩,⟨(R Z1920 u103 103),Z5724,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u56 (R u39 Z2795 39) 56),Z6976,(R u56 (R u39 Z2795 39) 56),(R u56 (R u39 Z2795 39) 56)⟩⟩,⟨⟨Z265,Z4150,Z265,Z265⟩,⟨Z1347,Z5156,Z1347,Z1347⟩,⟨Z2170,(R Z6100 u64 64),Z2170,Z2170⟩,⟨(R u124 Z3031 124),Z7234,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z500,Z4450,Z500,Z500⟩,⟨(R u93 Z1487 93),(R (R Z5389 u20 20) u84 84),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2332 45),Z6360,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3306,Z7489,Z3306,Z3306⟩⟩,⟨⟨(R u16 (R u15 Z784 15) 16),Z4914,(R u16 (R u15 Z784 15) 16),(R u16 (R u15 Z784 15) 16)⟩,⟨(R Z1657 u80 80),Z5544,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u113 Z2551 113),Z6536,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3585,Z7641,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3886,(R Z7786 u64 64),(R u1 Z44 1)⟩,⟨Z1175,(R (R Z5079 u20 20) u84 84),Z1175,Z1175⟩,⟨Z1967,Z5768,Z1967,Z1967⟩,⟨(R u56 Z2847 56),Z7048,(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨(R u72 Z289 72),(R (R Z4254 u20 20) u84 84),(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1383,(R (R Z5314 u20 20) u84 84),Z1383,Z1383⟩,⟨(R u44 Z2199 44),Z6148,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨(R u124 Z3091 124),Z7268,(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨(R u15 Z531 15),Z4531,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u29 Z1503 29),Z5434,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2365 109),Z6402,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3375,Z7518,Z3375,Z3375⟩⟩,⟨⟨(R Z906 u20 20),(R (R Z4951 u20 20) u84 84),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1737,Z5593,Z1737,Z1737⟩,⟨(R u49 Z2589 49),Z6578,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3641,Z7662,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4080,Z7835,(R u1 Z103 1)⟩,⟨(R u56 Z1205 56),Z5101,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R (R u39 Z2001 39) u47 47),Z5810,(R (R u39 Z2001 39) u47 47),(R (R u39 Z2001 39) u47 47)⟩,⟨Z2942,Z7109,Z2942,Z2942⟩⟩,⟨⟨(R u72 (R u68 Z391 68) 72),(R (R Z4288 u20 20) u84 84),(R u72 (R u68 Z391 68) 72),(R u72 (R u68 Z391 68) 72)⟩,⟨Z1409,(R (R Z5335 u20 20) u84 84),Z1409,Z1409⟩,⟨(R u44 Z2249 44),Z6202,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3158,Z7334,Z3158,Z3158⟩⟩,⟨⟨Z568,Z4596,Z568,Z568⟩,⟨(R u93 Z1535 93),Z5464,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2492 49),(R Z6448 u64 64),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3467,Z7543,Z3467,Z3467⟩⟩,⟨⟨(R Z984 u84 84),Z4973,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1800,Z5623,Z1800,Z1800⟩,⟨(R u124 Z2662 124),Z6624,(R u124 Z2662 124),(R u124 Z2662 124)⟩,⟨Z3726,Z7693,Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u72 (R u68 Z180 68) 72),Z4115,(R u72 (R u68 Z180 68) 72),(R u72 (R u68 Z180 68) 72)⟩,⟨(R u93 Z1299 93),Z5126,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2083,Z6056,Z2083,Z2083⟩,⟨(R u124 Z2988 124),Z7148,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z471,Z4328,Z471,Z471⟩,⟨Z1445,(R (R Z5364 u20 20) u84 84),Z1445,Z1445⟩,⟨(R u109 Z2315 109),Z6252,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R (R Z3235 u47 47) u64 64),Z7356,(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4676,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1583 93),Z5498,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2517 113),Z6484,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3531,Z7588,Z3531,Z3531⟩⟩,⟨⟨Z1108,Z5000,Z1108,Z1108⟩,⟨(R u44 Z1832 44),Z5671,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨Z2754,Z6696,Z2754,Z2754⟩,⟨Z3797,Z7725,Z3797,Z3797⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3874,(R Z7762 u64 64),(R u65 Z27 65)⟩,⟨Z1146,Z5042,Z1146,Z1146⟩,⟨Z1940,Z5737,Z1940,Z1940⟩,⟨Z2828,(R Z6991 u64 64),Z2828,Z2828⟩⟩,⟨⟨(R Z270 u8 8),Z4156,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1354,Z5163,Z1354,Z1354⟩,⟨Z2182,Z6118,Z2182,Z2182⟩,⟨(R u124 Z3035 124),Z7242,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z504,Z4474,Z504,Z504⟩,⟨(R u93 Z1491 93),(R (R Z5402 u20 20) u84 84),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2337 45),Z6368,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3318,Z7501,Z3318,Z3318⟩⟩,⟨⟨(R u16 Z793 16),Z4920,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5552,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2555 113),Z6548,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3594,Z7646,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4052,Z7792,(R u68 (R u65 Z64 65) 68)⟩,⟨Z1187,(R (R Z5086 u20 20) u84 84),Z1187,Z1187⟩,⟨Z1973,Z5777,Z1973,Z1973⟩,⟨(R u56 Z2856 56),Z7082,(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨Z298,(R (R Z4262 u20 20) u84 84),Z298,Z298⟩,⟨Z1391,(R (R Z5318 u20 20) u84 84),Z1391,Z1391⟩,⟨Z2233,Z6164,Z2233,Z2233⟩,⟨(R u124 Z3100 124),Z7284,(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨Z546,Z4546,Z546,Z546⟩,⟨(R u29 Z1507 29),Z5441,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2435,Z6412,Z2435,Z2435⟩,⟨Z3417,Z7527,Z3417,Z3417⟩⟩,⟨⟨Z927,Z4955,Z927,Z927⟩,⟨Z1754,Z5601,Z1754,Z1754⟩,⟨(R u113 Z2603 113),Z6586,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3649,(R Z7677 u64 64),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4087,(R Z7845 u64 64),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1229,Z5108,Z1229,Z1229⟩,⟨(R u39 Z2032 39),Z5845,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R Z2969 u60 60),Z7118,(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨(R (R u72 Z403 72) u80 80),(R (R Z4295 u20 20) u84 84),(R (R u72 Z403 72) u80 80),(R (R u72 Z403 72) u80 80)⟩,⟨Z1413,(R (R Z5341 u20 20) u84 84),Z1413,Z1413⟩,⟨(R u44 Z2257 44),Z6214,(R u44 Z2257 44),(R u44 Z2257 44)⟩,⟨(R Z3182 u64 64),Z7339,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u44 Z575 44),Z4615,(R u44 Z575 44),(R u44 Z575 44)⟩,⟨(R u29 Z1554 29),Z5471,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2505 49),Z6456,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3491,Z7557,Z3491,Z3491⟩⟩,⟨⟨Z1042,Z4979,Z1042,Z1042⟩,⟨(R Z1814 u103 103),Z5641,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2713 113),Z6658,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3733,Z7700,Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z194,(R (R Z4126 u20 20) u84 84),Z194,Z194⟩,⟨Z1311,Z5138,Z1311,Z1311⟩,⟨(R u109 Z2121 109),Z6068,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2999,Z7163,Z2999,Z2999⟩⟩,⟨⟨Z481,Z4350,Z481,Z481⟩,⟨(R u124 Z1452 124),(R (R Z5371 u20 20) u84 84),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u109 Z2319 109),Z6262,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3259,Z7364,Z3259,Z3259⟩⟩,⟨⟨Z714,Z4702,Z714,Z714⟩,⟨(R Z1604 u79 79),Z5511,(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨Z2522,(R Z6492 u64 64),Z2522,Z2522⟩,⟨Z3540,Z7597,Z3540,Z3540⟩⟩,⟨⟨Z1119,Z5005,Z1119,Z1119⟩,⟨Z1850,Z5700,Z1850,Z1850⟩,⟨Z2777,(R Z6712 u64 64),Z2777,Z2777⟩,⟨Z3826,Z7733,Z3826,Z3826⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32616 ok32616)
