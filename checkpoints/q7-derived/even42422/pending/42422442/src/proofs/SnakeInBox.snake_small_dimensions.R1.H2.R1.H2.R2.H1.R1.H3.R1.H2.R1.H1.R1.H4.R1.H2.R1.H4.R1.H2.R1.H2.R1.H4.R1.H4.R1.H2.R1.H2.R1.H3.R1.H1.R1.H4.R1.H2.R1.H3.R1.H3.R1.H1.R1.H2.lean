import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1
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
private def s19436 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 900805692616146972) (lf 57349) (lf 57349)) (node (lf 12953559213) (lf 963882482523619404) (lf 12953559213) (lf 12953559213)) (node (lf 15638257833) (lf 17181802604) (lf 15638257833) (lf 15638257833)) (lf 3473791)) (node (node (lf 118209782145159) (lf 7822239229252087496734) (lf 118209782145159) (lf 118209782145159)) (node (lf 963880284776317062) (lf 8265060184905422045248) (lf 963880284776317062) (lf 963880284776317062)) (lf 141303419347177) (lf 107214464712748)) (node (node (lf 127005875364007) (lf 9371864816135868874792) (lf 127005875364007) (lf 127005875364007)) (node (lf 1761367) (lf 1080981572540874836) (lf 1761367) (lf 1761367)) (lf 2089211) (lf 963877535526600768)) (node (node (lf 26941189365801) (lf 1135039059036438572) (lf 26941189365801) (lf 26941189365801)) (node (lf 1925349) (lf 137999716352036) (lf 1925349) (lf 1925349)) (lf 3457325) (lf 1144052852273938499))) (node (node (node (lf 7158066364012550996100) (lf 9298122869240100470812) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 4228243487) (lf 131955758104662) (lf 4228243487) (lf 4228243487)) (node (lf 16040943787) (lf 140748494602276) (lf 16040943787) (lf 16040943787)) (lf 131952335355932)) (node (node (lf 1302559) (lf 1080973872335487006) (lf 1302559) (lf 1302559)) (node (lf 1053954476615417994) (lf 1080987068756918336) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 16443662549) (lf 1144008871808360492)) (node (node (lf 7046766629) (lf 7527055302971760164908) (lf 7046766629) (lf 7046766629)) (node (lf 712789) (lf 9372081019704308629600) (lf 712789) (lf 712789)) (lf 1720444884832141374) (lf 131954817695779)) (node (node (lf 134702322458773) (lf 1080969475362652206) (lf 134702322458773) (lf 134702322458773)) (node (lf 7852597349) (lf 1130537658029604902) (lf 7852597349) (lf 7852597349)) (lf 3227973) (lf 7895963154052764991516))) (node (node (node (lf 1006739467) (lf 9371702681051725103134) (lf 1006739467) (lf 1006739467)) (node (lf 17248559293) (lf 9371810780636921724982) (lf 17248559293) (lf 17248559293)) (lf 139104127590605) (lf 878301993499017246)) (node (node (lf 303139) (lf 9298122870339612098590) (lf 303139) (lf 303139)) (node (lf 16174915785) (lf 9371909869724328706120) (lf 16174915785) (lf 16174915785)) (lf 69826975260727) (lf 105565197197376)) (node (node (lf 1417261) (lf 8264961094718503436332) (lf 1417261) (lf 1417261)) (node (lf 1827019) (lf 13154607172) (lf 1827019) (lf 1827019)) (lf 17249050865) (lf 16107724878)) (node (node (lf 9076653868811560468630) (lf 9298113871936450363438) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16443547813) (lf 13153894412) (lf 16443547813) (lf 16443547813)) (lf 3539291) (lf 6715398554930970476572))) (node (node (node (lf 99516339626117) (lf 7822203200455068467230) (lf 99516339626117) (lf 99516339626117)) (node (lf 125908377247941) (lf 1080980471015964726) (lf 125908377247941) (lf 125908377247941)) (lf 140203907735783) (lf 98967322124328)) (node (node (lf 125905424130181) (lf 7896026211044618059816) (lf 125905424130181) (lf 125905424130181)) (node (lf 16309182611) (lf 9298167931624653324364) (lf 16309182611) (lf 16309182611)) (lf 140204310323383) (lf 864791188308672547)) (node (node (lf 129754989961380) (lf 9371864818334892130348) (lf 129754989961380) (lf 129754989961380)) (node (lf 16980353181) (lf 10401988620) (lf 16980353181) (lf 16980353181)) (lf 3391773) (lf 1135024762163740739)) (node (node (lf 1564827) (lf 1144014372990861366) (lf 1564827) (lf 1564827)) (node (lf 15638257831) (lf 130853024677926) (lf 15638257831) (lf 15638257831)) (lf 3178869) (lf 1144013271868620828)))) (node (node (node (node (lf 1138821) (lf 7896125283639350624284) (lf 1138821) (lf 1138821)) (node (lf 16980091061) (lf 1144026467618766924) (lf 16980091061) (lf 16980091061)) (node (lf 15638241449) (lf 130851950936078) (lf 15638241449) (lf 15638241449)) (lf 756694358065217564)) (node (node (lf 963870385950048390) (lf 7527136360068471586846) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1646665) (lf 963875879145553984) (lf 1646665) (lf 1646665)) (lf 1153054011731837160) (lf 918828892922937388)) (node (node (lf 8486285992611741450374) (lf 1144006672785195048) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 135804116164807) (lf 9298167936022699835476) (lf 135804116164807) (lf 135804116164807)) (lf 1711436586065756268) (lf 131954280783936)) (node (node (lf 1369121227842879528) (lf 1008905284255219758) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 1925351) (lf 747687708499165220) (lf 1925351) (lf 1925351)) (lf 3244337) (lf 810734804814512156))) (node (node (node (lf 4630814725) (lf 9371954881531346681884) (lf 4630814725) (lf 4630814725)) (node (lf 12953575599) (lf 1135030263480287328) (lf 12953575599) (lf 12953575599)) (node (lf 68726792429645) (lf 140753461166128) (lf 68726792429645) (lf 68726792429645)) (lf 1135014318951071772)) (node (node (lf 14966579351) (lf 1080976071358775326) (lf 14966579351) (lf 14966579351)) (node (lf 1495237412451287052) (lf 1144046259633373248) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 16980549861) (lf 878301994572759086)) (node (node (lf 127554691580068) (lf 9371729710346070769708) (lf 127554691580068) (lf 127554691580068)) (node (lf 6510256201) (lf 1269774) (lf 6510256201) (lf 6510256201)) (lf 9445881521099734106334) (lf 1144024269602144328)) (node (node (lf 1098977826827436180) (lf 7822320302841473335342) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 7315693605) (lf 1130533261996294212) (lf 7315693605) (lf 7315693605)) (lf 3293511) (lf 6420241642551826022428))) (node (node (node (lf 42334217805837) (lf 7084324430306089467934) (lf 42334217805837) (lf 42334217805837)) (node (lf 614467) (lf 9371846809433940754486) (lf 614467) (lf 614467)) (lf 9298240007368016167084) (lf 954849988058832926)) (node (node (lf 1368227) (lf 1135039058096914462) (lf 1368227) (lf 1368227)) (node (lf 1974477) (lf 1144046260170244168) (lf 1974477) (lf 1974477)) (lf 17114783987) (lf 116561320247380)) (node (node (lf 59926403915789) (lf 7896071249239915102252) (lf 59926403915789) (lf 59926403915789)) (node (lf 2056403) (lf 15570526312) (lf 2056403) (lf 2056403)) (lf 17248952545) (lf 963886881576763476)) (node (node (lf 532521) (lf 1080987067548958766) (lf 532521) (lf 532521)) (node (lf 7449944167) (lf 2097164) (lf 7449944167) (lf 7449944167)) (lf 3490145) (lf 7895990175650529263644))) (node (node (node (lf 810733704834072708) (lf 819754098831573022) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 7822338331541218279556) (lf 9371909859828724056118) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 140203773452463) (lf 92369916117032)) (node (node (lf 8412490009117514285188) (lf 8265006128515753967656) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 7852433477) (lf 9372081008709192351820) (lf 7852433477) (lf 7852433477)) (lf 16577896681) (lf 1008906378532118582)) (node (node (lf 61026184060943) (lf 1135001672419491884) (lf 61026184060943) (lf 61026184060943)) (node (lf 14967038111) (lf 16844718092) (lf 14967038111) (lf 14967038111)) (lf 3359007) (lf 131956428505155)) (node (node (lf 2056371) (lf 1008911881727639616) (lf 2056371) (lf 2056371)) (node (lf 16577781959) (lf 15570108464) (lf 16577781959) (lf 16577781959)) (lf 3449251) (lf 1080963976596471836)))) (node (node (node (node (lf 1138823) (lf 1008892084881047580) (lf 1138823) (lf 1138823)) (node (lf 1564735) (lf 16107601998) (lf 1564735) (lf 1564735)) (node (lf 15638012073) (lf 91269532647462) (lf 15638012073) (lf 15638012073)) (lf 900809546141335580)) (node (node (lf 1286299) (lf 8265006123018195828766) (lf 1286299) (lf 1286299)) (node (lf 7047028805) (lf 1144019866924728384) (lf 7047028805) (lf 7047028805)) (lf 16443662547) (lf 1008900880973791267)) (node (node (lf 26940786663461) (lf 8265105207707556298792) (lf 26940786663461) (lf 26940786663461)) (node (lf 1108007568553951430) (lf 9372081013107238862932) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 141304224719085) (lf 1144019866924638272)) (node (node (lf 12148170899) (lf 7822239238048180518958) (lf 12148170899) (lf 12148170899)) (node (lf 1990891) (lf 1130531060825522212) (lf 1990891) (lf 1990891)) (lf 3522875) (lf 7822131141761518780444))) (node (node (node (lf 1105927) (lf 6346436652957855711262) (lf 1105927) (lf 1105927)) (node (lf 12819292319) (lf 1144052855897833596) (lf 12819292319) (lf 12819292319)) (node (lf 132507057873069) (lf 1153049061244076102) (lf 132507057873069) (lf 132507057873069)) (lf 756694358199435294)) (node (node (lf 15100797085) (lf 131951999172638) (lf 15100797085) (lf 15100797085)) (node (lf 13758980293) (lf 1008916274136858696) (lf 13758980293) (lf 13758980293)) (lf 16443547829) (lf 1008913530592428078)) (node (node (lf 15570641060) (lf 918833291573428268) (lf 15570641060) (lf 15570641060)) (node (lf 614427) (lf 1269910) (lf 614427) (lf 614427)) (lf 9408965512754617893054) (lf 1135019267223158860)) (node (node (lf 7986405415) (lf 9298059828740921819182) (lf 7986405415) (lf 7986405415)) (node (lf 15906709733) (lf 1130533262130511942) (lf 15906709733) (lf 15906709733)) (lf 3359055) (lf 774704903049543708))) (node (node (node (lf 10134659219) (lf 8264916051025648255006) (lf 10134659219) (lf 10134659219)) (node (lf 1663171) (lf 8265060179407863906358) (lf 1663171) (lf 1663171)) (lf 9298240007367613317292) (lf 131951999082526)) (node (node (lf 88255274378863047984037892) (lf 8264916056523206393896) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 131956429390024) (lf 1135019264605536332) (lf 131956429390024) (lf 131956429390024)) (lf 17114783959) (lf 123157382692931)) (node (node (lf 90673421238057828838834188) (lf 9371810775139363586092) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 9224371956932425629850) (lf 15973179502) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3187075) (lf 131955624009812)) (node (node (lf 94905178124558540946620442) (lf 1144046258425413678) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 7449927751) (lf 2097300) (lf 7449927751) (lf 7449927751)) (lf 3260771) (lf 9371729701549977747484))) (node (node (node (lf 7822230220957683957892) (lf 954862087652933662) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1630279) (lf 1135039059707527222) (lf 1630279) (lf 1630279)) (lf 1144046262788341934) (lf 1008913530189774888)) (node (node (lf 88859811084653856798556166) (lf 7896107275837910876200) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 121510330671253) (lf 1135023662652096590) (lf 121510330671253) (lf 121510330671253)) (lf 140753999134952) (lf 1135007172595253302)) (node (node (lf 91277957943849737030778894) (lf 9371900847131911159852) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 2883681) (lf 137999715434510) (lf 2883681) (lf 2883681)) (lf 3522847) (lf 1144037459110920259)) (node (node (lf 9224227824150015983770) (lf 918844287226576968) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1908841) (lf 127556503011396) (lf 1908841) (lf 1908841)) (lf 3391869) (lf 7527136358968959959068)))) (node (node (node (node (lf 1204363) (lf 7896161312436369653788) (lf 1204363) (lf 1204363)) (node (lf 8523358271) (lf 1008922876843917396) (lf 8523358271) (lf 8523358271)) (node (lf 16040960235) (lf 130851950936112) (lf 16040960235) (lf 16040960235)) (lf 954870333855924252)) (node (node (lf 1286173) (lf 7527172388865490616350) (lf 1286173) (lf 1286173)) (node (lf 127556839325892) (lf 8265105220901695832128) (lf 127556839325892) (lf 127556839325892)) (lf 68727329300565) (lf 131952939393068)) (node (node (lf 57727649128487) (lf 9298167911833444024360) (lf 57727649128487) (lf 57727649128487)) (node (lf 1108007568553853078) (lf 1144046261109768278) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 9445872513899808129212) (lf 954873085252239432)) (node (node (lf 16308920467) (lf 9371765740242601426990) (lf 16308920467) (lf 16308920467)) (node (lf 1990819) (lf 137999849750566) (lf 1990819) (lf 1990819)) (lf 3506497) (lf 9297870667660967264284))) (node (node (node (lf 11208417415) (lf 7822176178857304195102) (lf 11208417415) (lf 11208417415)) (node (lf 17114325151) (lf 7896071254737473241142) (lf 17114325151) (lf 17114325151)) (lf 132507057823917) (lf 98966986539038)) (node (node (lf 1843357) (lf 1080980469405351966) (lf 1843357) (lf 1843357)) (node (lf 1504262753983479878) (lf 1080980472223924296) (lf 1504262753983479878) (lf 1504262753983479878)) (lf 139104664330421) (lf 1135002771931029550)) (node (node (lf 15772000427) (lf 131953476337708) (lf 15772000427) (lf 15772000427)) (node (lf 1810635) (lf 11141341222) (lf 1810635) (lf 1810635)) (lf 17249067249) (lf 1144026468625399884)) (node (node (lf 1107989974220161190) (lf 1008901980485697582) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 16443613413) (lf 1130534364192292972) (lf 16443613413) (lf 16443613413)) (lf 3359067) (lf 1080958479038251036))) (node (node (node (lf 7748434236364146507923) (lf 6715398556030482104350) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 97926681079912863791333380) (lf 1008906378532208694) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 69826438291503) (lf 1144001175226966046)) (node (node (lf 95119098552453) (lf 819754099502661672) (lf 95119098552453) (lf 95119098552453)) (node (lf 14430150867) (lf 8265105227498765598796) (lf 14430150867) (lf 14430150867)) (lf 16577650871) (lf 138550546030716)) (node (node (lf 1062952877763674276) (lf 918828887218683948) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 16980353237) (lf 16510050422) (lf 16980353237) (lf 16980353237)) (lf 3547567) (lf 1008923970718318659)) (node (node (lf 1548443) (lf 918834391621926966) (lf 1548443) (lf 1548443)) (node (lf 6912794663) (lf 127554355527716) (lf 6912794663) (lf 6912794663)) (lf 3244397) (lf 954862087518715932))) (node (node (node (lf 118209782145171) (lf 1135006072748081182) (lf 118209782145171) (lf 118209782145171)) (node (lf 98531217785703672605851654) (lf 1080973874617188416) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 16175194349) (lf 1144021519011135528)) (node (node (lf 127005338443943) (lf 918826688195428392) (lf 127005338443943) (lf 127005338443943)) (node (lf 1098999269653364884) (lf 1144037459110920270) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 17181868264) (lf 1144021519950659638)) (node (node (lf 130853629149350) (lf 9371909854331165917228) (lf 130853629149350) (lf 130853629149350)) (node (lf 2105569) (lf 130852286480398) (lf 2105569) (lf 2105569)) (lf 3260709) (lf 139654084190334)) (node (node (lf 4094009373) (lf 1135017069340753992) (lf 4094009373) (lf 4094009373)) (node (lf 1621353597059530792) (lf 17181491270) (lf 1621353597059530792) (lf 1621353597059530792)) (lf 3539325) (lf 8265006121918684200988))))) (node (node (node (node (node (lf 155653) (lf 8265042150715703230492) (lf 155653) (lf 155653)) (node (lf 16980123837) (lf 1008918478797406284) (lf 16980123837) (lf 16980123837)) (node (lf 16175145189) (lf 17181868148) (lf 16175145189) (lf 16175145189)) (lf 3506559)) (node (node (lf 819742003734659206) (lf 7896026205547059920926) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1035937878814244998) (lf 1080976073640476736) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 16175177961) (lf 819749701120606252)) (node (node (lf 127005875298439) (lf 1008898681950814248) (lf 127005875298439) (lf 127005875298439)) (node (lf 7986667591) (lf 9298122900026426048596) (lf 7986667591) (lf 7986667591)) (lf 2056435) (lf 1008911876090257472)) (node (node (lf 35737416622125) (lf 1144046258291195948) (lf 35737416622125) (lf 35737416622125)) (node (lf 1990885) (lf 138005219278966) (lf 1990885) (lf 1990885)) (lf 3359023) (lf 1144052856904466556))) (node (node (node (lf 1089541) (lf 9371909845535072895004) (lf 1089541) (lf 1089541)) (node (lf 8523341871) (lf 1135024765922148438) (lf 8523341871) (lf 8523341871)) (node (lf 9224444023324234301610) (lf 140748628820006) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 131951864864796)) (node (node (lf 157234323775514) (lf 9298059819944828796958) (lf 157234323775514) (lf 157234323775514)) (node (lf 1679437) (lf 9298167925027583557696) (lf 1679437) (lf 1679437)) (lf 16443662517) (lf 1144021519279570988)) (node (node (lf 7046832169) (lf 7895990184446622285868) (lf 7046832169) (lf 7046832169)) (node (lf 6510272585) (lf 1144052859924365436) (lf 6510272585) (lf 6510272585)) (lf 1720444884832075838) (lf 131954817695811)) (node (node (lf 846776247694688404) (lf 9298023799943902789678) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 7047258181) (lf 138004279394352) (lf 7047258181) (lf 7047258181)) (lf 3293509) (lf 8264898035527627112476))) (node (node (node (lf 111062084173963) (lf 6420241643651337650206) (lf 111062084173963) (lf 111062084173963)) (node (lf 140750441922748) (lf 7896107283534492270646) (lf 140750441922748) (lf 140750441922748)) (lf 139104127590573) (lf 864777994370547742)) (node (node (lf 319523) (lf 9371909846634584522782) (lf 319523) (lf 319523)) (node (lf 1679561) (lf 1080987069293789256) (lf 1679561) (lf 1679561)) (lf 69826975162423) (lf 109963243708488)) (node (node (lf 26941055082509) (lf 1080963977670213676) (lf 26941055082509) (lf 26941055082509)) (node (lf 2056415) (lf 16845930564) (lf 2056415) (lf 2056415)) (lf 17249050849) (lf 138546787237955)) (node (node (lf 4362526761) (lf 9371900848231422787630) (lf 4362526761) (lf 4362526761)) (node (lf 15369543845) (lf 13288128524) (lf 15369543845) (lf 15369543845)) (lf 3318163) (lf 7084333436405832597532))) (node (node (node (lf 117108525670533) (lf 7895990176750040891422) (lf 117108525670533) (lf 117108525670533)) (node (lf 117111747289221) (lf 9371900852629469298742) (lf 117111747289221) (lf 117111747289221)) (lf 132507192058031) (lf 819747502097350696)) (node (node (lf 125906229502117) (lf 8264961092519480180776) (lf 125906229502117) (lf 125906229502117)) (node (lf 8929188018558074372242) (lf 9371954907919625748556) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 140204310192311) (lf 864791194952532022)) (node (node (lf 1433647) (lf 963864884029276204) (lf 1433647) (lf 1433647)) (node (lf 15101321431) (lf 90170355646476) (lf 15101321431) (lf 15101321431)) (lf 3473693) (lf 1135024766928781398)) (node (node (lf 2056383) (lf 900825490670551104) (lf 2056383) (lf 2056383)) (node (lf 16577847527) (lf 17181229094) (lf 16577847527) (lf 16577847527)) (lf 3277173) (lf 7527091322972686172188)))) (node (node (node (node (lf 1204357) (lf 1080976071224557596) (lf 1204357) (lf 1204357)) (node (lf 12684992669) (lf 116560312827982) (lf 12684992669) (lf 12684992669)) (node (lf 16175145161) (lf 140748628738062) (lf 16175145161) (lf 16175145161)) (lf 98966986522652)) (node (node (lf 963870386419851398) (lf 864777995108745246) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 4899528773) (lf 1008911876090347584) (lf 4899528773) (lf 4899528773)) (lf 7986913395) (lf 918841537910636588)) (node (node (lf 8486322021408760414342) (lf 7896161319033439420456) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 135804653068487) (lf 9371954912317672259668) (lf 135804653068487) (lf 135804653068487)) (lf 1711436586065756220) (lf 131954483134528)) (node (node (lf 1369129474381414440) (lf 131953476354094) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 1990887) (lf 137999715532836) (lf 1990887) (lf 1990887)) (lf 3162419) (lf 7084261378811794538524))) (node (node (node (lf 11074183301) (lf 1135039057962696732) (lf 11074183301) (lf 11074183301)) (node (lf 12953575583) (lf 1144037462735044704) (lf 12953575583) (lf 12953575583)) (node (lf 68726792233005) (lf 1153030369411907652) (lf 68726792233005) (lf 68726792233005)) (lf 1144003926019784732)) (node (node (lf 999903581552459926) (lf 9371864810638310735902) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1495254455082893324) (lf 9372081002112122585152) (lf 1495254455082893324) (lf 1495254455082893324)) (lf 16980549845) (lf 900827139535339566)) (node (node (lf 127554691580068) (lf 819754099771097132) (lf 127554691580068) (lf 127554691580068)) (node (lf 794709) (lf 2056206) (lf 794709) (lf 794709)) (lf 9445881521099734106302) (lf 1008918477656555596)) (node (node (lf 1098981675319459988) (lf 7896107279136445759534) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 7852564549) (lf 1130534361507938372) (lf 7852564549) (lf 7852564549)) (lf 3391821) (lf 6715389547731715719196))) (node (node (node (lf 9887797121270128132100) (lf 774706002561171486) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 680003) (lf 918834384776822838) (lf 680003) (lf 680003)) (lf 8855504637150434525356) (lf 963857187447791646)) (node (node (lf 1400995) (lf 1144046257351671838) (lf 1400995) (lf 1400995)) (node (lf 1843401) (lf 9372081006510169096264) (lf 1843401) (lf 1843401)) (lf 16577880279) (lf 117659824472099)) (node (node (lf 90671650296583557193433100) (lf 8265006130714777223212) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1728667) (lf 16846225512) (lf 1728667) (lf 1728667)) (lf 17248952513) (lf 1008922871206674499)) (node (node (lf 516157) (lf 9298167915131978907694) (lf 516157) (lf 516157)) (node (lf 7047274567) (lf 15570108430) (lf 7047274567) (lf 7047274567)) (lf 3514795) (lf 8264925057125391384604))) (node (node (node (lf 954848892909928580) (lf 864790095105359902) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 8412634141899923931268) (lf 1080987068085829686) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 1144046262788374758) (lf 954870334661230632)) (node (node (lf 8412526037914533249156) (lf 1080969474959999016) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 134704470319301) (lf 963886874261880910) (lf 134704470319301) (lf 134704470319301)) (lf 17249001705) (lf 1008913531129298998)) (node (node (lf 61026049777679) (lf 1144008871808450604) (lf 61026049777679) (lf 61026049777679)) (node (lf 17114587295) (lf 129752774836236) (lf 17114587295) (lf 17114587295)) (lf 3408159) (lf 131956429316192)) (node (node (lf 1400987) (lf 131954281709632) (lf 1400987) (lf 1400987)) (node (lf 16577781927) (lf 15972810800) (lf 16577781927) (lf 16577781927)) (lf 3187075) (lf 9297978754052024352796)))) (node (node (node (node (lf 1204359) (lf 131951864954908) (lf 1204359) (lf 1204359)) (node (lf 4362592311) (lf 138550545711182) (lf 4362592311) (lf 4362592311)) (node (lf 8855486620552901755048) (lf 10067542064) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 900805692213452828)) (node (node (lf 1302683) (lf 1080969474288910366) (lf 1302683) (lf 1302683)) (node (lf 13490512069) (lf 7896161332227578953792) (lf 13490512069) (lf 13490512069)) (lf 9224480056519836713138) (lf 1008900885470511148)) (node (node (lf 2751782949) (lf 1080981569588084776) (lf 2751782949) (lf 2751782949)) (node (lf 999917328870719638) (lf 1080987070233313366) (lf 999917328870719638) (lf 999917328870719638)) (lf 9445872513900345131228) (lf 1144021520621748288)) (node (node (lf 16308936883) (lf 7896026214343152943150) (lf 16308936883) (lf 16308936883)) (node (lf 1925315) (lf 1062939682415673380) (lf 1925315) (lf 1925315)) (lf 3375425) (lf 7895918118056491204636))) (node (node (node (lf 2617368583) (lf 6420223629252828135454) (lf 2617368583) (lf 2617368583)) (node (lf 17114325175) (lf 7527136373262611120182) (lf 17114325175) (lf 17114325175)) (lf 139104127639757) (lf 774708756708950046)) (node (node (lf 1581215) (lf 1134993975838097438) (lf 1581215) (lf 1581215)) (node (lf 15906480325) (lf 131954817744968) (lf 15906480325) (lf 15906480325)) (lf 16443416757) (lf 131953073610798)) (node (node (lf 3154485291) (lf 98967589863468) (lf 3154485291) (lf 3154485291)) (node (lf 1558312546783019034) (lf 2056342) (lf 1558312546783019034) (lf 1558312546783019034)) (lf 17249067261) (lf 1135019269370642508)) (node (node (lf 65424633258023) (lf 9371846805035894243374) (lf 65424633258023) (lf 65424633258023)) (node (lf 16443580645) (lf 140750777180230) (lf 16443580645) (lf 16443580645)) (lf 3408207) (lf 7822194192156302082076))) (node (node (node (lf 14161191059) (lf 1080958479172468766) (lf 14161191059) (lf 14161191059)) (node (lf 1728707) (lf 1080976072969388086) (lf 1728707) (lf 1728707)) (lf 1957999) (lf 1134996726899245086)) (node (node (lf 10773348921001831055364) (lf 7895990182247599030312) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 5839167571) (lf 1144026463994495052) (lf 5839167571) (lf 5839167571)) (lf 17114783927) (lf 123158390014048)) (node (node (lf 130303739125925) (lf 7527172396562072010796) (lf 130303739125925) (lf 130303739125925)) (node (lf 15101305045) (lf 16846274670) (lf 15101305045) (lf 15101305045)) (lf 3293443) (lf 1135023662652096579)) (node (node (lf 1564861) (lf 9372080992216517935150) (lf 1564861) (lf 1564861)) (node (lf 7449927719) (lf 2097302) (lf 7449927719) (lf 7449927719)) (lf 3309923) (lf 819754098697355292))) (node (node (node (lf 954862087519248516) (lf 963869286907691038) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 47834058006599) (lf 9372080996614564446262) (lf 47834058006599) (lf 47834058006599)) (lf 1144045712696983726) (lf 131952670957608)) (node (node (lf 88859811120682653817520134) (lf 8265042157312772997160) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 134704470204565) (lf 131955757334606) (lf 134704470204565) (lf 134704470204565)) (lf 17181884660) (lf 1135007169977540662)) (node (node (lf 131403384971431) (lf 8265105209906579554348) (lf 131403384971431) (lf 131403384971431)) (node (lf 17248821471) (lf 91269867290638) (lf 17248821471) (lf 17248821471)) (lf 3178789) (lf 138554572562556)) (node (node (lf 4362575917) (lf 963880283500363848) (lf 4362575917) (lf 4362575917)) (node (lf 1621353597059760200) (lf 17181474884) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 3416479) (lf 864776895597117468)))) (node (node (node (node (lf 1597579) (lf 1080980469271134236) (lf 1597579) (lf 1597579)) (node (lf 4228309039) (lf 131955623886932) (lf 4228309039) (lf 4228309039)) (node (lf 15906726091) (lf 8560036937906308562980) (lf 15906726091) (lf 15906726091)) (lf 1008895937198424092)) (node (node (lf 156134677913626) (lf 900806792127774750) (lf 156134677913626) (lf 156134677913626)) (node (lf 5302231115) (lf 1080981571198697536) (lf 5302231115) (lf 5302231115)) (lf 1675403390463279188) (lf 1135001675037114412)) (node (node (lf 7046766631) (lf 9371954888128416448552) (lf 7046766631) (lf 7046766631)) (node (lf 9076798001593970114710) (lf 9372081014206750490710) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 9335178535360133824700) (lf 963880277192015939)) (node (node (lf 99517816152213) (lf 7822284274044454305838) (lf 99517816152213) (lf 99517816152213)) (node (lf 8929278100447367282850) (lf 1044926383417786406) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3522881) (lf 7379454319987958022172))) (node (node (node (lf 13355901063) (lf 8264898036627138740254) (lf 13355901063) (lf 13355901063)) (node (lf 1581121) (lf 8265006136212335362102) (lf 1581121) (lf 1581121)) (lf 139104396091597) (lf 98966650249246)) (node (node (lf 15101075613) (lf 9298113863140357341214) (lf 15101075613) (lf 15101075613)) (node (lf 1504245711217672206) (lf 9371900862525073948744) (lf 1504245711217672206) (lf 1504245711217672206)) (lf 134705544077493) (lf 1135014320159031342)) (node (node (lf 11745452171) (lf 1144013272942362668) (lf 11745452171) (lf 11745452171)) (node (lf 2056413) (lf 16845684774) (lf 2056413) (lf 2056413)) (lf 17249067233) (lf 123151745400899)) (node (node (lf 1107989974220161174) (lf 7896161322331974303790) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 15906676933) (lf 1130537662727225452) (lf 15906676933) (lf 15906676933)) (lf 3391835) (lf 9297933718055750565916))) (node (node (node (lf 99516339626131) (lf 7084333437505344225310) (lf 99516339626131) (lf 99516339626131)) (node (lf 97926681115941660810297348) (lf 1135007169977630774) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 69826438094895) (lf 1144021518340046878)) (node (node (lf 125905692598437) (lf 900818892795478056) (lf 125905692598437) (lf 125905692598437)) (node (lf 16309199059) (lf 1080981572004003916) (lf 16309199059) (lf 16309199059)) (lf 140204310421719) (lf 138550545711171)) (node (node (lf 129753983303844) (lf 8265060173910305767468) (lf 129753983303844) (lf 129753983303844)) (node (lf 14832803997) (lf 16846340214) (lf 14832803997) (lf 14832803997)) (lf 3244301) (lf 131955757965398)) (node (node (lf 2056381) (lf 963870387895713846) (lf 2056381) (lf 2056381)) (node (lf 16040927463) (lf 17181212708) (lf 16040927463) (lf 16040927463)) (lf 3309933) (lf 963869286773473308))) (node (node (node (lf 100615985488007) (lf 1144013272002838558) (lf 100615985488007) (lf 100615985488007)) (node (lf 98531217821732469624815622) (lf 9371846814931498893376) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 141303419363561) (lf 783720904101576748)) (node (node (lf 100616656707719) (lf 8265060171711282511912) (lf 100616656707719) (lf 100616656707719)) (node (lf 1098995421161226388) (lf 138554572243022) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 1024123) (lf 900827140743299136)) (node (node (lf 130854635823274) (lf 1080987067414741036) (lf 130854635823274) (lf 130854635823274)) (node (lf 843877) (lf 138004682096654) (lf 843877) (lf 843877)) (lf 3162407) (lf 139654083887171)) (node (node (lf 8389107757) (lf 1144024268595511368) (lf 8389107757) (lf 8389107757)) (node (lf 1621353596925313064) (lf 129757942218856) (lf 1621353596925313064) (lf 1621353596925313064)) (lf 3359103) (lf 1080969474154692636))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1080973872201269276) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12685058221) (lf 131955087016012) (lf 12685058221) (lf 12685058221)) (node (lf 132506789388457) (lf 91269531746318) (lf 132506789388457) (lf 132506789388457)) (lf 734173611149213724)) (node (node (lf 963857191810515078) (lf 8264961087021922041886) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 8486466154191170060422) (lf 9298077853035035983936) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 17248952557) (lf 864785697394393132)) (node (node (lf 6715398561535624495238) (lf 131952670261288) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 65426781003847) (lf 9371909876321398472788) (lf 65426781003847) (lf 65426781003847)) (lf 2056427) (lf 1008913531800387648)) (node (node (lf 35737416622121) (lf 918833291707645998) (lf 35737416622121) (lf 35737416622121)) (node (lf 1876163) (lf 137999716368420) (lf 1876163) (lf 1876163)) (lf 3457327) (lf 6346391615862070296604))) (node (node (node (lf 2483134469) (lf 1080987066340999196) (lf 2483134469) (lf 2483134469)) (node (lf 8523341855) (lf 1144031965176905814) (lf 8523341855) (lf 8523341855)) (node (lf 1941613) (lf 1153049059096592422) (lf 1941613) (lf 1941613)) (lf 131954482839580)) (node (node (lf 1288063580369010702) (lf 9371846796239801221150) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 59928551661581) (lf 9371954901322555981888) (lf 59928551661581) (lf 59928551661581)) (lf 139104664576213) (lf 98967724777518)) (node (node (lf 128104447402149) (lf 8264925065921484406828) (lf 128104447402149) (lf 128104447402149)) (node (lf 794711) (lf 1269772) (lf 794711) (lf 794711)) (lf 14093884496544902529086) (lf 131954818703432)) (node (node (lf 1098981675319574692) (lf 9371810776238875213870) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 7047258149) (lf 138004547862576) (lf 7047258149) (lf 7047258149)) (lf 3162439) (lf 1080956280014962716))) (node (node (node (lf 42333143932939) (lf 810742501530239006) (lf 42333143932939) (lf 42333143932939)) (node (lf 565315) (lf 8265042165009354391606) (lf 565315) (lf 565315)) (lf 139104127393965) (lf 878307491057238046)) (node (node (lf 417827) (lf 1080987066475216926) (lf 417827) (lf 417827)) (node (lf 16175079629) (lf 9371954905720602493000) (lf 16175079629) (lf 16175079629)) (lf 69826975031351) (lf 112163273736268)) (node (node (lf 59926672416805) (lf 9297978762848117375020) (lf 59926672416805) (lf 59926672416805)) (node (lf 1826971) (lf 13288824902) (lf 1826971) (lf 1826971)) (lf 17249050817) (lf 138551552344142)) (node (node (lf 532535) (lf 1080981569990737966) (lf 532535) (lf 532535)) (node (lf 9003074085041038983332) (lf 15570108428) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3375457) (lf 7379481341585722294300))) (node (node (node (lf 117110136348821) (lf 1080959578684112926) (lf 117110136348821) (lf 117110136348821)) (node (lf 125907840311429) (lf 1080981570527608886) (lf 125907840311429) (lf 125907840311429)) (lf 140203907735727) (lf 864783498371137576)) (node (node (lf 125906229436549) (lf 1080963977401778216) (lf 125906229436549) (lf 125906229436549)) (node (lf 1744981) (lf 1135039061183922252) (lf 1744981) (lf 1744981)) (lf 9372058511608756486326) (lf 878307492667850806)) (node (node (lf 26941189316623) (lf 1008900880974069804) (lf 26941189316623) (lf 26941189316623)) (node (lf 17114603743) (lf 137999715434508) (lf 17114603743) (lf 17114603743)) (lf 3490077) (lf 1144031961552699459)) (node (node (lf 1466539) (lf 918839889180065856) (lf 1466539) (lf 1466539)) (node (lf 16040911047) (lf 13153894448) (lf 16040911047) (lf 16040911047)) (lf 3252619) (lf 7896026204447548293148)))) (node (node (node (node (lf 1335429) (lf 9371864809538799108124) (lf 1335429) (lf 1335429)) (node (lf 16980091053) (lf 117659824472142) (lf 16980091053) (lf 16980091053)) (node (lf 16175145129) (lf 17180262414) (lf 16175145129) (lf 16175145129)) (lf 107214464581660)) (node (node (lf 237595) (lf 7822284265248361283614) (lf 237595) (lf 237595)) (node (lf 57729259987013) (lf 131954280874048) (lf 57729259987013) (lf 57729259987013)) (lf 7852679219) (lf 94568939372588)) (node (node (lf 8486322024707295297670) (lf 8265096200508301541416) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 135804653068439) (lf 1135039061720793172) (lf 135804653068439) (lf 135804653068439)) (lf 1711436586065690684) (lf 1135012667535679552)) (node (node (lf 11289920813158002606098) (lf 7084369475098456277038) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1892547) (lf 891802896575283236) (lf 1892547) (lf 1892547)) (lf 3359035) (lf 7379409283991684235292))) (node (node (node (lf 13221666949) (lf 1144046257217454108) (lf 13221666949) (lf 13221666949)) (node (lf 17114341567) (lf 138554572701820) (lf 17114341567) (lf 17114341567)) (node (lf 13429720636300764741676) (lf 1153049061109858372) (lf 13429720636300764741676) (lf 13429720636300764741676)) (lf 1144021518205829148)) (node (node (lf 1302685) (lf 954849988058923038) (lf 1302685) (lf 1302685)) (node (lf 12249124496039062568972) (lf 918844280381472840) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 16980549813) (lf 918841538044854318)) (node (node (lf 127554691580068) (lf 864790096044884012) (lf 127554691580068) (lf 127554691580068)) (node (lf 696393) (lf 1269908) (lf 696393) (lf 696393)) (lf 9445881521099733975230) (lf 1008918473160097859)) (node (node (lf 1499191) (lf 8265042160611307880494) (lf 1499191) (lf 1499191)) (node (lf 7852564517) (lf 140750642962500) (lf 7852564517) (lf 7852564517)) (lf 3457357) (lf 7084324429206577840156))) (node (node (node (lf 43433863667727) (lf 7822194193255813709854) (lf 43433863667727) (lf 43433863667727)) (node (lf 1614019) (lf 7822338321638029361206) (lf 1614019) (lf 1614019)) (lf 9298240007368015970476) (lf 963877533244899358)) (node (node (lf 1466531) (lf 9372080983420424912926) (lf 1466531) (lf 1466531)) (node (lf 1974473) (lf 1008918473160114252) (lf 1974473) (lf 1974473)) (lf 16577880247) (lf 117659825102934)) (node (node (lf 90673421238059478307651620) (lf 1080969475228434476) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 2056395) (lf 15838961772) (lf 2056395) (lf 2056395)) (lf 17248821441) (lf 131955623747668)) (node (node (lf 499739) (lf 9371954891426951331886) (lf 499739) (lf 499739)) (node (lf 7047274535) (lf 15972810766) (lf 7047274535) (lf 7047274535)) (lf 3539297) (lf 1080959578549895196))) (node (node (node (lf 954862087519248530) (lf 918833290633904158) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 8412670170696942895236) (lf 9298167919530025418806) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 1080995317913796782) (lf 963877533915988008)) (node (node (lf 8412526040113556504708) (lf 9298023796645367906344) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 117112149942421) (lf 1008922871206674510) (lf 117112149942421) (lf 117112149942421)) (lf 17248985321) (lf 131953610481718)) (node (node (lf 91277957943850287122169894) (lf 7896161321232462676012) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1144037465621446814) (lf 138004547862540) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 3473695) (lf 1135030259721961539)) (node (node (lf 2056363) (lf 1135012671294242880) (lf 2056363) (lf 2056363)) (node (lf 15503777959) (lf 2097200) (lf 15503777959) (lf 15503777959)) (lf 3219847) (lf 9371765730346996776988)))) (node (node (node (node (lf 1335431) (lf 1134992876326469660) (lf 1335431) (lf 1335431)) (node (lf 4362592303) (lf 139650057355342) (lf 4362592303) (lf 4362592303)) (node (lf 1925227) (lf 91269531828262) (lf 1925227) (lf 1925227)) (lf 900827138327379996)) (node (node (lf 1269907) (lf 9298023791147809767454) (lf 1269907) (lf 1269907)) (node (lf 15638012103) (lf 8265096213702441074752) (lf 15638012103) (lf 15638012103)) (lf 2007157) (lf 1008900880973979692)) (node (node (lf 57727112241189) (lf 9298122875837170237480) (lf 57727112241189) (lf 57727112241189)) (node (lf 1108007568553951382) (lf 9298167937122211463254) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 9445872513900345131196) (lf 918844288233209928)) (node (node (lf 12282388627) (lf 8264961095818015064110) (lf 12282388627) (lf 12282388627)) (node (lf 1925283) (lf 1130533259848810532) (lf 1925283) (lf 1925283)) (lf 3408193) (lf 8264852999531353325596))) (node (node (node (lf 4764852231) (lf 6715371534432717832222) (lf 4764852231) (lf 4764852231)) (node (lf 12819226783) (lf 864791189248278582) (lf 12819226783) (lf 12819226783)) (lf 139104127639725) (lf 878296495940796446)) (node (node (lf 1843359) (lf 7896161313535881281566) (lf 1843359) (lf 1843359)) (node (lf 1062970472097464516) (lf 1144024264971239496) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 139104664461525) (lf 131953072824366)) (node (node (lf 11745468587) (lf 963869287847215148) (lf 11745468587) (lf 11745468587)) (node (lf 1827037) (lf 11007123492) (lf 1827037) (lf 1827037)) (lf 141304359002353) (lf 1144026466477916236)) (node (node (lf 135801968320663) (lf 8265060175009817395246) (lf 135801968320663) (lf 135801968320663)) (node (lf 15638241477) (lf 140754334302278) (lf 15638241477) (lf 15638241477)) (lf 3457359) (lf 7895981168451274506268))) (node (node (node (lf 12013723795) (lf 9371720695450234617886) (lf 12013723795) (lf 12013723795)) (node (lf 1613893) (lf 954863182198456374) (lf 1613893) (lf 1613893)) (lf 69826438324303) (lf 1134993975838007326)) (node (node (lf 10773348923200854310916) (lf 8264925063722461151272) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 7718232147) (lf 7896161338824648720460) (lf 7718232147) (lf 7718232147)) (lf 16577781975) (lf 16107602083)) (node (node (lf 130304812884133) (lf 900814488709169196) (lf 130304812884133) (lf 130304812884133)) (node (lf 16980386013) (lf 16375832692) (lf 16980386013) (lf 16980386013)) (lf 3482023) (lf 1135023667417153620)) (node (node (lf 1548467) (lf 864791196093382710) (lf 1548467) (lf 1548467)) (node (lf 7986798663) (lf 91270471270436) (lf 7986798663) (lf 7986798663)) (lf 3178857) (lf 900818891990171676))) (node (node (node (lf 100615985488019) (lf 1008905283181477918) (lf 100615985488019) (lf 100615985488019)) (node (lf 56630687948871) (lf 7822320312737077985344) (lf 56630687948871) (lf 56630687948871)) (lf 132507192107241) (lf 1134999476013858856)) (node (node (lf 100617059377319) (lf 1080973873006575656) (lf 100617059377319) (lf 100617059377319)) (node (lf 1098999269653364932) (lf 131956428505166) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 16510779624) (lf 1135014320695902262)) (node (node (lf 104465350082726) (lf 1080981569856520236) (lf 104465350082726) (lf 104465350082726)) (node (lf 1843423) (lf 107762541953038) (lf 1843423) (lf 1843423)) (lf 3195173) (lf 138554572243011)) (node (node (lf 4362575901) (lf 1008916279774150728) (lf 4362575901) (lf 4362575901)) (node (lf 13282128667113555558440) (lf 127556637229126) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3473789) (lf 7822284264148849655836)))) (node (node (node (node (lf 1335443) (lf 9371900838335818137628) (lf 1335443) (lf 1335443)) (node (lf 4228309023) (lf 1144030865665278036) (lf 4228309023) (lf 4228309023)) (node (lf 15906726059) (lf 1153012775078117412) (lf 15906726059) (lf 15906726059)) (lf 1008892084880957468)) (node (node (lf 1279055281468424204) (lf 7822320294045380313118) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 15772262603) (lf 9298122889031309770816) (lf 15772262603) (lf 15772262603)) (lf 13724936101522781798484) (lf 1135014320024813612)) (node (node (lf 3288670245) (lf 1144046258022760488) (lf 3288670245) (lf 3288670245)) (node (lf 6510272597) (lf 1135039062526099552) (lf 6510272597) (lf 6510272597)) (lf 2089087) (lf 963880284506996808)) (node (node (lf 103915996881045) (lf 7896071250339426730030) (lf 103915996881045) (lf 103915996881045)) (node (lf 1876069) (lf 1130531060959739942) (lf 1876069) (lf 1876069)) (lf 3547567) (lf 7527028272577902870556))) (node (node (node (lf 13356032135) (lf 1080956280149180446) (lf 13356032135) (lf 13356032135)) (node (lf 1441187619047702576) (lf 1080969475899523126) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 139104396091565) (lf 107214464598046)) (node (node (lf 1843393) (lf 9371900839435329765406) (lf 1843393) (lf 1843393)) (node (lf 1504262753983479822) (lf 1080981571735568456) (lf 1504262753983479822) (lf 1504262753983479822)) (lf 9298262528114529304756) (lf 1144021519413788718)) (node (node (lf 15772016811) (lf 7084369473998944649260) (lf 15772016811) (lf 15772016811)) (node (lf 1810587) (lf 1269808) (lf 1810587) (lf 1810587)) (lf 17249067201) (lf 123158389325902)) (node (node (lf 1107986125593821334) (lf 8265096203806836424750) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 15906676901) (lf 140754334613612) (lf 15906676901) (lf 15906676901)) (lf 3440987) (lf 9371720694350722990108))) (node (node (node (lf 117108525670547) (lf 7379481342685233922078) (lf 117108525670547) (lf 117108525670547)) (node (lf 117111747322053) (lf 1144014369366589494) (lf 117111747322053) (lf 117111747322053)) (lf 140203907735787) (lf 774711505823563816)) (node (node (lf 99517145063557) (lf 1008905283852566568) (lf 99517145063557) (lf 99517145063557)) (node (lf 14295916691) (lf 9298122895628379537484) (lf 14295916691) (lf 14295916691)) (lf 140204310421687) (lf 139650057658494)) (node (node (lf 129754989961386) (lf 1080976072298299436) (lf 129754989961386) (lf 129754989961386)) (node (lf 16980353229) (lf 2097307) (lf 16980353229) (lf 16980353229)) (lf 3244303) (lf 131955757334595)) (node (node (lf 1564851) (lf 1008906384169500726) (lf 1564851) (lf 1564851)) (node (lf 16577798375) (lf 11140464678) (lf 16577798375) (lf 16577798375)) (lf 3285391) (lf 1008905283047260188))) (node (node (node (lf 118208171532423) (lf 7084369466302363254814) (lf 118208171532423) (lf 118208171532423)) (node (lf 127008023060679) (lf 7822338327135587500096) (lf 127008023060679) (lf 127008023060679)) (lf 16175194345) (lf 878297596391964716)) (node (node (lf 127005875314855) (lf 1080976072029863976) (lf 127005875314855) (lf 127005875314855)) (node (lf 9003002017000365523092) (lf 139654083887182) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 1040507) (lf 918841539252813888)) (node (node (lf 130854635823270) (lf 9298167914032467279916) (lf 130854635823270) (lf 130854635823270)) (node (lf 106994141370981130044981282) (lf 10403102868) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3227943) (lf 139654084452478)) (node (node (lf 8389107741) (lf 112162266267724) (lf 8389107741) (lf 8389107741)) (node (lf 16175145191) (lf 130857453863016) (lf 16175145191) (lf 16175145191)) (lf 3383707) (lf 9298023790048298139676))))) (node (node (node (node (node (lf 1106053) (lf 9371846795140289593372) (lf 1106053) (lf 1106053)) (node (lf 12685058205) (lf 1135019268364009548) (lf 12685058205) (lf 12685058205)) (node (lf 15638241481) (lf 10066722830) (lf 15638241481) (lf 15638241481)) (lf 878288799225069596)) (node (node (lf 963870386419851410) (lf 9297978755151535980574) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1035945575395639430) (lf 9371864829330008408128) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 17248952553) (lf 900827139401121836)) (node (node (lf 8486322024707362447522) (lf 1134999473396236328) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1540295949585891398) (lf 1080987070099095636) (lf 1540295949585891398) (lf 1540295949585891398)) (lf 2072701) (lf 131954281570368)) (node (node (lf 35737416605737) (lf 963869287981432878) (lf 35737416605737) (lf 35737416605737)) (node (lf 1876131) (lf 138004548206700) (lf 1876131) (lf 1876131)) (lf 3506479) (lf 6420178592157042720796))) (node (node (node (lf 4630618117) (lf 9298167905236374257692) (lf 4630618117) (lf 4630618117)) (node (lf 12953575607) (lf 131956429193312) (lf 12953575607) (lf 12953575607)) (node (lf 68726792478797) (lf 1153052357631524902) (lf 68726792478797) (lf 68726792478797)) (lf 1134996726765027356)) (node (node (lf 1288063580369010702) (lf 8265060166213724373022) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 1495254455082893380) (lf 1135039060378615872) (lf 1495254455082893380) (lf 1495254455082893380)) (lf 139104664576181) (lf 819750800632234030)) (node (node (lf 11342758052) (lf 1080959579623637036) (lf 11342758052) (lf 11342758052)) (node (lf 712777) (lf 2056204) (lf 712777) (lf 712777)) (lf 141304358953199) (lf 1135017070347386952)) (node (node (lf 1098981675319574676) (lf 7527172397661583638574) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 7315693637) (lf 138004682096688) (lf 7315693637) (lf 7315693637)) (lf 3227975) (lf 9371702679952213475356))) (node (node (node (lf 42333143932933) (lf 6715389548831227346974) (lf 42333143932933) (lf 42333143932933)) (node (lf 581699) (lf 1080973873946099766) (lf 581699) (lf 581699)) (lf 9298240007368016167116) (lf 900827138461597726)) (node (node (lf 1351843) (lf 9298167906335885885470) (lf 1351843) (lf 1351843)) (node (lf 1843405) (lf 1135039060915486792) (lf 1843405) (lf 1843405)) (lf 13798700558169410289718) (lf 116560313475156)) (node (node (lf 59926672416781) (lf 9371765739143089799212) (lf 59926672416781) (lf 59926672416781)) (node (lf 1728715) (lf 16845946950) (lf 1728715) (lf 1728715)) (lf 141304224686273) (lf 963886874261880899)) (node (node (lf 450601) (lf 9298122879135705120814) (lf 450601) (lf 450601)) (node (lf 1892455) (lf 15838576652) (lf 1892455) (lf 1892455)) (lf 3408225) (lf 7822203199355556839452))) (node (node (node (lf 117110136283269) (lf 9297942726354516951070) (lf 117110136283269) (lf 117110136283269)) (node (lf 8412670172896167502018) (lf 9298122883533751631926) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 140203773485231) (lf 918826693899681832)) (node (node (lf 8412526040113757855906) (lf 7379562412976084877352) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 64327135158341) (lf 1144046260438679628) (lf 64327135158341) (lf 64327135158341)) (lf 17249001717) (lf 900827140072210486)) (node (node (lf 61026184060967) (lf 131952938696748) (lf 61026184060967) (lf 61026184060967)) (node (lf 17114587351) (lf 91269867290636) (lf 17114587351) (lf 17114587351)) (lf 3522845) (lf 131956429054048)) (node (node (lf 1466523) (lf 963875885453852736) (lf 1466523) (lf 1466523)) (node (lf 16040911015) (lf 13288128560) (lf 16040911015) (lf 16040911015)) (lf 3277175) (lf 8264961085922410414108)))) (node (node (node (node (lf 1597573) (lf 963856087936253980) (lf 1597573) (lf 1597573)) (node (lf 16980091037) (lf 123157382692942) (lf 16980091037) (lf 16980091037)) (node (lf 132506789159081) (lf 140753461166094) (lf 132506789159081) (lf 132506789159081)) (lf 819744752848519196)) (node (node (lf 253979) (lf 7896071241543333707806) (lf 253979) (lf 253979)) (node (lf 7047028807) (lf 1135012667535769664) (lf 7047028807) (lf 7047028807)) (lf 16577896691) (lf 107213927071788)) (node (node (lf 1384489) (lf 1080980470076440616) (lf 1384489) (lf 1384489)) (node (lf 135804116066455) (lf 1144046260975550548) (lf 135804116066455) (lf 135804116066455)) (lf 14020088513050675347516) (lf 1135014321366990912)) (node (node (lf 12282405043) (lf 7527091332868290822190) (lf 12282405043) (lf 12282405043)) (node (lf 1892515) (lf 1130512369127571492) (lf 1892515) (lf 1892515)) (lf 3391803) (lf 711654508266242076))) (node (node (node (lf 13221798021) (lf 9372080982320913285148) (lf 13221798021) (lf 13221798021)) (node (lf 12819292335) (lf 139654084329598) (lf 12819292335) (lf 12819292335)) (node (lf 139104396091627) (lf 1153051260133146692) (lf 139104396091627) (lf 139104396091627)) (lf 756691601501478942)) (node (node (lf 12953313437) (lf 1008893184392675358) (lf 12953313437) (lf 12953313437)) (node (lf 1495254455082844172) (lf 7822338331533634011208) (lf 1495254455082844172) (lf 1495254455082844172)) (lf 16443547861) (lf 1008901980485607470)) (node (node (lf 15570641062) (lf 900818893063913516) (lf 15570641062) (lf 15570641062)) (node (lf 794697) (lf 2056340) (lf 794697) (lf 794697)) (lf 9445881521099197104318) (lf 1008918479804039244)) (node (node (lf 7986405427) (lf 1080973873409228846) (lf 7986405427) (lf 7986405427)) (node (lf 6778560549) (lf 140754334285892) (lf 6778560549) (lf 6778560549)) (lf 3490125) (lf 7379472334386467536924))) (node (node (node (lf 9961593105863866925062) (lf 7895981169550786134046) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 1630403) (lf 7896125297933001785398) (lf 1630403) (lf 1630403)) (lf 9298226494919463764140) (lf 1008893184392585246)) (node (node (lf 1351717) (lf 810742502201327656) (lf 1351717) (lf 1351717)) (node (lf 1974497) (lf 131955086180428) (lf 1974497) (lf 1974497)) (lf 17114783975) (lf 123157383241824)) (node (node (lf 90673421238059478307651596) (lf 9298023798844391161900) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1663131) (lf 16846258284) (lf 1663131) (lf 1663131)) (lf 9482770506746634698944) (lf 131955623100483)) (node (node (lf 516123) (lf 1135039059170656302) (lf 516123) (lf 516123)) (node (lf 7986864231) (lf 1228948) (lf 7986864231) (lf 7986864231)) (lf 3162467) (lf 9297942725255005323292))) (node (node (node (lf 954862087049461892) (lf 98966650339358) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 8412670172895966150788) (lf 9371954895824997842998) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 1144046262788374702) (lf 1008898686447255592)) (node (node (lf 1368103) (lf 7822320299542938452008) (lf 1368103) (lf 1368103)) (node (lf 134705007206597) (lf 131955623100494) (lf 134705007206597) (lf 134705007206597)) (lf 140753999134952) (lf 131953609695286)) (node (node (lf 91277957943850287122169870) (lf 1080980470344876076) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1843297) (lf 90170355646478) (lf 1843297) (lf 1843297)) (lf 3490079) (lf 1135030264486920288)) (node (node (lf 2056347) (lf 1144019870549000256) (lf 2056347) (lf 2056347)) (node (lf 9076870068535266164902) (lf 108864805060676) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3375485) (lf 7379562406379015110684)))) (node (node (node (node (lf 1597575) (lf 1144000075715428380) (lf 1597575) (lf 1597575)) (node (lf 4362592287) (lf 963886880570130516) (lf 4362592287) (lf 4362592287)) (node (lf 7449976939) (lf 1071947980846514214) (lf 7449976939) (lf 7449976939)) (lf 107212853329948)) (node (node (lf 1269899) (lf 9371810767442782191646) (lf 1269899) (lf 1269899)) (node (lf 15638012101) (lf 1080980471687053376) (lf 15638012101) (lf 15638012101)) (lf 68727329415253) (lf 1008913530458210348)) (node (node (lf 3288670247) (lf 1080987067146305576) (lf 3288670247) (lf 3288670247)) (node (lf 1108003719927611542) (lf 1135039061855010902) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 9445872513900345000124) (lf 954873077803057219)) (node (node (lf 16308953267) (lf 1080963977804431406) (lf 16308953267) (lf 16308953267)) (node (lf 1990851) (lf 1130538757407031332) (lf 1990851) (lf 1990851)) (lf 3473729) (lf 1080950782456741916))) (node (node (node (lf 4765048839) (lf 7527028273677414498334) (lf 4765048839) (lf 4765048839)) (node (lf 17114325167) (lf 7822284278442500816950) (lf 17114325167) (lf 17114325167)) (lf 139104396091621) (lf 783713201077731358)) (node (node (lf 1581213) (lf 8265096195010743402526) (lf 1581213) (lf 1581213)) (node (lf 61028197523471) (lf 7896161336625625464904) (lf 61028197523471) (lf 61028197523471)) (lf 139104664461493) (lf 131954482987054)) (node (node (lf 11611234443) (lf 1008905284121002028) (lf 11611234443) (lf 11611234443)) (node (lf 1810643) (lf 16845668388) (lf 1810643) (lf 1810643)) (lf 141304359002305) (lf 1144026463994478659)) (node (node (lf 855784546461073558) (lf 1080976072432517166) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 15638241445) (lf 1071986464089030764) (lf 15638241445) (lf 15638241445)) (lf 3424599) (lf 8264916049926136627228))) (node (node (node (lf 14161207443) (lf 810743601041883166) (lf 14161207443) (lf 14161207443)) (node (lf 46734412161093) (lf 963870381587415094) (lf 46734412161093) (lf 46734412161093)) (lf 69826438324271) (lf 1135014319085289502)) (node (node (lf 99517413531813) (lf 1080959579355201576) (lf 99517413531813) (lf 99517413531813)) (node (lf 5839151123) (lf 1080980472492359756) (lf 5839151123) (lf 5839151123)) (lf 16577781943) (lf 16107601987)) (node (node (lf 103365704237220) (lf 8265042159511796252716) (lf 103365704237220) (lf 103365704237220)) (node (lf 14832804045) (lf 16846323828) (lf 14832804045) (lf 14832804045)) (lf 3514795) (lf 1144030862041055299)) (node (node (lf 1548459) (lf 900819993112412214) (lf 1548459) (lf 1548459)) (node (lf 7986798631) (lf 11006246948) (lf 7986798631) (lf 7986798631)) (lf 3211625) (lf 98966516121628))) (node (node (node (lf 118208171532435) (lf 131953476223006) (lf 118208171532435) (lf 118208171532435)) (node (lf 47834057990151) (lf 8265042170506912530496) (lf 47834057990151) (lf 47834057990151)) (lf 141303419363565) (lf 1144006675268616232)) (node (node (lf 96218610196615) (lf 9371846801737359360040) (lf 96218610196615) (lf 96218610196615)) (node (lf 990909030104334484) (lf 1135030259721961550) (lf 990909030104334484) (lf 990909030104334484)) (lf 17181884648) (lf 1144014371850010678)) (node (node (lf 1071961176664260774) (lf 9298122878036193493036) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1843421) (lf 129752774836238) (lf 1843421) (lf 1843421)) (lf 3227941) (lf 138554572824700)) (node (node (lf 8389140541) (lf 131954818580552) (lf 8389140541) (lf 8389140541)) (node (lf 13282128667113555558440) (lf 129755660517446) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3506557) (lf 7896071240443822080028)))) (node (node (node (node (lf 1597587) (lf 1080981568782778396) (lf 1597587) (lf 1597587)) (node (lf 8523341879) (lf 1008923976355545174) (lf 8523341879) (lf 8523341879)) (node (lf 16040943819) (lf 1044925280483147812) (lf 16040943819) (lf 16040943819)) (lf 1008913529384468508)) (node (node (lf 990895282651873428) (lf 8265042151815214858270) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 13758980235) (lf 9371909865326282195008) (lf 13758980235) (lf 13758980235)) (lf 16980549875) (lf 1144008874291871788)) (node (node (lf 57727649128485) (lf 810743601981407276) (lf 57727649128485) (lf 57727649128485)) (node (lf 5839167561) (lf 1144046261780856928) (lf 5839167561) (lf 5839167561)) (lf 1720444884832141422) (lf 1008916280780783688)) (node (node (lf 134702859460773) (lf 8265006131814288850990) (lf 134702859460773) (lf 134702859460773)) (node (lf 7315726437) (lf 1071947981182058534) (lf 7315726437) (lf 7315726437)) (lf 3195205) (lf 756690504540028956))) (node (node (node (lf 108862792450183) (lf 9297915704756752678942) (lf 108862792450183) (lf 108862792450183)) (node (lf 17248559295) (lf 9298023804341949300790) (lf 17248559295) (lf 17248559295)) (lf 132507057627309) (lf 819741998096760862)) (node (node (lf 123158188507292) (lf 1080981568916996126) (lf 123158188507292) (lf 123158188507292)) (node (lf 12322920480632667160590) (lf 9298122893429356281928) (lf 12322920480632667160590) (lf 12322920480632667160590)) (lf 2023543) (lf 100067639058486)) (node (node (lf 8633859947400709554314) (lf 7896026213243641315372) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1827027) (lf 2056240) (lf 1827027) (lf 1827027)) (lf 141304358904001) (lf 16106766403)) (node (node (lf 1107989974220062870) (lf 1080980470479093806) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 16443547845) (lf 140754334629998) (lf 16443547845) (lf 16443547845)) (lf 3473755) (lf 810743600907665436))) (node (node (node (lf 117110136283283) (lf 7527055295275178770462) (lf 117110136283283) (lf 117110136283283)) (node (lf 125908377215173) (lf 8265096208204882935862) (lf 125908377215173) (lf 125908377215173)) (lf 132507192090799) (lf 783718705078321192)) (node (node (lf 125906229469349) (lf 7379517376979811090472) (lf 125906229469349) (lf 125906229469349)) (node (lf 16309215443) (lf 1080987069562224716) (lf 16309215443) (lf 16309215443)) (lf 140204310323415) (lf 139651064430718)) (node (node (lf 1062952877763674276) (lf 9298077842039919706156) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 14832738461) (lf 2097403) (lf 14832738461) (lf 14832738461)) (lf 3375389) (lf 131955758227542)) (node (node (lf 1564843) (lf 131953610620982) (lf 1564843) (lf 1564843)) (node (lf 15638257863) (lf 127554489745446) (lf 15638257863) (lf 15638257863)) (lf 3482023) (lf 131953476206620))) (node (node (node (lf 118209782210711) (lf 7527091324072197799966) (lf 118209782210711) (lf 118209782210711)) (node (lf 1035945575462789314) (lf 7896125303430559924288) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 17248952559) (lf 98967590559788)) (node (node (lf 100617059360903) (lf 9298077839840896450600) (lf 100617059360903) (lf 100617059360903)) (node (lf 1098999269653250196) (lf 8265105231896812109908) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 2072827) (lf 107215269249088)) (node (node (lf 1071961176664260774) (lf 9371954890327439704108) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1892581) (lf 16845553812) (lf 1892581) (lf 1892581)) (lf 3309863) (lf 1144052854756982908)) (node (node (lf 12953559221) (lf 954875283268862028) (lf 12953559221) (lf 12953559221)) (node (lf 15638257865) (lf 17181769832) (lf 15638257865) (lf 15638257865)) (lf 3408255) (lf 9371810766343270563868))))))
set_option maxRecDepth 524288 in
private def p19436 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x15e624805681ab030406a45cb873e33222e4c3cd1949170e0648c7a8b830a3c681459d89f632d2287c4ff198109ee27d850e81a70304069409d811a0272053c08f014d028e04780a281e3091c13d40c3818603c2292c4fd0a49148627e85208a3f13f428f450d89f61432291c4fd0a4515c62ce85708acf16742b345bf8b9617222d7c5cb0b5d00162e180048b53170c2d445ad8bbe16b22a9c5f30aa507462f981d08b5717cc2d5458b8bfa162a2ddc5dd0bcd06362f5818c86fb174c1be45b98ba20df2199c5c10665163e2df83328b1716e419945538b760cca0e8c58f03a106362c5818c800b154c0024d0b87ca09fa13cc03504f1178e28185e281a30ea40684cad84a232b228cc4ff0a3132be1268cae994709346514ca187c2328202cc09500b1124e2818492827f032c09f45298a0214a2296c5010a5914be280852e8213032408441078192041a150c2510541027e048809e81db031c07640eb818e03aa073c0c701cd03a606380e8820b03240824269849a09a2137c24d04dd108e28284228a2f13fc28b451589fe1452289c4ff0a250a1612782848157024c055451b89fe146a684c1fd0a1509ae126826a84cf093413342e380720b8a187c3e9061d32ee1198cba997b140465e4c6d807a31b22f6c24d0bd911161ae84449a0f07940ef81b882c30b64188415b82b6075c0b04ce387ca0a0a66cc419088d311e1178c469993048c1fa4ca58232030c64f8167199131de1b38ca485c703240da8c7680af12441a8805705c517a61788cd884b7091412d410d807203240da810c8b7b030c67145b7866616dc2f485bc9a0b0e8c1e4c3c907e9340e1d08cda9a031064293846a98df106c1a8430b807a31ba184c30b06110c3e127803b061e0a1267fc35705f133ce0a383a7054a33ca2c6c5fd0b1a074267ec409073532661d8841908ea112a13cc3d1056e09e20dec4d903790bfe0648c9885f70bec19b82fe81e700dc0794cfb8402055a2d3c4d9062d09b6126826c8abb013c2ae85a699f30e042364cf7868e0d041884cf583ca05d2672c1d702e903ce1ea8ce5018603ca679c417085933c61c6838f0041339667285a886130c241a843d789920e6a085c0c9021503ce1eb80f299df10642254ced883211b2675c47507b611b2674c5610ad5339e09e81f087ab091c1ea830304f533962e1857e99c7059c0784319848a0eac174825a862f0c5c19f831898eb00f463a459b85b20c520dfc24d0b3506f60de81dd037d179623684730a7214b22bec57d0abb17942ae4ce18016001c0414cdf800e021213fc24f04fd337626884d3010d06ae06e8067035306ac0ea81a88117023c27e82250a4230ec05140878116004c043445189a63272028c05100d111362288381089916062ef858099b70f2c1fb4cd985da0d4266bc22f036d3356028808481a30304012814901a1334e03281a699a30324086c3eb0219333e1148c728b2307442ce85908bc70b6c249449d819604dc01040f3836203ca13cc24704f103561d680d5093a15e62bc85dd0bc533360c781f0999703241f3839a8b1317942c44cc981e211c42ea4cc7826a05d212cc24504b116962f585a4998b03040684cc382ea11b2248c50309220d42660c4b90a2d32fe028806a997b0dac11c852e997714041b384e30a5932e6047821d014502960478221009a0292648c215192132de25a84a5073532d60fd842b0a1932ce1b8823d196317242e585988a330d7428c407389fe145c28c848f07720e6a036c06d001601ca657c02d04d132b620f82a0850f00ec1434cab8a021324296833f092532a61b88523194f17ec2e24287849e0c3c1f48286994b08dc2984ca3876a099a650c3b7024a104a64fc3c907f13276119852a99370bac177835099330f840854c97832e07c264ac4b309e9324e0c781b8992307dc11e4c8f80320212646c051011114c6280853099170934063802f0041322616c835096f704d40ab4b7996f62de41a84c878aea175a2f6c3c3005e09aa2d1c5c30b4515d62f68574990b0a5463cc3df0505010e04b80428503093c1404283849e0a0a63ac24f18f115a663a85689907114c0bd4c81857631fe2aa856c98870ef4225450989f614222dacc430b6931f620c846a98f7140408683e707d614c263cc3ed050531de1f5810a98eb17f42e2405d80c601740104c73826a05ea638c35705ed3196632837098df093c1f6828698db03241f6810c98d704d421e815c8b4316842adc5e50ab516c62fe85b08bb317942ec4c6989fe14622cfc5ed0b3d319e2b085c68aab15542da4c658be2171a631c201189d14ae280852a98c310642244c5f87c611aa62ec13502ed0e461c5839108d5316e1bf838108d531662ab85f698af10946274c558bf617ba629c1c103ca05fa628c0cb019a07c2627c13502b9111627f820d088a146a285c4fb0a1531362ca85618be61582625c0d7040a055a624c25104a60d42623c18f188b04d410281f08137023404d45cf8be216522cdc3bf04d915ee2b984718bd615ea237c46f071211c22acc5590b3515462a885cf06f9310e2ef86008b0b177c2c245838bfa160a620c2d905f117c62f985f0987f164c61ec5fd0ad130ee301856f8b9615ba2fdc5fd0bf530e61028158986f08f42b2c5fb0bfa164a2abc5570ac930d604681f5013530ce04782170145) (ReplayFast.packedGroup 6 0xf341e58123012a025c2ba8b25168a2ce45968d2f01922cd4015824f00410ea620c8cca874f0eec159826a8733025404b8cf0869f06c446c418989560be2068cb3d169a07640f5815d073203445928147074e338c5a2834f054a06245a083a9005a168c2ba85d7085a2d2408f83cb051e0fd2216c2a3067a0d2c651842d05f10d3e068839903b207ac0ae8b25074e338c5a2814700460d3c0c485a3009715dc2ad8b290082012a1a7c34f067a095414582b512a50e9e1448399164a2ca41d38b41005a2cb22d1c3a91a5910b61518ca308fa12cc49c43a7854a0e9a0c5c5db0b4609620c4cb41005e2cd2068c1eb03c205ec31a8b350c6a03440878b89023e04241f08b4881a32c9431a8b51082e1a341d480d10aee176421685890cfa06240c5816716e60a8c34681d903d60574344823b0122024c345c2cf017d1a26048834503c234c469a853109a6170a33ec169031118d631a8b508cf70f840844635867a0d3c04b809519160ad41cc81d903d6057431a8b25028e2d0415289210d1624841a281e102120fac298896108b6256231ac097012a322c06e8b251682051c152893087332cf41cc8b4d028e2c921ccc1d903d6057459e839903c218d45db867d02f619ea33ec16916ed18d60ec81eb02ba0cf41a78097012a18d464582b5018e008433e8b3c8c6b0e640ec81eb02ba078459e868902f61a345a6867b012a025c34580c90042093431a468d8d1a369c5b54689967a0e640ec81eb02ba0d3c04a81e1067a025c15a824d004203240bb868b0cf61a343448b6a8d1b050c0a38b928d171a2c0b48165173d1a2e1a78345067a0d2c5b9816716f10e661cc8b3c8d132d9c5b08b6302ca051433d4633812a025c3194399969a07640f5815d1b52025404b8399028a051c5b180c70042051c04b8095028a2d8c645833d069e0ad45b381eb03c205d45b0868902ca10ac356468987260e345b381eb03b2078419e817516c211b40b2847f18d21aea319c0e9018e0e14010439983b207ac0ae8da9169a0e6419e834f056a07ac04a81e1012e024c0ba867b0c6a0084346863316de1a2231ac0930d1e1a2c31a8b6f809a2dd41528b60873307640f5815d1b52025404b824d191600845b78b89073219725c4cb3502222ce25b7c1d903d6057404b8095049a00846d48b6f19860e3c1c3810f023e04446948b9a96df025c04a8c8b1712025c04a824d0042322c0f08d9916de059433d4cc3812e025412680210cba322c0958395071e07ac0f0847d19850e661ca838f0732025404b8da30d3136ae1f8812e9b53025404b80c900422d3419e834f049a0ad433ec24d164a051c34582a5168119ee04a80970cfa19ec0104da7828a2d8a287c3590412143a6d2c0490139368e207812b018e0084070839a9b430eec1dc82f49ae715046b9431586d2136403f83149b3f150410783611b1631a424f8d909b3b14146cdc41f06a1366606580c902e9365e03b807d0041365627e808d0aa5364e09d817a9b2310dc217839a894f129c25b839a98cf319c1b84cef88f233ba6c7c35b0a8612ac6c54d8d81ea05e26c5c20f0a2d36261b08d729b0707cc0c18d829b0f075c0e980f702e9361611b817d89a20d9c296417982fa077c0bc4d838266053a69dc29b1a7536062328d7f846e14ba6bec3eb020d35ee1018c68850b0c3c14281b89af308942914587877a03a20b7c58702dd35de269852c8b0f15bc2c34d7587820ef428d4d73841e31a26b8c5431adf12b428b4d6d81fe335a6b5c43908620e6a6b4c2190a41359e09a823702f5359606b81269ac7063c0d34d5d895635726b0c0fb036d357e2e7850c9abb08342a18d5b86aa145a6acc5af054d355e14d82a69aab0f9c0834d5382ae0ef4075410d821a04ba6a8c0d70349353e16c83129a9b10f46344d4b887e057215ecc7f05790fee1f183fa87d30fa413f45b58b6a0ae26a4c45b0a45351e0f281589a8b0b6417a4d4383be05626a0c22902f534fe62d83db082534f61f081069a770aac2d685628bef12fc29045af8b5e17da69cc02d0af934de07a81749a6b249c22d8982978f01242158bc69a670edc0734d3192ce2b3c0248812850300ec1404d2f875e0092696c11d0049347668e81f09a570d942964d2988fa104a686c3c31a19349e00380ea9a4b0424623810a9a4700ac1e081a101d534861d280249a3f0f0c017826e9a3b108409f4d0d805e09b20dfc02d037d16f60928d0c87a70f4c2de4d1b807631e268cc3ad01a5345e14e8422998b063c0dd4c8787da0422012c02502863312014c029051a034c6438cda9a2b063c11781ba9a270cd418a4d11840a313a687c3b701d134361f083b7021604240758c4701d1340e1e180ea9993077c0ae4cc1878603a265ac2310375329605080be98f7175c1bd4c53844e090a2aec03504f205a42ae4c1f87d6042260dc13d07350bce179826e971f0e2422345a189660bd21d3c3a70082009c0a3804b0b4209625c6c36f017d17f611981f087f70e4427243f986aa144a02cc05f00b10e861d083f681870594061404f82ca013a1bdc3fb06f60fe21f9c5d507e506fe17981be8be70dac055429f853e010a2f5cb8d171e0d422f3c22f18a5177e1d183f4891f13e424784f68bbb27a40e289dc8ba70e841fd457d877609aa027c04f0afa030a2e8cc1f022e306a142c3ed0509)) (q (ReplayFast.packedGroup 6 0x1fc05545578aae180a6d1c22d0a7e090a0a5cb6b029509ee2b3827a97ab2f540908bde9b1711842954d8389fe105465e836b07c632a26a1cd43048535f61c6839308d535ce007801f00d5322e0dc84bf191535862a3843d0911354616f84cb09462d22643c225190e35e25edcbff023e2f6a6a3c18f036d34e661e8cb884f717e413d4d37967e048c5a54d3588b62bd20cdc19b03e134ce2bf85fe9a63063c26981b89a5f038c1ec4d2d9aaa35f42954d2980f63582690c4d308291ab611a8c448aa3072433844c389b201fc0dd44c186b61ab21f9c4c1098615441f94cc3831e2e6c62385031985345e0e481c511c515e62bc849a8b870dac11c85c29a0307dc2854cf989c614c2678c4ad19d715042ed4cd783ea07cc3db4cd3887a15041fa4cc3831e311c11785050d19330606b815a996b12c406f81a8875732f422e83aa995331240394ca788761462645c589190f30ec0514c85866e0d1c15a4c83826a31ee11b8c7788ca05ea62ec10118b9306e6418d78976f10946884b9f8a0a04e40f84b9b840a038c25881a4972714e42284b8981ae109424a83d896f3103406b812896ef02540c88c4496e707f45b9809a96eb018404f4b7398b234225b7cd8316d716042b14b678afe15aa5b1c03902112d8602d806100412d6619a809e96ab313411e4b5186fe33e22e1c5c3007202aa0f5c1e503ae07ac5984b4d83ca075c0d24b498326124a5a2c1a5034e00ac07446938d261a5c1cd47678ece1dac1cd4b418326128c6554b3d89a231da59cc4b109e105be052822102dd13861af809e89bb138426e4b3581ee05e2598cc51183607c2596c19303e12ca60f88c5102720e6a592c0e302b5254e00c808892730dac11c8530926311a41cd44dd89ba0e6a490c4671a2d236611881f08d7715c41fb46ad80ca027a355c0df02611a3e12e82fa8d1b0e6c33e810103711a260c7818c8cfb133426b839a8cdb063c65a445f88be118c1cd45a389fa32a21d7c35b0b4500a61d780288b2f12cc2cb418d840a3542062c0c5031919ae0fc8da487eb08241fa463583fa0272319c3611ae50bce1df82f28be700bc66045db86c2362a2ecc2250b8330f405145a98bda055a2d1c3bd01d6018c04f4597831e334a2c4c2250a4115fe0fe857b8ac2026a2bbc1fd013515ce07a8cd68abb0d94119852c8ab710341d34471994e1482216c22f1a6d10561b582390a590fde14d833287eb12b428a43d9840a351c0d243d7840a035c6a38d5087ab08dc232852a87a714b4294821108a60af405343d1899e0f5a1d5c23906d632f4296846107ad0e9e06b8130873308e42f942f3805a0bca1a5c4ab0a2d0a5614b83a684b30a8c0f3c3a304b1062614982b30bd903ce27181c081b300ac31940d583fa143201ec03d190d030e2c0859680632ca40128031168a00ec598404f8bda0106159815c806300940188b3900722cc2018cb3d022e009407781e103d605d459e816507b22c9402080310186013c2bf8471056e16a42ea8b5101aa0f545ac80d9169217045aa84e716b9036623e846f0a4e2d7206ac271164a2cf40f581d9068a0d2c1478273169211f41ed846f19da05745a6814712460346268831081830de428b4097883233aa038c5330a2d00ce0938412804b01c45a480f3167a03440f5809503b2025c1d88483004a055c6458b2516a22d040608033168a0a2c1fb40c187ea0e62025c4110d5500ce0638095012e093c14a802101b2104a012c0d1004a120c1d8833d06960acc14b8d3904ce06242264025967a03cc06883b109062c9402584490712025c04a83950726008401284ed16b900965a881eb03c20094594817b02d207640f38109024a2cd40d28143123d00965a08b5507562d4459c8b2900660fd459c8b35171200942bd83d280972d045a881eb03c2012c060817701822ce40b380c707ea120c04a80970d6e0082060c1d903ce04946998633095a00ac0d3404b96a22cd408e848307622cd402582a3089610541d781430182141c013824503b2079c697857316ba14442168b55034a15441e880d5168a095c14a892e885b14445aa848b09d62d62025c3af1a5a050c013804a81e7034420c847901e610b41d8844907b607641a281e1067a11ac299851709d214b2216c071169103ce59e807101a207640f58157085a025c04a80c7169203cc01083f580562cb2079cc8507b6025c04a8c8b01e62ce4092810b07ea13ac5ae43f5812a0d140f081e70696024c1888085037503ce5a28345069603cc1fa8b5906220c0c08b866c87eb2d0419e834b09d20bd45aa811705d219aa079c10f01e62d641fa8b5c885b025c04a8c8b0512338c5a2828b168101c606881eb012a076404b8071085a156c645815704b5156e1448ce3168a0a345a0442d885a2cf45928b51166a050c08f8d210aee162433e8b28885b01c459e80d103d602540f0809719162d445a0828d168a2ca40bd8169085a043c08c8c87167110b604b8095018e093c010842d11ae03744c5425b8776096a216c48516b90fde5948041056e15721fac47707c63402038cb3d012a025c0388b251682322c59a811f1a4215d42eb8097012a322c59a811f06f50146016805084b70acc6774071967a0e8c04a809102460fd41fb85d70b3e15d45928b2d004e34bc12d8319166a0b945aa802b034201c21fac12318f6) (ReplayFast.packedGroup 6 0x11ac5a945d39686172e1458b46878f141428180c7049a0f0c1cd43a1849e141428180c707420e6c1e383e50bbe327c5d543cd977234145d443a1877a0f041d083cd0ba62e821d0c5cb07422eea524c54b126111ee1ed847b0825290e11180a508b615bc5b548e5842e32ca186c31f07ba104a178c20906aa35c2176c205188a2e7c23642b191ca2fe2054c4eb01520a2473c40a989d60c7c1448bd1005a09b413582ed05e20ac45af8b5d06a22f4c1ba830d015233741b648e585162fca2dbc11318450c1e2db830683170a94013818b19e513a663a8174868f2d5461a4323864613642698ac08647290c2688a48863f0d1c2048403080e0c7c47a81c914f10c7e2748403076a10241a3831f03922f9a18fc8eb063e244c26c81c511c90c7e18f83231cee245a5f3c8eb038e28f426c8327153527e67268d68868f0ec420183b7080e13a4275834713f12f965f2828b17cd27e67398c031cea27e2601ce73017a0cbc58e434789d613a41da834717e60ba460143479cfa0ed41d88403076e101c27484eb1a860d1c73f8ab9058e0cbc58343479a8639cc1a38e81017a376a1a3c347056b0d5c15a4e8186e2171c2b08577065e02dc4024347868e0ce417a4e7f92de10ac56b4e7d876213ac6004e7b86ae0bd26f6c0131bd9350e1008d429cf32fcc1458bf9061e2f4a73bc90f064e0d4c17a82d9122539d60ff8e4b048539ce101851498830d4c6204c6f9b42111c2828c6e9ce315dc674cce9014539be0fb83710b8a171c2fd85f11ad2142c25f849509e9393e2568e4e9cdb10ec7324dff8a66347420a84331bfd39ae1018547194d388e2a28e229cd308dc2954e6787be09fa732c5411a39398e22084b50a3538be02682bc9a4f041c082837f1a4d0ca60fa83289a9308347174d2f843a029a490c13d1241165e1118d4885c3081c2cb419983320b82142c03b050929d6197832b14e90ece1d98d2e9cc313641884d399a72171272fc325065e0cac55b4e43898202fa1e2c1f90139039607283c497b3048c08e8bd88e3b155c61a432983f2390a18ec3290e3a0c7438c432986460ca43a44e5d99d230d262ccc590b39396e01c8cd49cb3171c1b84e5787da0e6a72ac2250b45394e5f48be5051a2f9a728c1f90135393e104851a9c9b16fc301447188e20dc2725c1dd03a60692724c2191965014e029806a9c83031c7204e4786c2146a722c2190b45390e0fe894e9b97002c0c8805f1b95016616e805891b3024c46c4bdf8afe171a5eecbdf17b9390606581589b5f07dc6d74e3f877a113a557c32b155d32be2f68267195e0efc0d44e3d87660edc0d2481d8656207271dc32b064a2a4a581c32b064a2c0a71cc209094e146a5efc123022e2f7a6fbc0c71bed1e2e424866b0f1501660c880589c6b17b471a4e378976069271ac2f703420bd2594c205165138ce32f81830cb938462ce8a9c9bef03240934bd58776099a3ddc1f503e607dc3dd45fd8a02063c2fe45d18ba2046c5ea45d18ba2044c5ea4bdd97ba046c5f445bf8b7e0dc22e7c1f70b9e340260dc2170ad30dc42b480a692a700444a944af8bf604d41178c1a894312842574c4d8cd631346db45198472146268ec3591bed32de1ac8cb70a2d06560fe85f11c22143200cc019032a3472718c35b05ed38be22184a90a291466049850118a21462716c08d011e1e52715c09f1a46055a714c3690b35389e26c80849c4b080c1138e029c47080c1a54e2182d6308a70fc1f70a1938765f4828f17cd386e24a84ee991708bc07a82251915376e58e8ddb12f53866106849f0a2d385e10681f081b7036c0ad4d83847214040498c511b0631a270ac4d10b35384e26985309b0710d46c14e11884a056a707c22d0a7a090a706c0f5045e331a705c47902b50b8617084929c130e3c1ca846a9c0f17ec60d4e05818e0324094434b86b20d2a69acd35163d380e2a282429a6b34d44e44e018a96090a6ffc3d11bfb0d742208dfb8952144a67cc23319f137e61ef839a9bef12ac2894df58a6634826d2c2311b4915ce21681e50ae537ce29c8d209be303d4683842c81d70edc0754def8942178a25ec3b30979340e0fe85f118ae1432017c02f1a0524c61148242895f12bc1cd427b83fa09ec31a414d83e60532233c467126137b6003806a9bd708246d8851a9bd332fc6e54de7834e00ac0d24de59b6214526f1c2250145378610484b906b2146a6efc225014d31c6131806718e116be1ab82b5068e0bf2157c2af0b5e167268bcd171476071c4744ddd82362f8a6edc42b15bd376609d829e9baf114c0bc4d6d80f635b26eac3b90891374e0308dd181ca06a26e7c0cb019205da6e6c0ff02f1130610384c09b97068c6da80e89b930ef42244dc788a6147a6e2c18f0962128c3464ce78a0a339a12ec2d906ae097417a4dbd987a36f26e1c07b00ea00826e0cdbb1b7f00e40ba4dbd843e028a596c503165936ee0bd817507ce042a038c209095a01c2644c357191136e625685330bb514661ae85190866360a5bac35f040e2dd22b2c5651b6f07cc11e44c38462130a395c72b0e5e00826d9c4b306b636ca6bbc2331aed36d60d183c1034d34a61188d2891b3063c46c4db380ca31026d8c1a5077a2d125b5c6030a49053e5b5814e9b5f086411e4dad86d202aa6d4c4d30375369e20584f88b9f173c11e4da586d2))) (q (q (ReplayFast.packedGroup 6 0x1b1601181588ba708a42e946bb841235ba0fccc670cd502760fc81470139187e29b82030c3d1ac63c1801b0c591a5e3878e450f05034612a824f01a235f2349c2030a6e090a2d0c01f001e09341298d730b4201a2068c31d01a20c943af46878a7a08b42f9468183ea23922c3c1f711c9113e29e8c52881f082c627431d881e113c166831c889f113c29c85870c33013c16683968b0f007c007824d04a60d642558586889f113c207c539081d113e22780ad0c3119c613982b8889f113c326c3710c8f062c2e24619864a1932173c2e70b15185e30b801b0e89113e027844e8c2b08e40be444f859a0b241c983850df61c546d180b70402080c30a8687089e2f1c393460d8d8a1a04335860c8c0f18643034633845a31dc0eb8da28c3f08b412146198036195a2f9c1ff0485174e10082428b9310f4319459f887618ca2c3c50f00d20bf22a8c20d087a1452168c20d1a99093e16887050aa20b4438286d30ed61034166824f0e3d103e0be8239081d093e127824d074e394c097869703061ac407a81c50dd5103e127801f002e094c29c8cbb06ce1344041831a82df04cc026816e85a30b442074579831e0fb22b3c547087a35ea168c2d10da50f26101824285a3159c0ff8099003e003c03583c905a20fb40ee82428acf006c711876e85a7023c16986bb186511ce12682531c61105e107809e881f02dc30f43f386ba01c21f6c4ad0412069a1e6c18f046636a21e4c54505a10f1e11381b6878310ac61743b7881a13c21d0c755003618621cfc5b10abd0a961198d3084ab0e8412a840b073d095600b8255004a13fc15243a38e7216743514255809e1ddc12a80b90c490e86127824d05320e7e027839f054a13fc3938255017218521cfc01700490e5e393801b0c290c4e1b183128633093418c828b051e30b218cc24f049a30ac1488c3085a3006c3b742b7875a15e468c404f809e0b4424382b685a3093412782b0856f093c12682b385660a2c1478bf0852707fc6d1404f809e0cbc14940d186ce0342159cbef05222fd214bc24f04a6398200dc2970036013e027824f05660a941bc828b17650ace027824f06f20a2c5da42a584a2094c1bb837506a1006e14b831905a20acc007801f0036005c395824d072e0a4c39e82b7090e120c5f982a518010ade338824f049a394c0918bff17ea2f2c23f82b717f90e5e144838d070a093c1268bc317922f041468bc5090e104a159c31905650b4618c8393071a0e141cb85770ace17e468480d5092a109436983d70d261674168437398b219aa18cc32f052d0bbe0ff8a4885d3157c2bb42b387260e341c2839705650b4639782b385921d9a14bc279052e0956165825481a3093c12980d0852f0a5c12a404f86f20ddc027429787260e341c28397059a1d9a149c393071a0e141cb876684ab095438f827997be0dc212cc32b0e31095605e80b50df6191c0f3c5770abe062e61e8c32831312545b9404f849a2eb45d783751891012e20c841d02f501061bf8389089500de6fb8664804f0acc1dc826705de0bac242851118de0dcc1684023804e008c2f980371a3e07b40ed8040806f008c02582971696008c02583c7009e0fac1f1829303122d1c59f8b53167600dc2e4404f8046012c14b8027192a00ba025c0270046076c2f981ed009d008e12a80231696012c5a3402380461414280818b16a60f9413c418b84aa2d1a011cb3f1686008c0c4839f03162c9a011c255168e012c5a5824f0a0a140c28080c700460f941cd846b077a11fc5de410f98ea11ca011c0c70046046c08783bd169d046e08d811982322cea011cb4303ce141427f80231772372416482e88047062468285d70b3e2d3c0c480270b0e0ba4011825883cf062406381e706320f341de810f07410c661d1818907922e9a0f3c5d70b3e062418c8b4f077a079a18cc1ed03b62d7c242815c85d3141427f8e3e8237046c5cc4255804e09545a1831905d22d5a18cc34906760bd41db831904e20624013829911dd0ede18c8d3686f72acc22d8ac886330c642078b5716860edc13881890a0a140c1a1833b0692031c25f82f506220ba41818ab70e920ffc1cd4319804e09566918b2e83130624144802703da076c2e9804f0be5062612a8b43004e17cc0f681db0312057212ac2911696012e06383b716a9009e0258027051231d412a8b46821f1414281824f1cad009e12a804b024a141428180c716962d1c12783ed078e0e6c1e0810f16ae0dec2eb859f16860c640138b2684f311ac23f8b5e84ab012c092810f0a0a140c5a586e706f617542d28255168609341e18ccb04f1095602586e7024a09c419d834904aa0a641f983c116ae0bd41748ab916ba13e21f9c04b024a2d2c087827104aa0a641d186e706f6175c2cf82470a0a140c28080c716be2cac5a78b5d0e4a2b243908ccb07362d4c07e83eb082e291c1f98b5a96bb2d2c087837b0baa169423f8278965712140f3c50509fe111c1518b27004e079a13ccb5304f22caa373c04b024a0a3c5a545df8a0614041f581b509c911ce28281ed03c614041f2817508e5172e2a784f0809736ac0638b4b076e10041e38b4316aa1414281839b0096103e5ad84eb16bd012e59f8b3b0a0a078c28081e9097e06c40dc85cb0dce012c20785de96ab1414281824f1bf1012e0f681e308a6059c0bb804a8bbf) (ReplayFast.packedGroup 6 0xb2c141449d893a298426089de893b02e41958a6a890310ac233447b987e0292239c4df09b60342233c1f71abe08f212ac13504a9117e09a8c7304ab05d4627825502ad014617c805105e90fc61b3852887a312cc27943cb987a02921c5ce2f0149054e0a9815503e100ce1ee8032867b145c19a833d0a5a31440df4389841212b46f241498712063c1c5837f02910eae1068e191a9231a421a80d080e70f8c634841900e50ea6269855c874b10641f280d0873b0d2c73281d503a632ac2958461023505861b1816087370efc28d400f801e37fa1cbc00f16510e3e0078e38869f003c65b434d801e2d821a4c00f09410d0e0078dc28677003c6e2430f801e119a181c00f166107ae00781ea83df003c1d541e9801e330a0e5c00f09b906fe00783d082bf003c1d44159801e35aa0a4c00f0d190516007845e8287003c33e4123801e365a08fc00f1b3d046e0078d908227003c253405d801e0172078c00f0939034e0078cca80e7003c03940d1801e0e6a010c00f004100de1b384d10a5100d601585bc8053247c499804d108900060008037004604840918b8a804f307c0dd81048003009c63a800f0052034401380c9006e0fc40118505069a140c1a1833b069200042f583cb01a6044c1f5839b073a336c2ea85a501e200d45b84113804613d40df8b8081a7008c1808303172e177c5c24001801e009c01480d10192008c282850303b60d0c28081e9069200041df81bf0736068c1f5831111b627ec4f980fd13ae13145c14001801e00dc013802901920fc4282850300020eec1cd83eb09e9000601b83a5004e03441f8811317620f2c66d85d70baa15d42d284f501a600045c380f10602177a089c02303d2076c0d2803701a20fc427a84bf0226072c49741138a0203444fd8b5f028a27dc2a589e3043215946b44029806e044c08d8b43024200a45a3411b80462cda089cc75004d034601b8027051e31d45a34027806e0fc45af802303da07bc0ed81e9023604b408980d1166e2d5c1488b43037e009c0d18b4f164e057c0a488ce81a3008c0f481db092a06941f8812d051e03445a3830f1665044e01b83f1004604b408d81db03d2044c0d288da822700dc08d83f1004604b45af81e303d2139c0dc88df023e152c089411f806e0fc4011812d023623d2089c1c511cd03465ad8023166e078c0f48b3b0372044c1a740379696140c5af8473004614140f681db023e00dc1d88159167e03440a188ce81a3008c1cb40378a06141408f802303da076c0f1847b01a20e3c6e784130902152c0ac8b3f006e0e5e08e8b36806f38cc01b40d1801e140c282811f08f613fc1cd80d1028e2cfc06881ed03c60f840bb83fd072d047e0078df7023d11ce01181db03d20e8e27681a4828f0ec40a343a18046050c5c58b6902922e920a3c4810891047e2008cfc8223047c0888b9c8287008c0a181471729050e0a2814316d9051e0a38b64872f008c59d8b3716a62d3c0b38145124d0dee1bd89ae863307940eb81a2856b0ad4486832512150ad6195825986422442127ce3b049d095600783bd0751094e0058cde849f2a541908a98849b0cac4b8401b8b2e30ec052400f8036003c0568259049a094c2d082f6809f08d4639401b801e02b412c8359056a09641ac800f015a1862007c319001e013c12786fb059a006a127c2550c9a093a1c9c5c506e10c660078255017e096423980650c79096618c8255049e0b3412c438d989e0e160e98c728633095418c431d846a05ea18cc24f06561d4210fc3650a51006e385800f843e003c3be822d016e1a4c15a400f843e02f4127801b001e0dc42e285fb199e1adc2cb8740860b089c6624297981a3884614421f843e006c2a5820109063324121421f801e006c2a580bd049e0c74059821f0402314c6b083710b8a30f42fd80b70d62181c30b8cb90b2e1aa2128c40d025d087e2e9801b816e006c166821f009e0e5a10fc0bd049e006c1668e2304b1006e10f80bd049e0a5c7118393070a112400d869d18ce19ac1288732852f02dc312421f817a093c10f82c304b3013c12c421f817a093c6338393070a112c05e824f016e183410f832b0741087e2a283f4839f080c70141cb83da1b12068c1db03da008c0ab400f801e095412740178422090a007c0d1063a1b4c0e781cb0e26003c23f847908fa114c1b885c70ac217c410f8205002e085c10a82130cb61af437c8093026a1b1462340178e260e3400b82970122362434b81f70a1632cc24a83d90046035c33c8d250246045c612429787ea1ac210fc73907461a8c3c1866b1b1218b20e7c4531caa13f40e586d308a639142d183710dfa19140e7821f0b8a171c37285fb0b62147c37f829b0572154c1828da50e01072e00780d108fe0c74229801f0396168c112821f016619020e5c0b30cb6007c37c80af9a720dc200fc1ff18a5003e00780d1063a114c72286de801f1b24068847d08fe0c74229831906560c94007801f01a211f423f831d08a602bc1668728815f168c1b881cb0b8a171c2fd85f10a3e142c25f8e1a803f034418e84530f061c3c31480af1caa195a007c01f001e0934129809904f201a435885a307421d8c17b821f066a0a5c37a46e7843e168a364c0d108fe11e468e832b0d911b4e16480d0851b2fcc5fc828d17fd0ad6312801b0eed0946128824d0569)) (q (ReplayFast.packedGroup 6 0xe3a0c5c00d069d05be006834c82b300341a44145801a0d0a0a1c00d06750506006830e824700340f7411f801a07a208ec00d039502560068094823700340df4113801a0562088c00d028903460068142819b003409140c9801a047a063c00d023502c6006811280bb003402e4085801a0342010c021001b044406480cd001a06e430c80b0801b032400680c70ba202142768e4b023a0724360411d847e0212088c0c9001a031c2e884eb010903ce22d816e819733c405f4085801a03240638085022e047460e40b1801a07240e386e2810b0bec006cdf70019020e2688938801b1864332800d010619d4058866f010a19dc07981db015a197c304821502210216041800d0c321994058866f0cea0864310861b022202b430440838c32199400680cb09fe198410488d9038a198a006c00d010a199404183470ce5021600680cd0476062c04281830282197c3398d99045e0a542a08388831718c40c586770aea085c064823d0b2617ec1d0865f003619a20c5c5750c62085c079823d0316164a079c0850306197c07986728aeb032c06381f303ea19742ba8608801b003405c86190cca188432e85870306197c6cc81c50c21161e31886750c3219942c3866e801b1864332800d017d18860a080848c371974332818303b6197a30cc0cb018e33ec041447b88f632421a2c1e1068a14ba30bc04916de19aa308c22f0cc502c6058800c8a370d7428d4197899a065c0dd45e386b212ac2a08e65086e10bc28b84ef03aa0ff42f180d0855f10ac157460f89e602a427c460d85b20c52305c4ab19d5181e1078e468017002c003808888bf11fc2a74423841a13fc11781350062325c22f439d8a66108c255839c8c0b397461941538046054a01ac023006917ae04986ac852b0a5433043398a6a0ce2295c2370a55177e1138c9286a70d4c6a245d786ba398a0f5c1df03d5175624e87e8875314ec1d4409589fe32a200cc095003116f61058e2a867708bc19d43b387620eca2dbc20d1b0507ae0f681ea83df14e40f745a586ce11cc29645a1832e124a20bc53306950e56116853d02f90d1e1068346810b105c06580c719f6021208cc119181e05946134085882e032c063808503a6055a042c0310196033404284ff1c2d021606380cb0aea0e5410280848af708dc0f845758416055a20bcdf70cba020c0e486848747377c0b48d78872b032c0638156868f10f472040f38192032c07942c583ea0d1a14ac6c103861afa109c47902f1021604286c0822307f465940f3846e0e52042c00d07461b3c019c3710b8e00562b08c34801b00541d1800d0b4a0814019869b01e602146268731058a1dca042c69b030e0a52019c3a3010a07246fb8032810b0e8c00a800d0b4a074c10280850476152429d8111082d02161b9823b02fa084c0428187022237dc162866684270b1c2ba40f3842e086410986530efe03cc37845758e6a0dcc34f4417810a1de21c3c53b02f900ce330865d040a105a00ac0150a760d9416785750a5a00341c380c9018e15ec25984f9059600ca2bdc75b06421d322bac1d30b4a003214acdf70ce9005600a83a31bee072405a82950c61044606480cb022238240bb40859b5e00762bf8594802b00342d281d30192005400e80cd038a021437b4417819a031c1e3c18903490a5610c81f5052902160db80b501090e8e3138621059e186c1d1862b065e18442058e6e874714e41e386051a420e8a1e3c23b19490e8e0e2860e8743375c6bc40f384620324066807f01e50e56232817683b70324065823502e904561b0841682231acc34c81830e0d020e088822703a6045405b8082822b044408a82270d060e540ed8662872b089c11486a703a6032406680c7030206942e884ed05f7032406385b71841076e17d86ec8233114c14b816902ce302a08ac1150daa0b3419786c2822b0034367411182220f1c0ed82430a960e541c384ff08920e8433f4111878e076c06680c702220e8c12141119c0a0f1c08881db09fe03340638675016e06940c4860882230324063811117462e2c08a8b9882230324063811902222e421e3c57b03fe37dc1e385748af7090c06580cd048216840f843c781660f1c0e386be8aeb07fc33043c78192005400e80cd044e15d406480cd078d149629d8614801b02e405e80b5001a182c360863903ce1b6217dc40d1c09003600680b90192033429284d90372130c17d86388a4b1afc04182030a490bee05c81d3042233a417d400d801a1b1c19086cc85f7182c27f80cb019a16840f88c350d82089c04186be852b028c2bd856a801b003400e8d8f00d2150c68e84ab05f60a5427c41b186ce3852041c01d0b4a00540d88083016614960e286c08363007400685a500d2168406480cb019a2dfc0f88211038a1b04114822b045a1a9431c86dd197230442b781b10c06304c0b385248b43003400a801d012602442d280690b42020c5be45a183c2024c0648015003a03342d045a5801a007406680c7034a068c259806a8b4306dc2bace270371108e26784c90236399219cc42f067214bc19a834118d2075c211433983a6077c6348339084515960e58c9c8abb137c1f8452b88ca14c228fc0f51925137601884dc82bf05ec0af817489bb07fc09a8229165a0954667412197b22fa40908bd6898b13ec2a944a7842a060c62644a187ca) (q (ReplayFast.packedGroup 6 0xd1e09b8144866707145324307814a2bca16fc20100c90af61148348843b087473842ad96ee311c0444295881a325212fc54b0be509262ec85c4848f0c1472d85de848b0a6c052804d08b60af20fac20501ae063c1e3405580aa07d211ec21903e6165c0c18c3683eb00e404441e988b639120eccc650b3906c62bf8094813b157c2f7809d01a902562b58de280cb152c629400f8492003c04a80650f01025604a800f04921dec7368e65055a1cda04ac00f049208f43ab400f812a003c0d886150a7208f43a741b185be003e04a81f5048a091c00781d9036214e409184150c2a12fc2498c2b060e097c197871a8363025414a81b100fe07a438481c50ddd0a560fa83250eb9003e04a8245048e14cc68e829506b2003c65e84150b6e106422583bb092630aa0ecc09503d21c340e286f31a4214e43ba406580ca13ec0ec42df8c4a07d204ac09503ea169412480950cb207a41d18642857f0b7c04241e983d202540fa80b3072a16920f4c095049202cc32c4095866613ec1a380950ec207a415f83aa868f0c940fa433380ca076604681d903e907a604a81f504920194046878109f607661a38e58812b130c26282d906b20e3c1998367096a36840ec8517094a07a41f8855d012907a603981e9062107661b381d303b214bc6ce823e896b0d9c16c835909fe144c63484b503a6076411f8d9b0a5d0cce1c78249098a0b94261850706650e3e265823b0142019404c838f017d132e12485e2898b02840328099071e02fc124861903e9130e0fa862503ea0c941248765052a1d72125c4b304b909260fa8065049609246ca8e58855b01941228249084a10f41564493850e0e621d9c4f108061684042434589fe01c41fa8209095a0cdc19a8437085e0cf408d81dd092614a423080c6855b1a84024866b055a158a199c7570f021dec68e82f9801a10dc217827d89aa132c042423d865607d61c7827d0e0601940fa823d07661dc213ec38f047a1dc427e8065011a092c124873b05f21cb413e83330abe15c4059864f014a19ac35786d109ba1a5217cc38f05921da213ec38f047a1dc417c827c847b0e3c1a28759047a0c843a543f7808233b211ec38f047a1db414a8768868b0e3c11e876d0a660d1216fc2df16910d162688367071e14b40e9822d046e1c0c3578345071e08f43b6851706ba1cb428a8065071e08f43b684250c2e1a542a88768868b0e3c11e876d095a1b4204ac5010a5e0d140e9809506a2106c634438988ba0ce211ec38f047a08e41b586090a7214b40be84bf060e1d6211ec38f0c9e1cec1c783890e06085c03281fd09f6023412582490b16154c2af85930bde15ac05286af0a1a08f4212809d0da2344434a438980ca13ec046838f0496091c124853d0712193c2c785530aaa15ac39d8cb90dd2114422982b887130e3c1ca87590a7a105425f830780ca13ec046824b048e0924183427d8166193a032c38f04fa01943a5838906421d621c4c27d071e0fdc3b685870c9e130c2b282490496023c262856b04760e22261c38f04fa0fdc3b684fb0b0e16ca1fbc38f04fa184430e42f9811e130a032c38f04fa18742ba827d071e1cec13e838f05f21db4125808f09f6019439683f70ae2187465c86e905c21b42032c38f04fa187403284e1040e1b422cfc3690c0d01961c7827d0c3a0194368458784fa0e3c2c342f9871e09f430e860b0ed10bce29c803684fb09f41978613059a188a13ec61b05f2188430d832f06560c9438b87470e9e0914123859f0a820324179827d1855189619583250e8d188619587528c370be430d83250c161d746d986d68c37186c19287608c3736cc36d461986560c943ab83950e8d1696192864a85f302b419282f909f6092c124864b011e162c1c942f9865613ec125824906e217142e3858b0be20734047850b092a16941ad82d905f20194056863a8b4b092412584fb06e217142c5808f0b4918461c78769071e33c43684609871e1da2303c0cd01550eae3b083950e190afe3ba84d106ce091c12485391b0200dc20a87430d720eac2298655009a0afc63f80a68b67193c3b4808f06ce0e3c12382490a72360401b873b0d5e114c02683470b660afa1d1c60704660e8a303c17d0a7219422f1c5450a661c422e8c461006d1696056864885e7045401682f304de0eec3034587815a18722bac0ad0c9d159630e80b70e05130e125824909fa162a1c7c0bd071e0b3c38444739ab216721cec18f19150e3e05c838f0a7611cc1678623011a0e3c1b28247049202d439f8651042e0e7435a8d7f08a60ae42d9834709f61b5c287877488e70b3c1658723065a1d3a1ecc26b06a50e3e05a82cf0ef6194427e8219071d0ece04684fd049609242c5855f01350eae10a82170c6d0e961338bd5077e144a1cec04d07390e8e0e2863e8743063c26142ad8b5a0ab21cec24704923204053438f811e092c12483330ae2028a1c4cde30146085c3884177845e03d40bb81e519150d3e61e85fb07450d3621e85351b110d261008e00868f092412585528687100406b8c3907660f6409c84a301090cee22d85a2810f3274043430f805603aa17dc53b043d021e49c83f1010d003600685e2852b00341ce423f801a16920f7c00d0ac907a600683a483b700342394073801a01ca0e5c00d075505260068148801f003400741bf801a) (ReplayFast.packedGroup 6 0x24241f88a5c894f129c722837108b6171c2e685610ab2192445885a1108a30d42e487888b43334c6788c350f09129e46582f9065622f2179c4a706e2171461e8de305e515c64358cd319e21e2a253c0f105e60dc42e28c3d014a2a42179c19501e20dc42e285fb112e165c445417d9976292a078c0f10c9a05f20c6c3710b8217120bec0f1032a05f445485391976071443f417d81e206540be88650a7232ec0e2885882fb03c40ca817d05e614e465d83710b9a15640e4818d094e07dc2e385f11c3e142c0e28425092a21a41eb8834894f07144434481842a1202179c21505e62324240885285e70bcc464837119623242179c185119220f40fb83710b8e17c470f850b084a12541eb887682fb03c40ca817d0c2e0dc42e68559031b19240e2884682fb03c40ca836f094e0724299817d03ba20f443b84ad031903c60ca80f110b60dc42e28c3d1972263465d853913410a5e51f859d127903c60ca83710b8a30f40788cbb052e029429c8a8c852f14e444940f181e206541b885c5187a0d9c28082971972222444a81d91092224c179846108ba13442f2886b03be3544089808501c630e2078c19501e2216c1b885c5187a32e430b898c88ef029454640f18c2e11da030c0910466138c1b38cf90a02063c2fe806100b60bb407883e701021682253c34d017d11de0ca83710b8a30f414b8cb9171a0d84038886a852f21f40528a3484e30884313424d950a1ff40fc894e832b1914138824d052e06540e289850742263a0cac19515a62b442b8818503060dc447c89590b8e17c470f8d01084a12541eb89fc832b06541b885c50b9a17ec2ac85970c9225820cac3710b8a171c2fd859703922ba44808a09015a035c0ca880c852f09341388477038a0a5c4c74477849a191413884770ca607dc2534653842a257c0f98651830632ca253c2151966060c309895c88ef09343228271015a0dc42e385f1039211dc70f8425094e184c50244a7998215fc3ce4477940e23fc06b847715c912060c18480849b09c432280ad0ca6194412683710b8e17c401987cf0b3a1ea2126c24d094e205440b87b10cbb060c2b844a7894e09e44b4424d842a1eec0f48cb303060714126860d128d1946329865d00661f4432889f9046201fc25f8cc50f7d197632e865f102a205c2b8818506e21e7c2e385f11c3e3404212849507ae1f5a32fc27914260e840e28a5a8cbb07a41b885c70be2072400a882f0f4e1f8432dce1f1712340232cca31074229ca329c3710b8e369430986530ca9195e0e289de8cab07142ea4653838a15fc5384651838a1f02262c4c50c9e0b342ba464f86562c3a322c0ad0c89192610a86488c8b184413886450c9e0dc42e38561186a1efc0e283a10f81193e32780330f62205c0f981831c91193e10a81e906e2171c2e685610ab230d43de8649830636da322c2710c8a192417c8cd30c970cac50546498066204a322c61104e20dc42e385610c8a19246698c350f7d19261b885c70ac207a46698c350fc119161b885c70ac2191461a87cc8c8b0dc42e3856103d230d43f0863f874207143f64271815a18fc13887f30b6309e454742718c7e09c42d846258c2618941b845b1934609e43e142718c7e09c41958a7d05b20c5451985b1150e116c37345b18c262a0a138c2710b62190e1b885c50b8e17ec2b085970aee1ffa2d8c63d155509c614d83690c261344041845306e217142d882b904e20c4416c86228c4b171c2b086248c7f18fc4d082f90656266a31fc63f05f219061668a748c7f1844546863f1b4a2aa43738a3c8c7f116c55444b7841212dc28a463d84460cea17cc2f91cc911de23b815a8c77031c13e83fd09e104566a884b1010903b6076802b02290a5e03f8398822f045c5f64107820e35541f084888233046414b463986ce33e231bc32b103518c668d83108c5b0dfc5c7462b86562ae2223c229026a080463181570096111a1dec0d7169a312a18bcc6d19a20c5a08bc11717c5055e0ae83bd02ad12f624884bc837b03fc04081bc8c530a6c62b82a687a70a6c02683d28c4f01342b446258ff615dc553462386562a5a1f6c4ad07da379c65f46218962100c27c461d99c232fa20cc41907e9155e2ab8d688c370b64188803b0b3506fe1ae81be8c33062412e461786ce14cc6bb41599c5213540ac46138a721852308c5330c29182621e8e648c0f0cac44e45e3865622e22bdc501026a15ea2dcc48717b916de0408079004111de11c84310872076c11f8477127116ce1b78de30ad617c4680849509ea13cc205854e8b4b0cdc68945a1831e07022c7cddd17fd111625684448b17139c0d3458797360e5a0cdc0230335101e1ff8407010915d6197832b157509860e289e082b30b640ac827d04c239ea037c00900de04522b8c1f71c9115962328b3c8abb12fc6e381788a5b04741ea44cf86562c12265c32b160113260e289da898b08341a5405580aa05d2261cc370b2d12961068c6a8673119419c8d81066a0f5426784c9094a031c6fd44b59a92046a252c11b1cd1124e2998d49039638640a084cf1cd11066221843501090fc62568688861b13cc18684f88553095c154400f8a7e3602002c005001d04b609684ed03510f1e0e2893e8757140c64b43a389160e3e26385bb06910df608e8414801f003c1be4349801e16e2002c00f0009))))) (q (q (q (ReplayFast.packedGroup 6 0x1b9c4ea4297845e33320e6c371039a0d242b3829705cf071424e4297839a0d2414b8567002a0b9c2078cf1038a21a2207c1c5108e076444342e78b8e17c42d5820b0b92313c2128e1f10f222cc6d986291176095c16688a2839b0dc420c82970ace005444981cd112a33c443541cd8aca225c27e85c70be21674424820b189e10942868509039a21ac6d9888d1116171c2d585c505360b9c314434986e20d242e385f1052e159c00a84d9081e0d8421180c910ee12b40c78455867a37aa064c0c908c604040bc440f89b2103c2ce887903920cf441f440f89b202442078853023e21da207c113108a072419e8830822708bc048820b026a313c0ab83ab0226044462e4349852e159c20c80150b8e17c42b088930ae2024444a859d1092047c435429786e20d2414b85670b8a30f465c849c86930dc432383710692106414b861704922aa21a4c2970ace106400a8aa70b4607644a642978ace106400a864d052e182c320429786e2159418085c50b8e30f42fd85f1197212bc52082970dc228fc6bc8589081e0f3c2128509091627542638db30b7628dc24c8a3508aa0d22257c5c70be217142b28091095e047c2ec8aab0b3a2542257c56513de171425789ed03b224b22d1c22f0122082c09a840f0756055c0af45a1845e05e46c980ff00b915a602e809e8acf10645c6451f8ffe2aac681820513dd106605b8418898b17142e38c3d0ac232e4335892a8833106400a84c50a3e08a446485450be621da26ac56109a9147e1ca851f04522c8c2a285f3145d147e28f882b1c4618da28fc2290a3e151471185f30656286a28fc5d90abe19ac51684dd1301131620c8015098a147c11481cf0f31147e1778879094a319c26a44c5872a106400a851f098a20bc711881c898b0bbc1ca8567094a388c71284c50abe0cac61e8cb914c5159e1ca8a308a3f0054114839303ae38021c9c2290725135633588448833106400a84d50f2e0e5428f85670bb220b22b3c5ef0b3a1ee228fc395045204d441683939c0e0e4a26ac37309aa0e8c42944d586e60e541d1802913051316335893a8833005420c82bd098a07643c244c5872a0dc42e285c70be216742ec87bc88330bbc1b983a3108a0dcc177839506e217142ec893a874708046818e58801f0d9c007431b82ca2f820bec6bb066a0cdc6a884ad1c46080c20c85f309aa077427883ed07be0c6a0a7c66b0092053a00ac4c502fa0e8c00a8517872a2b9a262c17d074626dc1d1817d002a131405988a8898b05f41d1801b159d05f61d184c5002a0e8c28b839502fa02cc4554517802a0e8c059851700360cbc16688988a2f0cbc1668aac898b0cbc16689a682fb08842b48371009a17145698c3d0a7e32e40be44298a7e32ea1d1c4c508520e8c28f8014898b00541ca8429074602cc46582230b46116c458442988520dc42e283a3002a0e542ec89d088530dc42e28c3d0442028a1d1c2cd085200541d184c50a2e147e0598864885300541d184c50a2e0e54214832f136510a61b885c50bf610a46bc45178a2e02cc197885c8a2f0e541b885c50b8e30f42f8802913a6167465c892905be2662262c015072a131428b80b3065e229228bc395098a088c2d1845b01660cbc44d44c5844215a40268029065e2ad225dc439164912d609884a78bda0a3224bc3e716c511c625d80671ba111662a38203095a0fd466985f303ba36c2213c32f0c0d0e8e21383a3002a388c2ba83710b8e15842e28c3d08b2088c2d1845b08a611c425f84970a8e080c0598c53096a02dc25344b58ace358419b83350c621692253c4a719720cac52a44a7909619ac3c7449787460054711845688b30cbc19589a888af0cbc3154429865e0dea1d1c427002a0e8c1668e23085238941b885c5187a115c19588611972264222bc3710b8a17ec2cb819488530dc42e28c3d13a2232c0528afc884f0e5400a43a3816600520cec32f155d066e0ce819a871f14cc25a43398a660ce21a2c53306890d3e29c85d0867b08bc28f4149845e0522179c533067906561958aee831b07144ec40f1838a2932065c1c514a501162a0840b0089011e10480b10a2d01162568d5107ea13bc26a80c6802b065400a8045008e193406540d5884e10a41d140cb90be219c1b881d90b8e210c2f88e1f084a215c0e48cc11065011e022864d008a00540ca83710b8e158442b8c350f0e33c44324045802a03c40ca89a510b600a6112818c800b18d406a8047008a109c2148004802b0bcc10a81950052032c722837108b6115c22c85c50b9a30f42ac86490392028c1b885c70be20d3c43783710b8e17c44fc8301002a36cc1c7855b10950e3e41b883f107218bc70f8d01038a125c214838e802b0dc42e380150f1d0d3e464887710a6196c41e40cb80520bcc078819501960d3c60d8371009a17342ac8649039228544b5855b12110d3e46688ab0902215443d855b03922102065c8cb18360dc402685c70b9a17c42ac86490392259c5178b230cb62472014c2f301e206541b784a718360dc402685c50b9a30f42ac8cb90c920724262834f0d02168406580bf0b9200a22d0c5d51422259c1f88904898b0bcc07883710b9a156432485c70ac216842a085c1098a24ea2e0c64919a633c461a87bc8b430bcc0ca80f1094e0dc42e28c3d0b9a15640e486491972306c0268a1512ce) (ReplayFast.packedGroup 6 0x1814461827907262c6a002c27704ea0b5400240c9864a2892006c32502260354014800f001a0ccc06483c7038a33c40ec8a6681930f1c0e281f90fc9003606a8029001e003406480d5001e0b8426540c9801a03242ca85f106560f442ce8cf105c22c0a064c00d04320dbc20d832f0656122c1e88db7030e0bd425f8d69011617fc2f8859d01920f3a245c2e11375106e006864906560f46170896c801b00341e885950ac2207c335897487a307241e889c5083630d440f441b8abe17ec6b484bf067a244a1e8c64912e9003620d800d06560f4424581e91031122e197836f03920bd461a84bf0aad0f464dd81e98a82143a006c41b03d20f442c985950bf615846b4832b097e30d400688188837106c245836f03920cbc17a84bf13f10bd619e82f48917248c4e383730f91106e20d844b8b7e166220dc1e907a319244b1411381aa00a4007811307a20c9420d4423895a0ef220dccd306650f4608980d50052003c1928cd303920fc448941138052003c08983d1064a0cca1e8c0d506de00a411d81130a9e003c19283d0868f0d1c33643d187a2106626084ca87a3072420585ff1ad212fc1e884ca82270354014800f064a044a14ac1c9120d044e0898295039207144c988e1026a312a14ac1e90529103e2ad8914852b071452b4113852a0724089840b1cb1044e089855b11a50a560f481c906de0cbc1958295081613042ad82b4852b0dbc2ff8d69097e0bd414a8aea85eb0ad417a88f0881717c42b0818f040a102c06b81a5092a340461a8820881724542bf87a081ab003c06a832514421504197832b13e6285c20584ab09f10356014800f064a03521e7c0ad118103564fc83711c8a0f3c2e385f10d96288c0fb81c50a1a035428543c981ea09421d1c0f50aba37c2156c9931972218a04ec59d12e900a604e802905590e4e27f8205012608c40c788d9173e04dc2568b9b1bce03440a28cc4855b003c1928b18805302740078029049b0c9454d4029864a00a20c6c18d117d00a60598029117d09266df82ac831b02bc53240f1962e207c1b98974813b003c04e80f1064a02dc0c680ad111d063605b836f031a25241248a391972093c2b5860b0be23842124c0b70192073e0ec8a9c831b044c0c640f1813a003c05b80ad049a0c94447899d048a2a2204ec00f01e2027417c800f064a0af411481cf0691027604e8249064a07e44a44249894a0c940dec2791539027605981bd064a02740198e23099d027604e8e23008a092204ec2ef013a0dc41a8c5c7098a13520dec135094a0e8c1928b1b07262302078c00f01e206f405982f8869320840ec87b485f30c943fb41bd864a1e4c41187c9048a203a078c00f01e206f4059824d064a03c4059899d04460be44a4866b0656157c54985fb0bee003217cccd313cd06f6192800f01e202cc54e899d0c862a22078c1bd01e109361928a9e837b0c940de836f017e388c124c249065622d2124c3710b8a171c61e8561197219ac4ed8cd3127d06f61b78045017d03c607881bd064a29a405788c2837b0c9454f82df006503c619280f08373223c0c6c0af147103c61b885c7049215fc460409d813a0dc2066c4f7037606e420683fd16c502762e285c70ac219ac04e857f1539027616f85d9109d01161138547079100ce58d837312f100562c9809d1b6d003e0228033019a0054007856505ce1594078400f819a00cc0228015001e0b9c078c0791409003e00780cd008a00cc0c68db3065603c2007c01500660324007807989b208bc04882070292063c6a88d15037a339c0428079028636d46e98021034a04ec0cd400f819a0114019800f141213640568a0710da0cbc2d989f0833b075c1ad85a1013d0116066800f00660cac53e8db313c900ce022824d1b4a00cc06680ca808b00cc066800f150500ce066803305f20cac0ce804513fd00ce066800f049a36941a48033038a1f8a1a4ca8504f21fc217ac40b192909360078b8c839b151435d400f8166003c0668517016e003c06688a9001e033440585d90abe0cac56b8e230aee2b92007c015019a0bbc00780b314120dc42e285d910d903860d781d0819b033412681cd002a3694070861105ea07144a181d914e10bd61cc807d1b4a08d409a8dbb1896195a070c1cd015a02cc12686110c49033612681cd002a0da429584df09b6119411a8179063a0e646c982e303d6033420280e10261098606e8130849b073400a82351b4a36b4056824d069209841a882f5038a0cac530435186a219541b981c514e10d460e2894285eb13fc1b4809305b20d64255835100a20bd472783bb0836112a130c23518e6114c7228da5026a08d46d6807d1b76312c1304349802a07341268349015a02cc1b885c70ac2103c33587fa881f02cc4a64349846a36b403e80b31b4a04d46398dbb08a6312c6d28349155109361268015039a369405980ad046a36b403e840f08320be421181c50656298a211ce4506e2114c2e3831d0ac207940eb81c5084619ac1f687d2884730d43d54419849a00540e68da5016602b411a8dad00fa103c1b885c70ac2071420c81d90cd61faa20cc7ab0afe2512126c015039a369405980ad046a36b403e840f049a0be40598640849b09341b881d90b8e15fc3d6440f846a04d42528c731b76114c625840f1c8a0982207c13518960d2428f8e588693)) (q (ReplayFast.packedGroup 6 0x252c4cf87f915162a0453b8a9908b619ac1cf81ce821b335c49b89890fba280c0998183029500660388a2b0a6a0e2400c80bf082a0474202810d0731006629a801880e3083c58f8071154225ec05b80b3104a231472882a38bb2157a13fccb904ef15ac2b08e50841f01c430f8aa080a312ac16c805081870e4418e407184ee01c4061820f04eb072448b40c380e22bd458f89c9047a25ea038c0c315be0d740388a26841f03d42168df102f204f462f41bf895a063c0688454829b0714528413f888206fa061c27712f6030c41282a3029a083c58f8219012619ac2af85fb09fe08c45138209095a063c46c85791bce04fc65f85f71989083e6fa8276829b25ec412866b0abe30f461988c48187030c05688c4818709dc1568b1f041e0d844bd8a27095a393c0c7827f084a06944e480cf04ea04cc32480c302990ab66dc8a26855307144a0427f831e12b41ce8dea84ef071453541c199ea0702076c20f06c235d40764275830625ea138c1e50493064c0af40b18a8202c211cc5111b6107e61198e1283d308cc6498cc5092e14c20ecc94b00921fe20eac29b0551073e14d8670837b14e46bb418983120ef20dcc1a304fd052e024814b0cd503ce0c180f283470f940c6cc7502f1062e048820b0af503c629d8d84808f134417d40199b1210dc1a683610712083c04885010466011c0788018808f14d41c4804706fe11840f7416f867a23f2066c5390199054e2698939054a0f9c0c7809304661404176413f9bc212e420e81a502a6310a081c359097237aa063c0c7064a00340078ada818f04fc081814f001a003c19281c5149e0b84063414f801e00341928a00827f040c006800f064a02dc53f4103801e003408183251402150428780c68207040c192880882070c9413c8adc81c704ec01040c786562b52037c1fd085604cc0a7401983de118400c818b018e0eac037813e819b063c11984d3019902c610484ad07ea063c21b842f1b6203441db409d895a1164019c40d09f100a610280930462063c6b18de7034a2e7c5cd819b01a20d1a006c00f001a00a40588033064a038c1b885c70be2027458b820f082e132a071c0ad08960c940718103067211945c981c514cd040e0818db9126a19244c3410392ee19244e340e3838a038c2328b9303b224fa019c0b1015a02c4014800d001e05bc08183611b72124c19283710b8a30f4019898682070c9410583710b8a171c61e85f101aa271462784251c3e040a06ac3710b8a30f406a416f816200a4006800f064a0724641834d02de038e0c681c501c5063629c84d31aee114419f845d08c20ecc24a8c651a0105be2078a22820730cc46040f1871214d4296843718d1035618388be8163003406a80b10052003c0c68df5064a06e2058c0d5016200a4006800f01e237d419281f9078d03c6302832518ce040a06ac0b1001e0354192834881ab02c4014800d001e0c9406a836b06e2171c2b0866b078e35dc29c80f081ab18140b78373109d02c6007800d005202c419280d4826f08e402a839881ab068c06a82391bea04dc26441b9838a1f920d1c3890a6a0b442a883351a920e3c24f852908c20212058c029001a003c19280b0800b001415c41238976048a0c6c02904762e32058c0b106e2171c2f881c9162e340470f8a211712244a058c539190602c40918d210872170c1b885c70be207240c68a2316f224520c6cd01038a12544ed83d711c102c6058837081ab207c30288be816307142e380d501c6072420580b082df2304302882081ab218c30287c8805300a4007816f01aa0c944a480ad03f21fda06ac00d031a03546dc816f171906360b78029001e0c940e7894882df0354343800c82071e4c335884e81ab035405683250052035405b800d001e25240ec8a9d15360d8410785350712176c63483b91512223c1b881b90b8a14b461e80a5133903ee73f8b0c81ab003c06a80b301f503561b780bf0052003c00680d5064a03c429b80f10406314c0c640d5864a03541b885c506a230f43c98cb90fc9035629f822d089e134c0ea80cd87aa0332058c5c5187a00ca014c0d5020600a400784c11c7500a601480d5020600340078b8d01620e6411c80930a0205bc09a824882df170c6b28112826f08142808533095a0fd46a4843505e5044e51e81c711d502c60068b8d001e0c9405881bd0fed02c629a85510712105465e83e30161040e006822d040a090c29e800c81c7264c52b82711105035600780fb01aa003430f800d1906111a06ac029001e0c9405983710b8a30f41568033941a02944394029801a14041b78033031e00a426e8c470bd6024405f4029806600a406a800d04661404102818f012207c409b80e3079a0a940d18b63020605ba071c0d504661404102818f012207c409b8b9f01c604746628c9316c6040c1f3816f16b214c2014c0290066003400783250fee26740898a9a81fb03f46494113831e08141198a8906e217142e38c3d014a223c0498b9f0afe2a7421e8535096e0df207dc32513cd00ce1928032805300a40064033801a003c4f380298402113a006c00d0052003c0898033001a003c07d832505c2133a07dc00f001a032206ac0d718960c6409b816f01f63592019c00f0052003406a8325104600cc512832b163207a458240d581aa044e19281c514d1035606483251046) (q (ReplayFast.packedGroup 6 0x3c1648035016e0e540818129001e0884051832f0ad606542bf814a8253006c0528b671059040e007812906560cbc081824b158d04a6041800e8067018400681290a96003c0ff85f303ba035c16084270c4212cc0198b448253003c04188c9016e048e13c8796823b062441c406180c2031a089c1b302e1040e578801b1621035e0ef81d31a9501861648060806f354429c84d1069e00dc22e8115010a100c2774061801a018454d88bf0832035a030c00f001a00d408e812300c2044c096801b014a15ac2b08129020630d44164129825a04a40db412d8c0a204a094c0a50ad615fc31b4113888a0fcc302820f105901860068035023a048c0898db3040e13840948db3032a081c00d864f00c20b9a094c12903060cac4b74129836e11ec0ca41139b66081c6a884ad0a361104219827d0226115a091c11d02461e5c0948279119104a610a844501920b12091cdb30bc50476007889302461fec08e8477029a15aa091cdb30c4504761f98aa900362a32089c40709e9040e1b384d104960b6430d831118f2325206bc605103d0326449818310a502c673580c6806b00d4064409586ce06f201ac00d006a031c0918103023a031c04a80b1016e04a4197832b01ae06c408941298656270419784b304ba26c2091c00d006a0a4c04a411d818e02540588867016e09e43c34095818e1a1c432810306560cbc0638083016e273c08980950afe1f32089c7d1138618644d9403582fa00d206bc7c504961f1a01ac00d171a130419589be801b00d4006817d01662682041c35d039900360598083006a27ac01a8083059200344f24083828a00d4041812302a6035c059811281af054c2e180d6810702cc0418df307420932041c0b302fa093413f817d0b86031c041811d058604a41cc809309a20dac0418501034602b403e8ce30356024c268836b010614040d18615025a34346428310835732fc0acc0dd024d04a6059827f025228fc0e388ec825302cc0be80ad04f21fea086c0df1c6d035e06b8129021a025c1a1414f88b62a320a2c035028a02cc0a780ad05f1053e06380ad029e092c19787ee829f02b419587f48297092c4004145828a00d406380b30c7a052a0a6c57f154d052e1648aa8828b00d40a280c706ba02c435d85451519051601a80b30b6103b6259802880a308ac12f403580a200d4064c17d1315014601a814f006a014406480ed1bea195a064c0c9006a0b2405687de819300d406482c9064a2882064c051019209e430981b681930dac280809305b2322414e861309a2020c23683e5062101460288035019202b419287da8193032419580ad0fb1032616c80ad062a07143e94051818e00d4028814b028a03220a5c2c91421014604c803502960144325814506562872028c36909fe024c644829d06ba01440ac414b806a052c0a282791461052e13c8a12828b08540a54035818e053414a803505920aa41b584b3047e0f3415284d303f20f9c0f4846d0356108414f814482070b0c19282ac806b0b2415484b3047e00a40c78093047613fc1048de10bae15e408188d9034a10cc69480d11a0e00d427a423b896608ec1b7854f0c1e0b0c1bd8e4513650ab619789aa85530c9419589ba852b053416483a1047f07144cb414d847e053213fc345041212b42998515197a14641fb423f82fa031c11f827585860c941978abc84b30c94265423f86d6140404984d10106068c1618456836f0cac58641a39912092c30d8ce319ed016603a8058829b05340d18445018d068e0db81a3047e02b4416423f842a080c4c141b7834606dc056820f8f7208f440941b78346083c11e81b6841f08544b3820383060b120d1c0b1018d05360a681a3015a080c1928822840702b431f41a3829a09e40d141d58966073e16e805f19fd068e0e28659064a2c6a0a6c14d015a031c10a82c90676204a0a6c14d04f2031c10a81a3087e33040a582948347085457d814b88b6052a0a6c0ad029a031c0e782c9034620b20e7c32f064a0cac3d787b504961eca0a6c7bb02fa05344c181b7842a052c22d8966834708f432e8afa82fb0b24063414d842a19420a5c71d0a450476676837f18c1043665e84eb127101c6016826a804f009c0db40198032047405b810d00e2052c287814d19a605f453581c704b224320a6c20d0486077c625414b8a8a0476086811d1a2d04e60ef8139047d0476038842300310436712810c813b0274550410d803201c41f88cd304ea2a8204ec9c9030a245a034c00700d101c65138019059a182450c832d13e900660388019013a02c61ae843b1c9d027600c80710162151c04e40b1821a0064038894b01620aa2086c01900e2150404e8071003202c4086814d150104360388541003208241a5810d023a071454a411d821a0c84038854100320fd421b842f095a04746a8863a823b071454c410d80e2150400c8209069633c40588a3b14be1f9c61a80490ac616b452c81d5059a2912076c35d0a8210ec289849f194e074c6fe83890236362c042404583460a0a00cc937008a02cc00c80ed0fba09fc43a401980e20114735801914a202cc44282030a8e03b43f3866b0abe24c461e8995014a2962076c0b7008b177400cc071008a00644f440cf830e060c46a40198032072446e401980e20f2400c8071081a0b241668131019e03b405f8da5021a) (ReplayFast.packedGroup 6 0x2c3db417f80161fe20bec00b105105c6005880282bf002c3ee41598016246a0abc00b1219054e00587a2829f002c47d414d8016245a0a5c00b11e505260058af6828f002c57a4145801620420a1c00b15d905060058a58827f002c54541378016240a096c00b136904a600587ca824b002c4e44123801626e208dc00b133d045e0058ade8223002c412410d80162c1a085c00b14d503e600588ae81d3002c50740e58016231a071c00b154903860058b1e81bb002c57140db80162c8206bc00b13990356005897e8193002c56140c780162b12058c00b156102be00589f48157002c4d640a38016255a04dc00b0172289a04cc43901b5023e08881eb02f502261d88cd8810b140c282808480c30d540304083846e34aa033c1d319910196005893680c3150c0e5405f80162be202dc14f1341002e0be80c700160cbc16189f6805f0cd419f802f061e0bda002c2d7000901661b581f880ab129c0ad404f8b72045a01ac0351311010e2ce80338bb217ba010c18308f5003e0648864801b0374010400b801e00cc00682370016062c102813502ba055c1384033818e003c102800d026a352c00780c7001a04d4625836f09ba11142a7800b06be16f4161830c80170034007836f09ba002a007c00f018d002e00580be801f0b24063804306de013c007805b098201545ba820701220264019800d00b2017c2ea822f031e339c0a18023034a04ec01080ff054a324c2a784bf01a20c7c2c7808b01be247202fc36f038a093a02cc043009e130404c800d00f2175419581c5152d0156021800b0982178a027c0b70087002c1b78043017d012e269833c808709d400680650066010c59182791059010e005803300860894025804f065e18dc1258804809f002c0d88042809720ac4c082770145010e09188c88067031c1ae8033001a0824256851b086606fc0418043009602bc24e404b80160b9c44940438106002c5c6403386fe0e0409f4023831e0a5c01181a48017003402780c70592031c006800b00c202b405984b3046a0dbc033804b00b200cc1cc80d512a6010c02a8cbd168205040868cb51b0e323202ac2350966019c02a81cf004101566c38b35021a05042938dee808700346e081d70236372c071803917ba1e941948c67013500ce11a84b300ce016402580610166153c019805f03ca064402a8175015603dc1a080430041017e11a84b300ce0164030808900be1a3c0d481a703ae05d40bd8ca101c102260478d870111023e11a809319ce069c0d2819b0276023c0104059831e01646b680899bb20082019c089063a07940eb8032809708d42598067012613fc104850f1bc2105c2eb81d504e203a40f8813b00422cd40258c7c80cf0d5c131806708e202c406b82fd05b6057a030c06101c903861fd84f080672d1407080331671035e13180670b5d023e59a804b08d5019629e808e809703e4200812e8017031c164804b00ca00341cc8235168232f40a08d210c2a002c0568cbf196a013c06a8dc103ae37a2032c00d00ca035c025800d00ca052408582c3082612c4186410b809600340498065074208d40858149031e2d7c161830d091e12c4181819f0185042e1b782b48207339c0a140c397b62fb2032c00d0096019408184010252042c27984e5025a04945a680c2825b0e440bc410b88221024200800d0096023c251810a825310242008411001a012c0478d51021707ac18e845314ea39142ba410380ca0034025826101ca13e4251812f01f2139427b40e5846a37642cf4065815a0034027804b001a08d403280e51b5a042c0448103023707940eb80e08217012c03284f881cb13e4085800b197e0392085c23500fa37642cf8dbb016307940eb8de680cb003411a80651b5a0962032c0b10216012c08b8064821700e417f40b189460034025823506de02c46d682b509ee13941f5858e8163012c05882e309ed02c600682350236042c058411b99ca0032085c4b1001a012c11a84f704fa04f40ba410382fe04dc08580071bda039668781a881c338f45a2408987f613ca032c32b121d012e02583a10251012e044800d02060e641f9804f046a019402584491b92051c3558b4d1b810226006810312420e6405680e101ca13ac2768401081204b404281931aa22d24005808900a6361c0d340e58d56046c49c8141094613d2070c00d02060e6402780ad046a37040eb80e103ca13b46f38de881c3003411a8103073237040eb80ad009e02c44908399046a354459e807d00ee11a40a080e1022a0994072413787fe34fc1f0817e8207040c094412d89d610040cc808482530b0c72f4103801a08d41b780b30a9e08241ae8e4f088209c405683ed1b5903a60748239169a0922071cdbb01c207946f340d781ae15ca070c0e31b75035e07a842d00f601d409d8159004103560f2818f026d02c60058de900ab079402a408f83fe24c2027c235012604d4102804f165a0952032c04b1ba9018616c8c7080670e0c1bf84e4801f081c270400d864a0184019800d018e035c12f400d806a0034030800f00660354081822101620194738854b16060cbc2598da7157d019601a8061001e00cc00680b101aa040c1498221011e07fc3da8821104604cc27d81fb00ca1f9465c856b01c2022a081c793016209e446040d5816e0182019c00d006a0354007c0610066)))) (q (q (ReplayFast.packedGroup 6 0x405d8ac9060215240e481c511ee0c8c20684f6816310ac33580491a7502ae08580008137026c16780008137026c56381470001026e00080ab1142071408181c911ea026c1ce8135135d02ae05a80018002031c08880af014703340054095812a002a000c163019200040e280af0392040c0a580fd0792028c055823d0161058e12e81c5020602c400d80ab015e07241ce814a829b13cc25e84f6828f0454178809a8177031c0a3810d029a27ec17081030176071453d414d95820c8455d4147818e051c56582f113f5051e0638147017a29ea0a3c14703ce22920a3c0b5018d04d600d80b9021a07d44aa801d0c9104be05a8018824b068c0e481f0822b0b3c00c410187fa135c231810107dd04460e28102821b05c408680bd0fdd04360868807038a040c0b880b510021e3400d87c503921f541ce879a821b05c4085c1c50752040e52382cf054903be14d838a81c3354c03340df85be012a06cc1d90455027615f823880f307dc0fd81b280b304d4109806702e9012e00c829f060e012c00c80b301c9012e005830d003207a400c829f0096071c0c8404b80320a7c05b82d5197215ac2b08019081a012c1d381cc8097006433582c905ad00e62a5800b8136002c0ff8e0f01c202dc05981110476378c2b5857f0631002e005810b038a083a005c09b0016044401c80ad0475002e00580390475002e06c820f0016049403c809d0096016204ec20f01c20e8c02cc1c90299002e06c820f00f2002c25f84d31ad20382005c0d9041e08540b18231063200643368c9300f6002c04e8b630cf6173c1f3849500b2172a005c231192603bc06c820f042a0c640c481ab002a060c099858302da114c02c800a80f334cc18c400b803203642a780e102c6083c0a3800b08de08f45df80fd035500e606c80a1017e0b8408680390642098a01cc03901c201e4092801b028d00e61038091031e08cc2fe84e30c72341c0dd83e70206108401c8109022a037c0d240d9803202cc05b823b0222008c16d857f0ad60bda011c0bd0045022e032859d0411008e01180b30492036425f84d301160752073c3550031036606c80bd004607aa06cc54b01b208bc12181d71a81036605b802301b2174c05980bd01ce026c23280650492057c10482a303a9039e01182c90135036612080bd0032040c05b802301b2039c06841218322066c0a98373029d040e0b98d0681cf0364011822f02ea10b4080810301ce0b241c0853d08d5040e21680bd08fe0b0c0a681210a7a34fa06cc22f026a00c41d5825481a307a4032815f06e60822011c4dd03fe02dc00f80bd0032040c06885df067a03640b98023092a348c27681210665036606885df01fe02cc0818247060a08bc6c985b70056009411440d1803e03440da81b0804703d407f818f034a036401140d1820602f4059801f031e07fc1178d47034e13642738cd5034a00ec0ba842109d603441e1812e834f02cc0818dcd09b23352081c1ff003e063c2c581ff031e069c11785df01fe0094081433383222dcc0a9412f853204ba0d8c3330a9602f4059823b017a02dc29e80e103620442199c305017a006405980e5066614f406d4333897e022a0e0c22f038100b61ec8353005a3102071c26717aa0e6a06bc0d70236088c07140d78432085406b432f87fa100c042432b89fa13ec06d4329838a0ab2192c1c505690c7e0e4819a82df07240c8411785b238d202dc05b1551032e08b80cb017a2a0a065c117063e032c5738acf186615bc30181c5003635a452981c9136e026c25f816e863f02d4454431d86ca011c268861b09420582065c1170752032a18cc01905b50c562a1834a861f12cc620430d80320a7c183c1c5047108160e4813681fb063c1188093040a00a45cf8b9b0946034407e8396860704fc0e28140842f00640e64017802e0c0c429401783560c1c0c58017129a085c04d82f11ce2260200bc1ab0a9a026c0ff801703560c1c04d82f1130239c40c54307817206aa181c0b503550bfe167894c83171ee4167818a845308a40ff818f0206069217ec0e90492013401a42bf845606cc1b9817e81bf037c15f42fb85520714115412f856604bc5ee814a85f307140e742f7824a02940a342f58236029409f409b83d6026c05a887681370bd44f5809b0c0a1f7a151c2a30cd50bd605e81ea8017002c69a409d80160272067c00b019d0066005801883b3002c0ec42f3801638b2176c00b1a2d0b9e005869085c7002c49242dd8016272a16dc00b16390b5e0058ae085ab002c41342d180162b32160c00b15fd0ae60058994856b002c3f342ad80162772154c00b14a10a960058a44853f002c536429d801629ba14bc00b116d0a560058a5e84ff002c54a4279801626f213bc00b161109d60058b0a84e3002c4b9426580162b62131c00b1625097e0058b1484bb002c44f425980161e52126c00b114d092e00588848493002c43a423f8016224211dc00b118908e60058aa28457002c5404225801629da107c00b154108260058a0283f3002c50f41f1801627a20f5c00b144d07a60058a2883ab002c51541cf801625020e6c00b12f9072e0058850837f002c4b241b78016256a0d9c00b129506ae005897a8353002c48841a3801623720cfc00b11a9066e00588d08333002c41d41958016238a0c9c00b11d1064600589188317) (ReplayFast.packedGroup 6 0x2ba023c40d007a0b3c1d380af000638340ea803501d2006c124403d807a0b2410082cd1c0210340ef85a9013500f61668c7504a100de13a801f01b900160ab801f029d000e07880b3004e18340058115065600dc001803d001a011c0568029011a01ac037827101aa0b9c17181b701fe0a6c22d85970bfe18042b085f10aa61554002406f83060dcc096406b839a060c16e4047801a035c00180ad058a00a201ec2c90015000e056800d0016009c0d682e5022a0cac01b823901ae0b240d9811b026600a4046807901b208ac03783c5085606042af856304f616342c0848d02a20eb415b849b000603142f04037804e002c16480ad001a035c07681150c1a0b340f880ff03aa00d40fc820908b6011414d85b50a45009e00580b3004e07c4088800d015a009c08f80290a0e15dc0ea80350ac2044c2ca80fd0c920192013c0930462063c059806b001a3694013807b007a324c26b84cd008e0a1c1278077059a0b2401b40479736011a01ec03d0cf60b341648074804f01ac006818f015a08c4013807f9bda2f3a035c3a100d501d6657809a80d708c40358d47081a098418582cd0592028c137809a80d702b4118807f00ea1034130806b196a1034130818f059a0a14136809a823f04bc13b811f07420c8412f411f825e07a208ec217016602b4014812f001a0b7408880db0446080c11c41139a66165a05dc0bb04e9044600782cd00ae0224160410d88fa026a085c09b0afa0212081c3e91a160a042f3408597f602145fb410184fe007c11540ff81fa00a40a481bf00160dcc16482d081fb00a40a480e903ea0812064c2dd06e60b8a051c4050d5501460058df3017d00a6064800d0252051400c82d500a2062c01c817f01fa05f42cb85ff0be2028c0af8029092a3402051c039064a05fa028c03902fe01440be80c9001a04a411e814480a3057c02880a3056903f602882b501e30dac0de800a819300e405f4051807207140bf4039807204a40af82ef001500e60af8051007217ca028c0b304b20bcc028818b026603c415a821b00320b5406484fb045a05f465c856b0ada07442c28145009a116c0898a4280a3057c028800a81e3002c113854b0be6057a067c379019d038e1ad856881c30d8c730406d97e601b45fc400197fe00045f940df870a2dea067cbff010a2fe2066c0550c59021e04380cd019e05a40b28c16819f30140b38c08819b305460c816b180d014616f8051017a156c067854b0be602dc16f80bd01be08440668e71056903362a585f3016e02f406f82110ab639c406640cf8496071c0cc40cd838e054a00ec8b9002b0a5c00a884d01721e4406680e2802b21c406788bd052e02f444681151176086405c879101c2007443081871072071400a88810bf617dc19e40e3817a2232067c297017a033c44640e1819a213408a81830039033e14b83a9019d033602a88711176033444081c30239007645d80e1109a086400e8db681c322ec0fb821901c2218426188ac81c322ec10c8467176e21c2067c1c51101033645d81f5039220e2064c1fd03f6062a060c0d506e6037205dc2790b2e050a054c2b9053a165c0a0406f836608ac037811a812f012421582aa812b077c0e980e080030a440004089864e0002042c28f000101b6145800080d30bfc0d9406188ea0222023c085072d004e0098068806f00045f28ca31c39003e04a80b900c2025418e8037070e077c0e9852501e2011c29d8367072a134416382cb059e2d440008cd902ba003c19680cb15de0f4c4df4061812a0e1c0e980470a760d546348d5b095201541638cee806f02541c381e103a603c4023853b006e0d9c26880bb018201841ed809708fa11b4634841f0299018604a80bb01e2011c01b806d01520b3c1638b5100c1030604a804706ce134419b85a5062200ec0548ce281770c7404a40a985960252040c08101fe070204ec2f5047d025601b839503e200dc04a81ad0651025601b8095055901de06782e3030a066a01bc077006e002a047c59b05b218c203bc4d10a7601dc27b80370596011c1ed838703a6077471e841309e60684259852501e20ea405c861d1bda01f618b812680ef0b1c268853b061e13dc1658ca300022f3c68d82b080c300041338e5307ca0a0c01d8c1280af0cb400040558032357400c837501ce006410680c100320de40738019041a0b1c02a80b909fe31a421a80b50062015c5e782f100d9015e02b82a10022323a02ac019041a0c5400c82cb00020b1c073820d01c60de463484350886018413e84f707be0ac2022c2730001003605a800b059202d4005800d059a0002006c0b50016023c11a8dad00fa0a2402280771b4a184c05680b305da1034144801900aa04c425a809d08fe0ca46c9800c80ab0a2400c8c7308be11e402a408f816a002c16482cd03720004047840d026217b4159408f816a002c16482cd037202b40598019046a024c1768101011e02a4061847f18e602ea054c121023e068a047c00108fa121c20180a902f6023c0f28def04ce0ac2061c001051a17b406140c78962128c04740ab8156064a05dc1c9013902be19481f0815707140ca409b8566000200fc2570003007c0008225059e29e200fc0bd0072026c2b580af003e02cc0818cb904b9026e05780390136043400f857f0095026e05c8001016e0892000c0ab0136)) (q (ReplayFast.packedGroup 6 0xfe0708004805b00b4002403d8106001201cc21f000900de0b08004806b0d8c002403385960012017c2c7000900a61bc8004804f0ddc002402386ea0012000c00506f20002010c0cd0081007e05e8004803b02d4002401b82ea05ec62d80d2803302e400240158532026a005c0cf000b002c001c00500360b3c00c82c9005e0b340018015036e08ac168812d004208f412680dd0c26022413240038292073411c82dd0096192400185930796039200ac00500360054167801d0b3a0dcc2f785f9005230f42ac84c1015a02743248034803b0b3c0178005059206fc171801d039e000c0e5803701de114c5c9401d805e006c0e28068800b006c00a82cf001a001405f84c1015d006e00e82cf0036006401780b7007202cc013401d816e006c167801d035a012c164802f0072007c011803d06e606fc171804d05d230f4697402381aa02c402f401f807202840d6804b0a3a007c01b8dbd0bde0bbc045401f835a0dcc025401d80360b3c00c82c9005e02dc01c801f0046000c013801d0a3a00dc1b98149048a0b72013c0e5039602c407c401f8096050405881ce803b006c167803900320b2401782cd0192011414980c101b5006e05b82cf0592006c177820880370b3c164802f05a204b400d80dd00320a4c068401b803602cc1264015859e0b2401782cd02220074013804b0066007c06e81b705a202dc01c803f025a006c0598014807f003410e824c803f0b3401782cf004e012c00e8043003e00fa021c043001a0b3c013804b059a00bc1648033003a011c0e580b7043a00e2023c29b059e009c025801d0b3a17d42d68097007d010e00e80b30085007e0a181bf003e01241574043859e009c02582cd005e0b2400e8111008600da013c01d059e044400c82c90046009c02380db02920b5c16e824501c9011e16482cf022200740118027008e0374168824d003604b2023c02f05920b3c088801d0046009c01b82cd008716742f785fb0176007c1578049007f02dc014403781aa06dc0df81cb048a0b8a019c1410066073a00ec2cf005e0074002803f059e0074002804b06060b241668033038a01441154015859e0b24166801500860932019c29500860aa200ec2cf02220064164802f059a00dc00e80030066011c215859d0bde17d42fd85ad0176007c6ab8123090204fa023c0d5037e0b8c00d81ca803b0b3c0178019022200dc19582c9059a0bec00e803f85f201a200ec01d0b3a007c01f401d8856007201fcc55017500de06d8149039a08e416e811d01e60392019c0dd025a06dc11582d101e6093200ec07901ae14342f785f50bf217ec2d680a91aae0a9c02f8123037e0cc42908133035e1642002c2c9007e008c1678019007a003401782cd00b200140e580d500ca0e7418f4005859e0b341648019005e003401e8023007e0164002847f006600dc00e824d01f2010e00f804e806f006400680330392010c215859d0bde17d42ec85ad00be00dc6ab404381ba05dc0a7403381b603940bb816e800b0b3c16682c9003200bc006803d004600fc00280590066010c6c6816e80870b3c00c82cd0592003401e8023007e0014017832b00b200cc13b814905ae0394169825f09b208bc23184f1018e07a2019c033084a10ac24480dd049a114c643403383e6010c06e824d00661432021c047006e007c021801c808f015c023814280b301a409f822b04720146080804f8856011e14d8472800b0b2401f8023005e0b3c00c82cd0906121c651840d000a072402b827e800b053c0c880050782066a01fc03f00460034345403f807e008c21682cf00dd00fe164813b027a0a840f681d706b6024401e800d059a0b3c04f819d00ba018c0b9803f02060db42f4810c807f02042db8309007d00f663d81d708ca05e411b8d93059e0444006803d01ee18cc07180be807b075c6d18111001a01bc05f402f80b2011c0178465071900be017805902b600f416780470222013c033805100df130409240678b86390c693404785920b3402c815b0bda00bc63a8047090e026a023c05902b600bc01e82c9059e019c037847d07c20e340838109000e011c075406f85920b340178c750185019e0d18d1100dd016602782cd007a0b3c1648483090a019c0068059017e17b403a806b000a2fca03ac15509820eba033c2c9059e0b3401e802f18ea013c23c8483090a10e42188067018601be0a78137033e0a6c03740678222359c65e81ef1a5a04140038e430129016670580de809f00bc01e82c9059a0af42a582df18ea34f40828107000e109408540458006082407482fd04920a6c11080a7071615b422d855503aa0aec0288429008a07e2017c04f059e00f4164814f026e0a6c02c819f059a01d4241847d090e01bc088806702b614bc19f83351c6a00ba03ac2c9059e00f40a78137053601640cf80750a7201ba03ac2c9059e00f40a78137053601640cf806f05920b3c01e814f026e0a6c02c819f059a01d40cc838b009a0294229856d0912021c2aa84390862076c15d8045035101d616782cd0c2602240d4406f82b2116c1c58199000602cc055406b818631d42c74047831e00c424183e1065e019c5b181970b0d00f616682c900d611e40ad85ed013211fc01e820b02ba011c09c8d0b021900f601e806b08f2330416780bf000602ba035c40d007a0b3c1d380471726) (q (ReplayFast.packedGroup 4 0x9a41d2837f000e0a0c042805701f500060138023001a00040178003006600141df82eb04d600240038cad004a326c6ce84910a02078c0f6801b08dd00160018019005200bc019800d0bda002c00080cb000a00440078c5b005900460ad801701122bcc40f80b1162d00360198043000200bc0198ce3002232b401380190076342c01a810f00620c2430d807e801700040178003006600a40108ced18fa08dc01e800b1932113412d80e700e6075c2748014801700cc0178003000200846768c7d046e01540308cd90776005463a8cc6800300340178003006600042f68029001601ac63a81790256046446b4001801a0002005c033001500060198000801b007c0018033001a0f7c1ee83e10052008c01c840102f2004c02b8089003a244c047890e803b05e400e8bcd06362faa00ec1c900b5004e02b8089137e00dc4e2400d800600cc0068413076a00a40368d1b17a50036204800d006600bc0148023003a00640138045007e2f3c0158c7518f2049c6f68117002500ae02085a71a9e014c6f6802b00f900fe01780331a3601b4133804705b200fa022c4091cce01b4038826b04a62f3a006c045081200cc0c6800d005e00a40bc80f500da011e038826b19c22f3a022c033031a000c20983b5008700a4036400587f20012020c3130009) (ReplayFast.packedGroup 0 0xbc0018033001600342f6815b0052009c0008ca304ce))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19436 : (runProg 6 (evenMask 217) (s19436,get4 s19436 0) p19436).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [14, 19] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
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
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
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
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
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
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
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
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  intro h12 h26 h28 h44 h46 h47 h56 h64 h72 h76 h80 h88 h103 h104 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u71 := (R u104 (R u80 (R u72 Z388 72) 80) 104)
  have u70 := (R u104 (R u80 (R u72 Z394 72) 80) 104)
  have u68 := (R u104 (R u80 (R u72 Z397 72) 80) 104)
  have u11 := (R u44 (R u28 (R u12 Z575 12) 28) 44)
  have u10 := (R u44 (R u28 (R u12 Z581 12) 28) 44)
  have u16 := (R u44 (R u28 (R u12 Z584 12) 28) 44)
  have u4 := (R u44 (R u28 (R u12 Z585 12) 28) 44)
  have u92 := (R u28 Z1413 28)
  have u29 := Z1466
  have u93 := Z1467
  have u40 := (R u104 Z2030 104)
  have u108 := (R u44 Z2242 44)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s19436 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z5149 u103 103),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u93 Z1528 93),(R Z5619 u26 26),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u124 Z2663 124),(R (R (R Z6877 u4 4) u64 64) u68 68),(R u124 Z2663 124),(R u124 Z2663 124)⟩,Z3884⟩,⟨⟨Z558,Z5251,Z558,Z558⟩,⟨(R Z1813 u103 103),Z5720,(R Z1813 u103 103),(R Z1813 u103 103)⟩,Z2877,(R Z4320 u26 26)⟩,⟨⟨Z980,Z5389,Z980,Z980⟩,⟨Z2189,(R Z5839 u56 56),Z2189,Z2189⟩,(R u109 (R u93 Z3147 93) 109),Z4532⟩,⟨⟨Z1202,(R Z5504 u56 56),Z1202,Z1202⟩,⟨(R u113 Z2507 113),(R Z6180 u10 10),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3531,Z4731⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5181,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u29 Z1567 29),(R (R Z5639 u26 26) u56 56),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2720 113),(R (R Z7511 u64 64) u88 88),(R u113 Z2720 113),(R u113 Z2720 113)⟩,(R Z4174 u56 56)⟩,⟨⟨Z724,(R Z5273 u56 56),Z724,Z724⟩,⟨(R Z1920 u103 103),(R Z5743 u56 56),(R Z1920 u103 103),(R Z1920 u103 103)⟩,(R u124 Z2975 124),Z4367⟩,⟨⟨(R u28 Z1004 28),Z5422,(R u28 Z1004 28),(R u28 Z1004 28)⟩,⟨(R u44 (R u12 Z2246 12) 44),Z5868,(R u44 (R u12 Z2246 12) 44),(R u44 (R u12 Z2246 12) 44)⟩,(R (R Z3234 u47 47) u64 64),(R Z4573 u56 56)⟩,⟨⟨Z1353,(R Z5538 u56 56),Z1353,Z1353⟩,⟨(R u49 Z2524 49),Z6440,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3635,Z5082⟩⟩,⟨⟨⟨(R u1 Z195 1),Z5207,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u80 Z1648 80),Z5662,(R u80 Z1648 80),(R u80 Z1648 80)⟩,Z2777,Z4208⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5301,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u104 Z2068 104),Z5778,(R u104 Z2068 104),(R u104 Z2068 104)⟩,Z3012,(R Z4426 u26 26)⟩,⟨⟨Z1095,Z5449,Z1095,Z1095⟩,⟨(R u109 Z2319 109),(R (R Z5990 u4 4) u68 68),(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R u124 Z3301 124),(R (R Z4636 u56 56) u103 103)⟩,⟨⟨Z1412,Z5570,Z1412,Z1412⟩,⟨(R u113 Z2557 113),(R (R (R Z6721 u4 4) u68 68) u70 70),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3741,Z5103⟩⟩,⟨⟨⟨Z502,Z5228,Z502,Z502⟩,⟨Z1755,(R Z5689 u56 56),Z1755,Z1755⟩,Z2818,(R Z4262 u26 26)⟩,⟨⟨Z925,Z5357,Z925,Z925⟩,⟨(R u109 Z2128 109),Z5809,(R u109 Z2128 109),(R u109 Z2128 109)⟩,Z3043,Z4469⟩,⟨⟨(R (R Z1147 u70 70) u88 88),Z5480,(R (R Z1147 u70 70) u88 88),(R (R Z1147 u70 70) u88 88)⟩,⟨(R u109 Z2365 109),(R (R Z6030 u70 70) u71 71),(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3452,Z4687⟩,⟨⟨(R u93 Z1491 93),(R Z5597 u26 26),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2605 113),(R (R Z6814 u4 4) u68 68),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3842,(R Z5126 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5159,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u93 Z1533 93),(R Z5624 u26 26),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u124 Z2669 124),(R (R Z7064 u11 11) u71 71),(R u124 Z2669 124),(R u124 Z2669 124)⟩,Z4126⟩,⟨⟨(R Z562 u76 76),Z5259,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1818,(R Z5726 u103 103),Z1818,Z1818⟩,(R Z2888 u88 88),Z4334⟩,⟨⟨Z985,(R Z5396 u103 103),Z985,Z985⟩,⟨Z2229,Z5845,Z2229,Z2229⟩,(R (R Z3179 u46 46) u64 64),(R Z4539 u56 56)⟩,⟨⟨(R (R Z1224 u8 8) u56 56),(R Z5516 u26 26),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u113 Z2511 113),Z6350,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3547,(R Z5060 u26 26)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5186,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u93 Z1581 93),(R Z5645 u26 26),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2751,(R (R Z7684 u64 64) u88 88),Z2751,Z2751⟩,Z4184⟩,⟨⟨(R u80 Z757 80),(R Z5281 u56 56),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R (R Z1946 u40 40) u46 46),(R Z5749 u56 56),(R (R Z1946 u40 40) u46 46),(R (R Z1946 u40 40) u46 46)⟩,(R u124 Z2983 124),Z4376⟩,⟨⟨(R (R Z1037 u88 88) u92 92),Z5430,(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨(R u44 Z2253 44),(R (R (R Z5958 u4 4) u68 68) u71 71),(R u44 Z2253 44),(R u44 Z2253 44)⟩,Z3258,Z4588⟩,⟨⟨(R Z1357 u92 92),Z5544,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u49 Z2529 49),Z6552,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3649,Z5088⟩⟩,⟨⟨⟨Z267,Z5211,Z267,Z267⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5671,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,Z2782,Z4227⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5308 u56 56),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u104 (R u72 Z2072 72) 104),(R Z5785 u56 56),(R u104 (R u72 Z2072 72) 104),(R u104 (R u72 Z2072 72) 104)⟩,(R u124 Z3026 124),(R Z4444 u26 26)⟩,⟨⟨Z1114,Z5458,Z1114,Z1114⟩,⟨(R u109 Z2323 109),(R (R Z6006 u4 4) u68 68),(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R u124 Z3307 124),Z4652⟩,⟨⟨(R u28 (R u12 Z1430 12) 28),(R Z5577 u56 56),(R u28 (R u12 Z1430 12) 28),(R u28 (R u12 Z1430 12) 28)⟩,⟨(R u49 Z2576 49),(R (R (R (R Z6730 u4 4) u64 64) u68 68) u70 70),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3762,Z5109⟩⟩,⟨⟨⟨(R Z506 u76 76),(R Z5235 u26 26),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1760,Z5697,Z1760,Z1760⟩,Z2831,(R Z4282 u103 103)⟩,⟨⟨Z932,Z5368,Z932,Z932⟩,⟨(R u44 Z2150 44),Z5816,(R u44 Z2150 44),(R u44 Z2150 44)⟩,(R u124 Z3080 124),Z4495⟩,⟨⟨Z1158,(R Z5486 u103 103),Z1158,Z1158⟩,⟨(R u109 Z2421 109),(R (R Z6056 u70 70) u88 88),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3460,(R Z4695 u56 56)⟩,⟨⟨(R u93 Z1495 93),(R Z5603 u26 26),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2615 113),(R (R (R Z6823 u4 4) u68 68) u88 88),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3861,(R Z5134 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5167 u103 103),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1553,(R (R (R Z5628 u26 26) u56 56) u103 103),Z1553,Z1553⟩,⟨(R u124 Z2674 124),(R (R Z7175 u10 10) u11 11),(R u124 Z2674 124),(R u124 Z2674 124)⟩,Z4150⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5263,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u44 Z1832 44),(R Z5731 u103 103),(R u44 Z1832 44),(R u44 Z1832 44)⟩,(R u113 Z2927 113),Z4349⟩,⟨⟨Z990,Z5403,Z990,Z990⟩,⟨(R Z2236 u108 108),Z5852,(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3195,Z4551⟩,⟨⟨(R u93 Z1286 93),Z5525,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u113 Z2515 113),Z6380,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3596,Z5066⟩⟩,⟨⟨⟨Z88,Z5193,Z88,Z88⟩,⟨(R u93 Z1591 93),(R Z5652 u26 26),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2764,(R Z7786 u64 64),Z2764,Z2764⟩,Z4190⟩,⟨⟨(R u80 Z807 80),(R (R Z5288 u56 56) u103 103),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u104 Z1951 104),(R Z5763 u103 103),(R u104 Z1951 104),(R u104 Z1951 104)⟩,(R u124 Z2987 124),Z4404⟩,⟨⟨(R (R (R Z1041 u68 68) u88 88) u92 92),(R Z5434 u26 26),(R (R (R Z1041 u68 68) u88 88) u92 92),(R (R (R Z1041 u68 68) u88 88) u92 92)⟩,⟨(R u45 Z2310 45),(R (R (R Z5966 u4 4) u11 11) u68 68),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3263,Z4614⟩,⟨⟨(R u28 Z1369 28),Z5549,(R u28 Z1369 28),(R u28 Z1369 28)⟩,⟨(R u113 Z2549 113),Z6584,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3680,(R Z5094 u103 103)⟩⟩,⟨⟨⟨(R u65 Z434 65),Z5217,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5675,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,Z2786,(R Z4239 u56 56)⟩,⟨⟨Z906,Z5322,Z906,Z906⟩,⟨(R u104 (R Z2077 u103 103) 104),(R Z5794 u103 103),(R u104 (R Z2077 u103 103) 104),(R u104 (R Z2077 u103 103) 104)⟩,(R u124 Z3031 124),(R Z4451 u26 26)⟩,⟨⟨Z1120,Z5463,Z1120,Z1120⟩,⟨(R u109 Z2328 109),(R (R Z6014 u4 4) u68 68),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3318,(R Z4660 u56 56)⟩,⟨⟨(R u29 Z1483 29),(R Z5583 u56 56),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u49 Z2587 49),(R (R (R (R Z6763 u4 4) u10 10) u64 64) u68 68),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3771,Z5114⟩⟩,⟨⟨⟨Z510,(R Z5240 u26 26),Z510,Z510⟩,⟨Z1765,(R Z5703 u56 56),Z1765,Z1765⟩,(R Z2838 u103 103),Z4296⟩,⟨⟨Z959,Z5376,Z959,Z959⟩,⟨Z2180,(R Z5821 u103 103),Z2180,Z2180⟩,(R u124 (R Z3100 u92 92) 124),Z4506⟩,⟨⟨Z1174,Z5493,Z1174,Z1174⟩,⟨(R (R (R (R (R Z2459 u16 16) u40 40) u46 46) u47 47) u64 64),(R Z6116 u71 71),(R (R (R (R (R Z2459 u16 16) u40 40) u46 46) u47 47) u64 64),(R (R (R (R (R Z2459 u16 16) u40 40) u46 46) u47 47) u64 64)⟩,Z3467,Z4707⟩,⟨⟨(R u93 Z1499 93),(R Z5608 u26 26),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2628,(R (R Z6842 u4 4) u68 68),Z2628,Z2628⟩,Z3874,Z5139⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5172,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u29 Z1557 29),(R Z5633 u26 26),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2708 113),(R (R Z7339 u11 11) u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z4164⟩,⟨⟨Z671,Z5268,Z671,Z671⟩,⟨(R (R Z1868 u68 68) u108 108),Z5738,(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,Z2963,(R Z4354 u56 56)⟩,⟨⟨Z996,Z5410,Z996,Z996⟩,⟨(R Z2240 u108 108),(R Z5859 u56 56),(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3208,Z4564⟩,⟨⟨(R u93 Z1299 93),Z5531,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u113 Z2519 113),(R Z6404 u88 88),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3618,Z5071⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5201,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u93 Z1595 93),Z5657,(R u93 Z1595 93),(R u93 Z1595 93)⟩,Z2773,(R Z4202 u26 26)⟩,⟨⟨(R u80 (R u72 Z818 72) 80),(R Z5294 u56 56),(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,⟨(R (R Z1998 u40 40) u47 47),(R Z5770 u56 56),(R (R Z1998 u40 40) u47 47),(R (R Z1998 u40 40) u47 47)⟩,Z2991,Z4415⟩,⟨⟨(R u93 Z1077 93),(R (R Z5439 u26 26) u56 56),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u109 Z2315 109),(R (R Z5978 u4 4) u68 68),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u124 Z3295 124),Z4620⟩,⟨⟨(R Z1408 u92 92),(R Z5561 u103 103),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u113 Z2553 113),Z6676,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3733,(R Z5098 u56 56)⟩⟩,⟨⟨⟨Z455,Z5223,Z455,Z455⟩,⟨Z1735,(R Z5682 u103 103),Z1735,Z1735⟩,Z2805,Z4251⟩,⟨⟨Z921,(R Z5340 u26 26),Z921,Z921⟩,⟨(R u109 Z2110 109),Z5802,(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R u124 Z3035 124),(R Z4462 u26 26)⟩,⟨⟨(R Z1143 u88 88),(R Z5473 u103 103),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u109 Z2361 109),(R (R Z6022 u4 4) u68 68),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3339,Z4675⟩,⟨⟨(R u93 Z1487 93),(R Z5589 u26 26),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u49 Z2591 49),(R (R Z6800 u4 4) u68 68),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3813,(R Z5120 u26 26)⟩⟩,⟨⟨⟨Z554,(R Z5245 u26 26),Z554,Z554⟩,⟨Z1788,(R Z5713 u56 56),Z1788,Z1788⟩,(R u104 Z2869 104),Z4312⟩,⟨⟨Z969,(R Z5382 u103 103),Z969,Z969⟩,⟨(R Z2185 u108 108),(R Z5831 u103 103),(R Z2185 u108 108),(R Z2185 u108 108)⟩,(R u124 (R (R Z3104 u92 92) u108 108) 124),Z4512⟩,⟨⟨(R (R Z1197 u71 71) u88 88),Z5498,(R (R Z1197 u71 71) u88 88),(R (R Z1197 u71 71) u88 88)⟩,⟨(R u104 (R u80 Z2481 80) 104),(R Z6154 u71 71),(R u104 (R u80 Z2481 80) 104),(R u104 (R u80 Z2481 80) 104)⟩,Z3493,(R Z4718 u56 56)⟩,⟨⟨(R u29 Z1508 29),(R Z5615 u26 26),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R (R Z2653 u56 56) u60 60),(R (R (R Z6855 u4 4) u64 64) u68 68),(R (R Z2653 u56 56) u60 60),(R (R Z2653 u56 56) u60 60)⟩,Z3879,Z5143⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5152,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u93 Z1530 93),(R Z5620 u26 26),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u124 Z2665 124),(R (R (R Z6882 u4 4) u64 64) u68 68),(R u124 Z2665 124),(R u124 Z2665 124)⟩,Z3885⟩,⟨⟨(R Z559 u76 76),Z5252,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R Z1814 u103 103),(R Z5721 u56 56),(R Z1814 u103 103),(R Z1814 u103 103)⟩,(R u104 Z2878 104),Z4322⟩,⟨⟨Z982,(R Z5392 u103 103),Z982,Z982⟩,⟨(R u44 Z2197 44),Z5841,(R u44 Z2197 44),(R u44 Z2197 44)⟩,(R u109 (R u93 Z3150 93) 109),Z4535⟩,⟨⟨Z1203,(R Z5505 u56 56),Z1203,Z1203⟩,⟨(R u113 Z2508 113),(R Z6228 u10 10),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3536,Z4732⟩⟩,⟨⟨⟨Z35,Z5182,Z35,Z35⟩,⟨(R u29 Z1568 29),(R Z5641 u26 26),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2731,(R (R Z7577 u64 64) u88 88),Z2731,Z2731⟩,(R Z4175 u56 56)⟩,⟨⟨(R (R (R Z747 u11 11) u16 16) u47 47),Z5275,(R (R (R Z747 u11 11) u16 16) u47 47),(R (R (R Z747 u11 11) u16 16) u47 47)⟩,⟨Z1924,Z5745,Z1924,Z1924⟩,(R u124 Z2976 124),Z4368⟩,⟨⟨(R u28 Z1007 28),Z5425,(R u28 Z1007 28),(R u28 Z1007 28)⟩,⟨(R u44 Z2247 44),(R Z5871 u56 56),(R u44 Z2247 44),(R u44 Z2247 44)⟩,(R (R Z3235 u47 47) u64 64),(R Z4575 u56 56)⟩,⟨⟨(R Z1354 u92 92),Z5540,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u49 Z2525 49),(R Z6472 u88 88),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3639,Z5083⟩⟩,⟨⟨⟨(R (R Z244 u70 70) u71 71),Z5208,(R (R Z244 u70 70) u71 71),(R (R Z244 u70 70) u71 71)⟩,⟨(R (R Z1654 u88 88) u92 92),Z5666,(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,Z2778,Z4211⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5302,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u104 (R u72 Z2069 72) 104),(R Z5779 u56 56),(R u104 (R u72 Z2069 72) 104),(R u104 (R u72 Z2069 72) 104)⟩,Z3017,(R Z4430 u26 26)⟩,⟨⟨Z1107,(R Z5450 u56 56),Z1107,Z1107⟩,⟨(R u109 Z2320 109),(R (R Z5992 u4 4) u68 68),(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R u124 Z3302 124),(R Z4643 u103 103)⟩,⟨⟨(R u28 Z1418 28),Z5571,(R u28 Z1418 28),(R u28 Z1418 28)⟩,⟨(R u113 Z2558 113),(R (R (R Z6722 u4 4) u68 68) u70 70),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3756,Z5104⟩⟩,⟨⟨⟨Z503,Z5229,Z503,Z503⟩,⟨Z1756,Z5692,Z1756,Z1756⟩,Z2820,Z4266⟩,⟨⟨Z927,Z5358,Z927,Z927⟩,⟨Z2133,Z5810,Z2133,Z2133⟩,Z3044,Z4470⟩,⟨⟨Z1148,(R Z5482 u103 103),Z1148,Z1148⟩,⟨(R u109 Z2409 109),(R Z6046 u70 70),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3455,Z4688⟩,⟨⟨(R u93 Z1492 93),(R Z5598 u26 26),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2612 113),(R (R (R Z6817 u4 4) u64 64) u68 68),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3847,Z5129⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5161 u56 56),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u93 Z1534 93),(R (R Z5625 u26 26) u103 103),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u124 Z2671 124),(R (R Z7106 u64 64) u71 71),(R u124 Z2671 124),(R u124 Z2671 124)⟩,(R Z4138 u26 26)⟩,⟨⟨(R Z563 u76 76),(R Z5260 u103 103),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u44 Z1820 44),(R Z5727 u103 103),(R u44 Z1820 44),(R u44 Z1820 44)⟩,(R u49 Z2895 49),Z4336⟩,⟨⟨Z986,Z5397,Z986,Z986⟩,⟨Z2232,Z5846,Z2232,Z2232⟩,(R (R Z3181 u46 46) u64 64),(R Z4540 u56 56)⟩,⟨⟨(R (R Z1227 u8 8) u56 56),(R (R Z5517 u26 26) u56 56),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u113 Z2512 113),(R Z6356 u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3553,Z5062⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5188 u56 56),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u93 Z1582 93),(R Z5646 u26 26),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2754,(R Z7740 u64 64),Z2754,Z2754⟩,Z4186⟩,⟨⟨(R Z776 u71 71),Z5284,(R Z776 u71 71),(R Z776 u71 71)⟩,⟨(R (R Z1948 u40 40) u46 46),Z5752,(R (R Z1948 u40 40) u46 46),(R (R Z1948 u40 40) u46 46)⟩,(R u124 Z2984 124),Z4384⟩,⟨⟨(R (R Z1038 u68 68) u88 88),(R Z5431 u26 26),(R (R Z1038 u68 68) u88 88),(R (R Z1038 u68 68) u88 88)⟩,⟨(R u44 (R u12 Z2255 12) 44),(R (R (R Z5960 u4 4) u68 68) u71 71),(R u44 (R u12 Z2255 12) 44),(R u44 (R u12 Z2255 12) 44)⟩,Z3259,Z4602⟩,⟨⟨(R Z1359 u92 92),Z5545,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u49 Z2530 49),Z6556,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3672,Z5090⟩⟩,⟨⟨⟨(R Z270 u8 8),(R Z5214 u103 103),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5672 u103 103),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,Z2783,Z4231⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5309 u56 56),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u104 (R u72 Z2074 72) 104),Z5788,(R u104 (R u72 Z2074 72) 104),(R u104 (R u72 Z2074 72) 104)⟩,(R u124 Z3028 124),(R Z4445 u26 26)⟩,⟨⟨Z1116,Z5459,Z1116,Z1116⟩,⟨(R u109 Z2324 109),(R (R Z6008 u4 4) u68 68),(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R u124 Z3308 124),Z4655⟩,⟨⟨(R u29 Z1468 29),Z5579,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u49 Z2578 49),(R (R (R Z6742 u4 4) u68 68) u71 71),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3763,Z5110⟩⟩,⟨⟨⟨(R Z507 u76 76),(R Z5236 u26 26),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1761,(R Z5698 u56 56),Z1761,Z1761⟩,(R Z2834 u103 103),Z4288⟩,⟨⟨Z933,(R Z5369 u56 56),Z933,Z933⟩,⟨Z2170,(R Z5817 u103 103),Z2170,Z2170⟩,(R u124 Z3083 124),Z4496⟩,⟨⟨Z1167,(R Z5487 u103 103),Z1167,Z1167⟩,⟨(R u109 Z2424 109),(R Z6082 u70 70),(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3462,(R Z4696 u56 56)⟩,⟨⟨(R u93 Z1496 93),(R (R Z5604 u26 26) u56 56),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2616 113),(R (R (R Z6825 u4 4) u68 68) u88 88),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3866,Z5136⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5168 u56 56) u103 103),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u29 Z1554 29),(R (R Z5630 u26 26) u103 103),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2677,(R (R (R Z7176 u10 10) u11 11) u88 88),Z2677,Z2677⟩,Z4151⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z5264 u56 56),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u104 Z1845 104),Z5732,(R u104 Z1845 104),(R u104 Z1845 104)⟩,Z2942,Z4350⟩,⟨⟨(R u28 Z991 28),(R Z5404 u56 56),(R u28 Z991 28),(R u28 Z991 28)⟩,⟨(R Z2237 u108 108),(R Z5853 u56 56),(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3205,Z4552⟩,⟨⟨(R u93 Z1287 93),Z5526,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u113 Z2516 113),Z6382,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3614,Z5067⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5194,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u93 Z1592 93),Z5654,(R u93 Z1592 93),(R u93 Z1592 93)⟩,Z2768,Z4194⟩,⟨⟨(R u80 (R u72 Z811 72) 80),(R Z5290 u103 103),(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨(R u104 Z1962 104),(R (R Z5764 u56 56) u103 103),(R u104 Z1962 104),(R u104 Z1962 104)⟩,(R u124 Z2988 124),(R Z4406 u56 56)⟩,⟨⟨(R u29 Z1044 29),(R (R Z5435 u26 26) u103 103),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R (R (R u45 Z2312 45) u46 46) u47 47),(R (R (R Z5968 u4 4) u11 11) u68 68),(R (R (R u45 Z2312 45) u46 46) u47 47),(R (R (R u45 Z2312 45) u46 46) u47 47)⟩,(R u124 Z3291 124),Z4616⟩,⟨⟨Z1375,Z5550,Z1375,Z1375⟩,⟨(R u113 Z2550 113),(R Z6598 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3682,Z5095⟩⟩,⟨⟨⟨(R u65 Z441 65),(R Z5218 u56 56),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5676 u56 56),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z2787,Z4246⟩,⟨⟨(R Z907 u26 26),Z5334,(R Z907 u26 26),(R Z907 u26 26)⟩,⟨(R u45 Z2084 45),(R Z5795 u103 103),(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u124 Z3032 124),(R Z4452 u26 26)⟩,⟨⟨Z1128,Z5464,Z1128,Z1128⟩,⟨(R u109 Z2356 109),(R (R Z6016 u4 4) u68 68),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3325,Z4667⟩,⟨⟨(R u93 Z1484 93),Z5586,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u49 Z2588 49),(R (R (R (R Z6778 u4 4) u11 11) u64 64) u68 68),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3773,(R Z5115 u26 26)⟩⟩,⟨⟨⟨(R Z511 u76 76),(R Z5241 u26 26),(R Z511 u76 76),(R Z511 u76 76)⟩,⟨Z1770,Z5707,Z1770,Z1770⟩,(R Z2839 u103 103),(R Z4298 u56 56)⟩,⟨⟨Z960,Z5377,Z960,Z960⟩,⟨Z2182,(R (R Z5824 u56 56) u103 103),Z2182,Z2182⟩,(R u124 (R (R Z3101 u92 92) u108 108) 124),Z4507⟩,⟨⟨Z1187,Z5494,Z1187,Z1187⟩,⟨(R u104 Z2469 104),(R Z6118 u71 71),(R u104 Z2469 104),(R u104 Z2469 104)⟩,Z3488,(R Z4714 u56 56)⟩,⟨⟨(R u29 Z1502 29),(R Z5611 u26 26),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R (R Z2649 u56 56) u60 60),(R (R (R Z6847 u4 4) u64 64) u68 68),(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩,Z3875,(R Z5140 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5174 u56 56),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u29 Z1564 29),(R (R Z5634 u26 26) u56 56),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2713 113),Z7495,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z4170⟩,⟨⟨(R (R (R Z694 u10 10) u16 16) u46 46),(R Z5269 u103 103),(R (R (R Z694 u10 10) u16 16) u46 46),(R (R (R Z694 u10 10) u16 16) u46 46)⟩,⟨(R u45 Z1873 45),(R Z5739 u56 56),(R u45 Z1873 45),(R u45 Z1873 45)⟩,(R (R Z2970 u26 26) u60 60),Z4362⟩,⟨⟨(R u28 Z998 28),Z5411,(R u28 Z998 28),(R u28 Z998 28)⟩,⟨Z2241,Z5862,Z2241,Z2241⟩,Z3209,Z4567⟩,⟨⟨Z1341,Z5535,Z1341,Z1341⟩,⟨(R u113 Z2521 113),Z6426,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3619,Z5078⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5203,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1606,Z5658,Z1606,Z1606⟩,Z2774,(R Z4203 u26 26)⟩,⟨⟨(R u80 Z819 80),Z5296,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R (R Z1999 u40 40) u47 47),Z5773,(R (R Z1999 u40 40) u47 47),(R (R Z1999 u40 40) u47 47)⟩,Z2992,Z4416⟩,⟨⟨(R u93 Z1082 93),(R Z5442 u26 26),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u109 Z2316 109),(R (R Z5980 u4 4) u68 68),(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u124 Z3296 124),(R Z4631 u103 103)⟩,⟨⟨(R Z1409 u92 92),Z5566,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u113 Z2554 113),Z6680,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3735,Z5100⟩⟩,⟨⟨⟨Z491,Z5224,Z491,Z491⟩,⟨Z1736,(R Z5685 u103 103),Z1736,Z1736⟩,Z2807,Z4252⟩,⟨⟨Z922,(R Z5342 u26 26),Z922,Z922⟩,⟨(R u109 Z2115 109),(R Z5803 u56 56),(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z3037,(R Z4463 u26 26)⟩,⟨⟨(R (R Z1144 u70 70) u88 88),Z5476,(R (R Z1144 u70 70) u88 88),(R (R Z1144 u70 70) u88 88)⟩,⟨(R u109 Z2362 109),(R (R Z6024 u4 4) u68 68),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3375,(R Z4678 u56 56)⟩,⟨⟨(R u93 Z1488 93),(R Z5592 u26 26),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2602 113),(R (R (R Z6805 u4 4) u64 64) u68 68),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3816,(R Z5121 u26 26)⟩⟩,⟨⟨⟨Z555,(R Z5246 u26 26),Z555,Z555⟩,⟨Z1789,Z5716,Z1789,Z1789⟩,Z2871,Z4314⟩,⟨⟨Z970,Z5385,Z970,Z970⟩,⟨(R Z2186 u108 108),(R (R Z5833 u56 56) u103 103),(R Z2186 u108 108),(R Z2186 u108 108)⟩,(R u45 (R u29 Z3115 29) 45),Z4516⟩,⟨⟨(R (R Z1198 u71 71) u88 88),(R Z5499 u56 56),(R (R Z1198 u71 71) u88 88),(R (R Z1198 u71 71) u88 88)⟩,⟨(R u49 Z2490 49),(R Z6156 u71 71),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3498,(R Z4719 u56 56)⟩,⟨⟨(R u29 Z1509 29),(R Z5616 u26 26),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R (R Z2654 u56 56) u60 60),(R (R Z6869 u4 4) u68 68),(R (R Z2654 u56 56) u60 60),(R (R Z2654 u56 56) u60 60)⟩,Z3880,(R Z5144 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z5153 u56 56),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u93 Z1531 93),(R (R Z5621 u26 26) u56 56),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2667,(R (R Z7055 u11 11) u71 71),Z2667,Z2667⟩,Z4122⟩,⟨⟨(R Z560 u76 76),Z5253,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨Z1815,Z5723,Z1815,Z1815⟩,(R u104 Z2880 104),Z4326⟩,⟨⟨Z983,(R (R Z5393 u56 56) u103 103),Z983,Z983⟩,⟨Z2203,Z5842,Z2203,Z2203⟩,(R u109 (R u93 Z3151 93) 109),Z4536⟩,⟨⟨Z1206,(R Z5512 u26 26),Z1206,Z1206⟩,⟨(R u113 Z2509 113),(R Z6240 u11 11),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3540,Z5058⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5183 u56 56),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u29 Z1569 29),(R Z5642 u26 26),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨Z2734,(R Z7622 u64 64),Z2734,Z2734⟩,(R Z4176 u56 56)⟩,⟨⟨(R (R Z748 u16 16) u47 47),Z5276,(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,⟨Z1943,Z5746,Z1943,Z1943⟩,Z2978,(R Z4370 u26 26)⟩,⟨⟨Z1019,Z5426,Z1019,Z1019⟩,⟨(R u44 (R u12 Z2249 12) 44),(R (R (R Z5954 u4 4) u68 68) u70 70),(R u44 (R u12 Z2249 12) 44),(R u44 (R u12 Z2249 12) 44)⟩,(R Z3237 u47 47),(R Z4576 u56 56)⟩,⟨⟨(R Z1355 u92 92),Z5541,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u49 Z2526 49),(R Z6476 u88 88),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3642,(R Z5084 u56 56)⟩⟩,⟨⟨⟨Z256,(R Z5209 u26 26),Z256,Z256⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5667,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z2780,Z4212⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5303 u56 56),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u104 Z2070 104),Z5782,(R u104 Z2070 104),(R u104 Z2070 104)⟩,Z3018,(R Z4436 u26 26)⟩,⟨⟨Z1108,Z5452,Z1108,Z1108⟩,⟨(R u109 Z2321 109),(R (R Z5994 u4 4) u68 68),(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R u124 Z3303 124),(R Z4644 u103 103)⟩,⟨⟨(R u28 (R u12 Z1419 12) 28),(R Z5573 u56 56),(R u28 (R u12 Z1419 12) 28),(R u28 (R u12 Z1419 12) 28)⟩,⟨Z2574,(R (R (R Z6725 u4 4) u68 68) u70 70),Z2574,Z2574⟩,Z3758,Z5105⟩⟩,⟨⟨⟨Z504,(R Z5231 u56 56),Z504,Z504⟩,⟨Z1757,(R Z5694 u56 56),Z1757,Z1757⟩,Z2822,Z4270⟩,⟨⟨Z929,(R Z5359 u56 56),Z929,Z929⟩,⟨Z2136,(R Z5812 u56 56),Z2136,Z2136⟩,Z3051,Z4472⟩,⟨⟨Z1154,(R Z5483 u103 103),Z1154,Z1154⟩,⟨(R u109 Z2411 109),(R Z6048 u70 70),(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3456,Z4691⟩,⟨⟨(R u93 Z1493 93),(R Z5599 u26 26),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2613 113),(R (R (R Z6819 u4 4) u68 68) u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3854,Z5132⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5164,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u93 Z1535 93),(R (R Z5626 u26 26) u103 103),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u124 Z2672 124),(R (R (R Z7117 u64 64) u71 71) u88 88),(R u124 Z2672 124),(R u124 Z2672 124)⟩,(R Z4140 u26 26)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5261,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1821,(R (R Z5728 u56 56) u103 103),Z1821,Z1821⟩,(R u49 Z2902 49),(R Z4338 u103 103)⟩,⟨⟨Z988,Z5398,Z988,Z988⟩,⟨Z2234,(R Z5848 u56 56),Z2234,Z2234⟩,(R (R Z3182 u46 46) u64 64),Z4547⟩,⟨⟨(R Z1278 u26 26),Z5521,(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R u113 Z2513 113),Z6366,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3589,Z5063⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5189 u56 56),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u93 Z1583 93),(R (R Z5648 u26 26) u56 56),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R Z2757 u56 56),(R Z7758 u64 64),(R Z2757 u56 56),(R Z2757 u56 56)⟩,Z4188⟩,⟨⟨(R u80 (R u72 Z805 72) 80),(R Z5285 u103 103),(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,⟨(R Z1949 u46 46),(R Z5753 u103 103),(R Z1949 u46 46),(R Z1949 u46 46)⟩,(R u124 Z2985 124),Z4388⟩,⟨⟨(R (R Z1039 u68 68) u92 92),(R Z5432 u26 26),(R (R Z1039 u68 68) u92 92),(R (R Z1039 u68 68) u92 92)⟩,⟨(R u44 (R u12 Z2257 12) 44),(R (R (R Z5962 u4 4) u10 10) u68 68),(R u44 (R u12 Z2257 12) 44),(R u44 (R u12 Z2257 12) 44)⟩,Z3260,Z4603⟩,⟨⟨Z1360,Z5546,Z1360,Z1360⟩,⟨(R u49 Z2531 49),(R Z6566 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3675,Z5091⟩⟩,⟨⟨⟨Z320,Z5215,Z320,Z320⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5673,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,Z2784,Z4232⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5312,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u104 (R u72 Z2075 72) 104),(R Z5791 u103 103),(R u104 (R u72 Z2075 72) 104),(R u104 (R u72 Z2075 72) 104)⟩,(R u124 Z3029 124),(R Z4446 u26 26)⟩,⟨⟨Z1117,(R Z5460 u56 56),Z1117,Z1117⟩,⟨(R u109 Z2325 109),(R (R Z6010 u4 4) u68 68),(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R u124 Z3309 124),(R Z4658 u56 56)⟩,⟨⟨(R u29 Z1471 29),Z5580,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u49 Z2579 49),(R (R (R Z6744 u4 4) u68 68) u71 71),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3764,(R Z5111 u56 56)⟩⟩,⟨⟨⟨(R Z508 u76 76),(R Z5238 u26 26),(R Z508 u76 76),(R Z508 u76 76)⟩,⟨Z1762,Z5700,Z1762,Z1762⟩,(R Z2836 u103 103),Z4292⟩,⟨⟨Z934,Z5371,Z934,Z934⟩,⟨Z2171,(R Z5818 u103 103),Z2171,Z2171⟩,(R u124 Z3089 124),(R Z4498 u56 56)⟩,⟨⟨Z1170,Z5488,Z1170,Z1170⟩,⟨(R Z2433 u103 103),(R Z6084 u70 70),(R Z2433 u103 103),(R Z2433 u103 103)⟩,Z3464,Z4703⟩,⟨⟨(R u93 Z1497 93),(R Z5606 u26 26),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2617 113),(R (R (R (R Z6828 u4 4) u64 64) u68 68) u88 88),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3868,Z5137⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5170 u103 103),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u29 Z1555 29),(R (R Z5631 u26 26) u103 103),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2681,(R (R Z7320 u11 11) u88 88),Z2681,Z2681⟩,Z4152⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5266,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u104 Z1850 104),Z5733,(R u104 Z1850 104),(R u104 Z1850 104)⟩,Z2946,Z4351⟩,⟨⟨Z993,Z5406,Z993,Z993⟩,⟨(R Z2238 u108 108),Z5855,(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3206,Z4556⟩,⟨⟨(R u93 Z1292 93),Z5527,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u113 Z2517 113),Z6384,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3615,Z5068⟩⟩,⟨⟨⟨(R u1 Z101 1),Z5196,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u93 Z1593 93),(R Z5655 u103 103),(R u93 Z1593 93),(R u93 Z1593 93)⟩,Z2769,Z4196⟩,⟨⟨(R u80 (R u72 Z812 72) 80),Z5292,(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨(R Z1975 u70 70),(R Z5767 u103 103),(R Z1975 u70 70),(R Z1975 u70 70)⟩,Z2989,(R Z4407 u56 56)⟩,⟨⟨(R u93 Z1070 93),(R Z5437 u26 26),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u109 Z2313 109),(R (R Z5974 u4 4) u68 68),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3292,Z4618⟩,⟨⟨Z1406,Z5554,Z1406,Z1406⟩,⟨(R u113 Z2551 113),(R Z6600 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3684,Z5096⟩⟩,⟨⟨⟨(R u65 Z446 65),Z5221,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1712,(R Z5680 u103 103),Z1712,Z1712⟩,Z2801,Z4247⟩,⟨⟨(R Z908 u26 26),Z5335,(R Z908 u26 26),(R Z908 u26 26)⟩,⟨(R u45 Z2095 45),Z5796,(R u45 Z2095 45),(R u45 Z2095 45)⟩,(R u124 Z3033 124),(R (R Z4454 u26 26) u56 56)⟩,⟨⟨Z1139,(R Z5465 u103 103),Z1139,Z1139⟩,⟨(R u109 Z2358 109),(R (R Z6018 u4 4) u68 68),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3335,Z4668⟩,⟨⟨(R u93 Z1485 93),(R Z5587 u26 26),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u49 Z2589 49),(R (R Z6793 u4 4) u68 68),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3793,(R Z5117 u26 26)⟩⟩,⟨⟨⟨Z550,(R Z5242 u26 26),Z550,Z550⟩,⟨Z1782,Z5710,Z1782,Z1782⟩,Z2867,Z4306⟩,⟨⟨Z967,(R Z5378 u56 56),Z967,Z967⟩,⟨(R Z2183 u108 108),(R (R Z5828 u56 56) u103 103),(R Z2183 u108 108),(R Z2183 u108 108)⟩,(R u124 (R (R Z3102 u92 92) u108 108) 124),Z4508⟩,⟨⟨(R (R Z1195 u71 71) u88 88),(R Z5495 u56 56),(R (R Z1195 u71 71) u88 88),(R (R Z1195 u71 71) u88 88)⟩,⟨(R u104 (R u80 Z2470 80) 104),(R Z6130 u71 71),(R u104 (R u80 Z2470 80) 104),(R u104 (R u80 Z2470 80) 104)⟩,Z3489,(R Z4715 u56 56)⟩,⟨⟨(R u29 Z1503 29),(R Z5612 u26 26),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R Z2651 u56 56),(R (R Z6850 u4 4) u68 68),(R Z2651 u56 56),(R Z2651 u56 56)⟩,Z3877,Z5141⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5177,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u29 Z1565 29),(R Z5637 u26 26),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2714 113),(R Z7500 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z4171⟩,⟨⟨(R (R Z696 u10 10) u46 46),Z5270,(R (R Z696 u10 10) u46 46),(R (R Z696 u10 10) u46 46)⟩,⟨(R u109 Z1905 109),Z5741,(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R Z2971 u26 26),Z4364⟩,⟨⟨(R u28 Z1000 28),(R Z5414 u56 56),(R u28 Z1000 28),(R u28 Z1000 28)⟩,⟨(R u44 Z2243 44),(R Z5864 u56 56),(R u44 Z2243 44),(R u44 Z2243 44)⟩,Z3211,Z4568⟩,⟨⟨Z1350,Z5536,Z1350,Z1350⟩,⟨Z2522,Z6428,Z2522,Z2522⟩,Z3620,Z5079⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5204 u56 56),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1630 u16 16) u64 64),(R Z5659 u56 56),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,Z2775,(R Z4204 u26 26)⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z5297,(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨(R (R Z2001 u40 40) u47 47),(R Z5775 u56 56),(R (R Z2001 u40 40) u47 47),(R (R Z2001 u40 40) u47 47)⟩,Z2997,Z4420⟩,⟨⟨(R u93 Z1083 93),Z5443,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u109 Z2317 109),(R (R (R Z5982 u4 4) u68 68) u88 88),(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u124 Z3297 124),(R Z4632 u103 103)⟩,⟨⟨(R Z1410 u92 92),Z5567,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u113 Z2555 113),(R Z6688 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3737,Z5101⟩⟩,⟨⟨⟨Z492,Z5225,Z492,Z492⟩,⟨Z1749,(R Z5686 u103 103),Z1749,Z1749⟩,Z2815,Z4254⟩,⟨⟨Z923,(R Z5347 u26 26),Z923,Z923⟩,⟨(R u109 Z2116 109),Z5805,(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z3038,(R Z4466 u26 26)⟩,⟨⟨(R (R Z1145 u70 70) u88 88),(R Z5477 u56 56),(R (R Z1145 u70 70) u88 88),(R (R Z1145 u70 70) u88 88)⟩,⟨(R u109 Z2363 109),(R (R (R Z6026 u4 4) u64 64) u68 68),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3385,(R Z4679 u56 56)⟩,⟨⟨(R u93 Z1489 93),(R Z5593 u26 26),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2603 113),(R (R (R Z6806 u4 4) u68 68) u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3823,(R Z5122 u26 26)⟩⟩,⟨⟨⟨Z556,Z5247,Z556,Z556⟩,⟨Z1799,Z5718,Z1799,Z1799⟩,(R u104 Z2872 104),Z4316⟩,⟨⟨Z971,(R Z5386 u56 56),Z971,Z971⟩,⟨Z2187,(R (R Z5834 u56 56) u103 103),Z2187,Z2187⟩,(R u45 (R u29 Z3121 29) 45),Z4520⟩,⟨⟨(R (R Z1199 u71 71) u88 88),Z5501,(R (R Z1199 u71 71) u88 88),(R (R Z1199 u71 71) u88 88)⟩,⟨(R u49 Z2505 49),(R (R Z6170 u10 10) u11 11),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3501,(R Z4720 u56 56)⟩,⟨⟨(R u29 Z1510 29),(R (R Z5617 u26 26) u103 103),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u124 Z2659 124),(R (R Z6870 u4 4) u68 68),(R u124 Z2659 124),(R u124 Z2659 124)⟩,Z3881,Z5146⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z5156,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u93 Z1532 93),(R Z5623 u26 26),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u124 Z2668 124),(R (R (R Z7056 u11 11) u71 71) u88 88),(R u124 Z2668 124),(R u124 Z2668 124)⟩,Z4124⟩,⟨⟨(R Z561 u76 76),Z5256,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R Z1817 u103 103),Z5724,(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R u104 Z2883 104),Z4332⟩,⟨⟨Z984,(R Z5395 u103 103),Z984,Z984⟩,⟨(R (R Z2215 u11 11) u47 47),(R Z5843 u56 56),(R (R Z2215 u11 11) u47 47),(R (R Z2215 u11 11) u47 47)⟩,Z3158,(R Z4538 u56 56)⟩,⟨⟨Z1212,(R Z5515 u26 26),Z1212,Z1212⟩,⟨(R u113 Z2510 113),(R Z6276 u11 11),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3542,Z5059⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5185,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u93 Z1580 93),(R (R Z5643 u26 26) u56 56),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2742,(R Z7629 u64 64),Z2742,Z2742⟩,Z4182⟩,⟨⟨(R (R Z750 u11 11) u47 47),Z5280,(R (R Z750 u11 11) u47 47),(R (R Z750 u11 11) u47 47)⟩,⟨(R (R Z1945 u40 40) u46 46),(R Z5748 u56 56),(R (R Z1945 u40 40) u46 46),(R (R Z1945 u40 40) u46 46)⟩,Z2979,Z4374⟩,⟨⟨(R (R (R Z1036 u68 68) u88 88) u92 92),(R Z5427 u56 56),(R (R (R Z1036 u68 68) u88 88) u92 92),(R (R (R Z1036 u68 68) u88 88) u92 92)⟩,⟨(R u44 (R u12 Z2251 12) 44),(R (R (R Z5956 u4 4) u68 68) u70 70),(R u44 (R u12 Z2251 12) 44),(R u44 (R u12 Z2251 12) 44)⟩,Z3242,Z4584⟩,⟨⟨(R Z1356 u92 92),Z5542,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u49 Z2528 49),(R Z6480 u88 88),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3645,Z5087⟩⟩,⟨⟨⟨Z265,Z5210,Z265,Z265⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5668 u56 56),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z2781,Z4216⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5305,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u104 (R u72 Z2071 72) 104),(R Z5784 u56 56),(R u104 (R u72 Z2071 72) 104),(R u104 (R u72 Z2071 72) 104)⟩,(R Z3023 u60 60),(R Z4442 u26 26)⟩,⟨⟨Z1111,Z5453,Z1111,Z1111⟩,⟨(R u109 Z2322 109),(R (R Z5996 u4 4) u68 68),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3305,Z4651⟩,⟨⟨(R u28 (R u12 Z1421 12) 28),Z5575,(R u28 (R u12 Z1421 12) 28),(R u28 (R u12 Z1421 12) 28)⟩,⟨Z2575,(R (R (R Z6726 u4 4) u68 68) u70 70),Z2575,Z2575⟩,Z3759,Z5108⟩⟩,⟨⟨⟨Z505,Z5233,Z505,Z505⟩,⟨Z1759,Z5696,Z1759,Z1759⟩,Z2828,Z4278⟩,⟨⟨Z931,Z5363,Z931,Z931⟩,⟨Z2144,(R Z5813 u56 56),Z2144,Z2144⟩,(R u124 Z3079 124),Z4476⟩,⟨⟨Z1155,(R (R Z5484 u56 56) u103 103),Z1155,Z1155⟩,⟨(R u109 Z2420 109),(R Z6050 u70 70),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3458,(R Z4694 u56 56)⟩,⟨⟨(R u93 Z1494 93),(R Z5602 u26 26),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2614 113),(R (R (R Z6820 u4 4) u68 68) u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3855,Z5133⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5166 u103 103),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u93 Z1536 93),(R (R Z5627 u26 26) u103 103),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨Z2673,(R (R Z7169 u64 64) u71 71),Z2673,Z2673⟩,Z4142⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5262,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u44 Z1826 44),(R Z5730 u103 103),(R u44 Z1826 44),(R u44 Z1826 44)⟩,(R u113 Z2921 113),(R Z4340 u103 103)⟩,⟨⟨Z989,(R Z5399 u56 56),Z989,Z989⟩,⟨Z2235,(R Z5849 u56 56),Z2235,Z2235⟩,(R Z3183 u46 46),Z4548⟩,⟨⟨(R u93 Z1281 93),Z5523,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u113 Z2514 113),Z6368,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3591,(R Z5065 u103 103)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5192,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u93 Z1590 93),(R (R Z5649 u26 26) u56 56),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2762,(R Z7762 u64 64),Z2762,Z2762⟩,Z4189⟩,⟨⟨(R u80 Z806 80),(R Z5287 u103 103),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R (R Z1950 u40 40) u46 46),Z5754,(R (R Z1950 u40 40) u46 46),(R (R Z1950 u40 40) u46 46)⟩,(R u124 Z2986 124),Z4403⟩,⟨⟨(R (R (R Z1040 u68 68) u88 88) u92 92),(R Z5433 u26 26),(R (R (R Z1040 u68 68) u88 88) u92 92),(R (R (R Z1040 u68 68) u88 88) u92 92)⟩,⟨(R u44 (R u12 Z2260 12) 44),(R (R (R Z5964 u4 4) u10 10) u68 68),(R u44 (R u12 Z2260 12) 44),(R u44 (R u12 Z2260 12) 44)⟩,Z3261,Z4604⟩,⟨⟨(R u28 Z1364 28),(R Z5547 u56 56),(R u28 Z1364 28),(R u28 Z1364 28)⟩,⟨(R u49 Z2532 49),(R Z6568 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3677,Z5092⟩⟩,⟨⟨⟨(R Z323 u8 8),Z5216,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5674,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,Z2785,Z4235⟩,⟨⟨Z883,(R Z5314 u26 26),Z883,Z883⟩,⟨(R u104 (R u72 Z2076 72) 104),(R (R Z5792 u56 56) u103 103),(R u104 (R u72 Z2076 72) 104),(R u104 (R u72 Z2076 72) 104)⟩,(R u124 Z3030 124),(R Z4450 u26 26)⟩,⟨⟨Z1119,Z5462,Z1119,Z1119⟩,⟨(R u109 Z2326 109),(R (R Z6012 u4 4) u68 68),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3314,(R Z4659 u56 56)⟩,⟨⟨(R u29 Z1475 29),(R Z5582 u56 56),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u49 Z2586 49),(R (R (R (R Z6748 u4 4) u10 10) u11 11) u68 68),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3765,Z5113⟩⟩,⟨⟨⟨(R Z509 u76 76),(R (R Z5239 u26 26) u103 103),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1763,Z5701,Z1763,Z1763⟩,(R Z2837 u103 103),Z4294⟩,⟨⟨Z936,Z5375,Z936,Z936⟩,⟨Z2179,(R (R Z5819 u56 56) u103 103),Z2179,Z2179⟩,(R u124 (R Z3099 u108 108) 124),(R Z4499 u56 56)⟩,⟨⟨Z1172,(R Z5490 u56 56),Z1172,Z1172⟩,⟨Z2435,(R Z6114 u71 71),Z2435,Z2435⟩,Z3465,Z4704⟩,⟨⟨(R u93 Z1498 93),(R Z5607 u26 26),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨Z2626,(R (R Z6839 u4 4) u68 68),Z2626,Z2626⟩,Z3873,Z5138⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5171 u103 103),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u29 Z1556 29),(R Z5632 u26 26),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2682 49),(R Z7328 u11 11),(R u49 Z2682 49),(R u49 Z2682 49)⟩,(R Z4160 u103 103)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5267,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u104 Z1856 104),(R Z5734 u56 56),(R u104 Z1856 104),(R u104 Z1856 104)⟩,Z2952,Z4352⟩,⟨⟨(R u28 Z994 28),(R Z5408 u56 56),(R u28 Z994 28),(R u28 Z994 28)⟩,⟨(R Z2239 u108 108),(R Z5858 u56 56),(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3207,Z4563⟩,⟨⟨(R u93 Z1293 93),(R Z5528 u56 56),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u113 Z2518 113),Z6396,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3617,(R Z5069 u56 56)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5199,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u93 Z1594 93),Z5656,(R u93 Z1594 93),(R u93 Z1594 93)⟩,Z2771,Z4199⟩,⟨⟨(R u80 (R u72 Z817 72) 80),Z5293,(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨Z1996,Z5768,Z1996,Z1996⟩,Z2990,(R Z4408 u56 56)⟩,⟨⟨(R u93 Z1076 93),(R Z5438 u26 26),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u109 Z2314 109),(R (R Z5976 u4 4) u68 68),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3294,Z4619⟩,⟨⟨(R Z1407 u92 92),(R Z5555 u56 56),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u113 Z2552 113),Z6674,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3719,Z5097⟩⟩,⟨⟨⟨(R u65 Z447 65),(R Z5222 u26 26),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1723,(R Z5681 u103 103),Z1723,Z1723⟩,Z2802,Z4248⟩,⟨⟨Z920,(R Z5336 u56 56),Z920,Z920⟩,⟨(R u45 Z2096 45),(R Z5798 u56 56),(R u45 Z2096 45),(R u45 Z2096 45)⟩,(R u124 Z3034 124),(R (R Z4455 u26 26) u56 56)⟩,⟨⟨(R (R Z1142 u70 70) u88 88),Z5468,(R (R Z1142 u70 70) u88 88),(R (R Z1142 u70 70) u88 88)⟩,⟨(R u109 Z2360 109),(R (R Z6020 u4 4) u68 68),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3337,Z4671⟩,⟨⟨(R u93 Z1486 93),(R Z5588 u26 26),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u49 Z2590 49),(R (R (R Z6794 u4 4) u68 68) u88 88),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3794,(R (R Z5119 u26 26) u103 103)⟩⟩,⟨⟨⟨Z551,(R (R Z5243 u26 26) u56 56),Z551,Z551⟩,⟨Z1783,Z5712,Z1783,Z1783⟩,Z2868,Z4310⟩,⟨⟨Z968,Z5381,Z968,Z968⟩,⟨(R Z2184 u108 108),(R Z5830 u103 103),(R Z2184 u108 108),(R Z2184 u108 108)⟩,(R u124 (R (R Z3103 u92 92) u108 108) 124),Z4510⟩,⟨⟨(R Z1196 u88 88),Z5497,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u104 (R u80 Z2476 80) 104),(R Z6150 u71 71),(R u104 (R u80 Z2476 80) 104),(R u104 (R u80 Z2476 80) 104)⟩,Z3491,(R Z4716 u56 56)⟩,⟨⟨(R u29 Z1504 29),(R (R Z5613 u26 26) u56 56),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R Z2652 u60 60),(R (R Z6851 u4 4) u68 68),(R Z2652 u60 60),(R Z2652 u60 60)⟩,Z3878,Z5142⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5179 u56 56),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u29 Z1566 29),(R Z5638 u26 26),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2719 113),(R Z7506 u88 88),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z4172⟩,⟨⟨(R Z722 u70 70),Z5272,(R Z722 u70 70),(R Z722 u70 70)⟩,⟨(R u109 Z1906 109),Z5742,(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u124 Z2973 124),Z4366⟩,⟨⟨Z1002,(R Z5418 u26 26),Z1002,Z1002⟩,⟨(R u44 Z2244 44),(R Z5865 u56 56),(R u44 Z2244 44),(R u44 Z2244 44)⟩,(R (R Z3232 u47 47) u64 64),Z4572⟩,⟨⟨Z1351,Z5537,Z1351,Z1351⟩,⟨(R u49 Z2523 49),Z6434,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3633,(R Z5080 u103 103)⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u71 71),Z5206,(R (R Z139 u68 68) u71 71),(R (R Z139 u68 68) u71 71)⟩,⟨(R u80 Z1642 80),Z5661,(R u80 Z1642 80),(R u80 Z1642 80)⟩,Z2776,Z4207⟩,⟨⟨(R u80 (R Z826 u76 76) 80),(R Z5299 u56 56),(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨(R Z2003 u47 47),Z5777,(R Z2003 u47 47),(R Z2003 u47 47)⟩,Z2999,(R Z4422 u26 26)⟩,⟨⟨Z1091,Z5448,Z1091,Z1091⟩,⟨(R u109 Z2318 109),(R (R (R Z5984 u4 4) u68 68) u88 88),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3299,(R (R Z4635 u56 56) u103 103)⟩,⟨⟨(R Z1411 u92 92),(R Z5568 u56 56),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u113 Z2556 113),(R Z6700 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3738,(R Z5102 u26 26)⟩⟩,⟨⟨⟨Z495,Z5226,Z495,Z495⟩,⟨Z1752,Z5688,Z1752,Z1752⟩,Z2817,Z4258⟩,⟨⟨Z924,Z5353,Z924,Z924⟩,⟨(R u109 Z2121 109),(R Z5807 u56 56),(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z3042,(R Z4468 u26 26)⟩,⟨⟨(R Z1146 u70 70),Z5479,(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨(R u109 Z2364 109),(R (R (R Z6028 u4 4) u64 64) u68 68),(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3451,(R Z4680 u56 56)⟩,⟨⟨(R u93 Z1490 93),(R (R Z5594 u26 26) u56 56),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2604 113),(R (R Z6812 u4 4) u68 68),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3830,(R (R Z5123 u26 26) u56 56)⟩⟩,⟨⟨⟨Z557,Z5249,Z557,Z557⟩,⟨(R Z1812 u103 103),Z5719,(R Z1812 u103 103),(R Z1812 u103 103)⟩,(R u104 Z2874 104),(R Z4318 u26 26)⟩,⟨⟨Z979,Z5388,Z979,Z979⟩,⟨(R Z2188 u108 108),Z5838,(R Z2188 u108 108),(R Z2188 u108 108)⟩,(R u109 (R u93 Z3141 93) 109),(R Z4524 u103 103)⟩,⟨⟨(R Z1200 u71 71),Z5502,(R Z1200 u71 71),(R Z1200 u71 71)⟩,⟨(R u113 Z2506 113),(R (R Z6172 u10 10) u11 11),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3505,Z4730⟩,⟨⟨(R u93 Z1527 93),(R Z5618 u26 26),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u124 Z2662 124),(R (R (R Z6873 u4 4) u64 64) u68 68),(R u124 Z2662 124),(R u124 Z2662 124)⟩,Z3882,Z5147⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19436 ok19436)
