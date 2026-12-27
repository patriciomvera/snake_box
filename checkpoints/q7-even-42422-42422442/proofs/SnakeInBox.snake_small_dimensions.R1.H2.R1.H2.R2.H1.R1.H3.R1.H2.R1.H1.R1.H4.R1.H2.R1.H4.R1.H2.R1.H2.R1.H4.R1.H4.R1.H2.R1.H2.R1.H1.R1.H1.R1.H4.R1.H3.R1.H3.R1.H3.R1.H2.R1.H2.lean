import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1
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
private def s31680 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473729) (lf 57349) (lf 57349)) (node (lf 15637733541) (lf 7526974227183351070744) (lf 15637733541) (lf 15637733541)) (node (lf 121510062301381) (lf 954873077803057198) (lf 121510062301381) (lf 121510062301381)) (node (lf 7852564517) (lf 1098992666543030352) (lf 7852564517) (lf 7852564517))) (node (node (lf 11476787339) (lf 3482023) (lf 11476787339) (lf 11476787339)) (node (lf 9002839869819446395028) (lf 7896161310237346398232) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 119311307530437) (lf 123157516910646) (lf 119311307530437) (lf 119311307530437)) (node (lf 909359) (lf 7674584203072756809742) (lf 909359) (lf 909359))) (node (node (lf 117110136348821) (lf 10469531676) (lf 117110136348821) (lf 117110136348821)) (node (lf 4362575901) (lf 7896125283639350624284) (lf 4362575901) (lf 4362575901)) (node (lf 123709622509781) (lf 139652339056726) (lf 123709622509781) (lf 123709622509781)) (node (lf 2056435) (lf 8781713118765142343716) (lf 2056435) (lf 2056435))) (node (node (lf 221195) (lf 116553870237760) (lf 221195) (lf 221195)) (node (lf 963880284776317062) (lf 918833285130780716) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 794719) (lf 1044926381270302758) (lf 794719) (lf 794719)) (node (lf 3326217) (lf 9076861041537218084932) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1597587) (lf 3457357) (lf 1597587) (lf 1597587)) (node (lf 11068316684945203691532) (lf 9297870665461944008728) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 7449862225) (lf 1144031961552699438) (lf 7449862225) (lf 7449862225)) (node (lf 7047274535) (lf 1153049058358591592) (lf 7047274535) (lf 7047274535))) (node (node (lf 918820095354028164) (lf 3539325) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 135802102669479) (lf 711654507326717980) (lf 135802102669479) (lf 135802102669479)) (node (lf 9002984002601856041108) (lf 1144026463994478656) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1657395038999380072) (lf 9076870019049658892302) (lf 1657395038999380072) (lf 1657395038999380072))) (node (node (lf 84023517546404981246148614) (lf 1008893184392585246) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 8523358271) (lf 9372080982320913285148) (lf 8523358271) (lf 8523358271)) (node (lf 761939) (lf 1153059502712422412) (lf 761939) (lf 761939)) (node (lf 115457138711704186634747998) (lf 9076861025044543668262) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 1302559) (lf 13422362691) (lf 1302559) (lf 1302559)) (node (lf 57730333745221) (lf 139646432968748) (lf 57730333745221) (lf 57730333745221)) (node (lf 6510338137) (lf 1130534360702631992) (lf 6510338137) (lf 6510338137)) (node (lf 3490077) (lf 8781695123058330501190) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13221666949) (lf 3424599) (lf 13221666949) (lf 13221666949)) (node (lf 7717969971) (lf 918817891967942680) (lf 7717969971) (lf 7717969971)) (node (lf 663625) (lf 109963242962996) (lf 663625) (lf 663625)) (node (lf 1908841) (lf 1108016360619688046) (lf 1908841) (lf 1908841))) (node (node (lf 1204243) (lf 819744752580083736) (lf 1204243) (lf 1204243)) (node (lf 1405158271937314840) (lf 819740897712652316) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 135804250415315) (lf 112163608428616) (lf 135804250415315) (lf 135804250415315)) (node (lf 139104664576181) (lf 9076870022348193775636) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 118209782145159) (lf 123151745310764) (lf 118209782145159) (lf 118209782145159)) (node (lf 1597507) (lf 100066161770526) (lf 1597507) (lf 1597507)) (node (lf 1827019) (lf 1130533258775068692) (lf 1827019) (lf 1827019)) (node (lf 70927023841345) (lf 9445669815625443835960) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 6509813785) (lf 1008922871206674499) (lf 6509813785) (lf 6509813785)) (node (lf 8560262142083443769540) (lf 14362001452) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1153045214430691536) (lf 1062957274601717828) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 3309863) (lf 9003074071839315427408) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13355835527) (lf 3490145) (lf 13355835527) (lf 13355835527)) (node (lf 64325255864341) (lf 9297978751853001097240) (lf 64325255864341) (lf 64325255864341)) (node (lf 14430134419) (lf 9372080995515052818484) (lf 14430134419) (lf 14430134419)) (node (lf 68726792478765) (lf 7674674273965792755724) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 83418980840614172431630340) (lf 1143997876692082712) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1548467) (lf 7527091322972686172188) (lf 1548467) (lf 1548467)) (node (lf 9076798001593970114710) (lf 123158993305676) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 13798700558169410289718) (lf 9445831926520331796502) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 3825410069) (lf 1008905279020490804) (lf 3825410069) (lf 3825410069)) (node (lf 125908377247941) (lf 117658348077086) (lf 125908377247941) (lf 125908377247941)) (node (lf 6241820701) (lf 1071941933532561430) (lf 6241820701) (lf 6241820701)) (node (lf 3187075) (lf 9002902928456405270596) (lf 3187075) (lf 3187075))) (node (node (lf 10773348923200854310916) (lf 1144037461594194016) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 51132727140421) (lf 900819985864507438) (lf 51132727140421) (lf 51132727140421)) (node (lf 1892515) (lf 1071965573368102982) (lf 1892515) (lf 1892515)) (node (lf 3522869) (lf 9003074085033454960744) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 1106053) (lf 3178821) (lf 1106053) (lf 1106053)) (node (lf 1515685) (lf 9297861658262689251352) (lf 1515685) (lf 1515685)) (node (lf 130306960629957) (lf 1144024264971190318) (lf 130306960629957) (lf 130306960629957)) (node (lf 15638241477) (lf 1062968269717995608) (lf 15638241477) (lf 15638241477))) (node (node (lf 1155085) (lf 3252619) (lf 1155085) (lf 1155085)) (node (lf 31339772796967) (lf 8265105198911463276568) (lf 31339772796967) (lf 31339772796967)) (node (lf 134704470319253) (lf 139650191573046) (lf 134704470319253) (lf 134704470319253)) (node (lf 139654017663206) (lf 7969876223440722624526) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 7822230220957885309074) (lf 89620801224734) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 8389107765) (lf 7896161312436369653788) (lf 8389107765) (lf 8389107765)) (node (lf 123709622509721) (lf 9372081019704308629600) (lf 123709622509721) (lf 123709622509721)) (node (lf 114852675792889672658419772) (lf 9076870031144286797860) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1269899) (lf 123156241842240) (lf 1269899) (lf 1269899)) (node (lf 1646665) (lf 1144013269854748716) (lf 1646665) (lf 1646665)) (node (lf 8523604055) (lf 1071947981182058534) (lf 8523604055) (lf 8523604055)) (node (lf 3260687) (lf 7969930297422576746566) (lf 3260687) (lf 3260687)))) (node (node (node (lf 172037) (lf 3408207) (lf 172037) (lf 172037)) (node (lf 11068532865973856010252) (lf 83567179038744) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 6375923727) (lf 16912449582) (lf 6375923727) (lf 6375923727)) (node (lf 6912794663) (lf 1071986461941547116) (lf 6912794663) (lf 6912794663))) (node (node (lf 3154239499) (lf 3441023) (lf 3154239499) (lf 3154239499)) (node (lf 9076653869361651925158) (lf 9371657643955939688476) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 48934106587207) (lf 1135023662652096576) (lf 48934106587207) (lf 48934106587207)) (node (lf 1990771) (lf 8707691946493453205524) (lf 1990771) (lf 1990771))) (node (node (lf 118207768879251) (lf 13087522846) (lf 118207768879251) (lf 118207768879251)) (node (lf 4228243487) (lf 1008893184392396830) (lf 4228243487) (lf 4228243487)) (node (lf 778315) (lf 1130531059349127182) (lf 778315) (lf 778315)) (node (lf 115457101795695841518534718) (lf 7674728341350577111096) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 105014031999119) (lf 1144024264971190339) (lf 105014031999119) (lf 105014031999119)) (node (lf 7047094345) (lf 13422362668) (lf 7047094345) (lf 7047094345)) (node (lf 106390194929471084095537232) (lf 1153059505665212472) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 3490079) (lf 9445795924111591833670) (lf 3490079) (lf 3490079)))) (node (node (node (lf 122887) (lf 3277145) (lf 122887) (lf 122887)) (node (lf 12282388627) (lf 10200924184) (lf 12282388627) (lf 12282388627)) (node (lf 6510223437) (lf 9298077846437966217268) (lf 6510223437) (lf 6510223437)) (node (lf 128108541542600) (lf 1153052355081494638) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 12013707411) (lf 900803493189935128) (lf 12013707411) (lf 12013707411)) (node (lf 12416622745) (lf 954848888547033116) (lf 12416622745) (lf 12416622745)) (node (lf 135804250415303) (lf 117661166649416) (lf 135804250415303) (lf 135804250415303)) (node (lf 134705544077493) (lf 7674674279463350894614) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 7896026202252887867526) (lf 109964249595950) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 680003) (lf 963857187447767070) (lf 680003) (lf 680003)) (node (lf 2056403) (lf 1130538756333289492) (lf 2056403) (lf 2056403)) (node (lf 8658067553) (lf 8781713129760258621496) (lf 8658067553) (lf 8658067553))) (node (node (lf 6510092317) (lf 1135023662652096579) (lf 6510092317) (lf 6510092317)) (node (lf 1044953874766045382) (lf 1135030259721961516) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 827427) (lf 1107993268392067099) (lf 827427) (lf 827427)) (node (lf 3457325) (lf 9445804936808404729936) (lf 3457325) (lf 3457325)))) (node (node (node (lf 891803995751956615) (lf 3195235) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 99517816152213) (lf 963853888912883736) (lf 99517816152213) (lf 99517816152213)) (node (lf 64327135158341) (lf 12214337590) (lf 64327135158341) (lf 64327135158341)) (node (lf 68726792233005) (lf 7969876222341210996748) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 117108257235091) (lf 89620667023388) (lf 117108257235091) (lf 117108257235091)) (node (lf 1564851) (lf 100066027552796) (lf 1564851) (lf 1564851)) (node (lf 48934106603545) (lf 9372081008709192351820) (lf 48934106603545) (lf 48934106603545)) (node (lf 140204310192311) (lf 8707691955289546227748) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 5973155865) (lf 1144013269854871604) (lf 5973155865) (lf 5973155865)) (node (lf 7822338331541218279556) (lf 138549069316126) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15101305045) (lf 1153059503383511062) (lf 15101305045) (lf 15101305045)) (node (lf 3350935) (lf 8707800059272789360708) (lf 3350935) (lf 3350935))) (node (node (lf 1026919682161262724) (lf 16913031292) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 59928551661581) (lf 1008906378532012078) (lf 59928551661581) (lf 59928551661581)) (node (lf 1990851) (lf 1130538759688732742) (lf 1990851) (lf 1990851)) (node (lf 3211577) (lf 9445804950002544263272) (lf 3211577) (lf 3211577))))) (node (node (node (node (lf 1597573) (lf 3342661) (lf 1597573) (lf 1597573)) (node (lf 127555698213028) (lf 6641539518842936737816) (lf 127555698213028) (lf 127555698213028)) (node (lf 8707800064226900869260) (lf 1144026463994478638) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 15906676901) (lf 1130538760896692312) (lf 15906676901) (lf 15906676901))) (node (node (lf 9887797112474035109892) (lf 3187075) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 65424767508503) (lf 123155503644696) (lf 65424767508503) (lf 65424767508503)) (node (lf 134704738771141) (lf 13422362688) (lf 134704738771141) (lf 134704738771141)) (node (lf 139654017663206) (lf 8781587005880947834894) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 1237015) (lf 89620801388574) (lf 1237015) (lf 1237015)) (node (lf 12685058205) (lf 8265105201110486532124) (lf 12685058205) (lf 12685058205)) (node (lf 119311307448473) (lf 738675560435449868) (lf 119311307448473) (lf 119311307448473)) (node (lf 141304224719085) (lf 8560172046994641551398) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 85837127663780156267462668) (lf 548928) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 48933703852103) (lf 12214255660) (lf 48933703852103) (lf 48933703852103)) (node (lf 8523603999) (lf 1153059504457252902) (lf 8523603999) (lf 8523603999)) (node (lf 3326229) (lf 9002947965552190685254) (lf 3326229) (lf 3326229)))) (node (node (node (lf 4630618117) (lf 3539279) (lf 4630618117) (lf 4630618117)) (node (lf 61026049777679) (lf 963853888912719896) (lf 61026049777679) (lf 61026049777679)) (node (lf 12322920481182422974478) (lf 8264961099116549947444) (lf 12322920481182422974478) (lf 12322920481182422974478)) (node (lf 15638257831) (lf 1108015258624950299) (lf 15638257831) (lf 15638257831))) (node (node (lf 10671480971) (lf 734172511369134104) (lf 10671480971) (lf 10671480971)) (node (lf 9076653868811560468630) (lf 900805692213264412) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 65426781003847) (lf 1135024762163740736) (lf 65426781003847) (lf 65426781003847)) (node (lf 16443662515) (lf 9445624759837960749076) (lf 16443662515) (lf 16443662515))) (node (node (lf 100615582834823) (lf 98966985670700) (lf 100615582834823) (lf 100615582834823)) (node (lf 17114325175) (lf 954849988058660894) (lf 17114325175) (lf 17114325175)) (node (lf 614427) (lf 1130485979774369812) (lf 614427) (lf 614427)) (node (lf 141304358887615) (lf 7969885253729721565240) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 999886538786652302) (lf 963882476215304259) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 128106595147973) (lf 963882476215304236) (lf 128106595147973) (lf 128106595147973)) (node (lf 123709890961617) (lf 1130512371275055172) (lf 123709890961617) (lf 123709890961617)) (node (lf 3178789) (lf 9445840960107865620550) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1543626759) (lf 3440987) (lf 1543626759) (lf 1543626759)) (node (lf 31339638579237) (lf 7379508360984463310872) (lf 31339638579237) (lf 31339638579237)) (node (lf 15101206733) (lf 9371900851529957670964) (lf 15101206733) (lf 15101206733)) (node (lf 16040960235) (lf 1153059509691744372) (lf 16040960235) (lf 16040960235))) (node (node (lf 7748434236364146507923) (lf 954870333587488792) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 499739) (lf 1134992876326207516) (lf 499739) (lf 499739)) (node (lf 118211661586583) (lf 139651399532616) (lf 118211661586583) (lf 118211661586583)) (node (lf 1103514964915290292) (lf 8781587010278994346006) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 1677910037) (lf 548910) (lf 1677910037) (lf 1677910037)) (node (lf 1728707) (lf 1144001175226941470) (lf 1728707) (lf 1728707)) (node (lf 9224371956932425629850) (lf 1153059503249293332) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 141304359002337) (lf 9076870042139403075640) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 1297089473536032792) (lf 14362894422) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 876619) (lf 1144052852273938476) (lf 876619) (lf 876619)) (node (lf 1892581) (lf 1153059506470518852) (lf 1892581) (lf 1892581)) (node (lf 3408175) (lf 8781695132953935151192) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1188989885655072772) (lf 3211625) (lf 1188989885655072772) (lf 1188989885655072772)) (node (lf 134702591025301) (lf 1143997876692058136) (lf 134702591025301) (lf 134702591025301)) (node (lf 64327403610133) (lf 109963377180726) (lf 64327403610133) (lf 64327403610133)) (node (lf 138554371817700) (lf 8707754992490189996044) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 86321931657349) (lf 918820090991370268) (lf 86321931657349) (lf 86321931657349)) (node (lf 1466539) (lf 963856087936139292) (lf 1466539) (lf 1466539)) (node (lf 53332287332425) (lf 123159530176596) (lf 53332287332425) (lf 53332287332425)) (node (lf 1112522164304265398) (lf 8560226089090658467876) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 119309428007061) (lf 1008906378532118582) (lf 119309428007061) (lf 119309428007061)) (node (lf 1630279) (lf 4295344172) (lf 1630279) (lf 1630279)) (node (lf 14832804045) (lf 1107975676205760539) (lf 14832804045) (lf 14832804045)) (node (lf 3514795) (lf 9445669822222513602628) (lf 3514795) (lf 3514795))) (node (node (lf 10847144912192639614982) (lf 1144052852273938499) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 100344827939109294114947084) (lf 112155286831150) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7315726437) (lf 1062963868517138459) (lf 7315726437) (lf 7315726437)) (node (lf 3391803) (lf 9445831973799331790956) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1597575) (lf 3342663) (lf 1597575) (lf 1597575)) (node (lf 24741897609229) (lf 7822131139562495524888) (lf 24741897609229) (lf 24741897609229)) (node (lf 5436432455) (lf 1144030862041055278) (lf 5436432455) (lf 5436432455)) (node (lf 1892455) (lf 1130533264412213352) (lf 1892455) (lf 1892455))) (node (node (lf 10537246853) (lf 3416479) (lf 10537246853) (lf 10537246853)) (node (lf 93696104730989123407855638) (lf 9372080980121890029592) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 134704470204565) (lf 963882476215304256) (lf 134704470204565) (lf 134704470204565)) (node (lf 7449944145) (lf 8781695092272004923406) (lf 7449944145) (lf 7449944145))) (node (node (lf 30238650327059) (lf 954849988058832926) (lf 30238650327059) (lf 30238650327059)) (node (lf 1564735) (lf 9298167905236374257692) (lf 1564735) (lf 1564735)) (node (lf 977398781112287384) (lf 1062934733606715404) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 9445872513900345000124) (lf 9445669805729839185958) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 990878240020267148) (lf 139646432993344) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 5973286983) (lf 117653516058668) (lf 5973286983) (lf 5973286983)) (node (lf 17114587351) (lf 1130522266074546232) (lf 17114587351) (lf 17114587351)) (node (lf 3326231) (lf 8707836089169320017990) (lf 3326231) (lf 3326231)))) (node (node (node (lf 10000375941) (lf 3473749) (lf 10000375941) (lf 10000375941)) (node (lf 1466419) (lf 1143997876691894296) (lf 1466419) (lf 1466419)) (node (lf 5436448841) (lf 954862082686713908) (lf 5436448841) (lf 5436448841)) (node (lf 16577781959) (lf 1153051255569743899) (lf 16577781959) (lf 16577781959))) (node (node (lf 14026924173) (lf 89620398571544) (lf 14026924173) (lf 14026924173)) (node (lf 35737953558553) (lf 1008892084880769052) (lf 35737953558553) (lf 35737953558553)) (node (lf 103367511432038939215151126) (lf 1144037459110920256) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2007157) (lf 8781695095570539806740) (lf 2007157) (lf 2007157))) (node (node (lf 118208171532435) (lf 112161125400620) (lf 118208171532435) (lf 118208171532435)) (node (lf 4362575929) (lf 8264952079822667284510) (lf 4362575929) (lf 4362575929)) (node (lf 1810635) (lf 1130517865612050452) (lf 1810635) (lf 1810635)) (node (lf 9408965512754617893054) (lf 8707800052675719594040) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 2080612377) (lf 1135019267223158860) (lf 2080612377) (lf 2080612377)) (node (lf 119311039013061) (lf 1144026463994478636) (lf 119311039013061) (lf 119311039013061)) (node (lf 1013431976714764496) (lf 972885277557686299) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3326245) (lf 8781695128555888640080) (lf 3326245) (lf 3326245)))) (node (node (node (lf 4764917767) (lf 3318163) (lf 4764917767) (lf 4764917767)) (node (lf 64324987412517) (lf 7527091320773662916632) (lf 64324987412517) (lf 64324987412517)) (node (lf 5839167571) (lf 9298167918430513791028) (lf 5839167571) (lf 5839167571)) (node (lf 16040943787) (lf 7969633027961332547596) (lf 16040943787) (lf 16040943787))) (node (node (lf 46731190542357) (lf 10939990040) (lf 46731190542357) (lf 46731190542357)) (node (lf 417835) (lf 8264952078723155656732) (lf 417835) (lf 417835)) (node (lf 135804116066455) (lf 9298113888429124780108) (lf 135804116066455) (lf 135804116066455)) (node (lf 65428660084791) (lf 9003074039953478221846) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 3825410071) (lf 98960543318068) (lf 3825410071) (lf 3825410071)) (node (lf 97926681115941660810297348) (lf 9298077834343338311710) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 8389402717) (lf 1130512368188047382) (lf 8389402717) (lf 8389402717)) (node (lf 141304291885280) (lf 7969885260326791331908) (lf 141304291885280) (lf 141304291885280))) (node (node (lf 1368227) (lf 15033172035) (lf 1368227) (lf 1368227)) (node (lf 1053954476615417994) (lf 1008905279020367918) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1876131) (lf 1130531063107223622) (lf 1876131) (lf 1876131)) (node (lf 3375413) (lf 9076870059731589120088) (lf 3375413) (lf 3375413)))) (node (node (node (lf 2885804043) (lf 3285391) (lf 2885804043) (lf 2885804043)) (node (lf 134702322458773) (lf 7896125281440327368728) (lf 134702322458773) (lf 134702322458773)) (node (lf 102762974726248130400632852) (lf 116560447045686) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1957999) (lf 8781695091172493295628) (lf 1957999) (lf 1957999))) (node (node (lf 117108257235077) (lf 1008895937198424092) (lf 117108257235077) (lf 117108257235077)) (node (lf 9224227824150015983770) (lf 1144000075715313692) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 103971162662587912732344344) (lf 9372081013107238862932) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 1040507) (lf 9076734923155465437220) (lf 1040507) (lf 1040507))) (node (node (lf 118759605084308) (lf 1135007169977540662) (lf 118759605084308) (lf 118759605084308)) (node (lf 98531217821732469624815622) (lf 376876) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 14832738461) (lf 1130512369261789222) (lf 14832738461) (lf 14832738461)) (node (lf 3211529) (lf 9445705851019532632132) (lf 3211529) (lf 3211529))) (node (node (lf 15503515783) (lf 6641530511643681980440) (lf 15503515783) (lf 15503515783)) (node (lf 130306155323595) (lf 524334) (lf 130306155323595) (lf 130306155323595)) (node (lf 7852630117) (lf 1071971067906097179) (lf 7852630117) (lf 7852630117)) (node (lf 3522875) (lf 9445840982098098176110) (lf 3522875) (lf 3522875)))))) (node (node (node (node (node (lf 155653) (lf 3506497) (lf 155653) (lf 155653)) (node (lf 1515687) (lf 7895909108658213191704) (lf 1515687) (lf 1515687)) (node (lf 130306155323589) (lf 963880277192015918) (lf 130306155323589) (lf 130306155323589)) (node (lf 6778560549) (lf 1130537660848177232) (lf 6778560549) (lf 6778560549))) (node (node (lf 13624270987) (lf 3506545) (lf 13624270987) (lf 13624270987)) (node (lf 9002857884217955877012) (lf 116558433779736) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 134704738771155) (lf 9298167919530025418806) (lf 134704738771155) (lf 134704738771155)) (node (lf 7449960495) (lf 7969732108252646506510) (lf 7449960495) (lf 7449960495))) (node (node (lf 117110136283269) (lf 13087506460) (lf 117110136283269) (lf 117110136283269)) (node (lf 8389140541) (lf 8265060165114212745244) (lf 8389140541) (lf 8389140541)) (node (lf 119311441764553) (lf 9372081014206750490710) (lf 119311441764553) (lf 119311441764553)) (node (lf 2056427) (lf 9003074047650059616292) (lf 2056427) (lf 2056427))) (node (node (lf 1286299) (lf 116561319460928) (lf 1286299) (lf 1286299)) (node (lf 1035937878814244998) (lf 1008905279020367916) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 8523620447) (lf 1130531060959739942) (lf 8523620447) (lf 8523620447)) (node (lf 3195149) (lf 9445795923012080205892) (lf 3195149) (lf 3195149)))) (node (node (node (lf 7158066364012550996100) (lf 3490125) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11068532865973856059428) (lf 9371657641756916432920) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 7449747471) (lf 15033172014) (lf 7449747471) (lf 7449747471)) (node (lf 7449927719) (lf 1153059508886437992) (lf 7449927719) (lf 7449927719))) (node (node (lf 1171471) (lf 3359103) (lf 1171471) (lf 1171471)) (node (lf 135802102669463) (lf 7895918118056491204636) (lf 135802102669463) (lf 135802102669463)) (node (lf 9003002017000365523092) (lf 963886874261880896) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1657395038999380048) (lf 7674584206371291693076) (lf 1657395038999380048) (lf 1657395038999380048))) (node (node (lf 84023517546408279848181766) (lf 1008913529518686238) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 4228309039) (lf 819741997224263710) (lf 4228309039) (lf 4228309039)) (node (lf 761931) (lf 882783600545136654) (lf 761931) (lf 761931)) (node (lf 115457138711704186634747966) (lf 9445795906519405789222) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 2080563215) (lf 13423370312) (lf 2080563215) (lf 2080563215)) (node (lf 5973286981) (lf 918844280247222316) (lf 5973286981) (lf 5973286981)) (node (lf 6510338129) (lf 1130537659237564472) (lf 6510338129) (lf 6510338129)) (node (lf 3522845) (lf 9076843028238220197958) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13221798021) (lf 3473751) (lf 13221798021) (lf 13221798021)) (node (lf 12282405043) (lf 954846689523777560) (lf 12282405043) (lf 12282405043)) (node (lf 794705) (lf 9371846808334429126708) (lf 794705) (lf 794705)) (node (lf 1621353597059760200) (lf 1130538762373087342) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 1543675923) (lf 89620398735384) (lf 1543675923) (lf 1543675923)) (node (lf 12416639157) (lf 85766202310684) (lf 12416639157) (lf 12416639157)) (node (lf 119311441748119) (lf 9298077857433082495048) (lf 119311441748119) (lf 119311441748119)) (node (lf 139104664461525) (lf 9445804903823055896596) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 6715326495144419672198) (lf 1335340) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 565315) (lf 9297978755151535980574) (lf 565315) (lf 565315)) (node (lf 2056415) (lf 1071941933398343700) (lf 2056415) (lf 2056415)) (node (lf 8658083937) (lf 8781623057767711047736) (lf 8658083937) (lf 8658083937))) (node (node (lf 6510092319) (lf 1008922877850550356) (lf 6510092319) (lf 6510092319)) (node (lf 972891882211819716) (lf 1135024762163740716) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 843877) (lf 1130533261996294212) (lf 843877) (lf 843877)) (node (lf 3326247) (lf 9076861048134287851600) (lf 3326247) (lf 3326247)))) (node (node (node (lf 11208417415) (lf 3514795) (lf 11208417415) (lf 11208417415)) (node (lf 64324987297813) (lf 9371765728147973521432) (lf 64324987297813) (lf 64324987297813)) (node (lf 8929188018558074372242) (lf 918834384642506806) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 8389501005) (lf 8707691942095406694412) (lf 8389501005) (lf 8389501005))) (node (node (lf 83418980840616371656237060) (lf 734173611149213724) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 1548459) (lf 7822239228152575868956) (lf 1548459) (lf 1548459)) (node (lf 1777753) (lf 9298167931624653324364) (lf 1777753) (lf 1777753)) (node (lf 140204310421719) (lf 7674593222366639472676) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 5972893717) (lf 12080930868) (lf 5972893717) (lf 5972893717)) (node (lf 117111747289221) (lf 9371909846634584522782) (lf 117111747289221) (lf 117111747289221)) (node (lf 8389369933) (lf 1130534358420930582) (lf 8389369933) (lf 8389369933)) (node (lf 3195139) (lf 9445624786226239815748) (lf 3195139) (lf 3195139))) (node (node (lf 10773348927598900822020) (lf 1144037459110920259) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 59928820162629) (lf 918834384642424878) (lf 59928820162629) (lf 59928820162629)) (node (lf 1990891) (lf 1071965571220619334) (lf 1990891) (lf 1990891)) (node (lf 3408183) (lf 9076861061328427384936) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1138821) (lf 3195205) (lf 1138821) (lf 1138821)) (node (lf 1908901) (lf 9371648634557661675544) (lf 1908901) (lf 1908901)) (node (lf 130305886822541) (lf 963882476215304238) (lf 130305886822541) (lf 130305886822541)) (node (lf 15638241445) (lf 1130533263338471512) (lf 15638241445) (lf 15638241445))) (node (node (lf 24740957888517) (lf 3277175) (lf 24740957888517) (lf 24740957888517)) (node (lf 34638441930791) (lf 117657945423896) (lf 34638441930791) (lf 34638441930791)) (node (lf 121510599237829) (lf 918844280247222336) (lf 121510599237829) (lf 121510599237829)) (node (lf 16040935654) (lf 8560172033800502018062) (lf 16040935654) (lf 16040935654))) (node (node (lf 7822230218758660702340) (lf 86865915248670) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 4094009373) (lf 8265096193911231774748) (lf 4094009373) (lf 4094009373)) (node (lf 119311441666201) (lf 139654889193596) (lf 119311441666201) (lf 119311441666201)) (node (lf 114852675792889672658288700) (lf 9445804912619148918820) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1286173) (lf 123151745310784) (lf 1286173) (lf 1286173)) (node (lf 44535120453701) (lf 100059853537324) (lf 44535120453701) (lf 44535120453701)) (node (lf 6376054815) (lf 1130534359494672422) (lf 6376054815) (lf 6376054815)) (node (lf 3424531) (lf 8560226107782356140102) (lf 3424531) (lf 3424531)))) (node (node (node (lf 303109) (lf 3440975) (lf 303109) (lf 303109)) (node (lf 25841409253391) (lf 900803493190008856) (lf 25841409253391) (lf 25841409253391)) (node (lf 7449665551) (lf 17046683694) (lf 7449665551) (lf 7449665551)) (node (lf 16040927463) (lf 1130534364192292972) (lf 16040927463) (lf 16040927463))) (node (node (lf 3154239495) (lf 3473791) (lf 3154239495) (lf 3154239495)) (node (lf 9076653869361651925142) (lf 85764994334748) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 65426915254343) (lf 1144030862041055296) (lf 65426915254343) (lf 65426915254343)) (node (lf 7986913395) (lf 8781478922788425629716) (lf 7986913395) (lf 7986913395))) (node (node (lf 87421443301511) (lf 1134996726899245086) (lf 87421443301511) (lf 87421443301511)) (node (lf 8523341871) (lf 10603560990) (lf 8523341871) (lf 8523341871)) (node (lf 778267) (lf 1062934733740933134) (lf 778267) (lf 778267)) (node (lf 141304358953199) (lf 8560172056890246201400) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 122606218043535) (lf 1144024269602144328) (lf 122606218043535) (lf 122606218043535)) (node (lf 7047159881) (lf 1135017065582231596) (lf 7047159881) (lf 7047159881)) (node (lf 123710025179345) (lf 891820483057057819) (lf 123710025179345) (lf 123710025179345)) (node (lf 3178785) (lf 9076870049835984470086) (lf 3178785) (lf 3178785)))) (node (node (node (lf 188423) (lf 3342681) (lf 188423) (lf 188423)) (node (lf 16308953267) (lf 1134990677302951960) (lf 16308953267) (lf 16308953267)) (node (lf 6510223433) (lf 9371864822732938641460) (lf 6510223433) (lf 6510223433)) (node (lf 1925227) (lf 1153059509289091182) (lf 1925227) (lf 1925227))) (node (node (lf 14161191059) (lf 900803493190197272) (lf 14161191059) (lf 14161191059)) (node (lf 101717040857240) (lf 963856087935991836) (lf 101717040857240) (lf 101717040857240)) (node (lf 119311441649815) (lf 9371909869724328706120) (lf 119311441649815) (lf 119311441649815)) (node (lf 1135041812513980628) (lf 8781478923887937257494) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 7896026205551489900678) (lf 112155286855726) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1614019) (lf 1008893184392560670) (lf 1614019) (lf 1614019)) (node (lf 1728667) (lf 1153002877057458196) (lf 1728667) (lf 1728667)) (node (lf 8658067521) (lf 9003074058645175894072) (lf 8658067521) (lf 8658067521))) (node (node (lf 6510092313) (lf 1144030862041055299) (lf 6510092313) (lf 6510092313)) (node (lf 1044953874766045380) (lf 1144037459110920236) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 843843) (lf 1130538759554515012) (lf 843843) (lf 843843)) (node (lf 3506477) (lf 9445831958406169002064) (lf 3506477) (lf 3506477)))) (node (node (node (lf 145137145528324) (lf 3309923) (lf 145137145528324) (lf 145137145528324)) (node (lf 134702322573477) (lf 1008889885857677336) (lf 134702322573477) (lf 134702322573477)) (node (lf 46734814781461) (lf 1135007169977516086) (lf 46734814781461) (lf 46734814781461)) (node (lf 139104127639757) (lf 8560172032700990390284) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 99516339626131) (lf 89620667170844) (lf 99516339626131) (lf 99516339626131)) (node (lf 1564843) (lf 9371765730346996776988) (lf 1564843) (lf 1564843)) (node (lf 53332287348809) (lf 117661971955796) (lf 53332287348809) (lf 53332287348809)) (node (lf 1144050111280365782) (lf 7674728330355460833316) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 101715094462613) (lf 900819991971561526) (lf 101715094462613) (lf 101715094462613)) (node (lf 8412634141899923931268) (lf 139648580960286) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15101305037) (lf 936838892849070116) (lf 15101305037) (lf 15101305037)) (node (lf 3416479) (lf 8781587035567761784900) (lf 3416479) (lf 3416479))) (node (node (lf 56628540203047) (lf 17046986878) (lf 56628540203047) (lf 56628540203047)) (node (lf 100344827939109294114947140) (lf 12214255662) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1990819) (lf 1153030366660919366) (lf 1990819) (lf 1990819)) (node (lf 3277113) (lf 9076870070726705397868) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 1138823) (lf 3162439) (lf 1138823) (lf 1138823)) (node (lf 3154485291) (lf 6715326495137909162008) (lf 3154485291) (lf 3154485291)) (node (lf 8707854109071898132620) (lf 963886874261880878) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16443547845) (lf 1153040262265569368) (lf 16443547845) (lf 16443547845))) (node (node (lf 9887797121270128132100) (lf 3219847) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 65424633258023) (lf 9371954879332323426328) (lf 65424633258023) (lf 65424633258023)) (node (lf 119311307415701) (lf 1135017065582231616) (lf 119311307415701) (lf 119311307415701)) (node (lf 7449976937) (lf 8560262105793049591822) (lf 7449976937) (lf 7449976937))) (node (node (lf 30238650343447) (lf 86865915412510) (lf 30238650343447) (lf 30238650343447)) (node (lf 16980091061) (lf 117658213859356) (lf 16980091061) (lf 16980091061)) (node (lf 123709622395033) (lf 1130494775330652172) (lf 123709622395033) (lf 123709622395033)) (node (lf 141304224653501) (lf 8707745999584586399782) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 103914386137229) (lf 1597504) (lf 103914386137229) (lf 103914386137229)) (node (lf 57729796874311) (lf 1135007169977434156) (lf 57729796874311) (lf 57729796874311)) (node (lf 15101321431) (lf 1130511270958104632) (lf 15101321431) (lf 15101321431)) (node (lf 3162391) (lf 9076734941847163109446) (lf 3162391) (lf 3162391)))) (node (node (node (lf 2483200005) (lf 3375445) (lf 2483200005) (lf 2483200005)) (node (lf 11142112669538808283150) (lf 1008889885857513496) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 12322920488879407054862) (lf 100067638165556) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 16577847527) (lf 1108015261108060268) (lf 16577847527) (lf 16577847527))) (node (node (lf 10671480967) (lf 878287699444989976) (lf 10671480967) (lf 10671480967)) (node (lf 1515577) (lf 918820090991181852) (lf 1515577) (lf 1515577)) (node (lf 65426780905495) (lf 1144031961552699456) (lf 65426780905495) (lf 65426780905495)) (node (lf 16577880275) (lf 8707800032884510294036) (lf 16577880275) (lf 16577880275))) (node (node (lf 118207768879239) (lf 98960543219756) (lf 118207768879239) (lf 118207768879239)) (node (lf 17114325151) (lf 1008893184392413214) (lf 17114325151) (lf 17114325151)) (node (lf 104576584825608356753915930) (lf 1130494775867523092) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 9445881521099734106334) (lf 8560181064089500958776) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 999903581552459926) (lf 1008918473160097859) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 119311039013063) (lf 1008918473160097836) (lf 119311039013063) (lf 119311039013063)) (node (lf 141302345474265) (lf 936856480001851419) (lf 141302345474265) (lf 141302345474265)) (node (lf 3195173) (lf 8560262142076933308496) (lf 3195173) (lf 3195173)))) (node (node (node (lf 2617368583) (lf 3473755) (lf 2617368583) (lf 2617368583)) (node (lf 31339638579221) (lf 8264952076524132401176) (lf 31339638579221) (lf 31339638579221)) (node (lf 15101206729) (lf 117659824472116) (lf 15101206729) (lf 15101206729)) (node (lf 15906726091) (lf 1153056753127964699) (lf 15906726091) (lf 15906726091))) (node (node (lf 1220629) (lf 963877532842246168) (lf 1220629) (lf 1220629)) (node (lf 1007677) (lf 1144000075715166236) (lf 1007677) (lf 1007677)) (node (lf 135804116164759) (lf 9372081006510169096264) (lf 135804116164759) (lf 135804116164759)) (node (lf 9298262528114529304756) (lf 9002947939163911618582) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 31337759301653) (lf 1597486) (lf 31337759301653) (lf 31337759301653)) (node (lf 1613893) (lf 109961766567966) (lf 1613893) (lf 1613893)) (node (lf 1810525) (lf 1130494776001740822) (lf 1810525) (lf 1810525)) (node (lf 141304291885280) (lf 9445804923614265196600) (lf 141304291885280) (lf 141304291885280))) (node (node (lf 303139) (lf 1135024762163740739) (lf 303139) (lf 303139)) (node (lf 614411) (lf 819754091852234798) (lf 614411) (lf 614411)) (node (lf 1925349) (lf 936857584546742342) (lf 1925349) (lf 1925349)) (node (lf 3457327) (lf 8781713147352444665944) (lf 3457327) (lf 3457327)))) (node (node (node (lf 145140366901254) (lf 3309929) (lf 145140366901254) (lf 145140366901254)) (node (lf 103915996881045) (lf 109961363914776) (lf 103915996881045) (lf 103915996881045)) (node (lf 64327135043605) (lf 7896125297933001785398) (lf 64327135043605) (lf 64327135043605)) (node (lf 130307833233612) (lf 8707800028486463782924) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 99516339658901) (lf 954870333855924252) (lf 99516339658901) (lf 99516339658901)) (node (lf 1466523) (lf 1008892084880932892) (lf 1466523) (lf 1466523)) (node (lf 53332287332377) (lf 9371954912317672259668) (lf 53332287332377) (lf 53332287332377)) (node (lf 1144050110474928310) (lf 8707800041680603316260) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 101165338640532) (lf 12215148598) (lf 101165338640532) (lf 101165338640532)) (node (lf 5839069255) (lf 109955994992684) (lf 5839069255) (lf 5839069255)) (node (lf 16980353237) (lf 1153059504323035172) (lf 16980353237) (lf 16980353237)) (node (lf 3547567) (lf 8560262135479863541828) (lf 3547567) (lf 3547567))) (node (node (lf 88859811120685952352403462) (lf 5829873772398985314328) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 100344827939107644646129676) (lf 116553870213166) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7852597349) (lf 1062963871671484496) (lf 7852597349) (lf 7852597349)) (node (lf 3440955) (lf 9445840980998586548332) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1204363) (lf 3375437) (lf 1204363) (lf 1204363)) (node (lf 59926403964941) (lf 7895918115857467949080) (lf 59926403964941) (lf 59926403964941)) (node (lf 6376005703) (lf 1008923970718318638) (lf 6376005703) (lf 6376005703)) (node (lf 7449944167) (lf 1130534363923857512) (lf 7449944167) (lf 7449944167))) (node (node (lf 13758472325) (lf 3441021) (lf 13758472325) (lf 13758472325)) (node (lf 93696104730988573316399126) (lf 711654505984540700) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 9003002018649834406084) (lf 1008918473160097856) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 8657936489) (lf 8781713106670514438158) (lf 8657936489) (lf 8657936489))) (node (node (lf 47832447049751) (lf 954870333990141982) (lf 47832447049751) (lf 47832447049751)) (node (lf 4362592311) (lf 9371954881531346681884) (lf 4362592311) (lf 4362592311)) (node (lf 1008925627905540248) (lf 1130533258238197772) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 9445872513899808129212) (lf 8560262118987189125158) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 990895282651873428) (lf 918844288233209928) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 7047028807) (lf 123151745286188) (lf 7047028807) (lf 7047028807)) (node (lf 14967038111) (lf 1130531062167699512) (lf 14967038111) (lf 14967038111)) (node (lf 3375389) (lf 8781623065464292442182) (lf 3375389) (lf 3375389)))) (node (node (node (lf 11074117765) (lf 3539285) (lf 11074117765) (lf 11074117765)) (node (lf 3691421747) (lf 819738698689396760) (lf 3691421747) (lf 3691421747)) (node (lf 6510223437) (lf 1008905279020466228) (lf 6510223437) (lf 6510223437)) (node (lf 16577781927) (lf 1153051255569866860) (lf 16577781927) (lf 16577781927))) (node (node (lf 1712271) (lf 83567380365336) (lf 1712271) (lf 1712271)) (node (lf 35737953542169) (lf 10469343260) (lf 35737953542169) (lf 35737953542169)) (node (lf 103367511432038939215052822) (lf 16912449600) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 68727329415221) (lf 8781713109969049321492) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 100615985488007) (lf 112155286855724) (lf 100615985488007) (lf 100615985488007)) (node (lf 8657575997) (lf 98966650126366) (lf 8657575997) (lf 8657575997)) (node (lf 2056413) (lf 1130522263658627092) (lf 2056413) (lf 2056413)) (node (lf 2105473) (lf 8781587028970692018232) (lf 2105473) (lf 2105473))) (node (node (lf 4362330141) (lf 1135019264605519939) (lf 4362330141) (lf 4362330141)) (node (lf 128107132035269) (lf 1008922871206674476) (lf 128107132035269) (lf 128107132035269)) (node (lf 1153045214564942040) (lf 1130522266879852612) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3162407) (lf 9076843033735778336848) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4765048839) (lf 3375457) (lf 4765048839) (lf 4765048839)) (node (lf 33538930286629) (lf 7822239225953552613400) (lf 33538930286629) (lf 33538930286629)) (node (lf 14430150867) (lf 9371954894725486215220) (lf 14430150867) (lf 14430150867)) (node (lf 15772246187) (lf 8559928838321111941132) (lf 15772246187) (lf 15772246187))) (node (node (lf 46732801155093) (lf 10201096216) (lf 46732801155093) (lf 46732801155093)) (node (lf 1007659) (lf 98966515908636) (lf 1007659) (lf 1007659)) (node (lf 9076798002144061571270) (lf 9371900864724097204300) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 69826975031351) (lf 9076861016248450646038) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 3825410071) (lf 918833285130903604) (lf 3825410071) (lf 3825410071)) (node (lf 117111747322053) (lf 8265096195010743402526) (lf 117111747322053) (lf 117111747322053)) (node (lf 6510321693) (lf 1130531059885998102) (lf 6510321693) (lf 6510321693)) (node (lf 17249059040) (lf 8560181070686570725444) (lf 17249059040) (lf 17249059040))) (node (node (lf 1400995) (lf 15033983072) (lf 1400995) (lf 1400995)) (node (lf 1679437) (lf 12080021550) (lf 1679437) (lf 1679437)) (node (lf 1925351) (lf 1062958374113345606) (lf 1925351) (lf 1925351)) (node (lf 3391797) (lf 9445804941206451241048) (lf 3391797) (lf 3391797)))) (node (node (node (lf 9597722763) (lf 3375473) (lf 9597722763) (lf 9597722763)) (node (lf 6936804533563976614036) (lf 112160387203096) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 102762974708232082422267924) (lf 117659958689846) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 7449960495) (lf 9003074034455920082956) (lf 7449960495) (lf 7449960495))) (node (node (lf 117110136316053) (lf 1008913529384468508) (lf 117110136316053) (lf 117110136316053)) (node (lf 1548349) (lf 109961632350236) (lf 1548349) (lf 1548349)) (node (lf 12691760790363645214744) (lf 123159664394326) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 1007723) (lf 9445669804630327558180) (lf 1007723) (lf 1007723))) (node (node (lf 1269787) (lf 109955995164736) (lf 1269787) (lf 1269787)) (node (lf 127008023060679) (lf 138546786975788) (lf 127008023060679) (lf 127008023060679)) (node (lf 16980353181) (lf 1130517866820010022) (lf 16980353181) (lf 16980353181)) (node (lf 3227913) (lf 8707908145663846449220) (lf 3227913) (lf 3227913))) (node (node (lf 1035927981061849222) (lf 6715317487938654404632) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 130305886871749) (lf 138546787123246) (lf 130305886871749) (lf 130305886871749)) (node (lf 7315693637) (lf 1071971068778758224) (lf 7315693637) (lf 7315693637)) (node (lf 3350935) (lf 9445840985396633059444) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 155659) (lf 3522881) (lf 155659) (lf 155659)) (node (lf 1908903) (lf 8264843990133075312664) (lf 1908903) (lf 1908903)) (node (lf 114912724033677) (lf 13422362670) (lf 114912724033677) (lf 114912724033677)) (node (lf 15906709733) (lf 1153059507275825232) (lf 15906709733) (lf 15906709733))) (node (node (lf 13624500363) (lf 3277173) (lf 13624500363) (lf 13624500363)) (node (lf 9002857885867424645268) (lf 9298113859841822457880) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 119311307530389) (lf 9371954895824997842998) (lf 119311307530389) (lf 119311307530389)) (node (lf 8523735087) (lf 8560027918612425900046) (lf 8523735087) (lf 8523735087))) (node (node (lf 6641530511650192507012) (lf 1144003926019784732) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 4094074925) (lf 112160655638556) (lf 4094074925) (lf 4094074925)) (node (lf 119311441764505) (lf 138553498501216) (lf 119311441764505) (lf 119311441764505)) (node (lf 2072701) (lf 9076861023945032040484) (lf 2072701) (lf 2072701))) (node (node (lf 1302683) (lf 117653516083264) (lf 1302683) (lf 1302683)) (node (lf 8486466154191170060422) (lf 12080021548) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 6510338079) (lf 1062940781927301158) (lf 6510338079) (lf 6510338079)) (node (lf 3260685) (lf 9076870048736472842308) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1089541) (lf 3539277) (lf 1089541) (lf 1089541)) (node (lf 11068532865973856059404) (lf 83565971079192) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 7449698375) (lf 1135030259721961518) (lf 7449698375) (lf 7449698375)) (node (lf 7986798663) (lf 1071986461069115419) (lf 7986798663) (lf 7986798663))) (node (node (lf 25840603750411) (lf 3383707) (lf 25840603750411) (lf 25840603750411)) (node (lf 135801968320663) (lf 8264852999531353325596) (lf 135801968320663) (lf 135801968320663)) (node (lf 9003002018649834291348) (lf 1008922871206674496) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1657395038999347280) (lf 7674674278363839266836) (lf 1657395038999347280) (lf 1657395038999347280))) (node (node (lf 87421443301523) (lf 10940039198) (lf 87421443301523) (lf 87421443301523)) (node (lf 4228309023) (lf 86865713922078) (lf 4228309023) (lf 4228309023)) (node (lf 761883) (lf 1130517865209397262) (lf 761883) (lf 761883)) (node (lf 115457138711704186634616894) (lf 9445831935316424818726) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 4228112399) (lf 1135017065582231619) (lf 4228112399) (lf 4228112399)) (node (lf 7047028805) (lf 954873077803057196) (lf 7047028805) (lf 7047028805)) (node (lf 6510288977) (lf 1107986673805738040) (lf 6510288977) (lf 6510288977)) (node (lf 3359007) (lf 9003074066341757288518) (lf 3359007) (lf 3359007)))) (node (node (node (lf 882795696851353733) (lf 3490135) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 12148170899) (lf 963853888912736280) (lf 12148170899) (lf 12148170899)) (node (lf 53331750395977) (lf 8265060178308352278580) (lf 53331750395977) (lf 53331750395977)) (node (lf 15638257865) (lf 1153052355081388059) (lf 15638257865) (lf 15638257865))) (node (node (lf 82814444134824463330082835) (lf 83567380529176) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 101717107974297) (lf 900805692213280796) (lf 101717107974297) (lf 101717107974297)) (node (lf 122610110881991) (lf 9371864833728054919240) (lf 122610110881991) (lf 122610110881991)) (node (lf 139104664461493) (lf 7674584207470803320854) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 7895918115861830975622) (lf 138549404860460) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 581699) (lf 918821190502973470) (lf 581699) (lf 581699)) (node (lf 1826971) (lf 1130534358286712852) (lf 1826971) (lf 1826971)) (node (lf 8658083905) (lf 9002983986652628320312) (lf 8658083905) (lf 8658083905))) (node (node (lf 4362313753) (lf 14227767363) (lf 4362313753) (lf 4362313753)) (node (lf 1044949476249747652) (lf 1144031961552699436) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 942181) (lf 1130534361507938372) (lf 942181) (lf 942181)) (node (lf 3375405) (lf 9445795929609149972560) (lf 3375405) (lf 3375405)))) (node (node (node (lf 13355901063) (lf 3539297) (lf 13355901063) (lf 13355901063)) (node (lf 93091568025198314593337364) (lf 918817891968090136) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1744981) (lf 954863182198341686) (lf 1744981) (lf 1744981)) (node (lf 8389500973) (lf 8781478918390379118604) (lf 8389500973) (lf 8389500973))) (node (node (lf 86321931657363) (lf 878288799225069596) (lf 86321931657363) (lf 86321931657363)) (node (lf 1548443) (lf 7896026204447548293148) (lf 1548443) (lf 1548443)) (node (lf 53332287348821) (lf 138552156323916) (lf 53332287348821) (lf 53332287348821)) (node (lf 140204310421687) (lf 8707610890496253411364) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 466969) (lf 12080144436) (lf 466969) (lf 466969)) (node (lf 125907840311429) (lf 123155906297886) (lf 125907840311429) (lf 125907840311429)) (node (lf 6241755165) (lf 1130537656955863062) (lf 6241755165) (lf 6241755165)) (node (lf 3219847) (lf 7969930296323065118788) (lf 3219847) (lf 3219847))) (node (node (lf 12148056197) (lf 16912769148) (lf 12148056197) (lf 12148056197)) (node (lf 44535388872717) (lf 954863182198259758) (lf 44535388872717) (lf 44535388872717)) (node (lf 1925315) (lf 1130534361642156102) (lf 1925315) (lf 1925315)) (node (lf 3424567) (lf 9445795942803289505896) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1204357) (lf 3260741) (lf 1204357) (lf 1204357)) (node (lf 15637880997) (lf 711652306961285144) (lf 15637880997) (lf 15637880997)) (node (lf 8707854109071898132676) (lf 1008918473160097838) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16443613413) (lf 1071975465952673819) (lf 16443613413) (lf 16443613413))) (node (node (lf 42334217805837) (lf 3342711) (lf 42334217805837) (lf 42334217805837)) (node (lf 31339772698647) (lf 9298122867041077215256) (lf 31339772698647) (lf 31339772698647)) (node (lf 134705007239381) (lf 963880277192015936) (lf 134705007239381) (lf 134705007239381)) (node (lf 17047609578) (lf 8707745986390446866446) (lf 17047609578) (lf 17047609578))) (node (node (lf 7822230220957683957892) (lf 89620801241118) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 8389107757) (lf 116558702215196) (lf 8389107757) (lf 8389107757)) (node (lf 123709622493385) (lf 129752774959212) (lf 123709622493385) (lf 123709622493385)) (node (lf 114852675792889672121417788) (lf 7674674288259443916838) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1946329101) (lf 123158389325888) (lf 1946329101) (lf 1946329101)) (node (lf 57729259987013) (lf 963870381587218476) (lf 57729259987013) (lf 57729259987013)) (node (lf 1040479) (lf 1130537658029604902) (lf 1040479) (lf 1040479)) (node (lf 3195157) (lf 8707800060372300988486) (lf 3195157) (lf 3195157)))) (node (node (node (lf 565253) (lf 3457359) (lf 565253) (lf 565253)) (node (lf 61026049810447) (lf 918817891967926296) (lf 61026049810447) (lf 61026049810447)) (node (lf 12322920488879407054918) (lf 1144052852273938478) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 16577798375) (lf 1099008061853302892) (lf 16577798375) (lf 16577798375))) (node (node (lf 3154370575) (lf 3506559) (lf 3154370575) (lf 3154370575)) (node (lf 9076626847213796245654) (lf 819740897712635932) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 48934106488855) (lf 1008923970718318656) (lf 48934106488855) (lf 48934106488855)) (node (lf 16577896691) (lf 9445615752638705991700) (lf 16577896691) (lf 16577896691))) (node (node (lf 100615985504407) (lf 1134993975838007326) (lf 100615985504407) (lf 100615985504407)) (node (lf 8523341855) (lf 1134993975837818910) (lf 8523341855) (lf 8523341855)) (node (lf 680011) (lf 1130534357884059662) (lf 680011) (lf 680011)) (node (lf 141304358953151) (lf 8707746009480191049784) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 122608365592727) (lf 954875276826345539) (lf 122608365592727) (lf 122608365592727)) (node (lf 114912455614661) (lf 1144024264971190316) (lf 114912455614661) (lf 114912455614661)) (node (lf 141302345490649) (lf 891820488761327684) (lf 141302345490649) (lf 141302345490649)) (node (lf 3244321) (lf 9445804931310846591046) (lf 3244321) (lf 3244321)))) (node (node (node (lf 319495) (lf 3359067) (lf 319495) (lf 319495)) (node (lf 8929043885775664726162) (lf 1143997876691910680) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 123709085556937) (lf 8265096207105371308084) (lf 123709085556937) (lf 123709085556937)) (node (lf 7449976939) (lf 1130538762775740532) (lf 7449976939) (lf 7449976939))) (node (node (lf 12013723795) (lf 918817891968114712) (lf 12013723795) (lf 12013723795)) (node (lf 499763) (lf 1008892084880785436) (lf 499763) (lf 499763)) (node (lf 135804250415255) (lf 123158724870216) (lf 135804250415255) (lf 135804250415255)) (node (lf 1135041812513980596) (lf 9445561710542689075222) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 7896026205551422750854) (lf 123156241842222) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1630403) (lf 10603724830) (lf 1630403) (lf 1630403)) (node (lf 2056395) (lf 1153006726691160084) (lf 2056395) (lf 2056395)) (node (lf 70926889394241) (lf 9076861034940148318264) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 1297071879068287000) (lf 14362632278) (lf 1297071879068287000) (lf 1297071879068287000)) (node (lf 1663051) (lf 16912449580) (lf 1663051) (lf 1663051)) (node (lf 843811) (lf 1153029265336860699) (lf 843811) (lf 843811)) (node (lf 3522861) (lf 9445840965605423759440) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1188989885655072772) (lf 3342691) (lf 1188989885655072772) (lf 1188989885655072772)) (node (lf 134702322573461) (lf 10201071640) (lf 134702322573461) (lf 134702322573461)) (node (lf 64327403610181) (lf 1144014369366474806) (lf 64327403610181) (lf 64327403610181)) (node (lf 139104127590605) (lf 8707745985290935238668) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 117108525670547) (lf 85766403784732) (lf 117108525670547) (lf 117108525670547)) (node (lf 1564827) (lf 918820090991345692) (lf 1564827) (lf 1564827)) (node (lf 53332287348761) (lf 9298122900026426048596) (lf 53332287348761) (lf 53332287348761)) (node (lf 1144050111280365750) (lf 7674737337554715590692) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 119307280507029) (lf 918834384642531382) (lf 119307280507029) (lf 119307280507029)) (node (lf 8412670170696942895236) (lf 98959536537644) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16980386013) (lf 1130517866685792292) (lf 16980386013) (lf 16980386013)) (node (lf 3449251) (lf 9002947964452679057476) (lf 3449251) (lf 3449251))) (node (node (lf 10846928735012479320070) (lf 17046683715) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 100344237589254090412032012) (lf 1144014369366392878) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 8929278100447367282850) (lf 1153059506604736582) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3309881) (lf 9445804952201567518828) (lf 3309881) (lf 3309881))))) (node (node (node (node (lf 1204359) (lf 3211591) (lf 1204359) (lf 1204359)) (node (lf 15771984011) (lf 711652308303462424) (lf 15771984011) (lf 15771984011)) (node (lf 8707854107422429315212) (lf 1008922871206674478) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16443547813) (lf 1153059507812696152) (lf 16443547813) (lf 16443547813))) (node (node (lf 10537246859) (lf 3375485) (lf 10537246859) (lf 10537246859)) (node (lf 34638307581975) (lf 138548666662936) (lf 34638307581975) (lf 34638307581975)) (node (lf 134704738771093) (lf 1144024264971190336) (lf 134704738771093) (lf 134704738771093)) (node (lf 7449976913) (lf 8707836058382994440206) (lf 7449976913) (lf 7449976913))) (node (node (lf 47830836387863) (lf 107212987432990) (lf 47830836387863) (lf 47830836387863)) (node (lf 16980091037) (lf 9371909845535072895004) (lf 16980091037) (lf 16980091037)) (node (lf 1008925627905638600) (lf 882790748511567884) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 9445872513900345131228) (lf 8707800042780114944038) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 121506572181645) (lf 138549404860480) (lf 121506572181645) (lf 121506572181645)) (node (lf 5436416071) (lf 112155286831148) (lf 5436416071) (lf 5436416071)) (node (lf 17114603743) (lf 1130512370469748792) (lf 17114603743) (lf 17114603743)) (node (lf 3277079) (lf 9445669823322025230406) (lf 3277079) (lf 3277079)))) (node (node (node (lf 4630683653) (lf 3391829) (lf 4630683653) (lf 4630683653)) (node (lf 11142328850567594852390) (lf 10200907800) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 12322920488879407022094) (lf 9371765743541136310324) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 16040911047) (lf 1108015258960576620) (lf 16040911047) (lf 16040911047))) (node (node (lf 86871016292486) (lf 711652308504789016) (lf 86871016292486) (lf 86871016292486)) (node (lf 35737953558581) (lf 954848888547016732) (lf 35737953558581) (lf 35737953558581)) (node (lf 103367511432038939215151174) (lf 15033172032) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16577880243) (lf 8781587009179482718228) (lf 16577880243) (lf 16577880243))) (node (node (lf 118209782161559) (lf 10939269164) (lf 118209782161559) (lf 118209782161559)) (node (lf 139650796011678) (lf 10603577374) (lf 139650796011678) (lf 139650796011678)) (node (lf 1827037) (lf 1130504671472320532) (lf 1827037) (lf 1827037)) (node (lf 9445881521099733975230) (lf 8781541992974418231352) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 999903581552459918) (lf 13690830915) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 128107132035271) (lf 13690830892) (lf 128107132035271) (lf 128107132035271)) (node (lf 141302345474257) (lf 936856485035114564) (lf 141302345474257) (lf 141302345474257)) (node (lf 3260709) (lf 8707836094666878156880) (lf 3260709) (lf 3260709)))) (node (node (node (lf 4764852231) (lf 3490139) (lf 4764852231) (lf 4764852231)) (node (lf 64325255864371) (lf 98966247473176) (lf 64325255864371) (lf 64325255864371)) (node (lf 123159329734856) (lf 9371909858729212428340) (lf 123159329734856) (lf 123159329734856)) (node (lf 15906726059) (lf 1153056754939986038) (lf 15906726059) (lf 15906726059))) (node (node (lf 46732801122323) (lf 1008895936929988632) (lf 46732801122323) (lf 46732801122323)) (node (lf 516147) (lf 7379508363183486566428) (lf 516147) (lf 516147)) (node (lf 135804653068487) (lf 8265096220299510841420) (lf 135804653068487) (lf 135804653068487)) (node (lf 1135041811574325428) (lf 8560262110191096102934) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 48929945346069) (lf 138546787147822) (lf 48929945346069) (lf 48929945346069)) (node (lf 46734412161093) (lf 8265060166213724373022) (lf 46734412161093) (lf 46734412161093)) (node (lf 6510321749) (lf 1130504671606538262) (lf 6510321749) (lf 6510321749)) (node (lf 17249059068) (lf 9445840952411284226104) (lf 17249059068) (lf 17249059068))) (node (node (lf 319523) (lf 1144031961552699459) (lf 319523) (lf 319523)) (node (lf 15772262603) (lf 900818886352863278) (lf 15772262603) (lf 15772262603)) (node (lf 1990885) (lf 1130522267014070342) (lf 1990885) (lf 1990885)) (node (lf 3506479) (lf 9076861052532334362712) (lf 3506479) (lf 3506479)))) (node (node (node (lf 145140366901252) (lf 3342697) (lf 145140366901252) (lf 145140366901252)) (node (lf 134702859460773) (lf 9371846792941266337816) (lf 134702859460773) (lf 134702859460773)) (node (lf 102762974726248130400632900) (lf 8265060179407863906358) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 138554371817676) (lf 8560262104693537964044) (lf 138554371817676) (lf 138554371817676))) (node (node (lf 117108525703317) (lf 963856087936163868) (lf 117108525703317) (lf 117108525703317)) (node (lf 2056371) (lf 10469507100) (lf 2056371) (lf 2056371)) (node (lf 48933972287513) (lf 138552693194836) (lf 48933972287513) (lf 48933972287513)) (node (lf 9372058511608756486326) (lf 8781587017975575740452) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 118757524684948) (lf 12214362166) (lf 118757524684948) (lf 118757524684948)) (node (lf 6912925767) (lf 116553870065708) (lf 6912925767) (lf 6912925767)) (node (lf 14832803997) (lf 1130504672680280102) (lf 14832803997) (lf 14832803997)) (node (lf 3383707) (lf 8707836088069808390212) (lf 3383707) (lf 3383707))) (node (node (lf 12282290311) (lf 702645107706527768) (lf 12282290311) (lf 12282290311)) (node (lf 100344827939109294114897932) (lf 117653516058670) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7047258181) (lf 1062963869524000848) (lf 7047258181) (lf 7047258181)) (node (lf 3473723) (lf 9076897093423981297774) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 1335435) (lf 3391821) (lf 1335435) (lf 1335435)) (node (lf 33538124849165) (lf 8264852997332330070040) (lf 33538124849165) (lf 33538124849165)) (node (lf 7449747527) (lf 14362001454) (lf 7449747527) (lf 7449747527)) (node (lf 7986815079) (lf 1130537662458789992) (lf 7986815079) (lf 7986815079))) (node (node (lf 13758603405) (lf 3473789) (lf 13758603405) (lf 13758603405)) (node (lf 101717107957911) (lf 711654506118758428) (lf 101717107957911) (lf 101717107957911)) (node (lf 8117540287063797563540) (lf 13690830912) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 7315726417) (lf 9076861011850404134926) (lf 7315726417) (lf 7315726417))) (node (node (lf 84022336846697872777953286) (lf 963857187447791646) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 4362592303) (lf 138548935098396) (lf 4362592303) (lf 4362592303)) (node (lf 1008925627771322520) (lf 1071941932861472780) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 9335178535360133824700) (lf 8781713119864653971494) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 990895282651873420) (lf 954873085252239432) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 57729796874309) (lf 524332) (lf 57729796874309) (lf 57729796874309)) (node (lf 17114587295) (lf 1062950677531951160) (lf 17114587295) (lf 17114587295)) (node (lf 3391773) (lf 9445705852119044259910) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13221601413) (lf 3359063) (lf 13221601413) (lf 13221601413)) (node (lf 3557187603) (lf 83567179055128) (lf 3557187603) (lf 3557187603)) (node (lf 663629) (lf 12080119860) (lf 663629) (lf 663629)) (node (lf 15503777959) (lf 1153059509154873452) (lf 15503777959) (lf 15503777959))) (node (node (lf 1712269) (lf 89620398587928) (lf 1712269) (lf 1712269)) (node (lf 1405154423445291032) (lf 1134992876326191132) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 103367511432038389123694614) (lf 17046683712) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 68727329169461) (lf 9076861015148939018260) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 118208171532423) (lf 116553870237740) (lf 118208171532423) (lf 118208171532423)) (node (lf 8657575993) (lf 7527091324072197799966) (lf 8657575993) (lf 8657575993)) (node (lf 1810587) (lf 1130531059751780372) (lf 1810587) (lf 1810587)) (node (lf 8658083965) (lf 9002947957855609290808) (lf 8658083965) (lf 8658083965))) (node (node (lf 6509813789) (lf 1144026463994478659) (lf 6509813789) (lf 6509813789)) (node (lf 128107668906181) (lf 14227767340) (lf 128107668906181) (lf 128107668906181)) (node (lf 1153045214564942032) (lf 1044942876092203076) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3211559) (lf 9445777915210640457808) (lf 3211559) (lf 3211559)))) (node (node (node (lf 10134610055) (lf 3408225) (lf 10134610055) (lf 10134610055)) (node (lf 31339638464533) (lf 7896026202248525037592) (lf 31339638464533) (lf 31339638464533)) (node (lf 14295916691) (lf 138550545711156) (lf 14295916691) (lf 14295916691)) (node (lf 9224444023324234301610) (lf 7674584201973245181964) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 46732801187861) (lf 13087473688) (lf 46732801187861) (lf 46732801187861)) (node (lf 94905178124558540946620442) (lf 9371756723147742019612) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 8191327264458147414166) (lf 117661435084876) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 13798732086116386390102) (lf 9445795897723312766998) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 5972893719) (lf 954870335466537012) (lf 5972893719) (lf 5972893719)) (node (lf 112713432342661) (lf 116558836432926) (lf 112713432342661) (lf 112713432342661)) (node (lf 6241820749) (lf 1062934734277804054) (lf 6241820749) (lf 6241820749)) (node (lf 17249042656) (lf 8707755023276515573828) (lf 17249042656) (lf 17249042656))) (node (node (lf 1466531) (lf 1135030262339436640) (lf 1466531) (lf 1466531)) (node (lf 44535388921925) (lf 1144013269854748718) (lf 44535388921925) (lf 44535388921925)) (node (lf 1990887) (lf 1130533262130511942) (lf 1990887) (lf 1990887)) (node (lf 3424565) (lf 9445840970003470270552) (lf 3424565) (lf 3424565)))) (node (node (node (lf 11476770955) (lf 3408241) (lf 11476770955) (lf 11476770955)) (node (lf 9002857885867424759972) (lf 9298077831044803428376) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 102762974726246480931749908) (lf 9298122883533751631926) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1040495) (lf 9076861010750892507148) (lf 1040495) (lf 1040495))) (node (node (lf 99516339626117) (lf 10469269532) (lf 99516339626117) (lf 99516339626117)) (node (lf 4362575925) (lf 9371846795140289593372) (lf 4362575925) (lf 4362575925)) (node (lf 12691792317210438467608) (lf 9371954913417183887446) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 2072827) (lf 8781623046772594769956) (lf 2072827) (lf 2072827))) (node (node (lf 237595) (lf 109964249595968) (lf 237595) (lf 237595)) (node (lf 118210990497927) (lf 98960341893164) (lf 118210990497927) (lf 118210990497927)) (node (lf 1826911) (lf 972868787232243750) (lf 1826911) (lf 1826911)) (node (lf 3260681) (lf 8781695121958818873412) (lf 3260681) (lf 3260681))) (node (node (lf 1368229) (lf 702645109048705048) (lf 1368229) (lf 1368229)) (node (lf 112713566560397) (lf 139646432968750) (lf 112713566560397) (lf 112713566560397)) (node (lf 7315693605) (lf 1130534362313244752) (lf 7315693605) (lf 7315693605)) (lf 3375425))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3547567) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15637880999) (lf 85772107743256) (lf 15637880999) (lf 15637880999)) (node (lf 130306155323533) (lf 1135017065582231598) (lf 130306155323533) (lf 130306155323533)) (node (lf 16443580645) (lf 1130531064315183192) (lf 16443580645) (lf 16443580645))) (node (node (lf 7453250302387237781643) (lf 3342709) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1499191) (lf 9371900836136794882072) (lf 1499191) (lf 1499191)) (node (lf 117112149942421) (lf 138550679928886) (lf 117112149942421) (lf 117112149942421)) (node (lf 139654017663206) (lf 9445561706144642564110) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 7822122132367603810436) (lf 1144000075715338268) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 4094074909) (lf 9298077833243826683932) (lf 4094074909) (lf 4094074909)) (node (lf 123709622509769) (lf 139653010145376) (lf 123709622509769) (lf 123709622509769)) (node (lf 70926889558125) (lf 9445795905419894161444) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 1269907) (lf 117660831105088) (lf 1269907) (lf 1269907)) (node (lf 1035945575395639430) (lf 1135006070465789996) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 778327) (lf 1130533259983028262) (lf 778327) (lf 778327)) (node (lf 3162383) (lf 9445804930211334963268) (lf 3162383) (lf 3162383)))) (node (node (node (lf 106501) (lf 3359055) (lf 106501) (lf 106501)) (node (lf 90673421238057828838834188) (lf 819738698689380376) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 5033746447) (lf 1144037459110920238) (lf 5033746447) (lf 5033746447)) (node (lf 7986798631) (lf 1071986464089030764) (lf 7986798631) (lf 7986798631))) (node (node (lf 2080497675) (lf 3408255) (lf 2080497675) (lf 2080497675)) (node (lf 7010591510958326464662) (lf 86871887822876) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1761367) (lf 14227767360) (lf 1761367) (lf 1761367)) (node (lf 1657395038865129552) (lf 7969822183543728963604) (lf 1657395038865129552) (lf 1657395038865129552))) (node (node (lf 100615582834835) (lf 10603749406) (lf 100615582834835) (lf 100615582834835)) (node (lf 8523341879) (lf 918821190502809630) (lf 8523341879) (lf 8523341879)) (node (lf 778323) (lf 1130522263255973902) (lf 778323) (lf 778323)) (node (lf 115457138711704186097745982) (lf 7305793459875714990136) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 86441664369572064459407374) (lf 1135017070347386952) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 5973352521) (lf 963880277192015916) (lf 5973352521) (lf 5973352521)) (node (lf 8657838169) (lf 1130538758749208632) (lf 8657838169) (lf 8657838169)) (node (lf 3473695) (lf 9076861042636729712710) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1105927) (lf 3178841) (lf 1105927) (lf 1105927)) (node (lf 16308936883) (lf 1008889885857529880) (lf 16308936883) (lf 16308936883)) (node (lf 5436448841) (lf 112162266251316) (lf 5436448841) (lf 5436448841)) (node (lf 15638241481) (lf 1153052356893474926) (lf 15638241481) (lf 15638241481))) (node (node (lf 10134659219) (lf 107212584779800) (lf 10134659219) (lf 10134659219)) (node (lf 12416639129) (lf 918820090991198236) (lf 12416639129) (lf 12416639129)) (node (lf 122610110881943) (lf 116561655005256) (lf 122610110881943) (lf 122610110881943)) (node (lf 139104664330421) (lf 7305658333195195957270) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 7896026205551489900690) (lf 139646432993324) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 614467) (lf 954849988058808350) (lf 614467) (lf 614467)) (node (lf 1728715) (lf 1130537656821645332) (lf 1728715) (lf 1728715)) (node (lf 70927023611969) (lf 8707908139066776682552) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 6509797401) (lf 14228676692) (lf 6509797401) (lf 6509797401)) (node (lf 1044953874296258756) (lf 15033172012) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 827459) (lf 1098986069003108379) (lf 827459) (lf 827459)) (node (lf 3391789) (lf 9076870055333542608976) (lf 3391789) (lf 3391789)))) (node (node (node (lf 13356032135) (lf 3162467) (lf 13356032135) (lf 13356032135)) (node (lf 101716973740181) (lf 954846689523925016) (lf 101716973740181) (lf 101716973740181)) (node (lf 48933972369477) (lf 1008906378532094006) (lf 48933972369477) (lf 48933972369477)) (node (lf 7315497005) (lf 9445561705045130936332) (lf 7315497005) (lf 7315497005))) (node (node (lf 99516071190675) (lf 89620667007004) (lf 99516071190675) (lf 99516071190675)) (node (lf 2056381) (lf 8264961085922410414108) (lf 2056381) (lf 2056381)) (node (lf 48934106603593) (lf 139651667968076) (lf 48934106603593) (lf 48934106603593)) (node (lf 140204310323415) (lf 7674674287159932289060) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 729113) (lf 13087703092) (lf 729113) (lf 729113)) (node (lf 8412670172896167502018) (lf 9298167906335885885470) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 8389369885) (lf 1130538756467507222) (lf 8389369885) (lf 8389369885)) (node (lf 3293443) (lf 8560226106682844512324) (lf 3293443) (lf 3293443))) (node (node (lf 15369412773) (lf 16912449603) (lf 15369412773) (lf 15369412773)) (node (lf 59928820162573) (lf 963870381587218478) (lf 59928820162573) (lf 59928820162573)) (node (lf 1925283) (lf 1130537660177088582) (lf 1925283) (lf 1925283)) (node (lf 3178809) (lf 9076870068527682142312) (lf 3178809) (lf 3178809))))) (node (node (node (node (lf 1335429) (lf 3293509) (lf 1335429) (lf 1335429)) (node (lf 1908921) (lf 711652307095502872) (lf 1908921) (lf 1908921)) (node (lf 8117504253868195217548) (lf 13690830894) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15906676933) (lf 1130534362850115672) (lf 15906676933) (lf 15906676933))) (node (node (lf 9887652997285959254020) (lf 3449251) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 65424767508519) (lf 9371909843336049639448) (lf 65424767508519) (lf 65424767508519)) (node (lf 121510599237781) (lf 1008916274136809536) (lf 121510599237781) (lf 121510599237781)) (node (lf 17047609574) (lf 7969885230639977381902) (lf 17047609574) (lf 17047609574))) (node (node (lf 7822230220957885309060) (lf 810734798842003486) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 8389107741) (lf 9371900838335818137628) (lf 8389107741) (lf 8389107741)) (node (lf 123709622493337) (lf 1130484879725854732) (lf 123709622493337) (lf 123709622493337)) (node (lf 114852565098911132447113276) (lf 7969876236634862157862) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 6241361933) (lf 1335360) (lf 6241361933) (lf 6241361933)) (node (lf 4899528773) (lf 1008906378532012076) (lf 4899528773) (lf 4899528773)) (node (lf 778271) (lf 1130538757541249062) (lf 778271) (lf 778271)) (node (lf 3277077) (lf 8781587036667273412678) (lf 3277077) (lf 3277077)))) (node (node (node (lf 2483134469) (lf 3490127) (lf 2483134469) (lf 2483134469)) (node (lf 34637770711055) (lf 954846689523761176) (lf 34637770711055) (lf 34637770711055)) (node (lf 12322848423588385046542) (lf 7896026217641687826484) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 15638257863) (lf 1130537662727225452) (lf 15638257863) (lf 15638257863))) (node (node (lf 9961448981879698046982) (lf 3539327) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 9076653869361651826838) (lf 85766202294300) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 65426915254295) (lf 14362001472) (lf 65426915254295) (lf 65426915254295)) (node (lf 16443662547) (lf 7674737328758622568468) (lf 16443662547) (lf 16443662547))) (node (node (lf 118208171548823) (lf 4496670764) (lf 118208171548823) (lf 118208171548823)) (node (lf 12819292319) (lf 86865713938462) (lf 12819292319) (lf 12819292319)) (node (lf 1007691) (lf 1153059502846640142) (lf 1007691) (lf 1007691)) (node (lf 141304358887647) (lf 7674737348549831868472) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 855771350710796430) (lf 954875284275494988) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 119310502125765) (lf 954875276826345516) (lf 119310502125765) (lf 119310502125765)) (node (lf 141302345490641) (lf 891820486613844036) (lf 141302345490641) (lf 141302345490641)) (node (lf 3277089) (lf 9445831952908610863174) (lf 3277089) (lf 3277089)))) (node (node (node (lf 581639) (lf 3391835) (lf 581639) (lf 581639)) (node (lf 1482805) (lf 810731500105793560) (lf 1482805) (lf 1482805)) (node (lf 14027432137) (lf 116560312827956) (lf 14027432137) (lf 14027432137)) (node (lf 109412288176133265261412394) (lf 1153055655428358260) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 14161207443) (lf 954846689523949592) (lf 14161207443) (lf 14161207443)) (node (lf 499755) (lf 10469359644) (lf 499755) (lf 499755)) (node (lf 135804116164807) (lf 138551887888456) (lf 135804116164807) (lf 135804116164807)) (node (lf 1135041812513849524) (lf 9076680872263355498518) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 1253401) (lf 123151745310766) (lf 1253401) (lf 1253401)) (node (lf 1663171) (lf 1134993975837982750) (lf 1663171) (lf 1663171)) (node (lf 1663131) (lf 1153002877058244628) (lf 1663131) (lf 1663131)) (node (lf 8657838145) (lf 9445795916415010439224) (lf 8657838145) (lf 8657838145))) (node (node (lf 1297089471254331416) (lf 14362001475) (lf 1297089471254331416) (lf 1297089471254331416)) (node (lf 630859) (lf 17046683692) (lf 630859) (lf 630859)) (node (lf 106994141370981130044981282) (lf 1153029267149291588) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3359023) (lf 8707908156658962727000) (lf 3359023) (lf 3359023)))) (node (node (node (lf 145140366753796) (lf 3178857) (lf 145140366753796) (lf 145140366753796)) (node (lf 101716973625493) (lf 1134990677303099416) (lf 101716973625493) (lf 101716973625493)) (node (lf 48933972254741) (lf 7896107283534492270646) (lf 48933972254741) (lf 48933972254741)) (node (lf 1135037413930598604) (lf 7674737324360576057356) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 117110136283283) (lf 107212853215260) (lf 117110136283283) (lf 117110136283283)) (node (lf 2056383) (lf 954848888547180572) (lf 2056383) (lf 2056383)) (node (lf 48934106505241) (lf 9371909876321398472788) (lf 48934106505241) (lf 48934106505241)) (node (lf 1144050111280234678) (lf 7969930278730879074340) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 119309428007063) (lf 954863182198366262) (lf 119309428007063) (lf 119309428007063)) (node (lf 8412670172895966150788) (lf 100059182383148) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15101304989) (lf 1062939682415673380) (lf 15101304989) (lf 15101304989)) (node (lf 3482023) (lf 9076734940747651481668) (lf 3482023) (lf 3482023))) (node (node (lf 10847144907794593103878) (lf 17047249022) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 100344827885064449117683724) (lf 109955995140142) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1876069) (lf 1044949473161969744) (lf 1876069) (lf 1876069)) (node (lf 3359035) (lf 9076897092324469669996) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1335431) (lf 3293511) (lf 1335431) (lf 1335431)) (node (lf 128654337392778) (lf 7526983234382605828120) (lf 128654337392778) (lf 128654337392778)) (node (lf 8707854109071898083468) (lf 14227767342) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 15369543845) (lf 1062977065811017832) (lf 15369543845) (lf 15369543845))) (node (node (lf 13758472331) (lf 3391869) (lf 13758472331) (lf 13758472331)) (node (lf 65424633159703) (lf 139648178307096) (lf 65424633159703) (lf 65424633159703)) (node (lf 121510330671253) (lf 954875276826345536) (lf 121510330671253) (lf 121510330671253)) (node (lf 8657952873) (lf 8781623034677966864398) (lf 8657952873) (lf 8657952873))) (node (node (lf 47832447000599) (lf 918821190502998046) (lf 47832447000599) (lf 47832447000599)) (node (lf 138551150149788) (lf 123155772080156) (lf 138551150149788) (lf 138551150149788)) (node (lf 1008925627905638552) (lf 1130531059214909452) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 9445872513900345131196) (lf 9002947947960004640806) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 846763051944411276) (lf 138546787147840) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 57730333745223) (lf 116553870213164) (lf 57730333745223) (lf 57730333745223)) (node (lf 15101321375) (lf 936849885817864248) (lf 15101321375) (lf 15101321375)) (node (lf 3293463) (lf 8560262136579375169606) (lf 3293463) (lf 3293463)))) (node (node (node (lf 4630814725) (lf 3424597) (lf 4630814725) (lf 4630814725)) (node (lf 11142328850567594852366) (lf 1134990677302935576) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1712209) (lf 918833285130879028) (lf 1712209) (lf 1712209)) (node (lf 16040911015) (lf 1130538762238869612) (lf 16040911015) (lf 16040911015))) (node (node (lf 1171597) (lf 878288798956634136) (lf 1171597) (lf 1171597)) (node (lf 31339772813337) (lf 963856087935975452) (lf 31339772813337) (lf 31339772813337)) (node (lf 103366625961301253300994070) (lf 1135030259721961536) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 9224480056519836713138) (lf 9445669795834234535956) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 100615985488019) (lf 4496818220) (lf 100615985488019) (lf 100615985488019)) (node (lf 4362592313) (lf 1144001175226794014) (lf 4362592313) (lf 4362592313)) (node (lf 1810643) (lf 1130512368053829652) (lf 1810643) (lf 1810643)) (node (lf 9445881521099197104318) (lf 9076689898154307928120) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 8191210140077751713934) (lf 13691805772) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 128107668906183) (lf 1135019264605519916) (lf 128107668906183) (lf 128107668906183)) (node (lf 141302345441489) (lf 1130517868833275972) (lf 141302345441489) (lf 141302345441489)) (node (lf 3309861) (lf 9445705857616602398800) (lf 3309861) (lf 3309861)))) (node (node (node (lf 2617434119) (lf 3539291) (lf 2617434119) (lf 2617434119)) (node (lf 29140480991253) (lf 9371756720948718764056) (lf 29140480991253) (lf 29140480991253)) (node (lf 1728595) (lf 123157382692916) (lf 1728595) (lf 1728595)) (node (lf 16040943819) (lf 1153059509825962102) (lf 16040943819) (lf 16040943819))) (node (node (lf 29139004497941) (lf 1008913529116033048) (lf 29139004497941) (lf 29139004497941)) (node (lf 516123) (lf 7527082315773431414812) (lf 516123) (lf 516123)) (node (lf 122609976533143) (lf 116561923440716) (lf 122609976533143) (lf 122609976533143)) (node (lf 2023543) (lf 8781713111068560949270) (lf 2023543) (lf 2023543))) (node (node (lf 204823) (lf 139646432993326) (lf 204823) (lf 204823)) (node (lf 97926681079912863791333380) (lf 112160789856286) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6510321741) (lf 1130511268676403222) (lf 6510321741) (lf 6510321741)) (node (lf 141304291885280) (lf 7674737355146901635140) (lf 141304291885280) (lf 141304291885280))) (node (node (lf 1351843) (lf 15033720928) (lf 1351843) (lf 1351843)) (node (lf 13758980235) (lf 963869282075574318) (lf 13758980235) (lf 13758980235)) (node (lf 1876163) (lf 1044943975603830854) (lf 1876163) (lf 1876163)) (node (lf 3522863) (lf 9445795934007196483672) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1006739467) (lf 3457387) (lf 1006739467) (lf 1006739467)) (node (lf 134702859460757) (lf 7822338305145354944536) (lf 134702859460757) (lf 134702859460757)) (node (lf 102762089264516544363790356) (lf 112162400469046) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 138554371768524) (lf 8781623033578455236620) (lf 138554371768524) (lf 138554371768524))) (node (node (lf 99516071190661) (lf 963877533110681628) (lf 99516071190661) (lf 99516071190661)) (node (lf 2056347) (lf 1134992876326354972) (lf 2056347) (lf 2056347)) (node (lf 53332287234073) (lf 139652204838996) (lf 53332287234073) (lf 53332287234073)) (node (lf 1024123) (lf 9002947946860493013028) (lf 1024123) (lf 1024123))) (node (node (lf 118759605084310) (lf 13087719478) (lf 118759605084310) (lf 118759605084310)) (node (lf 5839052807) (lf 117653515911212) (lf 5839052807) (lf 5839052807)) (node (lf 16980353229) (lf 1130511269750145062) (lf 16980353229) (lf 16980353229)) (node (lf 3178761) (lf 8781623064364780814404) (lf 3178761) (lf 3178761))) (node (node (lf 15503646887) (lf 702645107840745496) (lf 15503646887) (lf 15503646887)) (node (lf 114912724082885) (lf 123151745286190) (lf 114912724082885) (lf 114912724082885)) (node (lf 7047258149) (lf 1130533262801600592) (lf 7047258149) (lf 7047258149)) (node (lf 3506491) (lf 9445831974898843418734) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1335443) (lf 3440973) (lf 1335443) (lf 1335443)) (node (lf 59926403915789) (lf 86871619387416) (lf 59926403915789) (lf 59926403915789)) (node (lf 5436399631) (lf 1135024762163740718) (lf 5436399631) (lf 5436399631)) (node (lf 7047274567) (lf 1130538761970434152) (lf 7047274567) (lf 7047274567))) (node (node (lf 112710479093893) (lf 3506557) (lf 112710479093893) (lf 112710479093893)) (node (lf 101717107859607) (lf 6715326497336932417564) (lf 101717107859607) (lf 101717107859607)) (node (lf 9003002018649834406036) (lf 1135019264605519936) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 8657903697) (lf 9445795893325266255886) (lf 8657903697) (lf 8657903697))) (node (node (lf 84023517438318590189256710) (lf 1008895937332641822) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 4362592287) (lf 139648446742556) (lf 4362592287) (lf 4362592287)) (node (lf 778333) (lf 1130537656284774412) (lf 778333) (lf 778333)) (node (lf 2089087) (lf 9003074048749571244070) (lf 2089087) (lf 2089087))) (node (node (lf 8117414155484147122316) (lf 963880284506996808) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 5436416069) (lf 138546787123244) (lf 5436416069) (lf 5436416069)) (node (lf 1843297) (lf 1130533261190987832) (lf 1843297) (lf 1843297)) (node (lf 3473693) (lf 8707908146763358076998) (lf 3473693) (lf 3473693)))) (node (node (node (lf 11074183301) (lf 3408215) (lf 11074183301) (lf 11074183301)) (node (lf 3691405331) (lf 900803493190025240) (lf 3691405331) (lf 3691405331)) (node (lf 6510223433) (lf 1135006070465888308) (lf 6510223433) (lf 6510223433)) (node (lf 9076870068535266164902) (lf 1130537662861443182) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 13959807116) (lf 83567380381720) (lf 13959807116) (lf 13959807116)) (node (lf 1405158271937331224) (lf 1144000075715149852) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 119311441748167) (lf 1144052852273938496) (lf 119311441748167) (lf 119311441748167)) (node (lf 13724904574675183108148) (lf 9445795896623801139220) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 118209782210711) (lf 123156241842220) (lf 118209782210711) (lf 118209782210711)) (node (lf 11806492703664705601592) (lf 8264961087021922041886) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1827027) (lf 1062934734143586324) (lf 1827027) (lf 1827027)) (node (lf 70927023841377) (lf 9076734934150581715000) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 4362330137) (lf 963886874261880899) (lf 4362330137) (lf 4362330137)) (node (lf 128107668971721) (lf 1144030862041055276) (lf 128107668971721) (lf 128107668971721)) (node (lf 1153045214564909264) (lf 1130531062973005892) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3260711) (lf 8781713142954398154832) (lf 3260711) (lf 3260711)))) (node (node (node (lf 11208351879) (lf 3473761) (lf 11208351879) (lf 11208351879)) (node (lf 64325255864357) (lf 100065759117336) (lf 64325255864357) (lf 64325255864357)) (node (lf 16309215443) (lf 139650057355316) (lf 16309215443) (lf 16309215443)) (node (lf 1941613) (lf 7231952416195958210572) (lf 1941613) (lf 1941613))) (node (node (lf 83417800140907063963435012) (lf 1134990677303123992) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1564861) (lf 819740898383806492) (lf 1564861) (lf 1564861)) (node (lf 9076798002144061571222) (lf 9371909871923351961676) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 13798732086116386390070) (lf 9076870023447705403414) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 204821) (lf 963869282075697204) (lf 204821) (lf 204821)) (node (lf 117111478853765) (lf 9298113863140357341214) (lf 117111478853765) (lf 117111478853765)) (node (lf 8389369941) (lf 1130533258909286422) (lf 8389369941) (lf 8389369941)) (node (lf 3162371) (lf 8781541999571487998020) (lf 3162371) (lf 3162371))) (node (node (lf 29140078338053) (lf 1135030259721961539) (lf 29140078338053) (lf 29140078338053)) (node (lf 59928551710789) (lf 100059853537326) (lf 59928551710789) (lf 59928551710789)) (node (lf 1892547) (lf 1071965570347876379) (lf 1892547) (lf 1892547)) (node (lf 3473717) (lf 8781713156148537688168) (lf 3473717) (lf 3473717)))) (node (node (node (lf 13624254603) (lf 3457393) (lf 13624254603) (lf 13624254603)) (node (lf 9002857885867424759956) (lf 9371864807339775852568) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 102762974726248130400518164) (lf 9371909859828724056118) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 8523735087) (lf 9445804899425009385484) (lf 8523735087) (lf 8523735087))) (node (node (lf 117108525670533) (lf 10940022812) (lf 117108525670533) (lf 117108525670533)) (node (lf 4362575917) (lf 7822338307344378200092) (lf 4362575917) (lf 4362575917)) (node (lf 12691792317210304249880) (lf 138552827412566) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 2089211) (lf 8781695104366632828964) (lf 2089211) (lf 2089211))) (node (node (lf 253979) (lf 112155286855744) (lf 253979) (lf 253979)) (node (lf 1035945575462789314) (lf 900818886352863276) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 6510338135) (lf 1130522264866586662) (lf 6510338135) (lf 6510338135)) (node (lf 3293449) (lf 9003074065242245660740) (lf 3293449) (lf 3293449))) (node (node (lf 12416508069) (lf 7379400274593406222360) (lf 12416508069) (lf 12416508069)) (node (lf 130305886871693) (lf 918844280247222318) (lf 130305886871693) (lf 130305886871693)) (node (lf 7852564549) (lf 1098992666072973339) (lf 7852564549) (lf 7852564549)) (lf 3408193))))))
set_option maxRecDepth 524288 in
private def p31680 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x35b46b5809d06de17542e990f5035a085c17c41ad802635b46b581ad221545e60b38072a2ef19c48bac5e30d9545ce1a185ff08da0d628b8c26101c145be30e86e1057a1aa48b6c24f0da145ae033907aa2d3116c26f51678d5a184c2f6516588de0d62810c34b2041458e0258121000601c28b0c29722a1457e1c483af0c8617d4775515d8056009c72e515b8c4a12cc1bc5159a262013c8abc87300e20abe42c877e855b0ab417482ae80a301440d1811ea1a3074c868515183aa45428aac4cb0709454e0ea81ef21ee01c28a8c62100ae07c28a7c34d06fd45360ea80c302a60a340f8812122971efc8a4c8790f290a16030838285030a141708280a28f15a48a2c5930b71450e097859b09bd450607a8575093d44fe264837ea27b0eec3048648a27744e461f830d16f944e618182fd05fe2e1a0a5c53b0a6a0cc439a4147829600540a346d5818e0412367c5690a1a16e233bc6d50baa1b3a33ac6770ba619d289bc2e705be1d4439b5135913a1f2644087c8a26716e42ca87550b7d1f3640387cca263187c321512f842608da896c61703d144ae2438550a25308dc44bc89711321f42893c6ad0c261b32892c2e505be165c0da5123865e07ea890c60f081619da80cc2370df2406288cc7fb10e91f1e88c87c683c3074c017821f03c1447e063810aa23b1bfc37e8756a23740fc17c86b504991bce35686d08ddf1bbc2ee86f2a1c70b748718894a23322644535039830a40e42a8510d81da443288bc1d9222b18ec0fd45c1869615a42b5836e8b7f170429a85bea22722bc3fcc2dd100e1fe2888c2990fcb22a444787e4a21f18cc39586eca21b15d47ff510b87b215420cec183033944262cb85b8a20f1cac3ad5105851e07c2881c0170bd944061a5836b00160f6287fc34500b60de287ec7b5110b21e444250fb83aa055c14b806b21f307c487bc68f0eed43d606784c308c51cbe397868ca1e701bc3d9c7b321e3224c3bc50ef8d1e21ba876c81311221dda875c47521d3226c41bc88f106d402e37b900aa1cf17b438086b30aa143961de8648a1c722943f750e18a1a1d7286fc31d067d43761818708a1b70d0c1ab50d99122204a86bc1d303c11c2637b8708a1ab18ac32446af8e021aba869c3430bea0e741ab46af8d5e1542868c25d0bee00cc0f150cf8bea0e8432147e7857a1eec44887e6a19b1b1c38c50cb818e041a864c1b3218f0ccc34650c5879e155c1f650c38b3a0ccc39b5025865e4092860c57106b6103a85fc6ff0b321ba439a43f5861a19a438641b3830a06ca1f7c3ef0a460fd285ec55509e216a285dc5630cc6402a85cd0b919721cf465b50b98e8a1d2c684471b8aee1c6a85bc4430e8619f47e4410f8dfa1c6438d86ad0c1a17b2084c109001a043a85ac04106d11d9600387650ec542c603290b0a167401442d50b1869a136431c8386a15f18241b350ad8bee07823dcc34d0f7142ae2648384a15311941b650a78dc2171432150a58082042a851c0410932042a13ac613008609d40f447e9a11e1fa2850c89110dd427e06381488e731bfc39c47eb90f21faa845c34d211542761a581d70086008a84dc45b0aa142661d89086a12f183c204836ea12b224c3c65093a11e21c2848c61700860daa407c859101d423e44987b2a11b1ab4378508b89960ecc1c05089876a421e31790828f73132c1d983848ed31da43dc40878312021a424c879109142161a68380a1070d341c1507b869a41ea840c01b0299407e3b787a6905b407c416507f8fc2225283ec6ff03f618dc31d8738a0f718f41c1507983b207ea83bc44d0b71209e41388a510b541d607f80ed004541ce07480f90045066e2ba819aa0e30d341c3506f869a18f41c3506d83b218f40fd506b88b6128a834c7c50fc32294413478f90f21e3a3b9c7730fc1419e2b6831320cb1bf438d50639126202a41ec8a510791dbe3b7882ca0c322643e34845907a229444a484190c621123b6c76d1081416e0c1905aa0bf15dc20a505b8af6416a82ec80b112621c282dc315033941663288670a0af228c35150558fba223c44d50538c5a1922828c6070d9a1774324504f8ba21bb2826c5e30d0d412e2e885d30d0d412631986eca08f1a94451c8a3114a21ea822d0310cca2274351887f8ede21fa818c30b2061410e8028894a0831be42c6867d0e4140fe0ed81dd05f140a637b90288f3b22643ce503d8eea0cfa81dc30305fe2eaa81cc0cf03651f6e44c87daa06f0d3c1a88550a06b116425c5009a0121a9a819c665044940c62b386650e191dd680387fe8ed71bdc18686650d4621ec43e87750ed6209c44b870d0a3e400a817c31101e63ffa816c19d03320c44085502b858e05da814c5670e15409e07d8178a04b061409681b2a047181c32450218c260db2347c8910f751a3634685db0d1d219e457833f100b1dcc40247d78ee61f5a3b0c76110ce173a80cd0190e4d407e44088aaa03b0b1c0988176a03708dc80cc8ab0fa722043e9501798e20ad462050158d02084c351823710f61f3e45287cea027031c0115011830a06d2807c45b093d40360f28210a0171a8c386900990fa401e44c88968f4b22943d247a990c61ea2802c8a51145400e29184328f43228c45287fc8ee31dc43d0419b830603d40cd50018bc6176c0c281b3025e04b43784fff8306066a7fec6810d49) (ReplayFast.packedGroup 6 0x3be41028ee3009a0ff43bf88590f8217e40f851058b860d5c8c68eef0b920814771804d07fa1de43bf889310b2202c3e081f1050e083c8d78ee709b243e476243578b92170c776804f06ae18c4315862d1dc63bd48c7919700de1dfc42c87c10d0207ba1abceed06ae463c77c804f232e01bc3bf88590f820814771919b0bf30a3c88243579dda08148828ee30bf23bbc02783570b92170c0b480010efe21643e081ef236e39763408ef48bf3013c2f7919700de1e043bf87fb10b220643e082051dc646443568ef70bfe439477543579de617ec775834b06ae18bc8d543579de617ec775834b0bf23bdc2f78d6b1dda0d5c2ee862d231e0ef4248919506da42bc36586d11d4600f42bb83131cba067c0c68afa86af013c77985fb1dd617e477b85ef21ca3bbc2e387810ff620648c48ef90d5a0d5a2e3c16700010d5e2e385c30f021dfc3fd885910321f041bc9191094e12b41ab8ee2a3531fec44650e18e2243843654975893209c4368464b82be3a8a15fcef1057e25d432551938b4e3bea8bcc6511de925d64ba9105841e3b9a4bac9751df24634777816900021dfc42c87c1040a3b8c84fc1d5009a01d6313910480e71944339400180e6000403a4975a31a3bbc317834d040a3b8c02683fd0ef21dfc449885910161f043f6909f1dce25d48d6509fa36605a402681d50c5e181415e81f1049e172c8cf8eeb10d30ec432446a9868600b41ac464b857e3bc48da8ee31dda18a402783450c0a46a4773864b004a00b4014915d232e3bac7518eef231e0d2c205836f08ca1aa4434917906f121a625384ad1d8a1b660b5909e8d53013c14382a323363b143e184ad02ba1fec8d8464b8c520754027834500de1de43c0877f11261fec42c886910321f041bc919b03de1aa477c86d90b9e192c34191928d5318a40ea81ef068a1aa28d4ceed0c52013c1a290f91d8a46a4012802d005245748cb8eeb1d463bbc8c7834b018e05a431680730f021dfc3fd885910321f041bc91912336129c2f582870dde0534011833300f606d28d4c62903aa013c1a2806f0ef21e043bf88930ff6216443488190f82466c0f7828f235146de328868aa36b08147785195869646528d4cef90d5318b48c885e30d52173c34191a18d163bd28ced1971ddd45d68ba866ea23f1ab4326c7110d950d5e37882a51d890afe7788ef30c9a463477782051dc6013415f8ee707fa1de4449880b233a421c1d88eeb068600b41ac835722e611bc4ba846507d23bdc7518ef91cba09c414b80391d8a05ac88f4975868625d21fec62f069a35b46b5807300de05740b18025005a45747628ea31dd60ec4304836d06d60e1422d849707fa135c2a8519d809a07543bc877f1126216440587c103e2172c3138ef9210e0ec47758975805a0d648b9846f233e3bdc1388ea2857f46748c68eef009a05a403987791126202c3bf88590f821fb415f8ec512ea0a3c77c84d9235d25d60b4804d03aa07c44ba82bd18e2189c12783b11df2467c77542bfa31a3bbc026816900e61de4449880b0efe21643bb88910f261fb43c087fb10960a3415f519da31a3bbc026816900e61de4449880b0efe21643e087ed03aa18bc14391a103e20af476285cb0c4e093c77c91a9233e46728d9c287051a46bc26c8ec4a363212c27d51af8c5e0d341c286f107621ab477591a31ded46b677591ab87620e0a878d0f1101546a61a68385234f04d453951a5832604328d0c287231a3bbc0b4804b00e61de43c0877f0eee224c3fd88591122202c42587ed0f260afe15f82bd049e46828d1c02d22e546860258eef02d20acc8d08eeb0686467c77c84af09fa070c09151a182220ec40bb8a72a33f00b41ac917308ca3bdc30386f2a33b0ec4775518d8c5e0d341db83828c9b3bcc7788eed0c9a46328cac0412329466e0ea862903e14666232849306b23baa326c64d23170814771464d809e465c037918b0c99465e012802d0052465a326cef90c5207541a287790f021dfc44987fb10b221a440c87c106f207c436c85cf0c9619348c9cef50c561a2a8c5c62903aa013c8c98ec523321dfc8c58859050e1f040f8519980e601bc0a88025005a465e7518eeb09260d2c3049195877a0db287cc1d502b60a3487c8072a327013c266919302de0a8c0a480c71d4600a48c5806ea32718a40ea804f1dce464c14381f10f7622443bb816500e5464e77384cd2326053c0b08149018e3a8a8c9c04f00e6462e316918aa3230d140ea862903e20de414384a70de14636107918ca31718a40ea83450ef21e0444987fb10d220641bc84a72315463e7768eef009e3be48c49179902622443bb9178a31b3bb477982051dc618a40ea8eef009e0d14773816900e61de43c0877f11261fec42c886910321f048c4837903e23be425382871dda0d14316918b8de2178c354868b0b9e193477a5189868a18942558378a30f093c15e51858666460e2ce81b2a30321cc321517f851a09843f39150a2fb002400c861322f712441b6514b83aa0564146811d229607c2885c8590f81131e2f88642836b18a41cc83451d0235ac0da81670b3a131a826c0631dc60194776862907320d1402e8e81027a011c1998167098f01cc3c087fb10320de421584ab1dea3be4319904d0de9130e2638267898615420d6c0c70926042c13390cb0326065400b80130696)) (q (ReplayFast.packedGroup 6 0x187c143919b0f861fec43a888d2262171436f871f0cfa1a3477a50e1a3a63b8c0ea8eed0c9a4674762816f1cba013c053861f0c8235b43c0877f0ff6216443a87c122f244c426381f103de3bdc2f785f51de60a1c34091d11dd6051c77a859709221a348db8519066617748708734a3a73bb4101864ca3a3146c28b84910789467672e8ef91dda1934027919d22e3080c7714e5d9dda19348b882a31cba047e319811e9cbb19341518ef51cba00042158e8100ba192e36c864a9cbb19341018ee303aa013c053861f0efe21643e08e5d03dd45c6776864d1d8a080c7719171239f055c000517183aa013c053861f0f021dfc3fd885910ea1f048a881ef050e3974319908d22e244c28e6c1d5014e187c3c0877f0ff6216443a87c103de131c77986811dea472631991b6a30f1fec3c080008c9b3b9c02780a70c3e0d1432684a706f2204c4488777238d1936053864104223b9c8c3864d0ff61e048e3c1650001470e8ae806e8c9b018c0ec80a70c3e21d444691b51df245e489884c71dee17142f785f51de63bac24891c303f6177431b8ef50d2e193477d51c3850e07dc36f91b70cfa3bd28dac06303b20a9488a51879dce3b140ad9187000146ce1a580a70c3e44c426385ef23663bca8c3cee71d8a056c05386410422013c1a287810efe1fec42c881910ea1fb48ad8ef90c7644c42f785f30bea3bdc77586ad09221bc43688287230d429e43a888d214d1c1e3c0879922c5055602591ab0e0e0552851d0cf0c863bac2f98ef704e2428a8d5c02902c601c28c8c639069a46428d0c4ad06f146660328384a32f01941c05195814e019c8be8ee322fe3bda8c8c067070d462e03f8550a2f317cc89849758d5a184c4ba51718be63bda8a6cea30052057c03851198c3a457a26ad1190f01055606181550241133e26a84cea20f0e24841510580ca46aa242c4850aa143ee1a6806509b20e12778c0572299232624c836c814f46d4771804d11923bc488280651d8a441c3048eeb005a029c77c862721f5029e0538ef10c123bac1d18eef119218bc1a68389227d441e4648ef10c5e221c05344a5809a189c25251059192029c1c490871de10e0e1a68067070542ae0b082610fcf0a3c3f38074919342ac464478791221e1a855c20f1de1294600d80b491933bb405388c907323bba464ceed014e3bc41c78eeb0f26232251fc4910a311e4e304879291933bb48da8ee31de23b9c8cb805b1d460584464862d1df221a403a48c99dda3bc4053838f1dd61824443c3890c9121a63dd88910eee01aa3f7c7c30d7e1fec4434793892646523c8c8a50fde0b72383c79510f21df215fc29109220afc77b87910d561fec44686e0857f119424984911d463bdc0619170814f3bc415f80a7041e019403380471dc63b9c762815b051a43e42e186270c463be477a87071dde1c5c775802d00e21de43bf889310b2202c3e087ed21551c5e31788688e0f18bc6b683b7099219242ea86070c0a1bac3788ef71de60cc439582a71df60b843838717199d17ee0b1847109f5029e77882bf041e029a2e6c6ad0dd5029e7738eed008e44140538eef02d2081477185cd0bf63b123b1c24f058117ee02e8eed0c523bbc1a2804700021e043bf87fb10b220643e083792336129c1438147209a06d22e6c4ad2385029e7738047014e018c02e8ee31d02465c0b28629068a454c03882310f021dfc77a87fb10b218ac40c87c106f201d48cd84a71df20a1c08fc68b0bc61bc2053d1971dce011c762811f014e3b8a08fc15b238d029e7738ec502b6465c1a280470012005402f8e81034601b43bc87810ef6029c44987fb1112202c40c87ad023e456c21581071df23bd40c581cd039e0cf42cf91071df5047e2fc9198814f3a8c061805f1d0218c47738345008e005c00c87790f021ddc44987fb1122202c3b1878d10321e4c8ad8ef911920ef477580a7094e4724232835901c209842f785fb1dee3bcc356842b22f217b2053c77711221e4c3c087fb10321de44498763068a0de408f85cd014e001a464cea30186017c7408631008e232452880070d5a07d43788a3f094e029408f51059dda011c8c5806300ba04cc0988ee31dce3a048828eef235e3be431686f10bc610ac8d051058c5207540a7919722a601c411887810efe3bd43fd8859220a18ac40c87c11df246448e5c5e30d15470e1a291c2a317462c77651c99d46472477b85ff08e60d628e4c6070d5a1b4436586f104860c4c13d51c780e243dc8d4518ba31605da8e1c629238646a28c5cec5029e3b9c023919700e21dfc42c87c1231646a6146919a894b01d435586e123521f0a250c4a10a6e12928d7c05b235d29467518ee71dee0a041308a50a38b0d2c1b651c3a2160de28e0c575033146fe2e9868aa37b04d437551bb91221e4a8dcc28d03e146ce205836ea31f0d2c01e918e8bf3124c24a85f91dd546c624a86d0a35f4624885807583aa01d28d6c4a70ddd46ae317834d076e45528cfc5df0bc2008a8cec345052e456c8cd910ba216205a8c7c40b06d542ae0b4804d03aa18b40f882bd0b96093c8cf8eeb10d3182443444cf899e15421abc34d0c5a0edc85542bf9de20d5c15f518d8102085a882c04d051e07c43dd88910eee00040378169233917e62ff8ef68b930fec2a843fd809e46221abc5c90b860d5c8c68eef220a) (ReplayFast.packedGroup 6 0x1041b685d107363bb41c2806100ce3a047718621231a1eec4488777034601ac001914a836b05541c480a7074a3bac1cd8eed07563bbc1a581b50996465a0dacee71d4605840148155014e0e94775839b1dda0eac7778ec5018606d425384c91df2187414882bf02421e643cb87fb10b222343f686e10d563bdc309916e836b05541c480a707363bb47738ea302c20e9477583ab1dde3b148ca834b0c820e1431e8210835b226441a41558c963b8c02680a70c963b8c3108387069a06d40d68eef02aa3a8c0fd8ec509a2135c2e28eeb0b9221cc42c877f0b8d171605381670d5d07ee0aa8ea3035a3bbc0fd864b1dc6029c310815d0d5e3bac2e28643098e17bc2f98ef31dee41348ae80710efe21643e0916112ea3be22e2c1ad1dde05744cf4155835a3bbc0da83870c963b8c0538621094e058c8d587810ff6212c43a888d09fa190c2cf85c502aa3b1426c8ef90dba1c7c3a1875b1df505560d68eef036a192c77180a702c646ac3c087fb094e212c2fd8ef70efe21643e084fd22c23be40aa91928c97080c0fd415582ba1ab40538029235605540618779050e224c887880b0f1a3bd426a8eeb0c961a4c779464b8c26447c3888465224e093c07044d5868617d48b24387836a129c0d68eef014e190477683c9068a187c0278379102e204c42c889110e61ddc8bc91ab1dee3a8c89890cf0bde3bac1a58041119107ee0da84a7035a3bbc0538ee702d20e1c26a8047009a012c7718ec503b218f426c8ef903f60a1c8c3864a89ab3b9c1c3834d035a3bbc0b480a7036a135434b84d109b2135c77c861d0d5e3bac4cf85c98082029c6b68d6b0c86131c2f785f31de63bdc24c836f212e172234bcee7070e029c320869700ce084234bc1b5014e06b47778ee7070e3b143838ef90d2e18e426a834d02d21b6436f861b0c423bd477181fb0dd21a3236fc0a70d5e1b7c77546d9835a3bbc0b4899e8d2f029c32085f983b2084226acee7070e06b477780a7036a129c75191ab0f021dfc3fd88590f82135426c80651df201d43258ee3050e41b226ac1b5094e06b47778ee7014e3a8c8d5877f10b21f041c38ec50e0e46340aa8ef91dc60a1c0ec806722290e1e0d68eef02d2029c0da84a70c823bb41e483450c3e013c1bc86af102e204c7758859112221cc3bb8643098e01c42f78ef3231e45720dac1ad1dde029c2fc8819036a3be430e838702d6031c26a806504061b64771828703aa01340f887c30ff621d485144d5814e06d477c81ad1dde190477683c9095633221c3c5f904063b8c0268819035a3bbc0da8ef91d4613547768065069a058c053861d23561abc3c08eeb0ff621d432184c70bde17cc7798ef7070e0e042ee85db0c6a3bd434b8efb0e2219bc1ad86caa09b029c20591210ce61c443288efb0d2e3bd226ac04f231243b48d541b5903217e40d68eef05461354751816b0db2051c023806500c601748268eed036a3b8a26ac5f910320a8c0d68eef014e41bc7768639211a080c77b8ee30be61884026864309aa46aa837c1630052029c0279159235617cc8e68ef720de3b8a40ccec5035a3bbc0ae85f9009642a47718001014e18843c0877f0ff6216443a87c10c8645842f98ef910323bda854c2030bf12066053906f1dc618843c0877f0ff6216440c87c122a20a1c84686391dda429e1a291a0a0df18ec150908c8bf3029c32085f90421193632687ba933f21cc42c877f00011abe0169157219d033e3578551019e118a383c4af0e0d17e62fc884780ce41ba24bc49722551b7e02080a70c86131c2f785f31de63bdc356849922ce0dbc33586ca8bf306b47778ee702d2029c3208eed0792013c2fc8ec50dbe3be48da8ee3239a000236fc04f014e187c0b491890956205c409899f10b222444398777108e190c867807109f617bc7758025215117e677681ad1dde05a425686de835b029c0d685f9094e13242658ef91d8a1c1c77390e10c961fec3c08799214d438614b9170a14f055c8b147078522056c32587fb0e0d192e30e90a68bf343842fc804d22e117e687081ad014e46cc76291190c963be430e85f92299457e0ea823103dd17e6032816f014e1b64143829f1dc607540f887c30ff621d4321915f0bf21462325d119035a46cc762806521c20a8c3258000a23306b48d98ec500ca43840b7834d014e1e043bf91190ff6216477188750f82075431081f1050e0524006864322be17bc2f985f51dee45ec775435986860d628d9d1cf035a029c3c0877f0ff6216443a87c122323b8c310916122a23be41438639211a3bdc8cec5f30c85446610190e19dce471c0d6834d014e1e0487087fb008e013402588751dc63b1431e8385236a4462870c1ad069a029c3c0877f0ff6216443a87c121c201948ce8ef90c3a01d48af8ee30c7a0e128cec0a70c7243ec8af8621236a3b8a8c8c1d503e143863bf88590f821e043fd8875035a0d340538ec5231a3b8c033863d21c20e1488cd1191df146360ea8621237143868c881ad814e3bb41a2861f009e06b42538379102e204c42c889110e61ddc89885f30bea3bdc77584912366470a72ec65523191b7e053861f068a013c1bc88130c9b22443bb8000835b3bb40278e5d1df2467476291d31dc6438436f864d02de051c02791c300de009401680291dd63a8c0d686d8a36700f48d946df814e))) (q (q (ReplayFast.packedGroup 6 0x44848878fc32216434a891c60321b543d631790f4a217188c013910aa21f3fac1028f2104163c1488a8e7d004e44b4887841d224544fe30081e2a26f059c038512d8712445473e802722423fac037877920c63b8c8968f809dc7180c771512d876210747d3512b81763f0a32ec3d50cb9449e013806aa2473e9c74e862f05091fa63f482bca243013488fc2051e411e3e1da8fa681c31e3c0705115817a445288cc1671fa944567e18feb084602dc74e510f8c460134885c23100de43dc0f750fb87463f52870d0e11f4d43d61da8284a1df0e541c78fc321cb44f47c050e18856434e05d8e9c80af015c1469190a19b20dc42750ada15a21c2862c12901a1430e29f85b88ed300dc301846f04ba20443b481e288df11bc1ac44ad880a3f0a1c8c4ad07220de285fd1130e4542be8578fa6a1771e4c7c050b5806e078a857c41f1f8542b684781e2a157107c7d347b59de23b6a3c7c78f0f6942a607983110af23ffa1c3c03706b2078c23283868fc718840f742998ef21ddc847868f03c6435c0f79191060a095c10983230ebe1f8c14c4417809a46aa208c4110a72105a247c32f055512162478484823b030c0a9811ca14f016485350a585f2195403e50a38f921e2a3d7c0c721491e263d78788a14312641b750978bb619ba848c65900fb01f40ed508d86620be2845c60f0cdd41f6171819c853b0a740a4506f80ae4632836c63520e1413619990458b3a4042819c5f50c8540c614380a69d4717d405340ef81de0342018c0311d4540b62ff8358a053124c8e24efb8346284a77cc24501a1173631685cc9def12742a3840e9deb15042dc4ef38b4a13f2777c59703613bb624c90209dd716740db4ee787ae021a771c3e521b53b16885880a9d470f948694e818c1e0daa72ec2df055135b604a80229ad7165c80847858f5e1e124bac56f06220672464c32f202122962b78198913318f41c248938c5e0e12448c0a50ec9033e81b80ce911f01348a9488d87364562445c6f7217522260c1902c91031bdc82241218c4204823f3c04d0fcd21e60ec907c90ef0c3481946d586961b521cbc39722f1129614784a490db0134855486b868a456a431c05b235121860e990ac87eb1bdc1fa48598dfa433242bc43b2189215630490e48e1f1bdc38741e383a6078a0c8c17d0321069e0bf81a683e707540f941ed83aa07b21bcc34506f107be0ea81ee8e471be439147298df21ca2392c6f90e491c8637c8720900f1bdc818470b8dee1c2a386c6f70e191c9e37c87268b930e842e447a3900e1e8a3f9c8630fe520be43188609047218c41747fb90c6208a3c0c7fb0f011d9e42c8766902f216440b464f9102193a410c8811041031644780c48fbb223c3ee47f191321fc23afc8990ebd207644c881c8feb22943fa485390f2222a3d7c8790f5d1eb644487ac8f07224c3c140079122001a327c8770c9d173e43685ce90a321ac2e7453390ae14ca427c8510a65213642985328feb213429947f390aa14ca3f8c84f0a650b763f982dc8f171fd416e475f8fe20b72062c78b0189001e3af80068ecf1d9c00348758e2218348bb48698bc619c2425c183238120d631a914e903315bc88448138a02451a405c05b23350ff61cc83fc850b0d3414247f783b2448a3f6c1d7225907862fe81e08f870d4487a47bb8b2a44da38dc6fd0e351ee61a590b484eb075c13a479980ca422a3cbc34b215d1ade03287b881a3061c06842178e021ada0edc1db042d1cce37f87328e6b1bfc39a47378dfe1cda1ecc34f07b1065e0c181968333060c0cc419f8306067a0f4c1d703d10da61a5836886df0d2c1b7465d8e06197238cc6fd0e311c5637e8714870b0d341c2424d83ba0932231c35108c506c60c281b0836f06140db41af830a06ba38ec6fd0e391e56187902886d70d2c1b5436786960d9a3c6c63921f51dfe0ed8e5c8e0f0cc485f46df8dfe430a36ec06720d91b661a590908dab10141b546af88b6136a34bc125004507c612786d482ab0e840aa40a78c42075405381f08c9709b417c44d78a660b7426b885489ab0e8426a45fb8c72420a1c0c34d094e0e022e4c03509a9171631a908286db187c1b690a12261135e43187f6870f093c085437f8ff61f0a1b6c1d5068a1eec40981f106f20a1c2538148857f063406f41fb8e9e29b20aac035219e417426a412180ea029e87786428007029c0aa8389074a0e6c1d58eeb1dda3bbc1a58003008e01340258ee31d8a18f48aa4003814e05541d28eeb06960eac777839b1dda0e240018121092601041b685d10c263bdc1bf84a70992132c77c8ec50c3a438435586e1111621e43df915122e104860538155074a3bac1d58eef07363bb41c4812109960d2c8cb41219d4600a400180a702aa0eac777839b1dda0e2476280c302a207ec25384c91df24384090879510f21efc8a8916b1dc507ee053815507563bbc1cd8eed074a3bac1c481fb1df20afc0338ee310d2458215fc0a702aa0e6c7768389074a3bac1a5838083f70d2c0dac639227d000e0538155074a3bac1a583ab1dde0e6c7768389036a124c020836d0ba2000c76284cb2331000e0538155074a3bac1a583ab1dde06d4249838900820db43098ef70ba20e6c7768ee70006129c2648ef9052212941c18ee280073b9c0ad80a702aa0e94775834b07563bbc0da84930712) (ReplayFast.packedGroup 6 0x17448df42c181263f8c74e838922320abc4398274853317748e5427587063c8431080e30082190c2f785f70be63c147f7826b84f207a2049ce9d01260eec13a409381c61e4c7ea826b1f4e0e641c18f210c520d143048e9d00ee009c02080d303aa01247188e3506d60f6c88c87790eee1e0c3b2868f21b2024c04881ef1016429c1bc830b045608bc11f84a9018a0b72135c60901c61e4c1fb862b00820ec48e2848704d61504843914f00ca137a135c0e30c1201041d891c507ee18ac71b8e33092e453c2cc868c81c70e0c7908e9d00923af401482991e9a05840358779023a418c76d80e30b8618a43108fa71fc601948828fd5213200a41d1846e81c73a7402483831e423af401482991e9a0584035811d1db61de484a826b1fc60b047c080e31f860e7c20f8fa7220a1ada3b1c20b1e09038e1fb862b02c200a405e8e7d031a038c7f78607110e19241df86b784163f543b48f0481c711cc13080e285833af40148e9d05323d34024816100d609ac7f1820b1e0a18241fb862b21ca45ba13ad0ab1f8509ae14c8f4d1d3a012475e802902c201ac3be87eb0ef2423c8688f0522e23e04021861704d60b0412781e884d73a7475e82991e9a0e0c79080490052058403587770d1e46443bc908f21a23c148b88f810d6e3f0c1d4861700860a240f7822f04560abc43983f70cf238c471b8e331c6a190c34f85f31fe63fbc0f4827504d61d8c044909105f20ce4398878b0ebe1f2445382210e462f3a3b1ce9d1d7a0a647a683831e420124014816100d61ddc34791910ef2423c8688f0522e23e0405f86b78c2e010c014804902c201ac3be87eb0ef242543c180bd1cfa063403b809107b61d8c1b782b50d6d45c614c8f4d1d7a00a474e804902c201ac157887322e122463988334823b1ddc8dd868f0ef2075402b828d0186172c0f68891023945c61d290328ec7010c3b187eca1cb1de4847802907ee097486881e31fc6180c31590e48d6f1194071441787063c8474e804903de07b4314828d1f4e3b6c1da90f485333af4014820f1fc60e0c79086b71faa0eac20b8779211e3a7402487770d1e18848c88287056638c471a82091e0a17dc0f18299049e04440ba82ca8d6f083c7f183831e4218840148e9d00921adc03782af10e6190c2fb82091e09438630b90e08d6f00a402483f707120ea41cd8fc31f4e18d435b914f1db6129c061815100d61ddc8dd80508f671ecc0f143878c060e1a443c607110d43ee0168465092a43ec1ac46b18d6209328b7cfc30c9242ae1d890aaa2cf00e48d25165907e12d2814c03d06d10ebe1d79028a2bb0584446510b8c2e010c1b746378cb2076a1c1c383040a3f8a1c1c3f70c6e3a74885915d07120e6c1c18fa6a2bb01240fe8f05005601ba8aac02d00e1442e885911583fa3c12885c3f70c6e17dc2628fa700ce441c1fb86370bee00ac3bc908f03c6093c1018f4d21a63fbc8688ebd098a3e9c033877d1fd721243dac3f720e21a2c25385e30ba646c47ea816909f6119436844c5855e21cc1cd91308803178c2e986d087ef442c2008edb07ee3fac3da8fe310e60abc26291151cfa0fdc8aa510b9fd60fdc3da8fe322163c142fb861b0c85456e8ab9119804e0124037510b9fd607f4790804d22161ddc34787b51fc61a043f1510b88023b6c1fb8feb0f6a3f8c88584c5809a013c79080011f4e131431e86b72231442e1fb91151cfa41ee013806e88030fdc88a8e7d004e012c8ad8feb0f6a3f8c20084c58d323f0a200c77721b21a3c2008f0500960fdc7f587b51fc6186c83d8fd5214e05747d384c522ba3e041d6910aa2bb0abc4398feb0f6a3f8c30d90cea2171df442486170086471423283f7070213ea870c043238941ee3bb868f00960fdc88a8e7d1fd602ec74e842b22163e9c79084c5076641ea200cfeb0f6a3f8c34c8fc3080243828adc15700e145660259155804e12fe439848b855e01ba200c7b51fc617dc02583f7222a39f40138feb0c3610047ea815d22b110061d9804b07ee445473e802700de1ddc34784c507ee445473e8feb210618f405d8f2122163a721fbc7b51fc6455476d83f71e0a17dc24543f7a2aa3b6c02591151cfa0e243da8fe307523f0c1cd8fa707563f541d28f81004e38dc71986170db2010c1fb8401238a12fc2498ebd02a201ac84287770d1e13128aac7b51fc60ea47e1839b1f4e0eac3cc8fd48917445473e80270096122c880c15700d5122e3da8fe3074a3e041d58fd507363e9c1d48fc30712445473e80271c6e38cc3bc8777211e1a3c0f184c522aa122c25f83f7210617442ed91008917100424583670f72184c75e82631fdd13163da8fe31fd6019c03084c4a2ab1ed47f1839b1f4e0e2484244c59e42455474e44bf898a12fc2a840e181c2078a8acc07122af0abc8c0515584621f8a8a9c169000145461d6912ca29b0544038514b841205947a651478c120eec896513f80823bb2896c03d0da944ae1ac90db0aba11641f888211099426684c8f80a1770e9c1cf90bb1fa9443e015820d1e09434e12f913e8f6b3fac89091151cfa009c10782051e9a3c8431190d307121ed474e823103de1f04157806b0856056c7d38edb21eb019484347b58712443c7d38061112643d42538fc3073e0e9c7c08fd50f2644143da8ebca21f0e5489550d39fd6081479091151cfa)) (q (ReplayFast.packedGroup 6 0x18d40498061220e08bc71b8e33075a3f0c03787770d1e1a7c7f9820903fa1a2c3978f4d1e42195c8c684971db6442c8658579082509ae064824c83ff3f8c0028fa707ee18d40498061220e41c4117814f0a163f541358f81005a17d403887790efa0abc831884910e645cc7f7821d1e0a09e47f183f70c6a024c03091070c86188479081ff0f6a3d32135c3f70126018431a9107029e00043be8849045e0eb47e190710a163f542538ef2800b024c002802704e9001610e8f05000a06ae0fe8f20800b3f8c1cd821d1e0a0e0c3bb80050d1e218c06f40059fc6187c1cd821d1e0a0e0c3bb90d906f2129c76d868f095a3c843f187790f0642543bd87ad055e21cc245800501bf08247a6408f80ba29440a640058d1e3c844058287012601747f1839b0c3e087478280a307ee46747f780b70c2a39f434682bf029a06840d481ab0e6a1cec0028ebd007e09aa002c323031a07340e782b501be00142219015011d0afe00680c1018e3af40f4824f057d12b610e9114891708748a58f048707452c03842dd8bee00ac3bc8777211e1a3c43081e30fc60c1410982dc843b3f8c1c18fa70736013c01584671cfa122c79090f30439122e1cd82031e9a471c2fb84c488cf02dc0494383812609d41fb863501260184883802b07061edc1578001076e3d341018f21082f013403743b7812601841fb863520e205a40ad8fd509963b6a1c1c3f701263f8c31a8061220e17dc01581e3049e087479082031e9a434c12e8fef1d7a0e0c3be868b0bc6174c8d891531fa90e0e1018f4d01260fdc0308635220e3faa10ecfe30056218410c821d0bee078c1fb8093014619e47188e35009a0b7424587c085bb188402687e3232208ec191825a84eb02dc73e425b8ebe1f4411b42498b2a1cd2117c0610b8907ae01491ab21e213520a1c4732059031630b83b9225902963108642812709d474e804901263e04016806f055e21cc06280a520663f8a052c20f0149038e12781e2818b02941c18f210c42083c7f140a584ea3a7402480931f0200b403787770d1e1de484790630686038c06983831e4207547188e371c6638d47a68689014a0a1c15682a90492464440581ed1426044411c82430b8618847d3822b045e0d647f1834d00ca1194882810b1faa221c01f84671cfa3c1403b81e304b60312052c689076e02940a1901102860fdc2ce868c814b038c1db80c702223d3413a8e9d0092024c7c0802d00de1de483183831e42053c0b68fd522e63fbc16e84ad21f6171c509828b0512029413a8e9d0092024c7c0802d00de1dec3d6877920c645cc7f782dd01c6031c87d84ad0b8e0e0c79082af10e63a8c7f1877d10921ddc347862903d63e9c20b80651f8616940e784fd0342129c0a640a587ee0e0c79080931f0209d474e8049005a01bc15788731d463f8c315877920c645cc7f782dd06b2119c3bd87ad0eee4364347834301c6034c0ea8e311c6a07bc11580a50b4a13947e183790f1e408a052c1cf03a2029419c80c49d4718848674a1381c609d474e804901263e04016806f0ef2418c0b68fd522e63fbc16e90fb095a031c34487770d1e0e0c7908e371c66202c7518fa71fc60d340328887211202fa443c03922ce043481f8d6c876f3d3413a8e9d0092024c7c0802d00de1ddc8dd868f07063c8476d8863051a43e48c68fa70c323f8c1db8f4d07063c8476d828d02b61a2474e81af1df51a267a68e9d07063c841fb868902ca221c7768edb051a068c8638a129ddb221c34483f7218e050a443c3f706621a32344cf4d04ea3a7402480931f0200b4037877723761a3c1c18f210d123b6c431828d21f246347d386191fc60ede0a781a302ee048c1db8769894e453a344c14f1e9a09d474e804901263e04016806f0ef61eb43bb868f0ef2418c07183831e420fdc063816d1faa45cc7f782dd095a43ec3b485c703a2073c19e81a11fe6221c398828723223a8c30c8fe30d12181c448c5e30da1171e071818b0b8e0432443c3f703a20cf44488ff28ed30fdc2cf85a71fe61cc43ad414381c6031c13a8e9d0092024c7c0802d00de1ddc86c83831e42050c0a38065094e3e9c3148378895b0b7413a8e9d0092024c7c0802d00de1de484780e3049e12b22e3c0931f0200b413a8e9d009201bc3bc906321b6423c071803f00723c1473e808d21ad0b760498f810c0617d4782820b1fc5031616e80c50ec912b60f182791e0909d61fb80931f020e947f1862b071e3e9c1c4914f094e0e8c7ea91051db60e0c7908e9d009209d43bb91bb02ae068c091828d0583083c7a6427581263e041c78fa707463f541d28fe3220a3b6c0168e9d00924402049c0e307063c8474e80491c6238d40498e7d04ea3f543c984931fc60b04782802b09f601bc1c483a9095a1ee227dc5f70056188402487790eee423c347886103c61f8c8c8823b060a08ac11784058f221f1411242c181c6010413a8fd50926024c73e8e9d0c2e442c1d78405215d09d60498e7d01c60b047f191471f8642ec13a42c1875609d62e382af10e60b047f183ab04e90b063be8849012639f407180411d3a0fdc3158609228e3f0c85d841f1f4e0ec48e28465210e453c03284a71db6057427d409381c601041c18f211d3a024c7f1862105823bb47f785f30ed23f541d5915a8ed3038c02082c107ee124c35bd1c5090f) (ReplayFast.packedGroup 6 0x143c19d8e870672330405e859520b609d416f87370cf2222c6674e87863e143c19d80bd01762294743816d03463b3219dc33d06762ea48e18ccf017a416a24ec0f50939122638f856f1752122466485930a12478c8ee448996a62ac42448cc701ea143c0bc44899752476c6208591063e116424486d70db631c48f28cc108a2027482d8275199e0b8416f87410abe42ec155889502221e940d391e9814602fa8f2cba923b631042c8817f23c9479e1e787f4a3cb157437c91e3199e0f3c3a087f3217512268ed8c410912478c66744898e82157c24490baa3c7416c04e91df198147860998176a3bf199c880c43d220147763aa85ba95632d4c5588fd523b715bc81751d791521c928e6c0f321dd2ac65a98ab12399330e04e905a9563330c8ec856d19220acc55890ef02e216fc39d8cd1063e0acc5d48ad585fe4752558c1bb15622b5457e830523ad47662b685950ea216f28ebc31f0e8a475619f87fd200a3f0a877c3151ffd330e6488cc3086e1cec228875117523304668866721dd330e21b856d1faa2ea418a905b1ffe330c0b891011fde3342203c31520b6101c38d51d3815a474634282368453022404e82290cd233028e6cb531faa324489c831f0ade0acc8e6913308a2473e6678ba90e96199419f87ff200e1c342b18cc0a39b44e4159850f199e0c7c8e5cba923871d2c332833f0ffe401c386855f198d470604e8198a37f164c28485b8a0371a1480d8728a3731af413251b38426199c0468224a363084c0568236a1cb439444d51ab8cfe46928d4c1350555469619685910e4d46862ca85baa33709443c851998cf2222a8cbc0f3032d46562248ec6a32702b4233c23708ce10ca8c7c30b09aa1af43d188a122a5224630688910ce546362b1870ca313084c20246b38d66118a35ac6b504d51f963f28728a3031e443e282229987197c332866720ca0274661517b88aa3f128bcc7a90fa945de12b8190891715a4245517187e214a42d4516f913a1f248b3516d8c2a184438e5167842608928a9c6690ac61c3a8a5c31520c944b62b183f4a2430c540cd511f8d7a284a88ac33f05aa0992887c0d308ed441e1648178a2031d1487750fb8c1a01ca877c3210cfa163476350ed892a1462872c83708f1434619087249f8716347e150c788a20b0285dc3090d7a1c2a857c3f7097142ae33f888aa13301940bb509588a215ac2dc50918b1e0cb47e150878a82104a82bc40f20ab183c8e247f38fe6227a819c33f0eea1c32816c67d1d8d40562b68718a0270edc1f54ff3879e0faa7f7c5950ea216ea509c30914261c2a7f5c61306d53f567ea8c909fc711740684fd583762bea7e1c67d0e4d3e9e66681c319213e062c780ad034d3d3643f86a49e43116c26e4f058b2614242dd4efb879e10ca779cef508253bb633f8ec69db7227c76ac82f0b513b1e82b87269d7b165c8124ea3a26a088a74ec7d304691a7e37c86db04761a7a73ec639229d38de416842c9c6b16341e788409c631a143934a518bb61922509d05504c92106393882d086520c61e783f08fd304047ff47d787ee1ca23dac7fb11591e3e3f988ac8ec70dcc7af472f906e11d234fd1130e511a261b98faa8b8f120c2a845c38b1a0dcc36d84e708b212d227fc6db0e4913f611d87908917164c24544d5860a157404684c581ba0642256c50f0ad216ea245c5010b751226821872488cf1f5c41843f7908222b21dbc7fb113d0e0e74981a31da90b061ec8550857f127c24d80411d010a2e24a867684eb15bc0ce420180ca42120d5c04b009a013c7634195809a0e64314807121da0de20c7d0d304be1fa206fc5370912033a049c039021a060c0ca8550800b0fdc0498005031e08bc7d380df0c52447a06fc2bf04ea08041fb8093031e08bc7d380df000a028c33c8e311c6a06ac3bc8777211e1a3c86b81e3060a081410780b71e423d3473e880b03de094410c828b04b50afe1608ebd04ea063c30186011f0244fc7f741ab857e0804002820f03563d32160c00505820afc13a820107ee063c06f800504ba05840388779211e078c2f790d4857f0fdc049818f045e3e9c002862b21dd09d63b1800483ff0174809418f800a07fc1de8fd50712037c0c79137040300140158762831f00140ff83b11f4e024c3bb868f031e00ac0148027221e3c1475e8e7d1e9a080403d8f2110c63b6c02e80c72139087631481ee831f1df4424877b0f5a1ddc86c868f0ef2423c00281ff07763f0c1de8fd507623e9c1a9838901be024c7188e35040a083c1058f211e9a3c143148863101605a486983791db60a1c2c38419094e12a404780b7034239f42d281cf031e063427f87f5106611f20ffc0050c8e0e241fb862b1f0200b4107820b1e9a3c14301868b0bc606ac3bc9063211e0d6486981e308ca45b47f741ab81be059403840dfa242001610e8f05000a01340d54005843a3c140028fa71fc60fdc31a809300c2441c0ff8ebd0052037c15788730efa21243bb868f20e2129c117820903fa3d3479083b70c4246343218edb0bea132c7c08fd5075a13f42d28fc283ff00147d383f70c6a024c0309107043a3c142338e7d004e07fc15780df80e20edc06f41ff9fc607fc7c085f5000a3e9c1fb863501260184883821d1e0a21cc3218621035507fe0028fa708ce39f401381ff043a3c1401f8fe307ee)))) (q (q (q (ReplayFast.packedGroup 6 0x1040188df3000e009c03b8d3f0776385c2fb83ad1bb60ee47048389030601e4716839710e24564446908f1aba053c0f881e280f301dc69f80311be6001c1dd8e170bee0eb46ed818703061264083814f111901de0188df3000e0eec70b85f7075a376c1dc8e0902c62232003c0311be601e400480d51b8248540038d2b00c201746ed8d5d07360e6470b8e09228e18243c9917d1a32471469f8e2d0416009c23280c302a235bc028c60104c60382003c1a51b0a485406a8dc100f2011c0188df3000e35740328ddb07360e6470b8e09228e18243c98d19004e082c107811c800f03546e08079001200c46f980070056009c6b78d190c2e1b52003c0311be602f403c804702ae01ac3bb91bb0346069408880a300d2361490a80d51b82002468c8077000e08c47138635229e1a2c25385d300a2048c061828d1a7e36741d7820f1c120eac70b41a5a42a01e40338ddb0736081470b40d5830a08a403c800900320e941c7802d1c2e376c31780d500ca36146ae820b1ade083c8118d9d1c5a056c146818e80f3069468c80791c2e00c46f981870312061405d8d2b1a2208a403b804907360e941d58ddb1b82382484e8d6f0bee467c0208d3f02be063403587790f06423c04881e307b6098c71686132445069601880bd1be501e60188df3030a42246ed8079040a36140188df32112376c0c2822900b6061c0c48d1107320e3c7048dc10f26083c84e8609023b35bc69f82e505e6367413d816100d61de43bb908f0d1e434c03a8e2d1c661ab424886d080f3451c6e0838f045100c60188d1900f200f41a581ef1a5604746b78d0d02f600ac02481a501aa36142e5806f09f61c5c70b41a583de1e0206ac18703120764033802280f304746b78dc10c0600dc1a184370a7a153c20681ef1a56074c0188d191a1a05ec0c18189073e0124037820d0ef21dec831908f0f5a0284891835903c600e41f083dd060a34fc235825701b6037406a876500f2101411281a50f8a073c2d187f4841b180c01b90f321ad04760188d19086e153c0c381830a7a062401d82dd023a376c1068d5d00ba107c695420d823a105c088806903df00c405b8d18823b01940238d5d023a105c6c2820b1c2e188487c82091b39047620b8d850f0e011c1ca83a9073e0e9c0f78ddb1c2e37047048d5d00c21e4c6958d3f00520834909811d1b391e1e0188d190076075c0c38189213a008c1a68dc10716376a20bc41700be019c3c0cd2b083e376a20bc0311a32062401d8183086e14f42a7818705bb427420680a0806307b469585cb006248bc6c2403185ba00c41c8c20b1c2d00c6013804d00de1ddc86c868f0ef2418c16e81ed1a5610dc2a7853d0112104c0c38189030a190431080312322370484e86d92216018402e8ddb079235741bc85110236045c50f42dd804e07b4686817b1ade0e4470b83a9082e3614026869905ba01ba20bc1ed245e34aa1c8c391040a36121c8cd6f082e37042e5804d004e07b4695818500de1ddc34790d9045206141d883bd1bb63824314880b07220de41438d5d094e023a20bc027073e3b8c40882050f02105c6c245cb872a0ea41cf8ddb1c2e1c5c6e041ef872a0ea41d38ddb1c2e441470441ed814604660448437017d001e0ea87870d1e07bc0f680af0b960464003519fa33e420a917c189030a48b602f80b4a457159c187870c9223230c0dc89109f4f1f244004dad8c6a46da1cec46d138d0e4e1c9839d1b5926360de898c9b7b036c7d34d15871636f246bc8d711f606e44914d11830e0624688909d1a29488e1dc92229a2b009c0168d14a4532e6c55781bd164929463028a510ce5344601580271a21481e01f9206a44f18ac34352258ef201aa911c49106cd48860278378a43f09e4086521d8c3a190a90dc04f243305a4038519f830e06248cf521798ba1d0462f44ab8956065290ac1850451484e025815100d521662b9831310b1484638186570aa1483e2ba808300f61544173819ca41b416c01c90eea41704e409e8022a413160c37c817d0ab61fc2903c279238548162ab8830a4071b0436285eca4030cbc2cd813f036547fe2bf8583196547f62ee85d10da147ee1e583c30c5e41c28fcc32f025a06ba8fbc59b025e06c28fac42f23e71dbc42151f18b3604bc0d951ef86561a1480c51ed865e04ec0d751eb8c2644fc8e2809f033d1276282849ca3cb3d9c1c78f8a84532d4c64881bf045229ca3f9c6f70e961fca7d3c55f0d7a1c3c8748fa6a3c7194c1ec51cf862a1c627d3c45909d211e2114cb5304523e9a8a5c57b229543be2bd90eea39b0bfc8b351cb8c1a19c42f186d2a38718540f451a98af647328cbc5990e693f5607a884a9d0f0c448cb43f58aae3b6c1fa4ab1811202fa114c2291921122622c87f4867719f47fc422996a63f542448cd116a6122419d82290ade0c7c2ca91d90b72143c667903b239508a62b791bf23b60cf419c8cd10b2a47642dc84e30a1e31045d48cc9199e331c332855f08b21af4386889b113a20dc3e4847901a60974114819886771224668845116a60c7c558833b0ea23a1c81d91ce9d0f476c19d87510b6e05e407a845120761cec2c7817f19820f3c05e827505c20b7c80b8e871752331c6648ccf0cce157422c86f70fe71fcc3864ecd8046179c1ec4e878dd246a219dc59508a210dc18f856f0b76) (ReplayFast.packedGroup 6 0x1844338522f8db61ca2911c45b0a0615c41ad849aa43f176c338521b827604dc0114d858e0236128c6d0db1969426e2b8909a8c6f46343584081810218da8bfc57b0306452c8bf86510dbd1c6e2bb871b0cd645fa90cc6ad209e1b2a90ac4610aa1484e77687fca41f09ec30a827ea40b01940a44d118486344280dc58d203547d66de82f89ddb0cac3e78eeca14303dc85051eba33e32d287cc24321f1474619591d0a39f1bc468a51bb8c721bb28d1c63b0dd9467e3a28d06a2a718ac8a9518d84e243ba8c3c57b21de09c438e48418b1a21028bfc6fd082e1b7c2ce8633214d45d63428ff8a2b706cc02e9010a2b322548abd00509fd454e316873884570a2411551478c5a1bb285fc4630aa109a613482f884570c8c147822b217d44ae2319210a2470e2432151038b121e1a81ac4e9206943e609f82aaa1e704440d950db8e96341202fc59d0666017a86bc30105fe2ae285dc65f0449429e81b810ea14307941404233814608ca84ec6790dae3452718c58d1c6142260b781b2a10f0f3c1b983dca08b07746e0502d87d23ca27f7c535210d0fbe3fd83ee9ddb0a4c11a469782561a5a775c6650426088a771c1251fc53b36282845b228138ce3ae84169c5b1f243cf4e278b3a409270bc6cb04fd382607580fd004537ce64082b9152134fe2b88d3e90f30c7418f8b3280bf21e402f90449bdf0bc4171827c9bb7039c0114dd7836640e40a44217848e085a6e9c66517652c0e2b18567160537061228022931b15c41ad898d093536f61ea83d703b536d618f831b167d367618e831b17d1361612382f89adf17542e886f09abb00f41b74d3f86b61032695c08103b5346620b80310dbd12861ad8511094134562ce83330e71153e2ba854e9a230cbc17c4d0d8f92473236ac3110da926362a3840c9247198c8c6489987e222163fd87ca891f090c247486b86223ffa408c32b1dd9037e2a380de8b471d0c2d144278e8a109a3fbc183241d1fb61a78ecc8fd3013490c47e38732486a295c6130a551e1e1958e30885315fc214426f8be648720f7c60104dd01e60f780788f070c246de449d88b6127237dc43b24090a760178ee2819b033414e464f8df6193a0a9c15322fd13fe19384fe82f7072c0bd4781806e448a10ec05b04391c8e2af90ba82870e8c8d14035806a050a38bc30d22a51b562ba87e8875f15b47f7426d80820eba0dac34d0369016602c886a819309b406443b58c260ed2358c57b239d172e03388988087010c3f645c98b2e143c2dd45a38b06110c816454f9ffe067403d907489ff162427f45338b2a0cc439a452b86ce15e48f544fb813a3f52237c75d0dbd0a4e80287270e4614ac149879088d70c440cd442989ca40d2213c3211dd9105e2ce83330e6910261e7855d0a651016020849720a90ff62bc819c87f70ccc77543e187f610242a842d38fee06ca168c2d305a221321eec58708b247d425b43bf805617dc44640c981921ac21ddc04d0fc50e1e831908f070d0ed602090a0872700dc3018358872318d434342dd8c1a45d2137c26303c5095e104827e841b0a3405341f180ba02d20f7c3931ba60e346da41eb806e180c86b40e183060614114845301c1069600c910282f7060c0c281638392070c4f94147837a27f2091c54505da1d4439b411d875a100c36c4105910a1afa03cc0791bdd038607080e381c606ec0e188fa81c7263447740e18306061406ac91511ca072449140c393ae23fc0de892480f334546eb40778c0a19ca018c6330d15001e03b8dc100f235bc3018007071200c46f980c31bb60354157887301c20efc8988e1681c301dc6e080791ade180c01b8007071203543bc906306b211943bb90d9211e030c6ed8e09078e468c1fe8e2d1c66181c35680e30da103560618ddb009e01dc6e080791ade00dc0708006818701dc6e080791ade00dc0038389006237cc1d98e09018644dc06a8d3f00f235bc0188df3000e0ed470b80771b82180c01b838905ee153c0c385450a961de41579063211e21cc1ac90db03c6218490e8465049e38cc0498d19011a02ec6958183030a42c46ae81a3154d030e0188df30092030a06ac0791ade00c46f980070766382403b8dc10c0600dc1c48163020a11ba03cc0771b82001c1c480311be601e401f8d3f01aa376c1d983b51c12385c0b185c9020b461c40840d580ee370400380311be6035470483bf1c2e17d41c4861f22ae001c03c804f004a03861c4806e81ab001c1b8807709c6082c1e34079872201dc6e085f503ae001c1c480311be6061c0c18189005a01e46ed834d0766008c704804700ca07ac6ae8d3f02ba01c43bc906306b2468c232921f1c5901e630f80771b8217d4003838900f2456c0188df3018702ec6954079806237cc68c8079017234aa03cc0771b82001c1c480311a1a05ec027802d00de1de43bb8429084e418c86c912b244101de0188df300ee02f468c4077806237cc00383b91c1201e469f816300ee35bc0c48187213a009c1d68ddb009e0eec70b861f0712061403887770d1e436491090a7094e35740318d8510160a1c1048179028d01e603b8d6f008600c46f98007004e0eb46ed804f077238241dd8e170712061c0c1807900e20abc43983971c5a126490f4079808600c46f98007077238240c38183029e05a4082826f1b3901de01380771a7e)) (q (ReplayFast.packedGroup 6 0x1bfc30c864d1b06354c6bc8d8f073620543bb90d9235a0de240ac15b07360002326c20b102a18cc70f8d671bd20e6c837815b0c9920560d5820b05ea0bbc15386ff0c7e30bc1468d5b0dde35641cd85d10c321c042a186fd0a92129c26e8379102a205c8318873233a3594365849108ca355c2fa86a8985f186410585430a9246443df87c122920abc40b9301094e13746988dd91ab23bc40ad8d3722c60e241d28c2f1b6134c61bc83890736356c97a8ef121c231f62498d3c985f124c8704853871e37423f7c7010dfe451a370c4950d951aee6a481531c99098697b86bb1aa635e46998d8d052212cc1308c2e8d770a3c35d8d651a6235642f982610d561fbc40546bba0de1efc42986bb0966379c0a98d368d770a3c37e8ef118fa30bc37086bb1a8d4c1630b826ca52b051c94a8b64a607132c10053018dfe1bba97fc6ed1b1d4bf62e886eaa5f718cc34852f98e061c040eb834b0c2e17b297bc61f0c4235e297acdd9071e36fa868c74721a11afe23685ff0d7d3ede0d982289ef33de497a4f9da5ee3e741ca8fb6a5ef0e641d38f94a5eb3d8c1d18f9c9ef30e641c78f78a5e7027420850ff8c5243fa87ed0fd03c53a961318ea4a5e33ed47e0846d1ed14bbe2b8849aa5db000c7e5825f1e8148f600a923ca01f15a4280900ea5d708ec93352e9856a0cfa94cc62f229d1976335865c8cdb19b4361871ca2271be410991130f0d439639186bd21c91f8e01587e288bb0c0422e50a1864a4a62771c2c9214103a60748ee2960715645814e31865638c22e4c5690b9107be01981eea5cf00ac001436d80b60db2149c32705251fce18187f2a5cb0c9c5ef52e3a5c623940e388b6a5c706f40e088b2870b132c1c252e186420c7418d8beca5bf0c34385445d8616117296ec01300120282862c0e721894b6e2c185850afe2d8a13fc49104fd32362728c8c870b01941c252d98c7a17b2799cca909ca32c26aec40b1ab93cae795838f1e654b5e3ff833ea5ab0c4c38e52d385d20b7c13e52d18af61c72967c511079111761878b9e81df11740774f65874a3d92688c1851a214b367048ffea5970d442f485df0dda13827accf591ee60e3c7cb4f5987360e947ac52c98aae155464b50c588c24312140c6d906ce1ee43098280a58f15642aa8ca8a58b1b6c65752c386020bfc55d52c1a582299c2768ca2a58313cc2728a6899db4b0454284ed19d94b0627984e515194afe2ad85570aaa2bfa95ecb5d09ca2d824d7c5570aaa26ba123cd0109ca33da122c24505ea091c85f45f983ae17e2169c63b236a0b4a95dc1e50089026e04d8022a573090c19882a681df091407750c5848a431284bc5d1212d4ade2e392b5837a070c57a45c7969a0724553448d891a171a816cd1506661e340d94f89a05a3ce26edc0391bb52a867c4839b1f65058e1da827c828f058c0a38163142a071c55041638396058a0a3c1c1028d4ace30783669abb183c6ae424b86621b9412552b181ee0112957c3e917454a8618082ff06062af2846c6ff04864232541d2a11516139454152a3a54632ba956c2ff0606251264fc5590aae327a6e0d03f1b820be2955c5dd0ba21b2a1fec09d07f9361618881830bc634ac6c252a9994e13c464852a794da13cc65352a58ab2155c2aa8cd8a5471394653520f84fe1ab470bd20f1c2d4a8627684f319d54a7e2bf84b4a53b17a42ef86f0a5370054004810ca533162c08d81a6a52f17a42eb86d08e370ccc38d47c7a2ce1f1c3c35295962e06e454850fb8d6243ec8a552938f0e410c4915291847649c235ac6b505f14a3e0cd86d0893b15d424e528d8c2207a2945c6751f894a2602181e90c2210328bfc33303061bfc18a903f22fd4a1e15182ca8e37061437f903f0e351316183856109894a160be817f15494a0e22c87f0a503028c8fc527f8c1a1b4a04fc57901e2027a93ec86709fd49ee18182b50e4649e63ba90de8d3f084c34f479f82364442110c17d0f3e08840c8522f864e48ba92ac59b22d10866182821904be094492a52778112416a132c2fd04c949d631086230d41027e04f819897d32f6415a8be8a4e70c0c38650e78c72439a938c213060a1d7a387c3090e1d49be877920d02150966830875f04b2088a931c665061a401c92f85250e19497e109830d0dee41843af82511dd5374e6e98ce30cce2f226e9c6631ba5320692f8c5689fb0c8c27e47e5996a498c640424b84960aa214dc3270fca0a6a343c5e10bce1a1a509c6bd0abe036c509522f8b1248ba936d201195949ae1848922a4d319f43408c26a4cf045c88852658c424642931c2b518ad498618d83211909497e65a82bb1521428e35686ec84a718bc2f6422184ba094c85182208f3f0c143cf525d856a321292dc08105f11a7e191867f0b121a7a3cfc79b0f3e1e443e4925985b2094411052578dbe105c8008030a2230c9c36d911109fd49563fc88a10e1146e606e91b8a4a7159c06e911ea4a31744366524f864e3f0a926c6070d99492e01d803904f549262a09010a48f320468386db19f549161908fc2a4870bfc111425784ae0a0a09dc13b07f549062fb81e2a47f0bfc112523d8012041a91dc04104f53d563778f54a4730c4c36385730e3937ce6f98cb4a46f0dec1e4460b8c16181c14052358bc6176c378523390fe1a8289ad1350e11089e89a8226a463) (ReplayFast.packedGroup 6 0x1bfc8dd406f8c72132437540298bea0e943544027841600a425281530e061c0437f81d7004e4be46df834300de0d342f685ef0c22185470c8e1d014a136437540a59b06075417786fd05ea0aa470f8627051e427c355837f190e2e4433085ce80df082c014802725f2360c6ec92f5041a1c0437f86eb0dda129c14380a4804f00a41058d83009a12940a986ff0c32083431c86331bb2386c0ca86ef050e46443e082af04a6345c0138dd900de01ac1c492f5073205848708c7d1c0d094e70d8dd9016e10ac6944195894e13347038169032a10ac0138d29016e345a106c0290416360c25282ef05ea0aa470f828f0dfa1bfc6448c870e7a1d54711411da02e3242052cec521fd00d63818701069a094a014c029094a00d405280c5805a17d40b2888c814b0e6c30f80c5073621cc15791c6806b00a4252815303ae00d46bb8db1009a029484f868f10de04741d483ab1b6e1e646dd411d8c42031626382611b8502966d887010dfe372c06284d90c721e342f786f5071240c201ac153094a047401a83a50bea095c1578873014a083212bc153094a047401a820d009a05941bc420d8e021bfc6bc820d1b1d00d61d285f505de0bd436b861d0552190c438886f20c61a3c84f8d791b1a01940a180351afe34cc2658121818e05b40a4411d874a17d438086fd0c2a047430e864310e221bc43990630d1e0abc354909f08ca1b4c13c8d3302c2000208ec615074a17d4381854d0e020bdc2a1853b0dfa075c090834d0bda439c30c864310e221cc83182af0d52047423282790da504861d285f50e021bf46bc80a510e2418c35484650d9504766c78d49009a05841bc40c58e06153417b85430a76372c6d8834d21cd00a6252811d018a0a340a98029018e048412b836d0be217cc1308e2e86db009c1cd80a5111a21cc0a78169055e0db488c805d1a4d0a3601484990519095e252839702ca095a1cbd2f90dfa17c42f98d1f1c5e102c84b4257894a0474062802902420e6c4cf80a482430e6c6bf8169240e36344cf83968053095c699802904c2048212bc25707364be430c86ff07720eb41cd80291a7634e48d78d490c6610746a243b984ae4be430c83b9017a18d21dcc39b0dfe0eb6446888f0be21a0434682611c550a3630b87010dfa1b2a12bc16902c234ea090cd7f1b0e05a42f8888c818b047425282570242185c6c5828d1b1a17cc20e8d7b077203148708d130926009c8ae8d3284af047497c861702a61c0437e83ad0c66133432682e705ea124412b80428c6b009c0148d0e89230e6c97c8619018e05b424990e1077212446fe8e03085617cc692805d06d912461cd849110de467420e8e3e89231a3c405841f050e10740a4805d1a590eb608e837125f2190437f868d0c7d0a3638086fd0c99048637f868c823b129497c835304c204746bc8ddd009a17c43498de50c6637a40908389075643841468493092234dc4368de6823b4be430b834b0e06153417b85430a76075c8738635023a390c3498004823b4be431a8353023a38ac6c585f1009a04841c483ab21c20a3498284911a8a21b471f411d8c2e0d4c3498699023a37dc84f9151075a1f0468d90e1055e009c35d8e0b260a12446a0886d1c5d1aee1d587e8894b12941058d9a894b1bfc1308d9f0d261a346d043818cfa3022106c4d90c721baa0a9c2ef05ea0a9c10581531b360e046d387010dfe0984824820d1b3d0e060a98d75009a35541058d9b05ce0bd48b087c10d1e0abc437838107120eac1d2839b1b32364c6ca9305008609fc870438184de368c9038d3500524532106c6931b41054e105820d02a6360c6ad804d0c4e427c0ad87c1055e1aec6df802d00e20e2497a87e7049e0e048e181e91c3a17443b484a48703002401f8d3d07023bc235dc20b1b06056c021824f0fcd193624886ca82a708340a982610c9a1a4c6c3464d84c2013484f87c1055e1a4c6af815b0fce093c02183791b8504766bd8d771af204746c34153841a0bd417782a70c3a09840a98d871aa6362c2f886bb0c8621bc86c80590c991aee1cd864d872235e20a9c2610c3a013403a868f10de054c6b18d5f098e0e6c1c88d5884c31c0c37e923082a7013403a87c1055e056c000815b0fce093c02680750f820abc1bc838907560e6c1468261072237148709305092235140a98e3e87231c0c37f839084c31b5c2a1854909c236c4870846509261244130428d9baa36ec707863525f1083610582f505de0a9c146834d0e06153438082f70a8614ec37f81d7041a360c6a98d8f0096056c31c90e725f21bd430a8d77099236341bc8d7f0c9a1de2106c04d041a18e470f8d6720de056c3e082af06f2372c000838907564384708849309221aea1bcc3a522a90836026834d0e061c0437f81d725f217b42f7861506f21efc10686f509922052106c20d1acd205638085430dfe152437684de8f7f0de438086ff1ab6387c6df8e1d02b61bd4016807109921de4703864da0c6050a1bcc7010dfe0de470f8dbf0dea0e8c2648e0686f31c0437f83ab074a372c6dd84c90de90a3610582f505de0a9c1bc92f9051a4bd41cd83a51b610a360d587bf051a19323dfc7010dfe1bb46b3428d851a056c3df886320de37623dfc7010dfe1efc3e09149055e458c03884a7005a1bd46e5464d8e021bfc97f43798356082c17a82ef054e))) (q (q (ReplayFast.packedGroup 6 0x393203cc07900b600641e089ee80f3006414f89c700b60d0411480e10022142400c85e5069a0d2c4e8834f136e0d5433e876280b7276c31f862500b6004424889ef1c62254a02dc011092211cc2c08019053e0d3c4d788ad105e1b841bc85a88033264c20d83b900b600642f984251205016e2ef85d70c920044248805b024601e411440198772264c33080e1002214242ef85e90dd6143c2eb8ebd0b2e0eb435486cb0eaa00642d886ba87730ee44c9442583760eb4494412381c2004428485e50245106e4c983410773128c4ed4341868200421bfd10f21dd0db641b881e8683144c070429f8daa00442eb85e90336106c1a041fd8b121be422c85550b52216c802883d0e4a1c8425a82d703f9048e2ca881480b71794091864c80b318643c340218b2a1cca008c011134601644ed80e100220db437e83ad053e060c010837f0b56016a1b6c3b90bbe00442eb864900b2276c03c80e10bd20db428c86cb0b26109203cc0e1069a0d2c2db85b300f21d52212c0e1003216c431d436d80b2276c07085df0022175c3248569101a0db43aa84250b5618ee2208642884b20342b4863b206d016e070856d075a16f414f859321de43b4358401180b6038421283ad002216b4010829e8023114c008442588a61094008c6830b7a15bc00848158e6e1ccc198929c80230384008829e8d07165c4c9868311b9109607085b3084a20360c28183053d202619887368023179436f85d7069a17a42868597075a1b2c2de856f0be600447fb8faf083a3f2a3f4c5830f0d1efe39f912c8f47033417c476989ca1862370c9c709ca2742369c32b22251b3633288108d7f27a44b386bd138d1aee2f2834d1f9a3fe420e8fb08be717cc4f446a992ee27bc36d89d08d23410c8964683837e24a231ac55f08b2036c8724019803218d2330c903037624a21a8c6e104f50d061a5835101ea0d0203cc07906d918560f4821087730ee44f4429f8c2a0a7c472464d8ada0db2321c34d06963dc47ca838d1f7918fe49481c3132517962f285df0d1518963a789928c2f0aec083434f813a416c1a745ff86e610b2263c81d0df5128e0e48902873b0ff41ce44918bca177c2ce8333204a06cc345849088e70d342cd812f24024b2a0f9c1f31e5511b6126925a88d310f4418434f8bca175c1a7834b0af20274338841488370c54366439d8ce6452a0cfc315033d0d062ba84a285070ccc8f842638af247020f9c39b074a3c9a083c309207a1c8a010c6fd030615ec81b4011803200442b48020820b160406ac43b07e9008613188b303e623ea008c0190aa60084008834b020e041475680d508d2240c13185b105060a7e30a8915038a22da141ceb71a960d347588d4f09c617942ef8419083610743f88ec3107e1a4420b83330dae06cc08884cd0972185c4c3426391ba071c4ed4105820a240a0f9c1cb11dd041606a80d911b9035647988d1038a260a00cc019206e041406a834b1b9e0d346f58183030a177c2eb84c703e61434114838d0c9238820f9c34b1b9e060c0c280210022041c6a68473123623cc0dc88d0820b0d2c6e78183030a0d44070849b1c2611b448d88f3037a270a06ac34b003240dc6e7834d1bd6060c0c2838f01aa144c114401985ea0b9c013839d003204140f980271ae60d2c6e883511aa2128c13141f3804e35cc0b88da904be259a082c28302e209f200cc34b1ba2009c17382f50042004400c846508e63544085827d020a1bfc2f485df0dd6395c4f789d10db60b0c4bb4105873a18ec283805b93b6016646e81cb132500661ce89c7069637440138d730bfe1bfc2ef85e90032093c31d83890a0609fc375880d020a395a00cc967004e35cc0e9834b1ba217fc1a68ded0dfe17942ef8341004200642f4825f1b5218ec1c4850304fe1bac404880f1cae1a3c86c86250d5601644288d6902920a7c1438d9100b607cc34186911c9518ee4d1834d1bda0d2c429439d869637441a8849b073a385231ac34f06a2393c72885508c4f401c391461f8b06434230cd0b30b5110263d184088c2f234c0e288f68c2b185446381b911dd18560df81bb11650ee63a5899281c303842ef85d7069a0d2c1dc8648875b15b437e834f06a20eb22e7c4530c910f060c1856f06d90ee622983c2875b06142e740e1869a0d2c0708453078103861d6834f06a20ee437e856d0c2a08a407085ce8c2b0eb488482288beb1a2c36f43b9875a269c11481850bca177c2eb85e9069617d437f836d0d1615a42b586df133a1b2c4cd866f087a0ee433192f08beb0eb44be89a70e96252481d89ab0eaa19fc2df843708a2222c4cd45f38e7a27ba2e7c5970aa1131e97188d6875b0d2c1a683ad094b3d641cc83ab07463d6a24cc5990aa1098e239826312b912462ef85e9025e473a212c36d0ea9102e2d9855087730d3c1a885af0b6a15421d6c3890bbe175c32443978ace404c915437f8b6616b481b4379887626da1b6c6ff0b2a40da1acc5d10bb619ca17bc601006e43f435f42a1861a19942ac870c851b15a42dc40e3923e02b44a640d581c6035213fc03706b109e63498e3c84c31bf437f875484af45cc82e90ce84a7198c106c665176907f621287f4832b1c0437f863b05421bb2082c6ab020905863818701069a4b62013c1fd004d054e249827e804f0824013406f8e021bfc03740a58e02) (ReplayFast.packedGroup 6 0x10962f3801d0b56431a20dc44d0b7d10660c186fd062a40fa20ac5e103b217ac0ee82a7055a0cc437543c18eb641921dfc43d1df50ee63bf87a2870b004c0048384875b1bdc2af87f087430fb429684768723165c136438786e610d21c2c597031e02cc0d84011816200421c0c4610272137a1bcc6e70dc6050a1abc6f9083210743f888a70e410d461898718821f16542b68735021e1cda1a7c56f23410d3622985be80cf0e7c033434b8b2a1a3217bc07b0072004217ad01105630b7c0ce42ab8ada165c18a8fff04ea48346b581b300f60042087c63320ca1944087427f8c06012c878827e853b018484240498092449a145c3210b121f5c25e42798dfe0ccc81c427188b215fc25b426f8b261aba136c56b08a216f2130c1270262026a01ec03d1aba0dbc0ffc6130e3901fe329807f07b1004600881fe84bb00449664257802241120fcc0111b8107be0088dda834b004470441958022486a0c7c0110d2d05a6008854e82c30044905415d802241ca0adc01124050556008907482a30044443410f8022043a0a1c0110bd9008e00880228283124c0b687ae814b1164038c55f21c9012e015804b00e1015e02b889480eb01d43328663170101d66248667170d01be302867080cf0a74878907a80af4014718402984c200a2027c18d159d00de340867d184100d63408380805300a402b8e22805300a46f6839b004e35cc2fb91310736013c0138d73005612fa014c011006a395c01487030e020bbc17a80371c2a019c0378e230c5e441430487931ad2081c0d285ed1aa236441588893001e0a5c8e281510a0a2302037c06f00ea0ea4702407580ce0e4472580750e061bf4349908b1c7901d6201827880df150c1778fb7006e38540378067006a395c0138d73070a132c2e88a3f04da39446a8826f212607ba037c0290a860bbc0b78fb680cf00dc70a806700de01d43cc8d6880eb150c17781111f6d01be7028029041e388c34c83911c95019e6e88057074a388a02bc20f005100de01a8e570a860bbc17a854909c6015c6e880371ad2137c25785cb1b220ac414b83a318dd00de02b80351cae00dc87a8e22806f009c6b98dd10c0600dc01487010dfa18741d0825702aa433c7288d5110e209c4063816b20c60e1c13f803908ca49fc1a5405780ae18bc71183ab006a015c31e862f00de364202bc03500ae019c014806f04063642037c0271ae6395c71185f7243a00ac43982af009a44da033c0570756388a02bc7030e0218240d29082806b150c177878d1f6e00d4711806f1c2a18e42fd87030e02069430483a31ba100d63c68d69005201bc70a80271ae600ac025815d075601c43bb868f032a02946c8828724c900a601a8e23005236a40138d7300ae37b436e80270421015e2fb802b07360efc8988c71056e42b201acda9004e35cc17382f500ae38540b480671cae00d4728827d04be1aac62089630fce0bdc1cc8d911ba237b43048160806b00440338e571b52015c70a8169004e35cc01587030e02181c03a85ed006a18c46f684ab1b2101d60338e571b52015c70a81690052009c6b981d91b220a3c3f3896b04ba0e8c6a8913f1ba1019e01487ee80af00a402b87ef1cad015e0088da9069e00a401387030e020b9c17a834d04fa31046198963051e0a446c88d690c620e142f68ded0c12214a014c0291c46015c0ec80671bda05840138d731b5200ac1438075031e39443098dd1074a172c2a182ef234e3eda03ac05700ce37b431e8da902b605a46b483851c2900a602b81d900ce37b40b0863d005236a40138d7300560bbc17a86070c1239446e890d30f6e203c0a18e1506ae0e14155406780ae019c1028e2280cf009c6b98da902ca0efa02bc2871b52009c6b9802b05de1bfc17a8d9105520a9c3c68ded10161ef43e0908f055e434c3f18e511c2a0a2c26681e30b9a17dc71140299b52009c6b9802b05de1bfc17a8029050e015c0338d91054e05040328ded10161ef43e0908f055e434c3f18e511c2a173414592411c45019e0fa802880af0bbc17a82a900c60aaa014cda90e061c042a185490052019c0318ded1ad2015c72b84e1052212cc63781f910a60e6c0d286091c45015e38086ff234500a603a8e57005202946f6402980ea395c6c88da90e061bfc31480290f82087402b8d6900ba34bc11892fb1c9500a66c8862900ea395c6d480271ae600ac38086ff055e203c3f18e150052394486987b10d1e087402b8d6900ba133469786f5046218cc72540298dfa1bfc90c917d0fde11946e880291c4501d601387030dfe01d402e80651a5e37b42158e4b244e084203acda9004e35cc0158d91008e01d43e082af1ad2056c035434d804e1c0417386fd05ea0d321a7c0271ae61c0437e824f04be4934728434d8c0e0d44926428b804e35cc37e824f04be0974728828b1aa10d2e6e88e3d004e35cc2a6853b1a42105410f92ae8197032c81c82df1ffd099e0c2856f1032099c0d943418022483490542f188b6140424d429f85e20b8c13d4019803248a455c81bb1651026e00880970135048e00880991ad901e6960807881c33ce47e08eb310da3c5203ccca5195a13a4535405b8cce2ae200cc019037a070c55740199536072459240118022177c2f4801903060a7c02d80e10a120f042b791db252e1bac03c8ebd0b2e0eb435490370d7e)) (q (ReplayFast.packedGroup 6 0x572065c183019615421c2c65f0e76452a1bcc23b223d0d061d48000802318343298142801f003c00842f7801e0bda154c00f07090986007826084bb003c1bc410f801e043a0f7c00f0681048e00781228137003c04d41dd801e09720ecc00f03dd069600781a4832b003c0ca418f801e063a0ebc00f0f8105a6007816882c3003c0b0415d801e05720adc00f02b5055600781548287003c0a14023801e008a09fc56b0b72150427d809d20ae1aa2085c19703320b7c29a81b281c70cac80c40c38ade46fa03bc5690a31007e18986d0803b0c441fe40178cca0772007c98f027e1bfc2f385d9001e005c00f85eb003a075c03b8595018619840c191db0ade19c40ec810b0fda038c2a8828308c5042e2ec800f08a20274354826325e6042c8e240e3801e005c00f801d0fda038c2a841d98ade3f5428780bd2265038e2ec85eb0bc2003c00b801f06de118c8df850908a6173c36540c38b2a17842f5875123b20ebc25185cf0a121bc416385f880ef075c09f85e70bb2038c0ec80c3224246a420c8315198601dc19886730d0617e20ecc5e70bc217ac8c28283025a1a2c8e740e383ae04fc2f385d90c8619c40ec8871111a10942f385e1002e00743458887016a1a0474d80e303bb110c2ac900a83b31d742fa41d7827e179c2f088d9037e072c0eb84bd123e177c18a868b08dd075e46c81bf027e1bfc2f385d9001e007c00e859503ae19840c1856f0ce2249482680bb016e206445288890926121497983d883af1d441ce85f50c750516340876a827f27ac33e898f0d0e10942f385d903ae04fc3aa86711e163fb42a18145013a193473f41458cc223fc0e484be827f1094343898f064219b44578805028a105415984250d0e391c37e85e103b217ac0ee839d0c7e40fc18986e7027e0a9c15491bd0979105619f8f530bf618dc3c64145931e051417f8942828b1d6c2b686fd131e19b44578805064210942f081d903ba075c19f82b3027e1aec3738763062609f41088335207e408c2e785450a2616e209fc5e103b217ac0ee81450c7e0a9c15486eb027e04d431d41458ada179c2f085d903b2005c00f81d720b6106418a80bd013a0cbc10886730c921f9c40a86f5028a10522f2c21323a1109621285e491630bb42a28736911f399c7a083e71e9d0e7618a839c8217003c00f86cf0a26042a438c88f10e224d2447c665132a22364ee81c31255221e48681c3129921c648481c3127d21be186912d0cd23a8a431c6652015214e2ac8edb0e451f0e3e185509063226c45087dd100a445240bc5770e392056283914485bb1c4416e480f8bc619ca26bc4590b0e0f3c26b480d801242123f7d0ef0bd212541d747e7862a4b42303c6070c0a1c52158c1b1035e14d41584149801a00240a4427189ca09c213cc59d04f114fe15b92ea81bf14fc06f47e38e861fa2137c50104dd0e062cd83808557106415542f18ad20bc2336c74524890ffe2bb866c80ff0ffc03f42a18e920a8212cc30504b1086610f821884430c2c110422b846208aa3ebd15b1bad1f0637e90a68d3f1be477642f3860a1a7a149c6f905250976188825c848b0bcc12247af861e46e23d1c2cd24b11e7e1868eea8f270cac80d40df8a96037a381c59d205900468c180112099043e3a8810e8c874ab43c691a90bf5173e2f085d90b9d17962f2898e8c7f263c31f88ff0392275a31fc425131e1c0c321878d063215b431f81bb0b22239c4748787042622ac3e991d28f1b0bfc18088e68c7f249418c878d0ec618fa3c6c6f906320cbc3b186bb117a230419f867f0426484a3b1c5e10bb207640eb87210c92084415991d48e43114c28991088e07263c16f872113d615b42f385d90e051c860618333120a07244f047038ea21654832826d0ce51c0611d879e8d0715ec38e85d90bd6461c94782ca8c7718ec34188e3037e22c231dc91111d512f631d84bd118510964c7874f084a275a1cec5e70bb20e72212c7450e761bf42f085eb0ada27ac2ca91d9075e128c2fa89250e020bb4198842509821bc2380c419037623fa2fac5e70bc217d2132c2b50476099203bc3150af6179c2ec85eb00ee1b4438e46f58bb217ac8ed928e8ddb10441ec46e792e60ad44b146e388c60b02370c4810f851b2e84184a504511aee46c82b912e5198636586bb0cc214242c985e10bd61b8475e812f0dda137c29b91dc8dc31a0c47f46bb91fe198414186828cc323fc0dd89250cc21b2c2f085eb1d7a1bc435d46cb8c86236235fc2130d0244a440346bb8bce17843458d148d571a0423346a988a2124234bc5970365198647f86610d2e071446c46979d7a1a0e0dd89248cc323fc330833d13d627944e6897309fe229c803922b0cca250a330c9eb0d0619844e684ff12e5198633086838e822792330c8af100a0c8447f8301067d193610f89428c87071447f463f91720714473463d8a0e16fa31dc4bd1162072446a462f8476284a2efc1850bbd189608884b68bf70bf417f89308be7160c39345ed8df2084c33f8eec8bd31d4435845e58e9627922efc6ff066640fa0cfc57b033d175e10990e28a87150c4a286631271153e22986ce8a87199433389b8897f2774332893e897b12f40e581c711d512f647c81c5131112be0b3816502be3a9a255ce310f42437a251c5e70bc21a2c39944918ad63bca239c4e707b9) (q (ReplayFast.packedGroup 6 0x183e0ce82df10e206bc17a812b0c1e063a438c0b310e1221e8fc878d10e302c4011407186922464038890e909f15fc40588418386265a405c17f0386260426b89588fdf157c25144d78dee0d0c1a483470abe1af426b43ef86860d241a3855507dd1fb60c791848e5f1cbc46d47c18f1a0cbc2ba81af202204dc2a0812304fe1baa3c6c0b323d9120e2bf8349068a4a7c241876d05ae475a2a1c4430a851e063a6874713e11d8e4e4873f13951cbe37387038396264237ac66907e51bce2f1904c8dd70554425460f8a8209fa2f1c0b30bc500f618a857b007a067c02083b506de183c3f346e7822a2762368d18520b643bc17b904c8d5b0d0c1a483470d591b2e109846689070d241a284828d77114488446ad8aba0db61f6836d08ed1a7e1a183470ac6404c8964115822a2642321c6090c6f454c32445f5a09a08bc38145eb88a2204a203d1d90ea2101a2f1c0b102aa098a176c48d0e29045617689b50ad611442f189ed0b2a16e42f189ed022a26842f589010bea143c28489c5139e18dc0dd89268c6f138c1a28347209a4614051811108820f722fac6430bd7178c4f6859505da26d4228856b0b7a1cec8ec89e709c60d2413183fd01a60b7c188896500e2271427d80ff0bd6003c49345e3822a178c4d045eb837e236a09fc09f027d178e22085438b1a0d141a385ea8a570b7c13a44cf86d60bc2142c4dd0c720a12251c34306921c8c35e90ea8907128c8b2447386ce4acc309871487df433423b42ed85da0fbc3a2831f0a850fbe21e847313ce0fbc24184cf0fde27b2267c9ed062a1bf42b78183022a0d0c1a285e90ea21484295914b1ec636b401086390d5a1bc400884ce890727b41f7873b087a16548a5865f0d621ae4241856f06860d241a3855d07d6207c41b847509c616ea241c7ef138911ce1a183470c6d0fbe17681bb12010bb6239892705da0fbc24189070642178a1f7c47320b6022449382ab06660c6408a83430bc626a44ab8947088e199c17f916707de1f2a2f1c7450a85178634f87c48a870d141a3843d0b1a17847e1447393ce0d0c1a386630e96158c1818923113a208421e83ea85db249c23981c50aca05f4176854309071d4436f84170c6600c48db84828a8704541a48345068e1a3435d831d0a861a0447082a90bc6275484285871bc61fc4414843d0859178e2b691f7017646fa176c4730aca05f41ed82ed0d960c842a142ed88e607142b2817d06920d141a3843d209a0bb4051895511be0c7434082830862274c41485870fe20b6c2334473838a04541a283470e761d2c2fa86df082e10f482691850c66028c088868b236e120c4d288df050617244e984731391120e36f86570bc60ccc8c286ff082e165c0c2856d075e484438a9039099a120c23145438df20d241a385428d770d241a389570df20c842a1c58d0a8518ee40683688beb1d144f642ed86860d1c1cb41dd85da0b940874115822a249c0ee89910d7615ac1c887210c7617d43aa46bb88a6165c36781dd13220d0c34686bb0e4216f44f6863b136a1d54480867d087a0c5482d803d1ed51aee0ee868d08a626442a9856f0ada1aec365c95713e226f4330c3030e9610f433046bb8df20d241a3858d0cfa19b445387f102fa37e421e88f08d0f198c88046838a0e20542df864d8ada1d520eec115124e114c2ca86cf23b22644199904d22b602c4326868309c6144c4f389c5139e18ec46d874b120218d42b781dd12c91a0e2298991103216fc2ec873b1202279c4a889b5087a0c04330c6811115193622989910a0e0a0c40c86438c76240231bc3030ac6198c3a586368c7f083c1e5463b838a236a31bd013124518a621e88408bf744b4334889d10420fca2fcc1ad08ed11362cb856f0b790d3618a810e822b113408a83af13da2644226834d037626d42faccc31201179e4d88cc311e90d3608a834d0e76179a2f5c5e10cd9179e2c88345068e10f484885e18cfa38da2e7c8c51302448447645458ade16e2226c11513ce17842a2844d0ad644ca2a2c5e70dee05fc1a4834708a6163c2e7897f1332158c2a245cf822a05fc2ca85b90d9e26042b785cf061e23b22f3c1150e760d322f0c115069a163c39d89e7060604540bf87550b2a17642e785e108a60a322f0c349068e26b42b185df8cc61fca2e7c6f706920d1c2af87f5112a173a2ecc56b20ed173e49189b48a8b0cb42a1c78f1f850e5e3318396822b144c46d850709c60d0c1a48115035a273c0df85430a8a17644f685cf11da158406c84768b9f06fc1a18349031617a435c85cf08e917662c581bf02fe0d241a386f90fe206e42e7c55d12fe330c47645458a1a27122a1c5070a1a04544e7858b037e27140bf8349068e0eb44cb41158a0e163c41f84e3022a273a290c331021d135e397884e822b0d241a28115096d12fe2cd8f2088f711ec290847e897b42e425e874d0e8e342a25ed0b919761cfc65e44a3868e0d243f844858d4a228c8d24425884a0adc15c8c3c884b295415a8a6c852b15b438e427f824641f4043421d81ca048a0f5cc5719e21af4682404b8b2e06540d9402d8c52180c016827f00961de43bb9063211e1a3c86c878103d6078c405821d24421574182821304760a5426b44198ada100c832871505be0c4c30986f30491100e20192b2882b0bfc19f439d825a47e40b980b10166) (ReplayFast.packedGroup 6 0x3b61f7873f0b4a150c07644a3935a245c074c19b1faa0b8416f8099012a03a2076c97f01da24da1f7c9cf09d61394276809d09460fbc0e189811faa2312251c3fd05be02741a188cf1196178c227924921810d0e131809d0af20d0a1f7c3ef1faa22d21a1c09f01ca183a168c34306920d1c1f58821113a0b4438643ef923a139448c4345827a1cfc2c185590dee0d241a3834503363f5476682df05f6022435c91f10e1622543fa817f013a17ea1a2c13d00e227143c084e307660dfc39f85830ab21bdc1a483470fea0d121d9c0f3218a3a1c091813302e90dfe0bf8926868b22543918964827b1c0c46d410b8b36116c2ba81830362404417a816105de462a07fc21301c503b6334869e80e301c4480813d0dce0d144e7870301da03fc45d80ed04c603fc466873f0b06035207fc73f01fe042c2ac83470692160c37c817f0fea216c2d482630945042e13185590e7e042c2e781968217098c18886ad121e1fbc48c40ff825e47c48fb810b05d20b7c3da40ed8e7e160c38f86f901a603fc02080ed07661fbc37a877310660b5c0bf90050e4e0fbc07980e506fe243a1f7c685117d03b62ba80ed01ea179a07fc0d307de0ecc2ba849d01da03fc2f3c8c5038622d428ec59b10e206c438b82f487df1c1408a83430ee61d5c6e643b39302233c0e180f101ca24641bfc87123ed0d164f3837f027a1b9c48083ef1322330c3a385830df204541a18349068a0d1c3df85e70aae16a442d885d0fea20741f5865f0fce0ed46dc8dab1b6612541d9851c8f7f10ec2f3c1cb11990fbe877890086ff264409e86e7120201c40e183ef13a644842f389bf08760dfa1f7c5830df20d0c3c0892d21de448466180d3123200f448b83ef1b720dfc222850b04511e0609791f123ee0ba416f878102161ed67ff80990a6e0344438478181e20394438477386920d1c2af90cd0deb0d0c1a4855f08ed04f63738071120204f44f386f513d91d8e0e189268deb1bd436889268e5f166422d833302c234540db925509c2140c1174717812a058209ec9cf13da1b9c09e86f583862642251c449136904f637389270e0a1bdc1a19185027a04e48268123016221c437589c50b02128c069804101fa0fbc4b286770d7a371a251c559032e2644188874d09462592356c5750ab206642e7c0890bf5120e19986e921f111d693c912c87db118409c80eb1df10dfe2ab8343068e0dfc93b83ec86ff0d0c1a4881f106e0dfa1f9c4430b5101c648080710e5e045423a912103363f5417082df0132025407483f3090626ec2ab89de890704542ac856313650fce044811506860d241a3848313be26cc49089410dee05fc2c586690fea206c1f9448381120d241a3857f090605fc4f386f703861fd440d884e89af049c098812289071bd449640e981d221c40c781ae88eb1cbc03885cf08ea43bc90680e509ae1ab438b89190da2221c4e5896f0df2260436d874709051c5e877905b01a602241a18349068a11dc4198839107a208494f871710ae245a38bd0ef01ca416c044920d06861b4444387170db6215c4b647178686215c4de46ada1de0394069920d022a0d0c1a483451382248423b86d1110e20cc4f18971107a162436d84b489af045435689c10aba26ca23ac11508ea154c28f8525254a40bc26b89de88eb04541a18349068a11d406980f101ca1c5c49689df139221c44438477209a25e441989f1107a1b6c94f471788ea039407880d306860d2437b871708ee20cc41c883b107a20843b987630112045437a884f0f6a26ca3b1c0f301ca03c406981150ec624844b088870d7a25c4132898a8ec70394078834504e2044449382b190e20ac238bc115138224644388887209a25bc3b189cb0db6120a23ac11506920d1423a89c1139224644d6857f0dea042c4c081110e9a24f425b8845225911d608a878113be26cc23a87b5131511d608a834306923a1c4b086bd128211d487487168f6b04541a1834701122504334894f07e622148e6478186861efc49689bb132e202c0448099012a063c8c2895513e21e043da480b868a0d1c0cc8197021614d416f81112022028c21d83dc8f7f15fc1a483450dea3a1c3df883f096e04440858913121e1d343f747bf86860d240d6900708ea1af44ad895912661d3489646f58dee15fc0448099012a17ec0c791850dea25fc4de893b12961d3424182130d0a1b6c071928112d91bd61a186f5126e24bc4a3874d0f6b215c3da8e308deb0d0c1a3866907e6208444e912d0f7e1d344cc45fb86860d1c489890b122e1d342fd45cf80e21cbc44485cf0d5b15542ab89ac8b9f1cbc03888890dea053c356883310820d0c1a490ef01a611dc0e185ce8d5b222437a858b02fe0d241a28347107a1fd425b880b0d5a070c4bf480ba0b62102356c6ad21de2102356c08901a60874405803d08761ab44e4480b86860d1440548898dea162c0bf811506860d241a2834713be27044d9905b21de00f42ae821d01a611dc419883d0fea12dc405cdaf0346018469146f58b1605fc08a834306920d1c37b880b205e3a1c2a980890fea206c42781c312821bd44d9484f86860d1c49b86f512fd202e2c5817f1016135e08a89c109ae2582038c72f022a15e427d809d205e416c131809f01ca183c038892113be161c4e0896102fe135a038c0d3109e279c489874d00e1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x194c3394931838629b2462c8c524dd1cfe39f874d1641131e263885c925f0fd45b4492d86aa3fca495cc5d225a2e1239fcaf70e7e2be2494c74f118d249e0e38af4924b2d3c1fa8b24924320bc3ea40178d02005a48fc3230d7d1aae2248581079e1aaa1dbc669076d1b2e34086ca923b199c3e5491b811245ba3e5c4490ff61f2c8b34919815a038a48bc21306520f3c34091928ff7155c41787fb22e124560518542922713c44294911a25a19a404683b6921f0cac37c9290921324241ec490d8cc6199c596490b8cc6199c5c948d991b2136a484c65b05f1241e33e8b3691e70bfc1818bb691db10f447648db8e7a4a4a468c04111b5150e1958542802f1d2400b45cf8e96173a139c74b11e508be265822e804f09cc013404b865e012a31ac4e90c691526467918c86af0bf446840df8a92037a133c58d06ad086637b821884571be411541fd89ca07f2028c59304cd00ce0198050920b028c0714903863a0c7c59a4901863a0c8418f8b3691ff0c741908c1091ef10ec21f8c8a91eb23d40e088f691f70c4c0ad871891f323d436881c708762bb247bc449168923d621d8a6491e7198c93948f18aae155453b48ef8cda2b4a476c6810fdd23ae7188cbc81b3036461c48e98cce109a3fbc16103650fee17f90de80ff0fec0e181cb00fe287a2bac59b08b6042c3fb80b301721baa03fc3fb039615d403f9201038623ac0cf8425152a29ec51a83ed149101fe2cf86d111d201fa475c7470e9a2a5c50f86d1152915d61fd84f3839611d60e48a0687db0c0c23a410b8aea166c085809905e90ac62798852833f166c1f6819f0132025443881610361067e2cd83ed01fa0ac40b08871033d0fee1fd9201116f29b4446c1c116990fee2cf83fb0eba0fec53681c1038e2d342cf8af50da223a240fc681103d0fee536888d116e07040e38b4d197a166c0c286ff06661b7c20b904d230a456c04184cd016204e426981610aa22bd40918575254e03f445c867707f503f618880fd032d22de53681c1038e2d3403f8af4911b29b40e381c1193a1c7c2cf8af5169a23a403f84bd111a229c8038cbb225a2e72446c583111a22da03fc59b0dfa452c2bd905b241a01fc065851c91d3166c0c18757223a15ec18a905b21de483428e80eb221a032c42b88bb80fe22ea473c743194121a63318bd0833f4044175886905e900ee0f4803f0076067a472d2a111a244ea281c50322d10d761ae83c491c71a34018919691c3097c75244998dfe126246fc5d5209d237631c90a291b73a0489f871c91b346d426e48d786fa01a246ac64706dd234e87a84da91a30c241838af6919f1d3c3a48cba918f1d0c65e4885918e105a364c6c91109233622d84db00ca45a2168c31b063a2faa0ebc2d103ad232e2aa8b0c909f213c5b445c58ab6155457744c989be136c09985c4850b04bc2cd8285228508be264822e918f13348c2486d9f963d0478c8fcd10da3ada462c1872429230e02081749183010408648bf8c120dba1fdc42505963d12117cd15045e0fea45dc4010fcd020e32b808307b1109645d842518d122f6108910b078d22ee2128a5f057630ca45ccc3d19761af46534405893a3fac7664269881e10142094027804e09a245bc727116b1a145fc48b3a3ca0e941cd8f5691630c84446c32b25c922264448a63056a295a444c2b9057630d2442c36125dd21a629c808690af006c23082c0907704cc41d4325864a069a428c44310a5213e5ae88458d7a2cea420c445217920ee09480229073015c391480f8a164784011462f8b0210ec42942b7856e18ba30cc7e308921862135c0c904d61f9c2ea880e904f2a3c2798cee903f209c1df480b8d0244ba3fac681077d1fbe33386a28f7f175443447b58476494a3bac5130bb10a36287828c8ecb1d9462945fb864217ea3b9c35d08211d9e82187228ecb1af467547038d661542038c70300e11d8e331866517611d863368b628e2f38c458a407180e22142387c0710ec11c0e03887668deb01c43b246e78f4238c2356c55f0d7a1c3a34fc6050c6d183e81487b9114900e6188803884b3401c37b927321ba149412c45fb863a308200bc30d002d01f603e82f88bcf1a1407f45cf900e1dd420a45a7811a473201cc56f04ea3ffc01c807b865e012c03d8d6a876f0edc37d45438d0a10ec71a44a386ba47ea250c57101360d8c77b43ef8c720fba22fc0a323ed085e10b814280e301c437381c913210fbe83890b106ff01841fd43498a220d6c22783ca868f0cc43728738842f117c10b43458dfe1cdc45882df03ae1544168c65320c906de4429166822b1a0419491b080e3045403889d8833706540d740ed8b3605840db4071920203b4038899107de066c3c08762827b048c82d40ed81da04f489089e681db03b409e419b91b613cc4e240ed81da156437b807106920d1c2d082d1033622543fa817f09420d141a1837e894315641a383490dee01c42d080ed033622543fa817f05a21194251419b85a2169c2ac8543033603d417d870b0d723b342e7897f130a1284275897a8b9f150c23282d10386128e27d84a28a870b442d3899103860d1485485cf0e46150c4b445cf868624622a1c4e50e46257c141890e868b26f448b89ad050613944d842d18b4a169c2d085590cc60b42007c333001d03b6038834501d90fbe4e784e51389) (ReplayFast.packedGroup 6 0xf6c02d8b650da21f7e0e28b1683bb0bfc0ee47db87b606fc02d403b862a15ec8b6803a8d9719b46134687a45e169e4168438850b0a148fb4385879e1a144a9422584261f7c3ed87c90ffe08941c283fa8b2302c4235c94f02e50e76163839c86731a347f642d986060ad412c92d6829740948fc857d1209016e670814b00b60b6465b83390b1a236c5fb4339861a2e6a16cc2d902961c7c02d8759097a01cc6e9833916ca1a1c9508b19184a2f2404685a70f8e320c2be90248673374c33a818b039e1eb43bd80010712111c8bd42d98296016c039871f0eb212f437c86751ba60b640dd817f08d50b662c881bb05b205fc19086f9058e3d3c19c80f30d96255446d8bd881e73a1c07984d702e525566128bc918b220943e342d996322b3418188da85371644195811b0db648bc14d88ab05b23a7202dc05b1969254e37c84590f1e48ba0f6c32124f9016e0a5807300b6254c0f647c1a04a47e42be85e1814647ba2d3c67f0e8a169a0f6d0d703da2c5c61187450cfe1f045e385a7842617842d347c1a3be2e3a2d3c6670b4d07b65b291f90146308c3a283210cfe1f0202dc71f23d606ec2c881a112a6435c566801900b619fc10988e90f8e07b407149538e3e44848d489518eb61ac2492d0050cd9052e0a58cb492471d743e6491b83762c5a426c563206506de8db8738829706dc03986751ba6052c68484bd0eb22f2c71c8c270606248c44e87c9112a1bdc18e821307da459c3cf8791011202341288b1b1d0e316a0a5c1b71ba619d40a58072904b0224743414ba1b61d740a581bb16ca1f362ce833324ad052e71d8e39029611ae6ce88250fca11ac3e6482585923d3c19c8c231a0a2f1c58b856324e6246c74347cd98b22e0c3f283ed17b111ae61182fd21be1ffc803892317924a44641414b9c7638e471382c71e9e0ce419b86cb08d62ce40a58aa488d71f340a588251599052e235814a904b23d455c414b848640bc0798311241e052a3e6cb8311ea2f62365cd05178e308c2b1827304262492180c58f05b702b43fa41b780e610f41e782db184e2f2c17f866706022c6c2b2808d036e0fc2180c66720b644840448cf322ce157444c42db887a0f3c4a8859d05061b448269025014602c46ce86cb178e0c042b2817d209a028c19982830b3a06141e786fd011a199c234881b104a20843f087cd22ce48fc60d82db0b0e122442683bf182a115c33c85730aa2345480083d88d972c4455c8acd0b0e1b2a4a8cbc7184623d45b246f58dea48924a7c0e701ee008a4a6c57b205e4484358d14b11221ac24a5d25d18b51abe28286ae9293139c84349478db6297a4a2c6032169250e33489272259195e2c886569267456489649279a1a2272492c86f1233466c44a4629879e19f431444898b0e122248bc6ef1f8d23e63e7904d014644ba0eec1dd22cd1cde05080be80e701cc53d45ff8376281a039c07314921984536407394f62a445368a3523be2a5454b85ff00e51b0e2c882130caf1a1448c448d887a20420eecfa707f501ce2ca86ff0ada0ebc3a881dd00e61234319c7370e6a0a6431980310cae1bc2039c5950ada0ebc8ec875106262164229871920ca1464362835900e600842608344891b0b7c38c90651122123436189328caf130490845ff8662165437f856d075e043c8ec875103ba1eec22985330e0e18cc28c8031236e195c17644398b0e0f3c21c85fe8fef166c3fb440982fa135422c840891eb10f42c78916897328ec36d8a44833b0eb425c40eb862221ac07581230339239e2c48a8a911b3d9c1d18fb28fc727f453380dd149d1f061e786288a7f2a543a58a6c86ef158c1394375828e072c64e4117928e076a07ed1850f1a413409b812301fa21c2038c37506ee01c2080c7c1028e01fc2c187e3111a239c0e581c71932318c57684ed0a7e045c8778c3708b2040464b48e7828e22343f1858300fe072c0e381c119322bb45a284ed20b648341978155012a110c5ca92c9032a16a40d7885b01462fc43e785e4911b1d1c47347e3828e01fc3a181cb1932327c2768583088616a442d90050fc62fc240fc44300b1045e27f811712851f066738147828e1d3c0a3873b111a249c3e0917f12511f064678146897320fc25c4169822e1b6c81a41558f1a1f0405881690dd605541708099024606547f142d7816e416a053c5f1014d051e0e582d70aae01fc0e38147209a028c47a88f90da22bc42bf84ed1586207c2d448f585ae051c03f88f5124a10ec276857f128924962ce833322b641342ab859f173232c40588669225a22741e7843b020a20841f8807901121baa47ac1c715e22abc57b84ed0209051e0a388f520b6022403f81c1169213b42bf8b25098f155c2218667098e16a247ac07f03822d24276857f11ea249237dc0890df5251e04092351a290b5e0e582d6928b2e741fa8cba92871b6c85744b18b52216c8028e31159d0b5e03f84b105ae47fc65984ed0aae11242d4885d103a2e8433383f50df649dc65f4941a2ae216a16bc07f0b06155c2248caf09da0b5a258c4b1038e2be2258c94109da15fc2ab844905af16a442d885d200a1f8437c83cf0cfa41047e1842d09620b5c3f8494180fe071c578493fa58a31a20fec43b0db607f249ec4ff1c622b0249dc43b1da924e680288eb91d62fe249bc4ff168124d69278b8a9267)) (q (ReplayFast.packedGroup 6 0x1d5c5898e310d0a22ac457814b01c61f4c4028ae90dde08d486f86db1ca608aa138c5e123ed015e0e481cb00ae28e454c8a0b033e1b5400e8a8f150e29fc272810480af07240e585830726156402b89f5033e1b5400e8a31145e28b4272861880af15642c181cb05fe084c2f6807f00ae1b547188685114e22a445688af01c6401c3b6882f100a44b486f8a7914ee0acc27284590b52107c13884b502220a4436b848f14b1015e0e481cb1402015c89645ed8392072c00e8a068727160c504819f06221b541fe92a519da186453e40d1a05e3a1c04c809501a107660ec80f7025e05d219bc55b119509ce76d8272822f1bfc0c280cd022e0be216ac3050652088a113c5670dee0c140468227225a225444f87910ee245da128c3291f01089e334808d044e44b20efc8950f9e045202dd1b70ba2416200cccb50032022c62c8b830cca077c18187e517b20c74128868100b6316c2c6811880b7016c0458c590cca1bcc8268c4d0146157c40588970e1909465ec831d0116316456c8807112a09444928c5a84a3022c62c8221a09a028c35f41df80b600640458c5916722e0c0dd8ad90cca0c7c18187e517b222641318a5301ea31342af870d112e0246056880a80330e4c00c81a10fca016c04882b505760cdc110866503be062c1a181cf148e1eac93182130d021a3c3e8887d046a08dc0299275232108865198b8f1c4e0e74812926917962eec2be87670e4d077e19b82bb056a0bf4110822302fa2b9c0ef8a0484432fa452381df9c4e2152048c2fd0442024418e90df020e1ff43ff900504a2077a048c343148e024416a8d9d1426055460a409185fa041c19f87a1012108865e382fd04420c7486f82510ffd088656685cf038a0c846ce8a471c4e309a0efcbbb0de619b45e54091982a1bcc36540198fca016c00c85ed178e0aec02d818b10f20bf41ed866504421c8c44e87c91846088c3cf91cd02fe06040ef81cf0f0a0242110c2bb10f20bf4110822302fe2d6c27d8a1c8447084c33286f7044517b600c887905fa041c19f87ff044217b4128c66504260962110cb33182a06fc479401990f21bdc17e928500321f7c332822103762b3410982238446094410c918884434a1437b8b33154a084c2b382210432088a3efc87905fa0cfc3ff86650b9e1f7c12c48f389f6291a2f6cb29177606fc2f647e58116152212ac8a71c61042e2f1810a84471bdc8c08255226a088a2f6c4fb14650e4e0458d0480b70e4c045805b188a30ec62d895d2201016e1c9808b097a1d6402d86751ba638ec71c85ed05762e6c64d8bf7197232dc4ac8305225a084c19589188bdb022c6e984bd0bda2ecc6718c9b11e6303447f87e504261ef612c87fe8bdb022c25e85ed196e2f24612913912ca1f922f6c08b00b6374c3de84bd0612158c4b4870d112a228440287e517362fdc65c85ed18cd1ef625e89670f7925a618485630e1a22544509005100a1f945fb8cb9220649b24b3c3090ac61c3444a88a1200a20143f28bf7197246ac5a549658ffe401c3fe9005011644b47188d0892b32e6c4ac8c9a8a370034004814c8727022c1c9867500b6374c0a7851a92c3057c7544393872625848c24963817641324b0c08b1c66016c0a7928692bf0c5c17c43f7874e0eac446439381160fdc02d814f07261d742a48c81041e3d3c3de866316aa06fc64d495d8cc631624adc04106d51ef665b81bf16cd0e4e0458dd300b6053c1fb83930a371d742a48c811e9d0e4e0458dd300b6053c1fb820304121d742a482cb1e0e3f9479182870e0e1884026816702be055c8c88fd71d7e3b743de851b0a2e0504831838908ca0e4c7c1495997ee32dc109886e87ef022c33a416982d20fdc9174957816e413225fc6ef2146141431c84be9297049c81541d9a3ee431443840d1831e14dc29a81b303620ba4059887103b203420b4c58902d1246e3428686913330ec0df8b388fbf084c56647db813624123e3c16502ae3b2a3d9c90f114d046610980e30146204408c87c68deb47ec03283c28d6322641e0c30b23650d061858667011a1fd48349166847b1b04008419b865e066a0f2c44f0a222632045ccb5178e022c35887de83ab0c4c1e040a9889e02fa045c1e5233e079435887db21ae2a4448d80a918460c4c1278d070cfe24943e2887b0426016c2bb875b162e419432f91cd24861a843518341011617dc3d940a9a4c22fa44a589250f8a163433f821321ae1e1c07188ab0fa608d40ea805301522b64618817d045502a6109867f01c6435c15a8ae702fa02a4369823d0f46022c37a491b8d1a49843f287fd200a1b2c10989250d02246c164875b1ea5246e3ad868d1636316c642817d0d0208ec72487908fb7079454887db233e2156812857d23f2028c9008854870f11041c3485590aa255c67e87871835215645587d31a0e179461147e5867e437c1908c2683cb1f6c4ac805b1522461482680b1031e0ccc2ce915b024a026c02f8d9d01461f3439d87e5129e246c199859d056605e480681e522a6215495847e59b3a1f9448dc4150ffa1f3c48d49599c4e2a424abcd072206308a4aac66b03b50d1e14c83469237202c61147db8fb62d92482c41108260d8c1eb8022905b42848bc912e8fb7246c358c31507fa33843ed8bc68af715ec0aa878d01d61ac23edc7db0cce440468347db8fb6) (ReplayFast.packedGroup 6 0x2b0a11bc02500e301c456740ab814e47e4900812d01461604055844315de2be45618af109ca0162055c58101561da4456882f2056138c1f940ab8b022c3c55f8ad3162a084c221831d0d0213942338236814f015c0538ab515de2c3c5718ac91c620bfc97082b510cd029e2c080a708862abc57c8ac300b2084c33e84e501c6117c57840a78b02015c97087730ed222ac45688af0fa621fc417880505fa0cfc15a8ac1155a19fc40584431022084c11a86a5015642f4053477380ae0bf49708581157e2bac5698443056a0cfc3fe88030f9e20bc40585a9014613948fb8b148ed338c447747678b5242f4646447588ea29b2076c24f01d906f612781bd01d913de27b84eb14d1171e1508cb0876724d45d041bd837a093c02b42c5957a07245cf41bd837a171c36a82c509c60ecc95e42c5858a171c85491a9037a2da40828b568b8f06f42e347638a364b7484080a08eaf0c3443142c5965606f60de81c103861d5c1628a2913fa29bc00e86d500fe1d8c53242c583864ad436a8767058a00743b4810519390b1627182c48ed3070c5ce47678eae070c65d4763a58204123abc1c303824ad48d48a6c8e9b0c6c5a147478ec62f0a3a1c86917710b161d992a281e70b14079473f972e13945cc472f87fe2c4a325cbc109ca2ef213bc2770c951c6e1398a8a84af095c41347179432139450d46cb8ab2155454246c986ea07ea322c66308d1187e1ca8f968893410c30f4273928e2a5a0a1c6450c8e050a0d2c06503f103b602b80ec832f06940cb41478e9a112413940ed828e070c0768a6c828f287c076c1cb0382167c07681471689138653284e114e11a46595821301c62daa335c37514f117c636e88d88bdb0d4c82f45e18ab215545af4577a17a08a2225cb4d037a2bd21fcc4eb0ab2112c1f085a912822dba1f7c4f107c103563a480d487c31564150844b1db50e0602b8b3503862fe2076c01d2529015e076805717f1096e8708dee84731774928411f9256311a080c5e3017d03b60768057187903b602b8101023e03b20fcc3ef20da345208fd04d0666028c11f80d10dfe061404083e106260be411c8117973a160457a8c6904260c2c221868102fa0c8c1174081a09a16741998d2b0102400468a40ed8202015c0768a6c8207005c51a40ed81da040c1ba904d016246142ce83330dfe061408f825b0626045c91c89552119047e076810306ea413405891850b3a0ccc37f818504b60c4c2bb811704860d1c09b83f9217d045e2bb831322b606140a487d71b7a07e2081c6d1209a02c4199859d22b6045a076c38100fe067c2cf810301da1d7408f41038b3e040c82680a3254e071c2e2caaf15be1a04221858109430c8c40584678a621f5212dc1c704b5047e2ce83330dfe061436f84170942047a081c73b0206152212dcaf7002e2aba117c4670a5e096a080c057020232f42cf875b118e08fc346822f0dde168e49f9174845f231c06881d9045e138c2e284430b0601622c8c74307a115ee13384b48a9b10fc27585a88a6320bc41190030b510ffe2728b0c8203015c1ff81008a2f1b6c57444f3861a2aea080c10114d9138651484a986560f42080c101003a2bd21e9c21307a5123e1e7848e87ff015c1ff448fa41212a421643ff838e29b21fcc54d23e90f4e36d879284af13b42728a8680af095c02b8bda84af015c12b81c907a61b4456d43d387a6095c1f0c59f1245095e02b825707c20f4c02b81c90b020fe41ff8adb18be311c62991211c62155c21d8769189d0ffe1ff8e31114e311c803892a87ff0fe42c08add18963154630843b17120fd41f684e309ca0acc62880f502f10fe63c091f715ba245456b43e187a60d0c02b81c915b50f4e02b81cb14a90f462c1867f0cce465212bc74718bd08be28281d8827702cc09d40ed8dfe166c0c280ed24720fe484d405780ae08bc12b80d103a9097614c8083217d095e5248147181d08be00e805703ab0724567410386261c6a076c3130b3a0ccc37f81850d8e48e41ff909b04ae488c0ea866b07ae040c117825d01d9095e2bb83e0822f03f40d2859d0666456c8c2814904ae413418886d51b0a045c70b423fa3f20b14096878d0b21015e02b848f0da213841418e27209a4614058818f0f9a1cec01280a3039201c69618581063a2aec47e8b1315d2084c34084431016119c3ea87d30f9e14bc29883d107a6208c43d878b086a3ff4351823f048217c4038447586ea11d2270c48f0da213ca1f0c6c72472116c1f0906a891f167c491859f0eba1b7c20b85ed00fe123c07e811e8943426c1ea88e2891f0dd40e48a09002e27d2241c44f016621c404d877281df04dc07743818586120a0eac59d0dfe061484d83d707aa116c364825d0e5e23341c081030941015e02b848f235207541c9c1c9163d07568d4858303aa072458283931575075618e859f0aee075432f85a2891f24a424781c909c20dd403f8a7f1472282c54782ff0daa199c82d8a87011213943e544e18392330c0e58a0a891f167c0e4875b10b2123c661819f0af60dd45458a830a2e297c37786db1fb9123e0e58a06872711244744271927a1c5a076c0ed02c21384230887080af072c0e480570e8e1d3439f80d11531015e0e4805701a22c7c02b80d1039209c455d42918e2e1a4458042718426072402b858301a24a8418e859f04e2))) (q (q (ReplayFast.packedGroup 6 0x11c0748b1e839b1a1430c843b0afe123a055c0470686015c1ce81d7015630746808c7b02972c4c5e0817d06ad02ae023839d03ae052c02b8343039a1bbc05581e51c62229c80382a117210796382859f0db61d4c3469174839b011c1a18057073a052c055858119120c242ac86f704760c8c58f8bcf02fa084c93887f910ba2284386870b0cbe1ae40f2854d19a102ae1848c2b01562fac18484ff0afe156445390070f2a1c3435c865f03ca19941fc8b72815715fc25385590156229c4569007105e1c34385865f0d7207942a68ac48297011c0a581cd19fe075e2cd812f0a0a116c26e9143020a237491141cd829630a402b83431a162c74643817d06561be411d84ff114e49c45e6414b829607320eac0a700ad052e023859f0d1a07540eb82470eb6052c0fe42478eb6052c65941d783aa1a342cf84a703ae07f6377875b0b45075e65e81d5808e015c1a1859f0eb607540a581c91625052e37e8571030a052a0eac393014e072457441cd808e167c0e681d50dfa15c40c28bf50eb6052a0eac1cd0b3e30ac25386ef0d1a1d6c49f833a839b0d0c0ea414b8b3647c4097850508b613748a1909b05be18e40eb410588b60a12053c2fd066d01b600b8b96808f167c05380470da2248a023c0a70f020d0c2c08105008e01b495192c917e6186464b406d99ee011e05380570f02011c036814b045e052c053804700da155402b85810686139430c8e31114e401c3918ce48297011c0538781048e0d0c67384c500ad01b63c08c1d00ae01b427284a080db0d0c60740478aaa041405380570f0216041a1818b0342053c0de90ef241a416c01e803b01ca025410e888710e2063c02386ef035e0c64951814b08be119c65e893f0e4a073445388ad0f5a243c417877b1ae237242d4839f005601b20a5cbf503fa2f7a082c0a700ae1e042c083430296305c23b92a5020a09c43258619175d09c6675821308521f0463c410599f22efc66d82470209052e05380570f0216041a184b10296192c23b83fe829712c405380570f0216041a1821308ee09c417985170d0a052c63d4517848e145a138c2130aaa139413885170c321f0463b451799ce13163178d0a8963029c02b8781068611dc60e84e5181e12863178c2888ef029c1a181bd0b3e2542233cba10c322e5222fcc6d0c32318a0fecbfd03fa2fc2214c2fd056a0cdc67c83ed19b50ffe2aa83ff1c620164453843b200e1c8c5db43ff97a218bc5dc42f3856a49ec1fd86e71a0509c6272855505fa0ad419b927b07f633a449d8802844b084c17e82b5044a0fec13287ff0d72418485d87e6815709c449e8aca814f02ac053828305e60ffc0e48ca319ae15fc214443384260c8c1134429a09a028c5cb834117e50ffe17980a71c4e02ac57f8ab515920ffc57142f3814e4134051828301564afc17981c9085233745cc8bf50b020d02214d185209a0444051857f058a3272179c0a70506389c05592bf05e62b2c5728b01156e0ffe1918213209a028c35542f38b024614088904d01462c14162c4e508760f3c2d4885b0fc220f4219909d0851029e05580a7058a07241798cab192e328c8fb80a30a862fca179c2c50392029c0558cf719ae05f40de8c39172e2fcc2a182f3014647e463242c5814e02ac95f8aff161e0ffc1628b0887ff47dc051854315910cde15a81ec858b10ec1ff858300b22b22053c0ab257e029c0e48337197a0b14204d1f92402028c64c854317e90b1602b817d0812117c5cc82c516e1117e45884d50f36401445a85f28813318c5ca8bf106af1ecc7184337997a015c37c84e50afe207c5f8840916e108de28b8b1e814f02ac95f80a723f248040518237162a2c042a18aca846f40942be84e5163e08dc19b846d08762b1a19bc4e50961029e05592bf014d0b1622f8542846f2acc30c8aaa81570cdc055422f907233fa055c057045e02ac0e48bf9046e4134713828301460b145cb801719510b160e4858106ae1cfc42882c486af005c2c08f3318d61a0422184a0846f08bc02b80ab03922fe40de823706ae2e5c6558ca91c62229c80388b925bd0d5e90081c901ba131465f8cb304ab13940524237839205f402b82371956119c12a423780ae0d5c0e4817d0a6211dc11b80568a6332fc6368ba10dee1c8c191823b0bad14be65f801717411316236847790720b12236c2130f810e3614c846c860f1394429422f80ae02ac0e4822f209a389c0518bf918d208ec08b423782fa38c4453890f18d108be2c08057045e40948fc92010a82028c5fc823706561a1439388ab115a1f4c41785e50e7e0fca11bc581195632cc22180dd0d02139422c85a90a622174441879d035a1a8c26284770cbe02242f6422f8b02015c183817d046e0e348fb91f101460c64117868501c6084c5ce422f8b0231b45d0844304761a04109822e871b08dc346838d046e16040be87e9114e22ac456879d0fa620bc23384c5011214bc05185e508861cfc02c452f815202fc21b876688cf2e5c4878c64871b1604183817d195631b45d08cb301ba0c8c11d84430d02084c27284590b52216c42e885f0fc21e440d6887f0a5e37ec23b86a5085a113c1c68c94846f0c1c0be8bfd17be2dc45f986f9116208ec221867d249e229c455879d0ebe21fc262821b0d4502ae055904d230a389c14180a30162063c39782370b8a) (ReplayFast.packedGroup 6 0x9ce012840502aa01fc13f905b21de02240698273148a28c41128a5c84e700940aa80ed00fe09fc2cf8272880b09fc2708a3c87ff477c51242738eb60b2c21282731ea90fe613f8a1e808f28e45188a29008e289a1fbc02504fe11d21f9c1c914d90fc64fb81c9147907f651b8a6103fa29ba1f7c07f04fe28f45258a2509721124896433b80fe09fc5228a6914622a3419d85fb14ba084c33482d887d703b402b8a1087c33f242d28fda87a31a3485b8bfc876f22c45fe832318d90e860c781f0873b1cac26f43938e5613221c3cb57166a19845b441478ac6051a1c0c74907c10de62b8890486eb15c43ed436d863a08d21afc587070d0d5e2af8378868b129c49f41cd80260732082c2fd02090cee03f866a865b138c1fb42f3888601ca150c92923d5089e18f8226852323c4039427f829e0dd2016c38f0059061e0c38856840f1cf485541d7868a1cca0ead1850069073600d827e827f1d4420c411988a204fa038c57f00e1035634089068173146c0b9409996d624dc5b0406d8cfe0462030c0c7029900960368b9d00da01840eb8025037a167c05c8705054219a406a809903aa19dc45c833a813308a40e6809925510736896889d1042227c4178669065a11141fa87fb0b0a02247ea8b4681ab009403680b905420734896889d104219a40eb80d5254603d437d884a817301b405c8cba813303d44258099080902e6150829100da01840eb8025224243bc82d80b901a602241038228854301b40308c9c852301840368c9d1976009403681d72242416c04492a3039a131a103c2a1194d07362bf8585169101b60e1806d0399075607a849d03aa212c1af8095107504d609a902a80db070c0eb806d004a0db40ea8b5d040e06f40eb806d06da075433b802505e60a44334806106ad0db60de802503ae01b41798207052219a403081290266048c7ea867716ba0d5e0de859f108a0cee33a875d1fe10a46103829083ab03d40ea432d888a155c1aa88410a520faa103c1c303ae43bc82d806d0112034c89082f300c2009405c8b5d05422d4a05cd0ef20b60874906809510760394890803d0a16203c1be83c3078e02e410388d68543155c222835509e20a8442e85a90a52149c1b642a1903a06b41d042718d7a3392036c1c3004a0bcc15081d704e203d4425808900da2da2179c02500c2070c5ab42a183ae4484138c1c3004a01845ab92bd16c209c421d80250afe24ba138c02503ae416c04482ff123a2cd2082c31b25d102463328ce880db0edc896406184e22e740eb8cc309f609c496380250b02098c07280d3013e02742bc8091197601b4082833b0d7a1c8c44d88370542169423f835325e6103c1eb83d5004619c40308605078a10fc11442a183ae13ec138806d0e46227c41780251986160408292c704c6034c1ab82b3058e0de46344105886e113c1148913020902461508271004a075c2c08cc3013a13ec05480bf045210dc0828091122601b60368bf281234b1c6548bfb09e20242150c1d7198609c40128b25169e005c5974291804a2da2138c1c3004a2cac0eb802509f6330c0e185e107fa0bec13180d3013a09c417982a10522226c41b833b0d7a20c419685270b4211e2196c2b3004a075c27d82910676330c2f082a1113e20bc196844306af075c04f809d198613ec2bc8025037a167c2d484e302ee07c41eb84132512472c3ae92ec8677005c1c0432d886e113c2bb42f383862da2138c025038602a405f8229086e2da4150889f105e09c4148c017166109c62c090bc844f0cb41948bfc83cb031c08641d7804a4ada0e6c02516550246194812d124202420a5c4d51c5a0f02096c58107e5045e7e18adc820b06f461c8c3f07de2df2055d11b1a29011e11d82b52221009602380ab1c4e00940748ae9039231a2038c4eb07c1009602380e9048e02ac713904d0146461402b80b1031e009411d8117008e03a412380ab1c4e413405191850162063c5fc8025804a072403840ab808e091c07480ab020a052c096822700ae0d5c6398c7f171a2b9460e817d06560792096c14b020a02ac023857f03ae089c13881cd23f21e3409680b102ba05d4271851111ee0fd45ce42718156052c1138cbd18ee2fc42368b94844f07240ebc14b04e2075a0e6c9111721052e08280ab008e091c07481cd00ae089c148814b18390a460be8bc519be10cc6104227956e0a4456541e58426089a082c0ab008e091c08281e505e60cec1abc40919650cee6398c7f171a12a45f341e5820a02ac023857f03ca0bcc19d855b06ae47e43c6812d016205740ba84e30a2223dc2d4885b200a38c45fc435798ee2e442548bea86770bcc0f281050156011c074833b155e11b4561433b95822ab42548ae085e7079408281c904e3011c0748abb159e11b457441e583ca32f2082c0ab008e091c07481cd020a09c40e48cae84e30c9c55b8b0107a22b2a082c1cd008e091c0828cb2848f47dc05980b102ba091a082c1cd050e02ac02381c90209091e09781d58a0a05d2082c0e9030a2c54590859b23e204bc282845b23ee041437e85730a060b7c2a880b1097e478c38e41cd8156091c0ea855b09fe22ac3b788a70afe09c45da81cd16f109c602b855b02fa20744878c0f08760f3c046866707e1075602380e903aa2bd2123ccbd03ab07540f241fd85fe0cda0f2c1c903af)) (q (ReplayFast.packedGroup 6 0x246c667435b83762cea1abcb6103762c4a1a2cacf235619fc05688ab0ede0d7a19dc67d1f860dcc4558fab0ede1b6c21c8c7685e70bcc5c2432d83762caa195c35b1a7e1c4424d42f3802e022c13f82f3179e0c2600b808b0ea21f32179cebd0e8a2f040538b9085632f045d4867d0b4e3f0a13fcb2b03762aea139c6671689099639686e90d6908661968219111a0e7c7b9421987523d92103c017199907f62cc839c839730045ea8be106ae301a0e4c5130835071e42382108387070c3a5873d1979070e6858745197506b635e855f0359070600b8bc6837b005c5b241ada2b21c2a0bdc01718ad051e15a810b8e8a07b2081c017184503b600b924681b3157c35e81ad200e0eb423e83df0d5901fe3328663172901e600b8cf080af005c65a4047802e3412012cd07002f036401281c9039605ec02b801713ee1b9c01281c9002e072c0bd81c313e6011c50181bd13f248044fd80d90209005e0bd80250396070c1f580ed01b201fc023817b004a072c00b810300f2042c0fe407981b201fc2bc809d00ae160c023817b004a072c5218a81145e166c03c410380ae05ec01281cb01b21c8c35e8895113640143ee8e3104c9005e076817b004a072c0e18207002e283a076c0d900fe15e404e827300ae160c023817b004a072c10c8a8d146e166c525807985ea028c2f34057808e036403f817b004a072c0e181c90206282c5118a8f04e60074131810b24022a6452b80d3150e298c4448356808f03640bd80250396070c0238a1e804b00940e38146804b2bd4158833b0206036403f81c10b02015c0bd80ed004a1c142cf875905e60f445b88437089e09fc03c8bef021613dc1c042f38206036403f868d0b3e1c143ac83fd05be098c04e80570612156419586850be6229c803870d0cbe0bcc21b83e125e63fbc0a081b285e7015c06c832b0d0a17cc45390070e4622b441781030d1a167c38287590b0215647e485a900f215d427682f285630cec06c807f0382015c0bd8025008e0ac451e433b804a1c14081852f17f907060bd88b680f32e5c3668bf280b31b0c4fb402586762bd41398583020603642cf875900fe0ff400e82fb187e2e7c221867d004a31ac11d8bfb0d1a3914369402581b200940e085830b3e48040aa8079258e01645fd41bd81b206f219dc103197e040c1398b1e860f1bf446242f38b8e2e6204cd00501310ac65348e310216229c3138a6684ff036415841fd9462005c52241c1838229ba081c10304fe040c06c81fc828f03640a3410381b201fc661810284e7036413941038206072c1798b9d002e2fe2179c103039632ea16dc31f0e9905ee06c802482070364012817b01b2040a132c0d9008e01fc1f88a4504c648040698265147505ee06c859f14de0864219817b0b3a461403f80470af21d7454684170dbe34642699210846f08dc58942c5842613f2150cb3516ba052c5ab42918df21bdc68541fb998625320d7c16d0c1503660d780d90e9e2bd40e381fa81b31d3c0d780d90895095e16d901f04a10956194882c844b116421c83550bf220a206cc59f0e761f3415040d78fc6035c06c40db868a32f206bc0d701b62bba0d7c8cf19861b244678cc30e762532096c52d085901c61e78489103624b2023c05700fe0094096804703fa1bcc13180d304aa1062023c12d03fa01fc13180d304aa0ff416f857f094e00941128257086e113c0d7811100e228bc0aa804680e3156403880350ead040e0128103149104b6253807f004a0a440fe8cc30de629bc8268a370d9633b452580a3025a0c7442d87cf10150a46253807f004a07f46618a6f153219b445680a7105e29840aa86cb19da04b2080c09d020109fe0e381cb15e907060e081cb169d09ce661807e844b01fc13180d3013a15fc012822504aa02fc12bc0a30bc628bc52185e7150d0896661809d153228dc52591e90bcd086653781c31441081e50681c3145107f601283f3140d01fe012827f126201fa0a3c02514d901fe1fb802500fe09fc1f5814703fa081c50b8a1b142a1c5c507857f05fa10a2103c02500fe09fc82691850da2160417980a30222081c1838a78840f009413f82f30da20b1418486d10b3e466423741fd828e00941fb83f9033741344ab80b101661baa0a3c02504fe0fac1fb807f03fa0a440a38a170e2e283c51192db0c31051e012807f04fe066c0a38a7914ee29f42bf84e505e6214a0a3c025080a0bf403f827f028e08642d28257040e33b210cc02504fe01fc202814704fe0a442c082f307ea11120a3ca43148a292c272857f028d066e012840505fa09fc14880ed00fe416c877920d05ae022404a80d3033608942c082f3043209cc2d482570812104a139c85b10ca40144028e311112437a10cc3ff149907f6012827f07d60fdc20281fd142e28345078a23120216420fec025080a09fc2cf815504e60cec1f7843b087e07f497087590cea084c33483ed128638e410c886e858b01fc13f858105220b1454644458c322a6221fca391452029c513443b94fe29940538a5887df09fc1f78a4c886728240e48a6e8853051c510905b0112247450644199486005c517430784fe29dc1838a7c858b0b1454241fd83fa2a621fac85307ea28ba209c8e9146108965208a6514b20894516440980fe09fc2cf807909ca095c17e833714b50fbe13f83ef1481) (ReplayFast.packedGroup 6 0x2b1436d817d0ac23f1c1338faa80ab303c02a8ebd17d50156027868d091e0f3c2c6867d087a0c9c123855d029e06843a2866d23be18a445580a30ede47dc216805516ee254c0be8181039e1e24057448f8cfa10f419382470b2e123c5fa850923ee028c314873b0e7a16ec2b68cba891f0f3c2c6855d0d0e254c5f784531bf1091e247849b182e013c1548ebd0b2e172414682470e761144377868d210a30ac60e8beb064e0cea24dcc05091f165c22986cf182d013e1548597050641348c280b10742123c02784530d9e1c8428991fb17e615bc020910701b1013e0278c04891f0c24614848f009e0c241418ebd0b2e30142298775181e0f6c24d86630abe11642c3843d079e37c42ef8bf8891f013c18482830552165c60f8c0308a61dd4367851323f6302c6098bf506a610f4247404f8506013c1b98c1c88ff0dcc605404f88fe4134058918507420a0c0d28441024a0aa475e8c0f08a2027c0a3809b024239bc0278eae88ff0c24614847f088e0f6c8c28309050606941998ebd0b2e198c3e6849b035a127424fc963051912761b98c12835b3e342db81ac89370ccc84b91b71a2a40046b7866e835b3e347cc83ab07463e7c0d68f5c88ff0a0c82680a3230a0444223830908fe0d545fc848f8cc615741bb889d10423fca23fc949183d11f60c28d110aa2196c6954479a01248aa23bc5d1243d02463a18667012111d65598665160d11164868b270cca2d6203ec0c9080201f2219c1571da10f860b28f5086eb05944b0421782ca3d2a012c02507c105ee32f8374804b015c15d817b029e11140e281bf045e06f400e80fd038210cc8ef802483cf079c10b447180ae11b611781bb0379119e1819032806711c4019445f8b2a17042dc444f8fce0c54852905a889716342f34017802e49a2045c017011501ce00b807283d7005c0f54449802e374a222c0171be5110e00b8db4887f005c599443b802e291a21cc01719c510ce00b8ce08853005c27c441b802e31d220cc01718cd104e00b8cd48813005c5884405802e32b20e7c017039d0ffe00b8aa487f3005c5aa43f7802e2cfa1fac01716950fce00b8c9a87e3005c64741d1802e07421f7c01715110fb600b8a9287d7005c50243e1802e2a421efc017171d0f4600b8b28878f005c5d943ad802e2e6a1cec01715e50e3600b8b1a870b005c5854381802e2fda1adc01719710d167ea80f50a1e135c0ba4337a556408a17ec0fb0d8e127a179cc3d0e96317216cc3c50b6e0f1a16ac50d221501de2ca85bf00ee16f2168c74b16390a861b984411f1d04b62c38729115222ac3b6876f025a12d212bc58f04ad0a4628385930bb10a2605881a50dfe06141a38137032a118c241835d0aa2194c0a1427f888e199c33a8f6883e307c405f42598b0e11642738373096d08be00b8b16844b15bc435422381b2015a0e4c3551ebd051e2b586ba81b30064040c0d901c602048ec83af08a2143c184814706b606ec1504147960a2a9c055c8f5159d020607180d9062e02040a3835b02fa0bfc48181bb166a2da43a5822281033af48c28081024a02aa0a3cadb163a2b3c332874b063a084c16c825915d21ffc75e83fb154e041e0bf82d481c703640718d011626314c0be81bb16c23af463d8c1d121e1ffc3a2810481c7036417f822505523af4083856d0e42051c0718c5f185632240e481050e7617241c88cf70296339a0e4cc2b042633440be87fd09fa1a34842868106e6378a071c17d1d7a07243a28589014e3af41548beb0cfe1e1c10980e3114e028c8308eef0782049463b809b08a202fa0e4c58905a20bfc5ed8c3304261d1433f87870da607b445582891d39051e17f8b1f15b6051c5744107844a3af406c82ff0522041c117817d04fe317c6858c2b191233dc10982b5047613f40e4427f81b2089475e822f020e09fc0e187550722029c63b8c87231e31e213fc5971d7a485c62e8c33189e24cc27f8c4711521dd43b685c3188108be17f8b1f15b62c745748741066d089606c822502fa0bfc481822f16762dac59a858904261d143c386d323de229c45780a320c220141e0841516ae1e8c2288ab0845f03640dd8225963e2a9c56787450d85088e11185ce820f1d542e440aba09a0ccc37f8185015503665e080d90033005c00c40d9970a0bf406c82f304fe3af42cb81071a16321c61487cd209a0ad439d80a321be161c34087fd0fc21fd41af8ce50eea333a083cebd030a041c37f8333230a41340928317010202ae1c680aa820f1d2c75e82d10eaa32242e482b5020e33da0e4c7d90f5d06b68a9913c81b3005c179871f0e8a1d540d680d9162633ec0dd8b610b9230741178cea81b3005c17981ad0e3e1d543a281c9044a34141968ebd072217241c0845301b10cb60dd8b68844b005c38f8755065a00642c482fd0e8a3af41c880a717d6236c63b41c9802e2c7458b81c907222b3c3308b0483930bf45678017154e2c5c2c4874511b62c140e48345045106b600b82f30e3e1d5456d8c5d18ae06ec59d839117b603763308c4681b33af417e80d9161a2ba40d68b1c81b305f42c48ebd044a44242a98385014e2fac63b8c791c62037422c80d9114d0e162c48ce5190e30a41c28cf4844b138c28983810ace0e745f58c7718e231e434280dd04490e7615a823b24a6305c663891b19ad0e066728c871852)))) (q (q (q (ReplayFast.packedGroup 6 0x31c415c80350666081c2cb818500aa081c025831d006a41340518ccf0e960c0c34090df0ffa1f3c8978ba8806b324401a8cd10e8a00e40388a7318e20ae466481ed059a499a038c2070096334433f868d00e100e60b4812f14e6081c01c856d02d204e40d88187192106c6906851c830f071457d4039992233443a282070eaa0e440c34035840e012c648831d065e48046b58035014606c46658587175a44bc3ea87d3104620043fa8cc507221cec75e8a7507f6071415d8afd0072310a0d8c745040e0cbc6b580a300960c742c686290bce2e8c0d881cb157506c69008ebd02aa330c01c8ba517562e9c515863516fd05a666882070096165c0d98319065e32440b481b1016202cc0ea90c9014619b42c688af23de2014167833f056604743e3846b14e507be2df864d0b71073e8fb82850a6e02ec88441cb840e3af40e28a7283331994186831b057240ca0c3c04b030e16340cc8c931916198c24641999982012c3308cce830f3254662866119a505a63a28cd082030aa42cb856f043a03c443882f480e3163437c8ebd192231c43a2866d114e22a4457876d100a041462091db05922bec0be8071028e07648138cc11992331c1e7855d250501c60be8c710b1a138c2878509198e332437784590ac21b6c2bd8fc70b6e3fe2027c2a91d7a1a34025804f197a1a041db80510a124214657893f0dde1a22028cebd18d2165c0a38c9d0d0e32bc8fb8285014614dc314873b0b75013e154868d00961a042208051009e143c2848cf71a024214150837308a216dc6f18ddf19ce3eb42ae869b00e1013e028804b0d020aa43468597028e339c3308d0b0ada16e40278d01210a0dcc1d58f9a80a3012c340831d05523af43468169028e040429b82850dde4214028416988821424377908500a211441cd8f8e80a31d14028410180961d1418e82a91d7a1a342cb81470b72013c377908500a30cec66e91df0561013e05d91f68097012c60b804f17f20144228810104b101465fc816900a230ac027807302f619b4455876f11521db42c6867d183a301422084ef06e60d7c21680a30a5a18947774169830e05a45fc4187809e29220b4c051030e05ec0cc8c1d180a1cec3a88169185105ee2cb854e82d3165c2c38569230a044482686ff030a13bc1b9844102f612ec25b86d708ae34542a880830de605a20bdc3030b2e15a482680a30666456c41f8843200e1dbc1bb842f181e0f34291845104f205ec38641a18cbe0de20ccc5970ad2258c2de41878096305a028c04b00a2305c82680b1030a165c900833300aa15a4245881308b614042ba873b086e114c22884990bea0f341ec84db0ba6414c6148acf180a303c1cb8353094901465fc804f0096014403985eb148501460288501182d0146900805117ca204c2ba81c515d101460288187183215d40e741878572014490092e10e8a07140c38ad516e9061e2ba8ace80a3204c40c81c51591012e0278a49009605a45fc404b97f2012c028819924021194027819f030e070c0d082b905762f4a0d0d2e103422fb456a8b6e8343068415b8bdd15aa2db20d0cc2d15aa2dea0c3c19f0ade165c37e8cc324de0c1c82d88bb030d06660278c21148a17ec3a2819915962ddc56a82b905762f9c01c8bd68333013c0e28a4480a3012c60e804f14922fe402581a108ca013c0e281ef0e962b3c0c285970666480402a904d01621fdc8c281390bea456c37f856f033e048c21282cb0332034c02081cb03e6454c32489630ba61814376805083df41340589185185207bc56741a1809e114c60e88150ad615bc0398169838a2b3a065c35504fd012e22c8bf9009e161c065868d00960f6c2ae83cf00e613a40b48c2b0df219f43a2866d114e1fc470685b71c8905a6065804b079e10f42ae868d0b0e11645fc81690df219f43368df90f1d05a661580cb8b0e2fe402791850222032c8ec81690cf2345436b81a100e640d441f900718520ddc60741a1a30a165c199915b209a129c232856b028e099c0c0416997f2032c8ec91850222413405185970666456c2c384a708ca013c0d08169048e15ac0a38267851204841318259959e071452442478146161c0398247077e303a123c1110dfe161c23288291056401c3b681c5206a1b5c68a82990106091c563837715a1091e2cb81850ade1f0c40c4169a3b24134051804f030205a20d0c25923e60d7a0b4cc0702d22ffa0c0c519028d05a61df907f06ed032e8c28111209a028c027843708a6114403984e901960f3c1ee83731809032e027845100e613a42298437230a044482680a30dfe129c2328597030a2ffc23f825907ba210c1e6876f038a0d7c56386790ade032c3818d148097161c22c84a717f2013c2cb804b08a611440398c1117fe13a433e866d08fe05a44548be30eda0cbc87984b680972fe40c0804b1ad5060616f832f0302068460883fd039f071456941a18cfa05a40e28be307fa2b020c0c32f05be1a342c38459094e013c0398a4d028e0ff433e87450cda12e427189f7115205f42b0876d0af6245a025c04f149202c46158bf90cfa05a40e28c0f07222fac5678755241a012a057c32f1ad6165c0d9920108a2051c144851880ab15b43a88633075d013e0278c2b009e1a3412382a91d7a165c02a856b08a20d0c1c88775237e1cec84286ef0cfa307422c82a117c2) (ReplayFast.packedGroup 6 0x12c13680dc84a7046c767422197b607ac2cb8221188e1dd400642219172198462e41ff838a22e20ecd18500ba41320cfc08505f106564858c768277114420884930d5103f62ea92fc81df15b404540eda4d61c8c66b40eb84a62f343338ce481b71bf412e40b38166133a068c62322bd02ce1788041201d026e1b392b303fd016e2d884c2804b13fc33f9046802f005c02383ad0cca0c341c0808b004a413425e835b0b1a01b2012c01707021a041d6808b0146016c20280250b0e12f407f835a80b7005c1c083ad0032011c0458549033e48041ce891f083100968c280b30162005c00c8025073a0c4405b8196804b005c2028587016607e40518381075a0d041f9804f0162028c00b83810d02011c1d686650ed6201c35f84370882227419183f110fe106435081950c820d7200bc0470e960764081831d002e070440381c5112a401401283ef220608841f64025803207640764017845e0064023801d0daa005c2af85630825005e00c80d10136011c3a58103063a005c01281990cc2106a012c30301162aec1ef80d1003a026c22483c70572213200bc0470e96006404580251576007407e84490cea005a012c05b0049026e06d83ea80b7011c3328103063a1d2c181808b08de19e402d870d11f2225202dc08b08de04ec00c80fd008e157c581838501de026c02d896306f1009601285530a3e011c33281030e960c0c00c878d01d601b41c64025808e199400c823f02060c743a583030049005e3ac8017067107660ec8019033e071411741d9808e0704332801903b2067c3a5830307d610ec2b3831d004b00948194267863a084c3de83fa83b3003428581d884b7096c1d483a70c3d097637f81c30051096e55083ab07323e2a114c745163d00d601a822884b314dc861424787b2102c68c4227838a2c12112c1bf044707145534207838a0b420f9cf2d1e720f9473141ed85aa1b620eacb4d03722bd20e7c3c90796019422f85d120e1072e1968b1c839310f444541ad8c260a520d3c67d1855063e33e86811821061e5898caf03762d8209cd0e1247604e20c0c2d103760e1a0b4c1b5106a0082076c08b0a921d7411f89230dde005c34680ed1ff1055645a868117f9051e11381a6827341541b49021102d04be06c88b8825b15ac1368fef0a82415a095c5391de904963408ace823b1a045fc40fb8a2607ba071d1db01b7007403940718ada0d42028c31104ea089482682f72309011e0458046809f022c2a440458db604b2006c0510d1a014401a8045011612f43ac800d0176005c2208fc8801b0144022808b0eb212f403880d1006a47dc027800d001203dc0719085002e3eb47618e7f031a0dcc204404f808a01440458759097a01c48fb82c9009e00d406d812b024a08040b6818f01c602fc22a8ee7002e0a7c7d6820b07363fa2071c08b017a026c22084492515036e022807123ee0b24027817301f61452038c04500310146022805080bf1104459404f808a013c028c08b1245013e01a80450116013c09791f7050a15243ac80170d1a02cc05884611fb6008c46183a31f0d013e01a8045011612f43ac804f04460d0c224867508aa11047e2404f808a022c3ac84bd006a0b240278179204e05dc06380f7025608040c7887101363de4773913f04b5013e022808b097a1d64164803508aa3e741008176808b017c2848035008a012c02882a90d1a013c842868100e21d14220866d11463ff2038c5090a1e340467b837305423e8422887970392339a02fc035008a012c028804f0d020aa40288071210a1a3475e805f20f218c406d405f8552014403890850b2e07bc346814700be3f447cd80bb017a449413a820f071e038c0bc805501f60a0202fc2a900a201c4842859703de1a3408e82a9210a02ec05e820f041635ac89283a304ea05e4174805f01c644fc13e411d87323e8206dcfa107323f4202fc3991ebd01567878f7704623a22028c051209a02c414182a90b2e1f3402a810f0ade16cc06c894f220d014682680b1230a04941d08ebd00be0a0c19982a90b2e11441c881470686026c146908901b2014408e841080a321d4771404585523af42cb8051066641348c2830900be02c409283a101b615ac228814701360a34844816d023a1044207804507aa48c208ed0e106ca18dc10840db80a2413405882830b2e036c287810f0b661f3206dc051061232ec03f8675006a11042fa83330b2e1f340d6896307323ed2028c07101b60aa475e804b006a1a04346804f210a014428786ef01063f9c7d58797071e3e1206dcebd009600d42b58451237e1a0434686ef0882036a087d185024a413419986ff030a043c12e8d14821f061480086b30581036e7e38083927e036c65940718a12073a028c04b0d023af41db803500a232f202ac597093d00d601a8c90807346143a883af082e133402a4035806a081c01c807106124764228807280e300e4103804b063a00d482680a30b2e0ccc8ad9185010601c4087856f01d640ec08e90df0ffa1f3c09c81250202048c4524139901628aa087c20700e200d4025904d0146333c18e8afb0d7e2ea2041c039040e3af49008073030205540e589fe8073081c01a814f007248040c381550a32258c40c40718e96333a02ad04d06661bfc2cb81850ada043c8ec8751075e1eec2288d190a32020c32882ec8073)) (q (ReplayFast.packedGroup 6 0x1a340aa800d002e165c0f7804b26063bbc0518233069a10ca0a9c0770eaa1cec028868d02aa003400b859703de012c0d482e905be0cbc0ce820b02a64c0c77787c70483028c11941538336017c2128153027106a603b868d02aa003400b859703de012c6b581b301464c0c0cd8165046506760ce80a303521f1c119ca29089629c20cec32f05be0ba400b8eef017e4c0c0cd842525a609ec363924b2195066e79d83391e6903365ce8c9d011a10f47394077802e01dc0bd91d919764614088833300a22bd40be8597019a01fc0cd873b193a16fc39a8885194e138c36b819d195d066e0288af5009648ac44e87c9173a0f0464e40cd802e05ec0288af51976159c37b904d01460ccc37f817d0096165c2b5826d05221dd405787d70e760f345ce8807112a03342448cae819b247c6324077802e476465d805115ea117482680b10666012c00680cd0fee01dc39d819b0d020582080c5d306c20f62066c0170bea165c19981010c86096c00691d91976014457a845d209a02c48c286ff030a08cc06685d50ba61b841234233802e165c199800d230a014457a826d06c61cec28c84cd0e7219e40b0819b8cca2e720b0c567069a402a066c0170bea096c007904d016247648c2833303b21bfc2cb81850cea01fc03982d506ce0dd40a4856909020b0c0668317056d003e020800e8203005c2fa91d91976255c199805115ea165c02f86410d3e18dc20885d300fe346439d830e80a3005c2cb856f01e62064080805106661b448c28957033603a433b88b9114a05040b088150996085e266805f0e72121c31b4161a30a005c0ec81a50242017c057820f0cea01fc10b80728203005c0798819089a15bc3aa90ef241a416c16b8cc3062a040403d80951dde01cc0b080c701061bbc90281f902f600f416c820f0d1a05541f041f98a32234424a805f14a20a520e9cabb0cce11d203fc07f197500be17f831d067e1ffc83087fd0f9e084c3cf887703a602240178233017d00be332831b082a200443f927505fe1ffc803870920c2119c29285230ffa1bdc0ee81d704261e7c01787910c0209040f187b10e1e19ec32741a5834a0dfc0fc4145869a051211fc6b3242108be57781ff15d9070601a83231cd506f67b7832d1f2504566b79052804f009c08641038c3a448a07dc4530a261512079c0170ade165c05e80bb05e9022e00b859701f6003203cc2510229015e96e80be809f3ee41a08f8e808f165484a4019953a2aa41e98a9e802f0064023801701e608fc238401780ae0d5400b8073037e06f2023c103008e005c1fa40478206011c1aa804f003201e400b83f907a20fdc89682b9113a01cc21f87c90782250c41283fe80f3040c02380790abe0d5402780470116005c222844308cd040e00c804f00f20d540e0810300ae022c11788f5087108be17f808b0892157c0dd835b037e02240398e87045d077e0ef870c86b7249c386435580ae0d5400b846c86ab007400c407980f2006436a801708e10c3e1a6847885db0c3c27940ab85da329a01cd1d90ea216541368453021e00e40558aa706b60d7a055c3550b2a043c3a8826d01550d96284808086bf2fe40558b3486b716548ec845300721d44136835b169a2e741aec8f519390d6e2ca91d908a600e43a8826d086e02ac5958b570aca0f3c04686670d6100e63a887cd007102ae0dd8abb01562c12087c751069e101c0874355973a1d442ca826d193a23d45fc40dd8a72037214bcf251dc20a5c7fd4353871210a2000c389000100d61d1803486a30e9401a434d888200d21a1c39f00690d061cd803486770e6401a4339872a00d2196c38f00690c9e1c5803486470eac01a4309875200d209cc3130271062e1908ad481af062c06b42cf877a0b3a17ec5630c89065e18881968203039408040d18ae60bf2029c05301a10c1e97083b681df03bc47d407180e2022a025c04b002d0c0e07792d48013002425142f78c12256a179c4350a5210c2128d17904a10bc68b4845b11a50bb627a8034803f419400f871485cf114c12c80c3228203c41b786f485ab096c02f85070a020d9a167c0730a1e1e5a166c68f213d0b060b28f30856f24242a842b1a10a08040bb923c855305e42578072854300d426d905309490a7e01a8649229e129205ac68d02aa020c7ec401b8036005405a421984320f2c01a4289969a1d145b54285888e00d213fc3e71f1109e60af8eb4835b3a040d6836a84cf0dcc01a425b8792096c01a425d83e6397c1f18e6080bf0f1402f80348443129401a41ff86aa00d20ebc66504cd067622c83cf0b0e0672087c751229617a4306834d066215b42ca867306b243ec0eb8733098248d2074d04d0162165c141856f01d20d0c08741eb8e7609b20ccd0850026005437140dd8a8216ea065cc5d189e157c0f588b901ba213c0cc8a5503fe311c3318377113a208411080cb03762b6a110c43708a624b462040cb970a15bc6238c4f2266144c620860f019507fe0f5819914aa22e406e884f02fe3174627855f0ad611448df80d9013a0ff413191330eca060c04f82e7170a144c22c858b025a19943f985ad079a09a20ccc8b901ba06fc42740dd85e622e462e8c4f0abe07ac1108a5503fe15bc12e8c47170a066461980af01b909760f588b918ba198402541ff94aa07fc56d40dd8eaa31740f585971172) (ReplayFast.packedGroup 6 0x17440f4400b80e61d5437f867502ca005c284817702660aa40bd800b032f1ee40b390f50127024c7ba83231ef5024e1a880351f9d002e33a807302ca001400b850902ee0aa406181290b2600342298259025617c426d81850432082c00087790eee423c3478197049e0434049800b03e1065e0cb909f1dca251478941979e5a25147744185a2160ec4108417b8552445c26c816708a622f41e186470082117a0b3c7b90241030e0948133002e14242c9856f018603d409e80f1043a09d47828453017619d41b4883b05be1d540e6854707261ce426c812082cb005c2848177025204cc0b2813d01d5059600b850902ee044400680a502bf054c0abc15717e201e45ca41578cce095c5b8415384e62c92052c14316ae199c052808a829f2cf43338b2282934b0c19f8f4310020c8c7a641459582095c57041438376022a0a0c00d00a104de0cf8550824304247ba833b1eb9042601a832d1f3103ce1a18f2c81d317742e88359003d035e7bf83431f8102864069085053a453c00980bf0bba176c0508183033102e61b487b9017102c62fe86031ed101ae0d581e30f6e0abc03540af9c023b4c7c88dff1e2e00b47b640ab86860ce47b0405180fe014422240a5965606ec5ce408b960a01de3338aba80ab237c26984d9054101460dd81d2809705dc1548219018e2302017c7bf08ee1bc40db400f9e7e0ce479b400d802e015403b9185001e003482680b1014647644ab8051009600bc04580a5038a2a52052c31d0e961afa045c1c5146900be8ec81d9063a022c0178a3515762f340cb86eb170a185c5de408b8e761134168402fa09a028c8ec81d9005e1bac2fa904d0146476419981d90b2e00bc40c8197114a14640a08216805f051458e400f802e01dc82680a300aa476402580510b2e05ec052808b001e15ac13680af0e7602ac0e28abb15d22c7415c802e81572a545038a35063a1afa007c01700a201dc052808b00e6089c00b805100ee0154052808b00e64764103800e8117413405882830fda144c04080f7220d003e02880a52586015400b807723b2003c33c81c503922c72007c14f00aa005c03b904d0162461419986ff0b2e345436f90b1001e083c151825b0a0e16cc3eb923507b1003e00b859700ee076468a82d300aa05ec8ec89570116003c88582a9077a0842045c6750115029602a801700ee05ec82680b123b2255c8c281d90ade113440c819701d2229440a873b09c6050406981a50242017c057820f00e619d403d808b82ca07cc13f825c80f7337466b8ce5014a311a03bc04b00a2035c03d8077063a10f404580ab05f64b0c1fe8bb4815719b445788050e8a0cfc0e282bb15762e1400e8bb481171d140b2818a80ef005c2cb805500f6014406b874500ee1a34045804b063a01cc136875519864b0c336858d069a22ac45786830fa6201419f8a350bca01b4051865f0d3a44948088109052a0bac38d86ef084a1b0432e81431fcd01ee03b805101ae1d1434680551f92022c02580170b2e07bc3aa807b00e6330c96180ab0d06239c213865f02121c6c48b40ab80aa37e40288745009602ac25587450cda163445587d314be28d410980ff04560db2055c07300aa014402580170b2e4804197878d0a32239c6b581b3084e02dc09b81a080f701dc02880d70e8a1a3402a8fc90eaa005c2cb81ef0116012c0e2807b1576062c22582b901462324574407b802e16cc02a80ab21de483482d8cc3062a031c03d81b102ca48140fc8f3b02f6083c01e82d881af01dc34680d7002e070c3aa83910cea02447f640d7979e005c0458a9700a2035c19782ab01e5035e02882ff002e01542cb856d0b7a1cec0458a970096322415c90df100221fc47680d701e7071458f40d79986339a045c055011502ae00b8eef0d2e02dc29540778d02012a02ac04b0d02005c2288453001a258c0798051009601cc0e28abb258610dc114816521be200443f87ef1609014600b859700a22bd403b845308a202ec4b1800d0d1a0554777912520220cbc02a82010292005c04186ef033a3eac0d6805b865a3e1202ac0170b2e01dc05d9011065e0c64177845108a6003403991251dde258c0aa868d017a10dc0288af5009606140ce856d00b61cec2db80d70cbe0a540a986c524720d9c05580551eee080c8b5832d0581054e165842502ce3d0a02ac0ab013639dc02a83e91939016e2b690650e32122c2dd8359112208f402d40d78d4621ec43e90050f9e41841d9821306160f0411a8ca10526318a03bc07700a22bd402580170b2e1a340aa81ef02a605ec341851303521cec3aa80d702ae0cbc0848d6b02be09020abc15714d904262cb832f1ad606cc09b848281af005c2cb807703de1a340aa81a90b661d540a985130d0605ec0288af500e6055c1978d6b036602c40af8233048e0c4c08480d704f21a740b28eb9041e3aaa123c6fd0b2e061414a80cf0a8e0f6423e840082bf005c1978d6b0dfa1c4c123877f1a22042406b81651d55055e04186ef02ae057c76f8ec1247a0482123c0170b2e0614197878d1ad60ee40d9423382ca055c0af8f491dae3aec91e8109058604820d4c0170b2e0e442de856d038619d403f8fec82a701dc0aa805115ea005c2cb8153072216f42b6819d88ba32ec0e1807f02c1054e03b868d02aa054c107819d069a013a0cec73b00ee))) (q (q (ReplayFast.packedGroup 6 0x63c0aa80d525860cfc0bf87fd200a0d0403d80771afa01aa03dce8f1cb23a0c02881bb00d22aec10f8e9480ef063c030c23100c101ae0dd81a300c2045c0a2822d09f901a62018711057d014e034832300a501860dd808b00c1014e1a88f771d1239a40298f0e80d300d47498e751fa2014c78d4061a2022b4a01ac1c1006a3df47888e8b00a7014c87b804880bb119c0dd8b1c80af005c013800b00e619d406d820f05920c5c0a080070126004c02880570266420c2e8823901660d9a02bc59302ea137c4ad87b911be122c24b8265010a0402028c45b09a21ee40ba401380260d041918f98804f002c03982c901b200345a68015993a2fe447a8b9c80273f3c19d8f9e801f421414e80568017005c039800d0016003c229851302f205dc01380c70a360f0c12d814d0c120ed4009805d05ce1cda007c00b00e6005c006800f0b96009c00a80e300a24a640bd914e80b735bc08a861480ab19dc33a807f1172035a028c51b01e205ca013c00d02ee0aa40328060802b005c028805500b6036433a850f0b96003494c9085040220d48a7816904224034009801502e6176c19a81c303b6009c0038e210d26391a02dc675002e01fc73e81690106001202ac0170a1e036c2db85ad0b660282028c0170a1e036c2b680290b6e00b62d680a0805303a48a7400f801601cc00b800d0052143c05c802d00a215b400780e900aa004402f80218c0e1922008c56d01b616ac00882df05ca18cc377868d0106055402d8faa802315b40749065202a46dc44886c102b61bc400886550042091419a808302aa390417c4055802e15b406d850f001a0364189807120ce03bc3609023236e004432a923500be008405e85ab066a091417c8069046e01540dd816d01aa350c0c68d1c80d3395419e8da480ab08dc0dd8b6101aa35842598de0801f005c2b6800d0a1e02e406d85b70b5a1d4402f83350dde29440078007000a020c06c831306061b0481185db00aa05cc07380c904ee118c09b81da80ab0034034400f802e1d442db873b001a143c05c800f01b2005c006850f0172017c52883030d720154069817300d31d8c04780be801f1bbc39d8153010605fc0de800f050a2fc464c8b9518c62bb4650869504aa0a6c185822a80ab005c28784e3001a015403b81bb16ba07fc23d8099106501560a18b5680a300b40068073002e002c014850f017201a402f820b022a01542d6805100be0cdc3aa820b0cea01ec39c92d3025e01aa03dc05f090e435202ac05f0cea005c287805503861654124873305d20b7c315902304fa0d94097807f00d702ac7e040698cea00b40068073002e002c014850f017202f405d85b700aa05040c08c9d00d239c47ae822f03fe02345cb4069865a0d047468e6d1e5a3dec0248205022a1ddc78982cd0009015633a800d00a9018e33a800d0386015602880379f520cb47c1402d802e002c01481830ade038c01680bd0b5616dc82d827505be18cc0e1868d0cea02ec06f8e9f1fda10ac7d4402d802e038c2b7800d00e6002c014850f0172138c02f820b040a045452880370b2a47642de83370e760154069816d005a0a1403d402d80064b9c05780b1109e01ac0bf825f1d92365c7978f29005a3c3202ac0170ade16542de873b00be476419b8a51001a3ffc16f87390cf2015400181bd01c2065403f807511c20ad479e405580be294432080ab109e22e4142817f063e2ed402a80750cca09c466c4055850a03cc350887d19ca032c92f8c0e806f01cc00b80290016003428780b900be045410280e3006e43bc3aa905103860d34436403780e6005c014800d0016143c05c805f14a2045410280e302da039401b905100aa02dc034821c80ab005c3aa868d0386038c00580551fda3ea420e8fc480ab070c3aa819500fe024403a8297056a029c3b2888f19c900de09e82d700d100a60058073002e00340bb82a9018e053400980550b7e07c439d92dd032600a40c180e301ea15142ca8335006e09ac03e844e806f005c2a2834b0b2a19d40b3819500fe024403a82b5014e00dc0cd40558186005c03981770016003415480c7029a018c082811d204e0a0402a816720ce014208ec017253602042568595069600fa082c0c3017a01cc00b82a90016038c07a905b069e19d40e180df02cd030e00b807300161cec06183af01d619d400b80bd086e0aa40b390271faa23940408cbb023a05844458aec818701cc00580c281bf1a3418380bd001a024403f844500ea1be489c817f032a0ad40538105047600dc3a387fd0f22086c73240c3802e1a340068335060e1cec01485b50b5e02f421b81770552031c0a6806300261bbc3aa905b007e036481382810626015438e816701be03240a182b701aa053c0a48e41051e362202ac35914a20a7c3088210807f1bbc0aa8083016a0cec7d5400b80e6005c00685930a1205dc154813302ca030c005856d075e46fc782833508a6057401f86af11be256c02a403f825204cc3dc805509b6059c2a5835905ba294483c8211007e4a34013883b042a079a0aec6dd21ea420c10885d106b200fc903830303d1002e0398165002e14240bb82a90cea002c24585bf08a6065a005c07302ca19d400380170a1205dc15480c30266164c3aa86ff001615a4813854f02ba03e422d8551062e17c4042826504de0bc4841817b8422) (ReplayFast.packedGroup 6 0x22e40a8804b021a3f0473d82050416010478f8f031efe013403340298a1204d2010c0170016165403980d901f6005c001800b00e603641a2856f03060cc42ca86ff058e008410286370496174c014803702e60a9c07282e108c609d42a8809507b100de0b684d7114900a6010801700e6000c06c834500161d4433a82c7203a0aa444980eb02cd008600b8073000603641a2860f0042407484282208043005c039800301b20d14307856f0016165437f85b70142017a005c07300060b1c00b800b0052144c287850906ca183c01080370b6e1d5402f803b0b96084201bc021002e01cc001802900160d9428785130c1e07ec33a81c3006e00f41a88f82807b01cc001800b002e00a4287802106ca07ec33a81c3006e1a34289860f012200f41a88f86806f1a347f48fe5007a0242010c01700e6000c014800b06ca143c289860f0a120b1c0068641040a2944010875503861a3494c8037088a024401e8fad090a0c9c7c3403d8cfe069a014c00b058e005c80e894b026a0aa406c856f027a048c078827500460b8c89980bb010e1d5406e400b858e005c006800b203a252c8158135022200a422985bf0e7600f48fd81550086057c0288641009e1a82028c1c7259d013e49c887a807b005c22985bf05521d5409e88c123f500a6163800b055204d48158029007a1ee41008220807b40ac08882c7055204d400680f904020884740815f002500a6005902b02220b1c1548135203a003417b88930d1a05540148b4d14a2055c084402d80fe059a014cf7706763d7a013c893001a2d34528815702cd0086013862d23fa0082013c649204603f4010c29505c23972008c0e90041002e00680170a122d340058c3d195e2e7464e8cbd17f2162c333830500d9002e00b850f0e76070c0fd8c3d194e2e7464e8bf902962bd2001c01700e6002c00185130a1e1424013803d00a2083c01480170ada00348ec8751027e0042014c0170ada1bbc041802906ce4acc31d8473209600142db802d1f463f9c20e8fba805b1a74349804e8053005c2b6800d005a16dc008c029002100b600b856d0dfa017c016802880a3005c284850f02de144c00680d906ae005c2b6831301364b0c159800d007201445b5810b1681014637781bb160a2c34574823703fe094a01ec02700e6002c001803d00a2198c03f800d0395014667280730006002c013820d007b005c284850f02de00f4028800d059219d409786771db2061c08d8c6880a30acc0dd8b1d161a0c7c2af82d108cd00f6159800d00562a9c0068b69001a2cac5a0831b0b9d00ae0068b4c804f01cc005800302e2005c2878513001a038c45290ef017a19dc1078675004e00ac4278fc1006b0c247f0402b804e000c03980170a261424005817121de038c45280bd0a1e183c107805f005601542b78fff05f60224159831f067e1ffc803811f01da30a40ee8bcc804f000c03980170a261424005817121de038c45280bd0a1e183c107805f00560dc402a856f1ffe0bec27182b3001a0654222802700e900ae00b873b02d2070a013c31b067e1ff43ff883d200e00ac2c5811b096e03b422c8cf48007002c159801700e6003400180e3004e10dc22980bd0176229482d82751faa05ac3dc867505f6083c10180930442065403f844506e20c6c01e834f0e760cfc3fe87e100a219e43498035070501462c782f3085a02b41e78c0e809320d473e8738807b065403a856f03861d5404887011e0a00ae66e86670e8d009e039800b0006005c2b785b90b2a16fc10782190eaa448401e400380160acc00b8073001a009c2c9804908a618f42a791bf0e76154c2b686750282014c001820f059219dc7f0884f063e0172001c00d00160acc00b80270092114c039863d0e7646fc2a9856d0282014c961802b00a219d42c9854f0c8248dc10c825b22160df483c800280571ff444a833f0e1a0b6a001c0030d3238947148f011e3a00042fb802b0c42015a001cfbf1be237d497380031e2a186c00085f700af01343bc8777211e1a3c43081e307760b148c8405380e6002c0138049002e114c8df856d028219d431e85530e76164c2a784a7056632ec02b80610c82186c34c92370432096c7da910b06fa4b9c00190790bee3c54029800080c30bb4386889d10fe1a9c030843d15d90186386889d10fe1a9c44f8771104222543d2800d00c20644069817502220bf45a28c630842108c19240618112033202bc017004e01cc0248453237e154c2b6814119760bb431e873b0e1a227443f86a100e6002c01380170092114c8df856d028219d40288fd3197618f439d85930a9e129c1598641246e086412d910b06fa3c0483c85f700563c74000862100a701343bc87770ef61df4847868f0f5a21240f1919103a21ed41a94051802e114c8df856d00a218f429e853b04b2164c39881fd0e5604a426d837b05321a2c164824d0cb2257a028c01708a61a0a024c017004e002c1598073001a015c2b683af237e3c1421b80bd01761cec107820904060b24183868d00a601dc024818f02aa0354961833f0ffa200443f80511d0a396c0dd8abb043e1a9a028c061200a05fc961818f1b0201aa024c0731cf23bfc74c8fd100920cec3bc8fa1211e01440f080691fbd01de039832300ee3bf474b8e77068201247cd877900a2423c03481e11fa501de183873b00e6)) (q (ReplayFast.packedGroup 6 0x265ce830522ce2fe2002c1b90001000e0df8001801a002c0088289001e0044001800d002e0014004850f00162d7428980010ad611448df84e316d62d345958b61154e1be4190867d1f86062c1b2858904ce11641a6817d0ac2229c15980451d8e1fc45a0865f079a090c09c840c801f002c0068b69001a001400b80090a26002c00180110386003c5534011800600340058aa70012005c000856b08a216542de873b23b20034002800b0a262da4007c34d165622043408b348007002c00b80050012144c06d850f000215ac22891bf001a060c0718cc307fa098c04e8011109e19dc3aa82df02e202fc2d6804904d2000c1eb864321c248b4108400b802e0014004851301b6143c000856b08a246fc006800f0b5a002c0c180e3013e330c1fe8263013a1d5417082df02e205b413480bf07ae48b4153805b005e1ce435b92f28017003c39d801700021144005801323b206ec55d8b1f0d862b3a009c00b001e1cec0dd8017000a0024289834d0a1e2aec5868b1d0abe04943ab400b95ea005c00280090a26003c39d80010ad611448df8bf9065202b400591d919761afc5ce400b8d020d34346800a8023114404f809d0259003e0078017000215ac22880090b7a16540028513069600440e18cc3037608a2008c34d1f921a040d3400f802e00042b58451001216f42ca80050a2646fc1a58155069a002e6578bf904ce02b47c7829d1d2100265368a490012002c0088a948013005c000845100120004661800f0017002c000853f198617fa008c00b0bfe28d4005801701c6295408381d6801f002c0dd800e8013476454b4005802e00140048000801f016455d400b801a287a002c00b001a001450f400b800a29b42ff8005802e000400280e3002e114484a8019012e02dc02385bf04b20044007856b237e0d2c88382c90016253c0bb901d02221bbc00981bb02aa020c7508fc7083e3eaa00cc017008e11442df82590022003c84a857d017e028c16481770222051c3d488ad0222005c22885bf0e76011c47581bb00272aec03c8ace802303443aa400f802e42542be804708a2003400780bf014603542df873b0d222cd2007c017001e022404b802b0ad611448df80470b7e1cec9618641001a441c16480d501a6253c0bb8131022200443b08aa3114e1e74009401196ba1164961801100262aec54e8a9f1552006401286db083e0a2a008c0990f35003e04b801708a2096c005d107059242644a74005802e00042b58451237e002c06c80048017005c004c4510b7e011c6618754800b005c000804702aa42541a5800b0ad611448df8009001a003c0bb81752056083c31f80830dde0d247f38fc7021a1a7400d80051aba02a2007c0170002011c0aa9095069615ac228812b001646fc0049289001a003c1a4825b108e0194858821120e20b1c0b591fd029a020c05a80c11e123b040198ff4801f04ac12c85bf0ad6083c899817906560792005c01708a2011c84a856b237e046406c800b0c824a64107834b02ee04440078261007d003e00b804702aa11442df873b212a15f40068491017e197c051800f028e48cc3d3400f965e2c9407f8b508017005c2b58451237e046406c804704b608040bb88351cfa0b1c0aa8083069a3f1a003cb9d0cce3272001c0ab1f220cb47b640018006005c03982c70052001c07182430002144c28782810016003c02f820504162944008801f0eaa0c4c181827b0b9a05b4156401f802e419c03140118a26165495c8331035e18da007c00b058e005c2878513050202f405d85ab0b6e16c400f800f040a004495c8062803f005c2d885b70b5602f400582c70a1e144c1408029026205b4093801f25760624011401f81b6005c00f806320ce01c407480ef0ca6033a007c2c70502005c014817301ce003c0fb81f5129e062400f806320ce03bc3298655010d007e40483470a6644ac018400f84224ae4903807100c5002e00b851300520b1c2e5800f0f3206d415640018006001c121801701c6093c0398029058e4074883902b204e03dc0058453003e15b433a8141004247ec03982c7050e0dbc1d881850bde0a9400280010efa0abc3f58873057a040c7a340218786235412d400b802e00a4815910704020b1c813800b0f72088452881668017002c00680a4802706440dd856116b9002e00b902b02220b1c8139107203a090c01480130a6a002c00fc017204e441c229913323f60c4c88581628027005c883901d01ee0b1c813902b0052044400b800b08a607bc8fd88bf039d002e3dc82b1004e0882003c01700e6000c01482c70016165400384ad1012004c80e82a9075e0d3c2df906d0cea0204229802c8027000c00b800b0b2a001c404853300e612b401482c7002603640c1856f006e05cc01880e5047d004e00b80730a26002c00180070a661b942ca8809095a0cc401482c7002616c40b480312392121c200801f06ce18dc03f88b91fc23d2c7bf80c51f49004e00b80730a26000c00580070a66165425682c723b2015401d82cf03da05cc1528210800f005c001800b00e600a43a88675004201fc00385130a1e16dc33b88b900aa3f041678034800f005c005875100e6000c014802100fe19d419885950dfe0b1c80e894b0552001c024801305ee048201dc017051a1ee402a4007802e0aa433a807f000e114c2a785450cee) (q (ReplayFast.packedGroup 4 0x5c0018caf0b2623d432b81eb193900065ce800d169a000c657801700021cec3a88cbb061a19940038501194e157c0ef4007802e000c6578593173a00345a6909506b900065ce800d169a000c65780010e0e31a40898078800b00040df8005001a0a240044005800a00040068017037e071401c8b2b154e2da43a58665166a07740eb800680130014000800d037e2cac0c58b6a800b000400282bb001a00240df8b3a8013000400282b9001a005c00481bf038a2cd45958b4116ae2a9c8ef866106222dac2908b6880130014000800d003a0892002c001001a2d345ce8bf902b201e2001c00d00062d340008223000a00340018b4d1656005c661810f16ae477c5b54005801a000c5958b4d0002005c5b4874b0cca00145ab8563038a2a9c4818b3508ce250c15d8007811225d459d4005801a000c5b4800d16562d343a58001000a2a9c00e8b3b0576075c59a4005801a2d340e2800080070004006800303aa005c00384510ad6000c5ce80051976199400084a7003a02741319133187a1e0c653813b0926143423b840f229e0f54037805e800f000c00a40058006162c0bf8017000a2bd4661905b021e32740038089197a1be40048ca708b215748f3881b08d10026001800515ea416c0448cc3000e327436a8c3d00121f143f0830117f1) (ReplayFast.packedGroup 0 0x145fc8001197a2e74109800d169a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31680 : (runProg 6 (evenMask 217) (s31680,get4 s31680 0) p31680).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1.H2 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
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
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6131 := (m.poolC false [6, 33] [60] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6229 := (m.poolC false [9, 63] [12] 0 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6231 := (m.poolC false [9, 63] [60] 0 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6393 := (m.poolC false [17, 58] [12] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6423 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6427 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6503 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [12] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [12] 0 0 (by decide))
  have Z6561 := (m.poolC false [33, 58] [12] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6585 := (m.poolC false [34, 54] [12] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 54] [60] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6609 := (m.poolC false [39, 53] [12] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6611 := (m.poolC false [39, 53] [60] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6613 := (m.poolC false [39, 54] [12] 0 0 (by decide))
  have Z6615 := (m.poolC false [39, 54] [60] 0 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 57] [12] 0 0 (by decide))
  have Z6619 := (m.poolC false [39, 57] [60] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6637 := (m.poolC false [43, 54] [12] 0 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [53, 54] [12] 0 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6675 := (m.poolC false [53, 54] [60] 0 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6685 := (m.poolC false [53, 63] [12] 0 0 (by decide))
  have Z6687 := (m.poolC false [53, 63] [60] 0 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6697 := (m.poolC false [54, 63] [12] 0 0 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6699 := (m.poolC false [54, 63] [60] 0 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6709 := (m.poolC false [58, 63] [12] 0 0 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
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
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h4 h16 h39 h56 h60 h68 h72 h80 h84 h87 h88 h96 h103 h120 h124
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u20 := (R u84 Z989 84)
  have u24 := (R u88 Z1201 88)
  have u86 := (R u88 (R u84 (R u72 Z1239 72) 84) 88)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s31680 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3617,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u84 Z1019 84),Z4912,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1961,(R Z5544 u87 87),Z1961,Z1961⟩,⟨(R u49 Z2531 49),Z6619,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3830,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1357,Z5036,Z1357,Z1357⟩,⟨Z2164,(R (R Z5699 u60 60) u124 124),Z2164,Z2164⟩,⟨(R u56 (R u39 Z2797 39) 56),Z7087,(R u56 (R u39 Z2797 39) 56),(R u56 (R u39 Z2797 39) 56)⟩⟩,⟨⟨Z504,(R (R Z4179 u60 60) u124 124),Z504,Z504⟩,⟨(R u29 Z1503 29),Z5159,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2269,(R (R Z5861 u60 60) u124 124),Z2269,Z2269⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7557,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R Z4527 u96 96),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R Z1813 u103 103),(R Z5434 u86 86),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u45 (R u39 Z2384 39) 45),Z6427,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨Z3359,Z7761,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3675,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1116 u24 24),Z4935,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u39 Z1985 39),(R Z5576 u87 87),(R u39 Z1985 39),(R u39 Z1985 39)⟩,⟨(R u49 Z2579 49),Z6670,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z298 u86 86),Z3879,(R Z298 u86 86),(R Z298 u86 86)⟩,⟨Z1395,(R Z5062 u96 96),Z1395,Z1395⟩,⟨Z2186,(R Z5724 u96 96),Z2186,Z2186⟩,⟨(R u56 (R Z2862 u24 24) 56),Z7168,(R u56 (R Z2862 u24 24) 56),(R u56 (R Z2862 u24 24) 56)⟩⟩,⟨⟨Z536,Z4235,Z536,Z536⟩,⟨(R u29 Z1557 29),Z5192,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2298 45),Z6100,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3232,Z7625,Z3232,Z3232⟩⟩,⟨⟨Z724,(R (R Z4579 u60 60) u124 124),Z724,Z724⟩,⟨Z1832,(R (R Z5463 u86 86) u96 96),Z1832,Z1832⟩,⟨(R u16 Z2442 16),Z6520,(R u16 Z2442 16),(R u16 Z2442 16)⟩,⟨Z3456,Z7783,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3719,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u29 Z1267 29),(R Z4970 u87 87),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u56 (R u39 Z2036 39) 56),(R (R Z5614 u60 60) u124 124),(R u56 (R u39 Z2036 39) 56),(R u56 (R u39 Z2036 39) 56)⟩,⟨Z2628,Z6694,Z2628,Z2628⟩⟩,⟨⟨Z406,Z4074,Z406,Z406⟩,⟨(R (R Z1439 u20 20) u60 60),(R Z5103 u87 87),(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨Z2218,(R (R Z5758 u60 60) u124 124),Z2218,Z2218⟩,⟨Z2979,Z7288,Z2979,Z2979⟩⟩,⟨⟨Z558,(R Z4351 u86 86),Z558,Z558⟩,⟨Z1659,(R (R Z5255 u60 60) u124 124),Z1659,Z1659⟩,⟨(R u109 Z2319 109),Z6216,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3268,Z7711,Z3268,Z3268⟩⟩,⟨⟨(R u16 Z784 16),Z4655,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1865,(R (R (R Z5496 u60 60) u86 86) u124 124),Z1865,Z1865⟩,⟨(R Z2487 u80 80),Z6550,(R Z2487 u80 80),(R Z2487 u80 80)⟩,⟨Z3505,Z7809,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3762,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1323,Z5000,Z1323,Z1323⟩,⟨(R u109 Z2122 109),Z5652,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2743,Z6984,Z2743,Z2743⟩⟩,⟨⟨Z483,Z4119,Z483,Z483⟩,⟨(R u93 Z1485 93),Z5129,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2241,(R (R Z5808 u60 60) u124 124),Z2241,Z2241⟩,⟨(R Z3023 u60 60),Z7396,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u4 Z579 4),Z4451,(R u4 Z579 4),(R u4 Z579 4)⟩,⟨Z1755,(R (R Z5300 u60 60) u124 124),Z1755,Z1755⟩,⟨(R u45 Z2336 45),Z6278,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3318,Z7738,Z3318,Z3318⟩⟩,⟨⟨(R Z906 u20 20),Z4706,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1935,(R Z5522 u87 87),Z1935,Z1935⟩,⟨(R u113 Z2514 113),Z6586,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3570,Z7834,Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3632,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u88 (R u84 Z1026 84) 88),Z4919,(R u88 (R u84 Z1026 84) 88),(R u88 (R u84 Z1026 84) 88)⟩,⟨Z1967,(R Z5550 u87 87),Z1967,Z1967⟩,⟨(R u113 Z2551 113),Z6634,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z247,Z3854,Z247,Z247⟩,⟨Z1362,Z5042,Z1362,Z1362⟩,⟨Z2172,(R (R Z5706 u60 60) u124 124),Z2172,Z2172⟩,⟨(R (R Z2835 u87 87) u120 120),Z7130,(R (R Z2835 u87 87) u120 120),(R (R Z2835 u87 87) u120 120)⟩⟩,⟨⟨Z508,(R Z4194 u86 86),Z508,Z508⟩,⟨(R u29 Z1507 29),Z5172,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2275,Z5868,Z2275,Z2275⟩,⟨Z3180,Z7562,Z3180,Z3180⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4534 u96 96),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1818,(R Z5442 u86 86),Z1818,Z1818⟩,⟨(R u45 Z2394 45),Z6434,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3386,Z7769,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3682,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z1121 u24 24),(R (R Z4955 u86 86) u96 96),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u39 Z1995 39),(R (R (R Z5584 u60 60) u87 87) u124 124),(R u39 Z1995 39),(R u39 Z1995 39)⟩,⟨(R u49 Z2591 49),Z6675,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u39 Z316 39),Z3883,(R u39 Z316 39),(R u39 Z316 39)⟩,⟨Z1408,Z5072,Z1408,Z1408⟩,⟨Z2191,(R Z5736 u96 96),Z2191,Z2191⟩,⟨Z2893,Z7243,Z2893,Z2893⟩⟩,⟨⟨Z542,(R (R Z4244 u60 60) u124 124),Z542,Z542⟩,⟨(R u29 Z1567 29),(R Z5217 u86 86),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2303 45),Z6148,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3237,Z7689,Z3237,Z3237⟩⟩,⟨⟨Z767,Z4587,Z767,Z767⟩,⟨(R u4 Z1837 4),(R (R (R Z5470 u60 60) u86 86) u124 124),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2456,Z6532,Z2456,Z2456⟩,⟨Z3465,Z7790,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3729,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u93 Z1292 93),(R (R (R Z4976 u60 60) u87 87) u124 124),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u56 Z2044 56),Z5623,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R (R Z2675 u120 120) u124 124),Z6699,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨(R u65 Z440 65),Z4081,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u84 Z1453 84),(R Z5108 u87 87),(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨Z2223,(R (R Z5776 u60 60) u124 124),Z2223,Z2223⟩,⟨Z2992,Z7345,Z2992,Z2992⟩⟩,⟨⟨Z562,(R Z4384 u87 87),Z562,Z562⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5262 u96 96),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u109 Z2323 109),Z6228,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u56 Z3278 56),Z7723,(R u56 Z3278 56),(R u56 Z3278 56)⟩⟩,⟨⟨(R u16 Z793 16),Z4667,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R Z1869 u68 68),(R Z5501 u86 86),(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨(R u49 Z2494 49),Z6561,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3531,Z7814,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3767,(R Z139 u68 68),(R Z139 u68 68)⟩,⟨Z1341,(R Z5006 u96 96),Z1341,Z1341⟩,⟨Z2144,(R (R (R Z5660 u60 60) u96 96) u124 124),Z2144,Z2144⟩,⟨Z2754,Z6994,Z2754,Z2754⟩⟩,⟨⟨Z489,(R Z4134 u87 87),Z489,Z489⟩,⟨(R u93 Z1489 93),(R (R Z5135 u60 60) u124 124),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2246,Z5816,Z2246,Z2246⟩,⟨Z3044,Z7517,Z3044,Z3044⟩⟩,⟨⟨(R u4 Z585 4),Z4467,(R u4 Z585 4),(R u4 Z585 4)⟩,⟨Z1760,(R (R Z5310 u60 60) u124 124),Z1760,Z1760⟩,⟨(R u109 Z2356 109),Z6292,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3328,Z7743,Z3328,Z3328⟩⟩,⟨⟨(R Z934 u86 86),(R (R Z4724 u60 60) u124 124),(R Z934 u86 86),(R Z934 u86 86)⟩,⟨Z1943,(R Z5527 u87 87),Z1943,Z1943⟩,⟨(R u113 Z2518 113),Z6596,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3582,Z7839,Z3582,Z3582⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3641,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 (R Z1039 u68 68) 84),Z4924,(R u84 (R Z1039 u68 68) 84),(R u84 (R Z1039 u68 68) 84)⟩,⟨Z1973,(R Z5558 u87 87),Z1973,Z1973⟩,⟨(R u113 Z2555 113),Z6648,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z269 u8 8),Z3866,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1370,(R (R Z5048 u60 60) u124 124),Z1370,Z1370⟩,⟨Z2176,(R (R (R Z5714 u60 60) u96 96) u124 124),Z2176,Z2176⟩,⟨(R (R Z2839 u87 87) u103 103),Z7148,(R (R Z2839 u87 87) u103 103),(R (R Z2839 u87 87) u103 103)⟩⟩,⟨⟨Z512,(R Z4210 u96 96),Z512,Z512⟩,⟨(R u93 Z1532 93),Z5178,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2283,Z6046,Z2283,Z2283⟩,⟨Z3195,Z7591,Z3195,Z3195⟩⟩,⟨⟨Z696,(R (R (R Z4543 u60 60) u96 96) u124 124),Z696,Z696⟩,⟨Z1823,(R (R (R Z5451 u60 60) u86 86) u124 124),Z1823,Z1823⟩,⟨(R u45 Z2398 45),Z6448,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3420,Z7773,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3688,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1167,(R Z4960 u86 86),Z1167,Z1167⟩,⟨(R u39 Z2000 39),Z5593,(R u39 Z2000 39),(R u39 Z2000 39)⟩,⟨(R u113 Z2605 113),Z6681,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u72 Z328 72),Z4050,(R u72 Z328 72),(R u72 Z328 72)⟩,⟨Z1412,(R Z5092 u86 86),Z1412,Z1412⟩,⟨Z2203,(R Z5741 u96 96),Z2203,Z2203⟩,⟨(R u113 Z2928 113),Z7264,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z546,(R Z4318 u86 86),Z546,Z546⟩,⟨(R u93 Z1592 93),(R Z5228 u87 87),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u45 Z2310 45),Z6172,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3246,Z7698,Z3246,Z3246⟩⟩,⟨⟨(R Z772 u80 80),Z4599,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1847,(R Z5475 u86 86),Z1847,Z1847⟩,⟨Z2472,Z6536,Z2472,Z2472⟩,⟨Z3488,Z7796,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3737,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1309,Z4981,Z1309,Z1309⟩,⟨(R u72 Z2071 72),Z5637,(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨(R u113 Z2708 113),Z6708,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z455,Z4096,Z455,Z455⟩,⟨(R u29 Z1471 29),(R Z5113 u87 87),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2230,(R (R Z5787 u60 60) u124 124),Z2230,Z2230⟩,⟨(R Z2996 u124 124),Z7373,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u4 Z567 4),(R (R (R Z4411 u60 60) u87 87) u124 124),(R u4 Z567 4),(R u4 Z567 4)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5267 u96 96),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u109 Z2328 109),Z6232,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3293,Z7728,Z3293,Z3293⟩⟩,⟨⟨(R u16 (R Z803 u8 8) 16),(R (R Z4684 u60 60) u124 124),(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,⟨(R u45 (R u39 Z1885 39) 45),(R Z5508 u86 86),(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,⟨(R u113 Z2506 113),Z6568,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3538,Z7819,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R (R u4 Z165 4) u20 20),Z3794,(R (R u4 Z165 4) u20 20),(R (R u4 Z165 4) u20 20)⟩,⟨Z1349,(R Z5011 u96 96),Z1349,Z1349⟩,⟨Z2152,(R (R Z5669 u60 60) u124 124),Z2152,Z2152⟩,⟨(R (R Z2782 u86 86) u120 120),Z7004,(R (R Z2782 u86 86) u120 120),(R (R Z2782 u86 86) u120 120)⟩⟩,⟨⟨Z496,Z4155,Z496,Z496⟩,⟨(R u93 Z1493 93),(R Z5142 u96 96),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2253,(R (R Z5844 u60 60) u124 124),Z2253,Z2253⟩,⟨(R Z3049 u124 124),Z7540,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z607,Z4495,Z607,Z607⟩,⟨Z1765,(R (R (R Z5420 u86 86) u87 87) u96 96),Z1765,Z1765⟩,⟨(R u109 Z2360 109),Z6393,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3337,Z7747,Z3337,Z3337⟩⟩,⟨⟨(R Z960 u20 20),Z4731,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1948,(R (R Z5533 u87 87) u96 96),Z1948,Z1948⟩,⟨(R u49 Z2523 49),Z6609,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3591,Z7847,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3651,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1101,Z4930,Z1101,Z1101⟩,⟨(R u39 Z1978 39),(R Z5571 u87 87),(R u39 Z1978 39),(R u39 Z1978 39)⟩,⟨Z2575,Z6656,Z2575,Z2575⟩⟩,⟨⟨(R u72 Z284 72),Z3875,(R u72 Z284 72),(R u72 Z284 72)⟩,⟨Z1383,Z5056,Z1383,Z1383⟩,⟨Z2182,(R Z5719 u96 96),Z2182,Z2182⟩,⟨(R u56 Z2846 56),Z7159,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z524,Z4227,Z524,Z524⟩,⟨Z1553,Z5185,Z1553,Z1553⟩,⟨(R Z2292 u124 124),Z6082,(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨Z3207,Z7611,Z3207,Z3207⟩⟩,⟨⟨(R Z719 u80 80),(R Z4551 u96 96),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u4 Z1827 4),(R (R Z5458 u86 86) u96 96),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u109 Z2420 109),Z6508,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3430,Z7777,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3712,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1254,(R Z4965 u86 86),Z1254,Z1254⟩,⟨(R u39 Z2031 39),(R Z5601 u96 96),(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R u113 Z2615 113),Z6685,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u72 Z383 72),(R Z4062 u86 86),(R u72 Z383 72),(R u72 Z383 72)⟩,⟨Z1419,(R Z5097 u86 86),Z1419,Z1419⟩,⟨Z2212,(R Z5746 u96 96),Z2212,Z2212⟩,⟨Z2946,Z7279,Z2946,Z2946⟩⟩,⟨⟨Z551,(R Z4334 u86 86),Z551,Z551⟩,⟨(R u16 Z1618 16),Z5242,(R u16 Z1618 16),(R u16 Z1618 16)⟩,⟨(R u109 Z2315 109),Z6204,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3263,Z7707,Z3263,Z3263⟩⟩,⟨⟨(R u16 Z778 16),Z4614,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1855,(R Z5480 u86 86),Z1855,Z1855⟩,⟨(R Z2483 u80 80),Z6541,(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3496,Z7804,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3756,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1316,Z4993,Z1316,Z1316⟩,⟨(R u45 Z2084 45),Z5645,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u113 Z2720 113),Z6894,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z472,(R (R Z4110 u60 60) u124 124),Z472,Z472⟩,⟨(R u29 Z1477 29),Z5122,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2235,Z5800,Z2235,Z2235⟩,⟨Z3015,Z7389,Z3015,Z3015⟩⟩,⟨⟨(R u16 Z571 16),(R Z4427 u96 96),(R u16 Z571 16),(R u16 Z571 16)⟩,⟨Z1736,Z5283,Z1736,Z1736⟩,⟨(R u45 Z2332 45),Z6260,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R (R Z3314 u96 96) u120 120),Z7734,(R (R Z3314 u96 96) u120 120),(R (R Z3314 u96 96) u120 120)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4699 u60 60) u124 124),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1920 u103 103),(R Z5516 u87 87),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2510 113),Z6580,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3563,Z7828,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3823,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1353,Z5023,Z1353,Z1353⟩,⟨Z2159,(R (R Z5690 u60 60) u124 124),Z2159,Z2159⟩,⟨Z2787,Z7023,Z2787,Z2787⟩⟩,⟨⟨Z500,Z4170,Z500,Z500⟩,⟨(R u93 Z1499 93),(R Z5147 u96 96),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2264,Z5852,Z2264,Z2264⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7544,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R (R Z617 u68 68) u80 80),Z4507,(R (R Z617 u68 68) u80 80),(R (R Z617 u68 68) u80 80)⟩,⟨Z1789,(R (R (R (R Z5428 u60 60) u86 86) u87 87) u124 124),Z1789,Z1789⟩,⟨(R u109 Z2364 109),Z6416,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3352,Z7753,Z3352,Z3352⟩⟩,⟨⟨(R u84 Z972 84),Z4908,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1953,(R (R (R (R Z5539 u60 60) u87 87) u96 96) u124 124),Z1953,Z1953⟩,⟨(R u49 Z2527 49),Z6613,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3596,Z7851,Z3596,Z3596⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3618,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u88 (R u84 Z1020 84) 88),Z4915,(R u88 (R u84 Z1020 84) 88),(R u88 (R u84 Z1020 84) 88)⟩,⟨Z1962,(R Z5545 u87 87),Z1962,Z1962⟩,⟨(R u49 Z2532 49),Z6620,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3831,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1358,(R (R Z5039 u60 60) u124 124),Z1358,Z1358⟩,⟨Z2165,Z5700,Z2165,Z2165⟩,⟨(R u39 Z2803 39),Z7088,(R u39 Z2803 39),(R u39 Z2803 39)⟩⟩,⟨⟨Z505,(R (R Z4180 u60 60) u124 124),Z505,Z505⟩,⟨(R u29 Z1504 29),Z5160,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2270,Z5862,Z2270,Z2270⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7558,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4528 u96 96),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R Z1814 u103 103),(R Z5438 u86 86),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u45 Z2385 45),Z6428,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3373,Z7762,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3677,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1117 u24 24),Z4936,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u39 Z1987 39),(R (R (R Z5578 u60 60) u87 87) u124 124),(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u49 Z2588 49),Z6672,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z300,Z3880,Z300,Z300⟩,⟨Z1396,Z5067,Z1396,Z1396⟩,⟨Z2187,(R Z5732 u96 96),Z2187,Z2187⟩,⟨(R u56 (R Z2864 u24 24) 56),Z7207,(R u56 (R Z2864 u24 24) 56),(R u56 (R Z2864 u24 24) 56)⟩⟩,⟨⟨Z537,Z4236,Z537,Z537⟩,⟨(R u29 Z1564 29),(R Z5210 u86 86),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2299 45),Z6131,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3233,Z7626,Z3233,Z3233⟩⟩,⟨⟨(R u16 Z729 16),(R (R Z4580 u60 60) u124 124),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u4 Z1833 4),(R Z5464 u86 86),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u16 Z2444 16),Z6524,(R u16 Z2444 16),(R u16 Z2444 16)⟩,⟨Z3458,Z7785,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3721,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u93 Z1281 93),(R Z4972 u87 87),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u56 (R u39 Z2038 39) 56),Z5616,(R u56 (R u39 Z2038 39) 56),(R u56 (R u39 Z2038 39) 56)⟩,⟨(R (R Z2652 u20 20) u60 60),Z6696,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4078 u96 96),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u84 Z1441 84),(R (R Z5104 u87 87) u96 96),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨Z2219,Z5759,Z2219,Z2219⟩,⟨Z2989,Z7289,Z2989,Z2989⟩⟩,⟨⟨Z559,(R (R (R Z4358 u60 60) u86 86) u124 124),Z559,Z559⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5256,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u109 Z2320 109),Z6218,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u56 Z3272 56),Z7714,(R u56 Z3272 56),(R u56 Z3272 56)⟩⟩,⟨⟨(R u16 Z787 16),Z4656,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R Z1866 u68 68),(R Z5497 u86 86),(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨(R u49 Z2490 49),Z6552,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3506,Z7810,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3763,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1327,Z5001,Z1327,Z1327⟩,⟨Z2133,(R Z5654 u96 96),Z2133,Z2133⟩,⟨(R u56 Z2748 56),Z6987,(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨Z485,Z4122,Z485,Z485⟩,⟨(R u93 Z1486 93),Z5131,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2242,Z5809,Z2242,Z2242⟩,⟨Z3037,Z7493,Z3037,Z3037⟩⟩,⟨⟨(R u4 Z580 4),(R (R Z4458 u60 60) u124 124),(R u4 Z580 4),(R u4 Z580 4)⟩,⟨Z1756,Z5302,Z1756,Z1756⟩,⟨(R u45 Z2337 45),Z6280,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3319,Z7740,Z3319,Z3319⟩⟩,⟨⟨(R Z907 u20 20),Z4707,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1936,(R Z5523 u87 87),Z1936,Z1936⟩,⟨(R u113 Z2515 113),Z6587,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3574,Z7835,Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3633,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u88 (R u84 Z1028 84) 88),Z4920,(R u88 (R u84 Z1028 84) 88),(R u88 (R u84 Z1028 84) 88)⟩,⟨Z1969,(R Z5553 u87 87),Z1969,Z1969⟩,⟨(R u113 Z2552 113),Z6636,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z264,Z3855,Z264,Z264⟩,⟨Z1365,(R (R Z5044 u60 60) u124 124),Z1365,Z1365⟩,⟨Z2173,(R Z5708 u96 96),Z2173,Z2173⟩,⟨(R (R (R Z2836 u87 87) u103 103) u120 120),Z7131,(R (R (R Z2836 u87 87) u103 103) u120 120),(R (R (R Z2836 u87 87) u103 103) u120 120)⟩⟩,⟨⟨Z509,(R Z4195 u86 86),Z509,Z509⟩,⟨(R u29 Z1508 29),Z5173,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2277,(R (R Z5872 u60 60) u124 124),Z2277,Z2277⟩,⟨Z3181,Z7563,Z3181,Z3181⟩⟩,⟨⟨Z671,(R Z4535 u96 96),Z671,Z671⟩,⟨Z1819,(R (R Z5443 u86 86) u96 96),Z1819,Z1819⟩,⟨(R u45 Z2395 45),Z6436,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3405,Z7770,Z3405,Z3405⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3683,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1160,(R Z4956 u86 86),Z1160,Z1160⟩,⟨(R u39 Z1996 39),(R (R (R Z5585 u60 60) u87 87) u124 124),(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u113 Z2602 113),Z6676,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u39 Z319 39),Z3884,(R u39 Z319 39),(R u39 Z319 39)⟩,⟨Z1409,(R (R Z5088 u86 86) u87 87),Z1409,Z1409⟩,⟨Z2197,(R Z5737 u96 96),Z2197,Z2197⟩,⟨(R u49 Z2895 49),Z7244,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z543,Z4246,Z543,Z543⟩,⟨(R u29 Z1568 29),(R (R (R Z5219 u60 60) u86 86) u124 124),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2305 45),Z6150,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3242,Z7691,Z3242,Z3242⟩⟩,⟨⟨Z768,Z4588,Z768,Z768⟩,⟨(R u4 Z1838 4),(R Z5471 u86 86),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2466,Z6533,Z2466,Z2466⟩,⟨Z3469,Z7792,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3732,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u93 Z1293 93),(R Z4977 u87 87),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u56 Z2047 56),Z5624,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z2681,Z6700,Z2681,Z2681⟩⟩,⟨⟨(R u65 Z441 65),Z4083,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R Z1462 u96 96) u124 124),(R Z5109 u87 87),(R (R Z1462 u96 96) u124 124),(R (R Z1462 u96 96) u124 124)⟩,⟨Z2224,Z5778,Z2224,Z2224⟩,⟨(R Z2993 u124 124),Z7349,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z563,(R Z4387 u87 87),Z563,Z563⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5263 u96 96),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u109 Z2324 109),Z6229,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u56 Z3279 56),Z7724,(R u56 Z3279 56),(R u56 Z3279 56)⟩⟩,⟨⟨(R u16 Z796 16),Z4671,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R Z1870 u68 68),(R Z5502 u86 86),(R Z1870 u68 68),(R Z1870 u68 68)⟩,⟨(R u49 Z2497 49),Z6564,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3533,Z7816,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R (R (R u4 Z162 4) u8 8) u20 20),Z3773,(R (R (R u4 Z162 4) u8 8) u20 20),(R (R (R u4 Z162 4) u8 8) u20 20)⟩,⟨Z1342,(R Z5007 u96 96),Z1342,Z1342⟩,⟨Z2145,(R Z5661 u96 96),Z2145,Z2145⟩,⟨Z2768,Z6995,Z2768,Z2768⟩⟩,⟨⟨Z491,(R Z4146 u96 96),Z491,Z491⟩,⟨(R u93 Z1490 93),Z5137,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2247,(R (R Z5840 u60 60) u124 124),Z2247,Z2247⟩,⟨(R Z3046 u124 124),Z7523,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨Z594,Z4474,Z594,Z594⟩,⟨Z1761,(R (R Z5311 u60 60) u124 124),Z1761,Z1761⟩,⟨(R u109 Z2357 109),Z6370,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3331,Z7744,Z3331,Z3331⟩⟩,⟨⟨Z954,(R (R Z4726 u60 60) u124 124),Z954,Z954⟩,⟨Z1945,(R (R (R Z5529 u60 60) u87 87) u124 124),Z1945,Z1945⟩,⟨(R u113 Z2519 113),Z6598,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3585,Z7844,Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3642,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u29 Z1044 29),Z4925,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1974,(R Z5566 u87 87),Z1974,Z1974⟩,⟨(R u113 Z2556 113),Z6650,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z270 u8 8),Z3868,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1375,Z5050,Z1375,Z1375⟩,⟨Z2177,(R Z5715 u96 96),Z2177,Z2177⟩,⟨(R u56 Z2841 56),Z7152,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z518,(R Z4211 u96 96),Z518,Z518⟩,⟨(R u93 Z1533 93),(R (R Z5180 u60 60) u124 124),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨Z2286,Z6052,Z2286,Z2286⟩,⟨Z3199,Z7592,Z3199,Z3199⟩⟩,⟨⟨Z714,(R (R (R Z4544 u60 60) u96 96) u124 124),Z714,Z714⟩,⟨Z1824,(R Z5452 u86 86),Z1824,Z1824⟩,⟨(R u109 Z2409 109),Z6496,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3422,Z7774,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3707,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1169 u24 24),(R Z4961 u86 86),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u39 Z2001 39),(R (R Z5595 u60 60) u124 124),(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨(R u113 Z2612 113),Z6682,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u72 Z331 72),Z4052,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1413,(R Z5093 u86 86),Z1413,Z1413⟩,⟨Z2209,(R Z5742 u96 96),Z2209,Z2209⟩,⟨(R u113 Z2933 113),Z7267,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z547,(R Z4319 u86 86),Z547,Z547⟩,⟨(R u93 Z1595 93),(R Z5230 u87 87),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u45 Z2312 45),Z6184,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3258,Z7699,Z3258,Z3258⟩⟩,⟨⟨(R Z773 u80 80),Z4603,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1849,(R Z5476 u86 86),Z1849,Z1849⟩,⟨Z2473,Z6537,Z2473,Z2473⟩,⟨Z3489,Z7797,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3738,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1310,Z4986,Z1310,Z1310⟩,⟨(R u72 Z2074 72),(R (R Z5640 u60 60) u124 124),(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨(R u113 Z2713 113),Z6709,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z459,Z4100,Z459,Z459⟩,⟨(R u29 Z1472 29),(R Z5114 u87 87),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2231,Z5788,Z2231,Z2231⟩,⟨Z2997,Z7374,Z2997,Z2997⟩⟩,⟨⟨Z568,(R (R (R Z4412 u60 60) u87 87) u124 124),Z568,Z568⟩,⟨Z1712,(R (R Z5274 u60 60) u124 124),Z1712,Z1712⟩,⟨Z2329,Z6244,Z2329,Z2329⟩,⟨(R (R Z3311 u120 120) u124 124),Z7729,(R (R Z3311 u120 120) u124 124),(R (R Z3311 u120 120) u124 124)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4687,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u45 (R u39 Z1886 39) 45),(R Z5509 u87 87),(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨(R u113 Z2507 113),Z6570,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3540,Z7823,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R (R (R u4 Z166 4) u8 8) u20 20),Z3799,(R (R (R u4 Z166 4) u8 8) u20 20),(R (R (R u4 Z166 4) u8 8) u20 20)⟩,⟨Z1350,(R (R Z5018 u60 60) u124 124),Z1350,Z1350⟩,⟨Z2156,Z5674,Z2156,Z2156⟩,⟨(R (R Z2783 u86 86) u120 120),Z7011,(R (R Z2783 u86 86) u120 120),(R (R Z2783 u86 86) u120 120)⟩⟩,⟨⟨Z497,Z4164,Z497,Z497⟩,⟨(R u93 Z1494 93),(R Z5143 u96 96),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2255,Z5846,Z2255,Z2255⟩,⟨(R Z3050 u124 124),Z7541,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨(R (R Z612 u68 68) u80 80),(R (R Z4502 u60 60) u124 124),(R (R Z612 u68 68) u80 80),(R (R Z612 u68 68) u80 80)⟩,⟨(R u39 Z1770 39),(R (R Z5421 u86 86) u87 87),(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u109 Z2361 109),Z6400,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3339,Z7748,Z3339,Z3339⟩⟩,⟨⟨Z962,Z4904,Z962,Z962⟩,⟨Z1949,(R (R Z5535 u87 87) u96 96),Z1949,Z1949⟩,⟨(R u49 Z2524 49),Z6610,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3593,Z7848,Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3671,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1105,Z4931,Z1105,Z1105⟩,⟨(R u39 Z1982 39),(R Z5572 u87 87),(R u39 Z1982 39),(R u39 Z1982 39)⟩,⟨(R u49 Z2576 49),Z6660,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u72 Z286 72),Z3876,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1386,(R Z5058 u86 86),Z1386,Z1386⟩,⟨Z2183,(R Z5720 u96 96),Z2183,Z2183⟩,⟨(R u56 Z2851 56),Z7163,(R u56 Z2851 56),(R u56 Z2851 56)⟩⟩,⟨⟨Z531,Z4228,Z531,Z531⟩,⟨(R u29 Z1554 29),Z5186,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R Z2293 u124 124),Z6084,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3208,Z7612,Z3208,Z3208⟩⟩,⟨⟨(R Z720 u80 80),Z4556,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u4 Z1828 4),(R (R Z5459 u86 86) u96 96),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u109 Z2421 109),Z6512,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3451,Z7778,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3715,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u29 Z1255 29),(R Z4967 u87 87),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u39 Z2032 39),(R Z5603 u96 96),(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u113 Z2616 113),Z6687,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u88 (R u72 Z389 72) 88),(R Z4063 u86 86),(R u88 (R u72 Z389 72) 88),(R u88 (R u72 Z389 72) 88)⟩,⟨Z1425,(R (R (R Z5099 u60 60) u86 86) u124 124),Z1425,Z1425⟩,⟨Z2214,(R (R (R Z5750 u60 60) u96 96) u124 124),Z2214,Z2214⟩,⟨Z2953,Z7283,Z2953,Z2953⟩⟩,⟨⟨Z555,(R Z4335 u86 86),Z555,Z555⟩,⟨(R u16 Z1622 16),(R (R Z5244 u60 60) u124 124),(R u16 Z1622 16),(R u16 Z1622 16)⟩,⟨(R u109 Z2316 109),Z6208,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3264,Z7708,Z3264,Z3264⟩⟩,⟨⟨(R u16 Z780 16),Z4615,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨Z1856,(R Z5489 u86 86),Z1856,Z1856⟩,⟨(R Z2484 u80 80),Z6544,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3498,Z7806,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3758,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1318,Z4995,Z1318,Z1318⟩,⟨(R u109 Z2110 109),Z5646,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u113 Z2726 113),Z6895,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z475,(R (R Z4111 u60 60) u124 124),Z475,Z475⟩,⟨(R u29 Z1481 29),(R (R Z5124 u60 60) u124 124),(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨Z2236,Z5801,Z2236,Z2236⟩,⟨Z3018,Z7390,Z3018,Z3018⟩⟩,⟨⟨(R u4 Z573 4),Z4435,(R u4 Z573 4),(R u4 Z573 4)⟩,⟨Z1749,Z5293,Z1749,Z1749⟩,⟨(R u45 Z2333 45),Z6272,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R (R (R Z3315 u96 96) u120 120) u124 124),Z7735,(R (R (R Z3315 u96 96) u120 120) u124 124),(R (R (R Z3315 u96 96) u120 120) u124 124)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4700 u60 60) u124 124),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1924,(R (R (R Z5518 u60 60) u87 87) u124 124),Z1924,Z1924⟩,⟨(R u113 Z2511 113),Z6582,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3564,Z7829,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3826,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1354,(R (R Z5026 u60 60) u124 124),Z1354,Z1354⟩,⟨Z2160,(R (R Z5695 u60 60) u124 124),Z2160,Z2160⟩,⟨(R u56 Z2791 56),Z7028,(R u56 Z2791 56),(R u56 Z2791 56)⟩⟩,⟨⟨Z501,Z4172,Z501,Z501⟩,⟨Z1500,(R (R Z5154 u60 60) u124 124),Z1500,Z1500⟩,⟨(R Z2266 u60 60),(R (R Z5854 u60 60) u124 124),(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z7545,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨Z618,(R Z4515 u96 96),Z618,Z618⟩,⟨Z1799,(R (R Z5429 u86 86) u87 87),Z1799,Z1799⟩,⟨(R u109 Z2365 109),Z6420,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3353,Z7754,Z3353,Z3353⟩⟩,⟨⟨(R Z988 u87 87),Z4909,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1956,(R (R Z5540 u87 87) u96 96),Z1956,Z1956⟩,⟨(R u49 Z2528 49),Z6615,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3613,Z7852,Z3613,Z3613⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3619,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u88 (R u84 Z1022 84) 88),Z4916,(R u88 (R u84 Z1022 84) 88),(R u88 (R u84 Z1022 84) 88)⟩,⟨Z1963,(R (R (R Z5548 u60 60) u87 87) u124 124),Z1963,Z1963⟩,⟨(R u113 Z2549 113),Z6628,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3847,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1359,Z5040,Z1359,Z1359⟩,⟨Z2166,Z5701,Z2166,Z2166⟩,⟨(R u39 Z2807 39),Z7089,(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨Z506,Z4186,Z506,Z506⟩,⟨(R u29 Z1505 29),(R (R Z5162 u60 60) u124 124),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2272,(R (R Z5866 u60 60) u124 124),Z2272,Z2272⟩,⟨Z3158,Z7559,Z3158,Z3158⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4531 u96 96),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1815,(R (R (R Z5440 u60 60) u86 86) u124 124),Z1815,Z1815⟩,⟨(R u45 Z2386 45),Z6430,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3376,Z7764,Z3376,Z3376⟩⟩⟩,⟨⟨⟨Z35,Z3679,Z35,Z35⟩,⟨(R Z1119 u24 24),(R (R Z4952 u86 86) u87 87),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u39 Z1989 39),(R Z5579 u87 87),(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R u49 Z2589 49),Z6673,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z314,Z3881,Z314,Z314⟩,⟨Z1406,Z5068,Z1406,Z1406⟩,⟨Z2188,(R Z5733 u96 96),Z2188,Z2188⟩,⟨(R u56 (R Z2865 u24 24) 56),Z7240,(R u56 (R Z2865 u24 24) 56),(R u56 (R Z2865 u24 24) 56)⟩⟩,⟨⟨Z539,(R (R Z4242 u60 60) u124 124),Z539,Z539⟩,⟨(R u29 Z1565 29),(R (R Z5211 u86 86) u96 96),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2301 45),Z6140,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3234,Z7631,Z3234,Z3234⟩⟩,⟨⟨(R u16 Z732 16),Z4583,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R u4 Z1834 4),(R Z5466 u86 86),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u16 Z2453 16),Z6526,(R u16 Z2453 16),(R u16 Z2453 16)⟩,⟨Z3460,Z7788,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3722,(R Z87 u68 68),(R Z87 u68 68)⟩,⟨(R u93 Z1286 93),(R Z4973 u87 87),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2041,Z5620,Z2041,Z2041⟩,⟨(R u84 Z2664 84),Z6697,(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨Z429,(R Z4079 u96 96),Z429,Z429⟩,⟨Z1442,(R Z5105 u87 87),Z1442,Z1442⟩,⟨Z2220,Z5760,Z2220,Z2220⟩,⟨Z2990,Z7312,Z2990,Z2990⟩⟩,⟨⟨Z560,(R Z4362 u86 86),Z560,Z560⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5259 u96 96),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u109 Z2321 109),Z6220,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u56 Z3273 56),Z7715,(R u56 Z3273 56),(R u56 Z3273 56)⟩⟩,⟨⟨(R u16 Z789 16),(R (R Z4663 u60 60) u124 124),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R Z1867 u68 68),(R Z5498 u86 86),(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨(R u49 Z2492 49),Z6556,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3527,Z7811,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3764,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1330,(R Z5003 u96 96),Z1330,Z1330⟩,⟨Z2136,(R Z5656 u96 96),Z2136,Z2136⟩,⟨(R u56 Z2749 56),Z6988,(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨Z486,Z4124,Z486,Z486⟩,⟨(R u93 Z1487 93),Z5132,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2243,(R (R Z5814 u60 60) u124 124),Z2243,Z2243⟩,⟨Z3038,Z7496,Z3038,Z3038⟩⟩,⟨⟨(R u16 (R u4 Z582 4) 16),(R (R Z4459 u60 60) u124 124),(R u16 (R u4 Z582 4) 16),(R u16 (R u4 Z582 4) 16)⟩,⟨Z1757,(R (R Z5304 u60 60) u124 124),Z1757,Z1757⟩,⟨(R u45 Z2338 45),Z6284,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3320,Z7741,Z3320,Z3320⟩⟩,⟨⟨(R u84 Z923 84),(R (R Z4722 u60 60) u124 124),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1937,(R Z5525 u87 87),Z1937,Z1937⟩,⟨(R u113 Z2516 113),Z6588,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3575,Z7836,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3637,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z1030 84),(R Z4922 u86 86),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1971,(R Z5554 u87 87),Z1971,Z1971⟩,⟨(R u113 Z2553 113),Z6637,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z267,Z3857,Z267,Z267⟩,⟨Z1368,Z5045,Z1368,Z1368⟩,⟨Z2174,(R Z5711 u96 96),Z2174,Z2174⟩,⟨(R (R (R Z2837 u87 87) u103 103) u120 120),Z7132,(R (R (R Z2837 u87 87) u103 103) u120 120),(R (R (R Z2837 u87 87) u103 103) u120 120)⟩⟩,⟨⟨Z510,(R Z4198 u87 87),Z510,Z510⟩,⟨(R u29 Z1509 29),(R (R Z5175 u60 60) u124 124),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2279,Z5935,Z2279,Z2279⟩,⟨Z3182,Z7580,Z3182,Z3182⟩⟩,⟨⟨(R u16 Z682 16),(R Z4536 u96 96),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨Z1821,(R Z5448 u86 86),Z1821,Z1821⟩,⟨(R u45 (R u39 Z2396 39) 45),Z6440,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,⟨Z3413,Z7771,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3684,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1164,(R Z4957 u86 86),Z1164,Z1164⟩,⟨(R u39 Z1998 39),(R Z5586 u87 87),(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨(R u113 Z2603 113),Z6678,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u39 Z320 39),Z3885,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1410,(R Z5090 u86 86),Z1410,Z1410⟩,⟨Z2198,(R Z5738 u96 96),Z2198,Z2198⟩,⟨(R u113 Z2921 113),Z7256,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z544,Z4247,Z544,Z544⟩,⟨(R u29 Z1569 29),(R Z5220 u86 86),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u45 Z2306 45),Z6156,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3244,Z7692,Z3244,Z3244⟩⟩,⟨⟨Z769,Z4595,Z769,Z769⟩,⟨Z1845,(R Z5472 u86 86),Z1845,Z1845⟩,⟨Z2467,Z6534,Z2467,Z2467⟩,⟨Z3471,Z7793,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3733,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1304,(R Z4978 u87 87),Z1304,Z1304⟩,⟨Z2067,Z5633,Z2067,Z2067⟩,⟨(R u49 Z2682 49),Z6704,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z446 65),Z4087,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1469 29),(R Z5110 u87 87),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2225,(R (R Z5780 u60 60) u124 124),Z2225,Z2225⟩,⟨(R Z2994 u124 124),Z7352,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z564,(R Z4402 u87 87),Z564,Z564⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z5265 u60 60) u96 96) u124 124),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u109 Z2325 109),Z6230,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3280,Z7725,Z3280,Z3280⟩⟩,⟨⟨(R u16 (R Z798 u8 8) 16),(R (R Z4682 u60 60) u124 124),(R u16 (R Z798 u8 8) 16),(R u16 (R Z798 u8 8) 16)⟩,⟨Z1871,(R (R (R Z5506 u60 60) u86 86) u124 124),Z1871,Z1871⟩,⟨(R u49 Z2498 49),Z6565,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3534,Z7817,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R (R u4 Z163 4) u8 8),Z3774,(R (R u4 Z163 4) u8 8),(R (R u4 Z163 4) u8 8)⟩,⟨Z1343,(R (R (R Z5009 u60 60) u96 96) u124 124),Z1343,Z1343⟩,⟨Z2150,(R Z5662 u96 96),Z2150,Z2150⟩,⟨Z2777,Z6996,Z2777,Z2777⟩⟩,⟨⟨Z492,(R Z4147 u96 96),Z492,Z492⟩,⟨(R u93 Z1491 93),(R Z5139 u96 96),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2249,Z5841,Z2249,Z2249⟩,⟨(R Z3047 u124 124),Z7531,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z595,Z4479,Z595,Z595⟩,⟨Z1762,(R (R Z5418 u86 86) u87 87),Z1762,Z1762⟩,⟨(R u109 Z2358 109),Z6372,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3333,Z7745,Z3333,Z3333⟩⟩,⟨⟨(R Z957 u20 20),(R (R Z4727 u60 60) u124 124),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1946,(R Z5531 u87 87),Z1946,Z1946⟩,⟨(R u113 Z2521 113),Z6600,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3586,Z7845,Z3586,Z3586⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3644,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u93 Z1088 93),(R Z4926 u96 96),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1975,(R Z5567 u87 87),Z1975,Z1975⟩,⟨(R u113 Z2557 113),Z6652,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u72 Z275 72),Z3873,(R u72 Z275 72),(R u72 Z275 72)⟩,⟨Z1377,(R (R Z5054 u60 60) u124 124),Z1377,Z1377⟩,⟨Z2178,(R Z5716 u96 96),Z2178,Z2178⟩,⟨(R u56 Z2843 56),Z7153,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z519,(R Z4212 u96 96),Z519,Z519⟩,⟨(R u93 Z1536 93),Z5182,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R Z2289 u124 124),Z6062,(R Z2289 u124 124),(R Z2289 u124 124)⟩,⟨Z3205,Z7607,Z3205,Z3205⟩⟩,⟨⟨Z715,(R Z4546 u96 96),Z715,Z715⟩,⟨(R u4 Z1825 4),(R (R Z5455 u86 86) u96 96),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u109 Z2411 109),Z6500,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3427,Z7775,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3708,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1170 u24 24),(R (R (R Z4963 u60 60) u86 86) u124 124),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u39 Z2002 39),Z5597,(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨(R u113 Z2613 113),Z6683,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R (R Z352 u87 87) u103 103),Z4055,(R (R Z352 u87 87) u103 103),(R (R Z352 u87 87) u103 103)⟩,⟨Z1414,(R Z5095 u86 86),Z1414,Z1414⟩,⟨Z2210,(R (R (R Z5744 u60 60) u96 96) u124 124),Z2210,Z2210⟩,⟨(R u113 Z2934 113),Z7268,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z548,(R (R Z4326 u86 86) u96 96),Z548,Z548⟩,⟨(R (R Z1604 u87 87) u96 96),(R (R (R Z5232 u60 60) u87 87) u124 124),(R (R Z1604 u87 87) u96 96),(R (R Z1604 u87 87) u96 96)⟩,⟨(R u109 Z2313 109),Z6192,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3260,Z7701,Z3260,Z3260⟩⟩,⟨⟨(R Z774 u80 80),(R (R Z4611 u60 60) u124 124),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1850,(R (R (R Z5478 u60 60) u86 86) u124 124),Z1850,Z1850⟩,⟨Z2475,Z6538,Z2475,Z2475⟩,⟨Z3493,Z7798,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3739,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1311,(R (R Z4988 u60 60) u124 124),Z1311,Z1311⟩,⟨(R (R Z2077 u103 103) u120 120),Z5642,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R u113 Z2714 113),Z6710,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z469,Z4102,Z469,Z469⟩,⟨(R u29 Z1473 29),Z5117,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2232,Z5797,Z2232,Z2232⟩,⟨(R Z2998 u124 124),Z7377,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z569,(R Z4415 u87 87),Z569,Z569⟩,⟨Z1723,Z5280,Z1723,Z1723⟩,⟨(R u45 Z2330 45),Z6252,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R (R (R Z3312 u96 96) u120 120) u124 124),Z7732,(R (R (R Z3312 u96 96) u120 120) u124 124),(R (R (R Z3312 u96 96) u120 120) u124 124)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4691,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u109 Z1905 109),(R Z5511 u87 87),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2508 113),Z6576,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3542,Z7825,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R (R (R u4 Z167 4) u8 8) u20 20),Z3800,(R (R (R u4 Z167 4) u8 8) u20 20),(R (R (R u4 Z167 4) u8 8) u20 20)⟩,⟨Z1351,Z5020,Z1351,Z1351⟩,⟨Z2157,Z5675,Z2157,Z2157⟩,⟨(R (R Z2784 u86 86) u120 120),Z7016,(R (R Z2784 u86 86) u120 120),(R (R Z2784 u86 86) u120 120)⟩⟩,⟨⟨Z498,Z4167,Z498,Z498⟩,⟨(R u93 Z1495 93),(R (R (R Z5145 u60 60) u96 96) u124 124),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2257,(R (R Z5850 u60 60) u124 124),Z2257,Z2257⟩,⟨Z3051,Z7542,Z3051,Z3051⟩⟩,⟨⟨(R (R Z613 u68 68) u80 80),(R (R Z4503 u60 60) u124 124),(R (R Z613 u68 68) u80 80),(R (R Z613 u68 68) u80 80)⟩,⟨(R u39 Z1782 39),(R (R Z5424 u86 86) u87 87),(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨(R u109 Z2362 109),Z6408,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3341,Z7749,Z3341,Z3341⟩⟩,⟨⟨(R u84 Z970 84),(R Z4906 u86 86),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1950,(R (R Z5536 u87 87) u96 96),Z1950,Z1950⟩,⟨(R u49 Z2525 49),Z6611,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3594,Z7849,Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3672,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1112,Z4932,Z1112,Z1112⟩,⟨(R u39 Z1983 39),(R (R (R Z5574 u60 60) u87 87) u124 124),(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u49 Z2577 49),Z6664,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u72 Z288 72),Z3877,(R u72 Z288 72),(R u72 Z288 72)⟩,⟨Z1389,(R Z5059 u87 87),Z1389,Z1389⟩,⟨Z2184,(R (R (R Z5722 u60 60) u96 96) u124 124),Z2184,Z2184⟩,⟨(R u56 Z2852 56),Z7165,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z533,Z4231,Z533,Z533⟩,⟨(R u29 Z1555 29),(R (R Z5190 u60 60) u124 124),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R Z2294 u124 124),Z6086,(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨Z3209,Z7623,Z3209,Z3209⟩⟩,⟨⟨(R Z721 u80 80),Z4564,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1830,(R (R (R (R Z5461 u60 60) u86 86) u96 96) u124 124),Z1830,Z1830⟩,⟨(R u109 Z2424 109),Z6514,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3452,Z7781,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3716,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u29 Z1260 29),(R (R Z4968 u87 87) u96 96),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u56 (R u39 Z2033 39) 56),(R (R (R Z5605 u60 60) u96 96) u124 124),(R u56 (R u39 Z2033 39) 56),(R u56 (R u39 Z2033 39) 56)⟩,⟨(R u113 Z2617 113),Z6688,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u88 (R u72 Z395 72) 88),(R Z4066 u87 87),(R u88 (R u72 Z395 72) 88),(R u88 (R u72 Z395 72) 88)⟩,⟨(R (R Z1437 u20 20) u60 60),(R Z5100 u86 86),(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨Z2215,(R (R (R Z5751 u60 60) u96 96) u124 124),Z2215,Z2215⟩,⟨Z2965,Z7285,Z2965,Z2965⟩⟩,⟨⟨Z556,(R Z4343 u86 86),Z556,Z556⟩,⟨(R u16 Z1625 16),Z5249,(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R u109 Z2317 109),Z6212,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u56 Z3266 56),Z7709,(R u56 Z3266 56),(R u56 Z3266 56)⟩⟩,⟨⟨(R u16 Z781 16),Z4619,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨Z1858,(R (R (R Z5491 u60 60) u86 86) u124 124),Z1858,Z1858⟩,⟨(R Z2485 u80 80),Z6546,(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3500,Z7807,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3759,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1321,Z4996,Z1321,Z1321⟩,⟨(R u109 Z2116 109),(R (R Z5650 u60 60) u124 124),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2731,Z6951,Z2731,Z2731⟩⟩,⟨⟨Z478,(R (R Z4112 u60 60) u124 124),Z478,Z478⟩,⟨(R u29 Z1483 29),Z5126,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2237,(R (R Z5804 u60 60) u124 124),Z2237,Z2237⟩,⟨(R Z3020 u60 60),Z7391,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R u4 Z574 4),Z4444,(R u4 Z574 4),(R u4 Z574 4)⟩,⟨Z1751,(R (R Z5295 u60 60) u124 124),Z1751,Z1751⟩,⟨(R u45 Z2334 45),Z6274,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R (R (R Z3316 u96 96) u120 120) u124 124),Z7736,(R (R (R Z3316 u96 96) u120 120) u124 124),(R (R (R Z3316 u96 96) u120 120) u124 124)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4702,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1925,(R Z5520 u87 87),Z1925,Z1925⟩,⟨(R u113 Z2512 113),Z6584,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3566,Z7832,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3827,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1355,Z5027,Z1355,Z1355⟩,⟨Z2161,Z5696,Z2161,Z2161⟩,⟨(R u56 (R u39 Z2795 39) 56),Z7029,(R u56 (R u39 Z2795 39) 56),(R u56 (R u39 Z2795 39) 56)⟩⟩,⟨⟨Z502,(R (R Z4177 u60 60) u124 124),Z502,Z502⟩,⟨(R u29 Z1501 29),Z5156,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R Z2267 u60 60),Z5856,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7548,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4516 u96 96),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1800,(R (R Z5432 u86 86) u96 96),Z1800,Z1800⟩,⟨Z2382,Z6423,Z2382,Z2382⟩,⟨Z3355,Z7755,Z3355,Z3355⟩⟩,⟨⟨(R u88 (R u84 Z1016 84) 88),(R Z4910 u96 96),(R u88 (R u84 Z1016 84) 88),(R u88 (R u84 Z1016 84) 88)⟩,⟨Z1957,(R (R Z5541 u87 87) u96 96),Z1957,Z1957⟩,⟨(R u49 Z2529 49),Z6616,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3620,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z1024 84),(R (R Z4918 u60 60) u124 124),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1966,(R Z5549 u87 87),Z1966,Z1966⟩,⟨(R u113 Z2550 113),Z6632,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z244,Z3849,Z244,Z244⟩,⟨Z1360,Z5041,Z1360,Z1360⟩,⟨Z2171,(R (R Z5705 u60 60) u124 124),Z2171,Z2171⟩,⟨(R (R Z2834 u103 103) u120 120),Z7127,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨Z507,Z4187,Z507,Z507⟩,⟨(R u29 Z1506 29),Z5163,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2273,(R (R Z5867 u60 60) u124 124),Z2273,Z2273⟩,⟨Z3169,Z7560,Z3169,Z3169⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4532 u96 96),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R Z1817 u103 103),(R Z5441 u86 86),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u45 (R u39 Z2393 39) 45),Z6432,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,⟨Z3382,Z7765,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3680,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1120,(R Z4954 u86 86),Z1120,Z1120⟩,⟨(R u39 Z1990 39),(R Z5580 u87 87),(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨(R u49 Z2590 49),Z6674,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u39 Z315 39),Z3882,(R u39 Z315 39),(R u39 Z315 39)⟩,⟨Z1407,(R (R Z5070 u60 60) u124 124),Z1407,Z1407⟩,⟨Z2189,(R (R (R Z5735 u60 60) u96 96) u124 124),Z2189,Z2189⟩,⟨(R u56 (R Z2866 u24 24) 56),Z7241,(R u56 (R Z2866 u24 24) 56),(R u56 (R Z2866 u24 24) 56)⟩⟩,⟨⟨Z541,(R (R Z4243 u60 60) u124 124),Z541,Z541⟩,⟨(R u29 Z1566 29),(R Z5213 u86 86),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2302 45),Z6144,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3235,Z7688,Z3235,Z3235⟩⟩,⟨⟨Z750,Z4584,Z750,Z750⟩,⟨(R u4 Z1836 4),(R Z5467 u86 86),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u16 Z2454 16),Z6528,(R u16 Z2454 16),(R u16 Z2454 16)⟩,⟨Z3464,Z7789,Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z88,Z3725,Z88,Z88⟩,⟨(R u93 Z1287 93),(R Z4974 u87 87),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u56 Z2042 56),(R (R Z5622 u60 60) u124 124),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u84 Z2670 84),Z6698,(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4080 u96 96),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u84 Z1447 84),(R Z5106 u87 87),(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨Z2222,(R (R Z5771 u60 60) u124 124),Z2222,Z2222⟩,⟨Z2991,Z7323,Z2991,Z2991⟩⟩,⟨⟨Z561,(R Z4367 u86 86),Z561,Z561⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5261 u96 96),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u109 Z2322 109),Z6224,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3274,Z7718,Z3274,Z3274⟩⟩,⟨⟨(R u16 Z790 16),(R (R Z4664 u60 60) u124 124),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R Z1868 u68 68),(R (R (R Z5500 u60 60) u86 86) u124 124),(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨(R u49 Z2493 49),Z6557,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3528,Z7813,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3765,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1336,(R Z5005 u96 96),Z1336,Z1336⟩,⟨Z2138,(R Z5658 u96 96),Z2138,Z2138⟩,⟨(R u56 Z2750 56),Z6991,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z488,(R Z4130 u86 86),Z488,Z488⟩,⟨(R u93 Z1488 93),Z5133,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2244,(R (R Z5815 u60 60) u124 124),Z2244,Z2244⟩,⟨Z3042,Z7514,Z3042,Z3042⟩⟩,⟨⟨(R u16 (R u4 Z583 4) 16),(R (R Z4460 u60 60) u124 124),(R u16 (R u4 Z583 4) 16),(R u16 (R u4 Z583 4) 16)⟩,⟨Z1759,Z5305,Z1759,Z1759⟩,⟨(R u45 Z2339 45),Z6288,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3325,Z7742,Z3325,Z3325⟩⟩,⟨⟨(R u84 Z924 84),(R (R Z4723 u60 60) u124 124),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1940,(R Z5526 u87 87),Z1940,Z1940⟩,⟨(R u113 Z2517 113),Z6592,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3581,Z7838,Z3581,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3639,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u88 (R u84 Z1033 84) 88),(R Z4923 u87 87),(R u88 (R u84 Z1033 84) 88),(R u88 (R u84 Z1033 84) 88)⟩,⟨Z1972,(R (R (R Z5556 u60 60) u87 87) u124 124),Z1972,Z1972⟩,⟨(R u113 Z2554 113),Z6640,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z268 u8 8),Z3861,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1369,Z5046,Z1369,Z1369⟩,⟨Z2175,(R Z5712 u96 96),Z2175,Z2175⟩,⟨(R (R (R Z2838 u87 87) u103 103) u120 120),Z7138,(R (R (R Z2838 u87 87) u103 103) u120 120),(R (R (R Z2838 u87 87) u103 103) u120 120)⟩⟩,⟨⟨Z511,Z4203,Z511,Z511⟩,⟨(R u29 Z1510 29),Z5177,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨Z2281,Z6036,Z2281,Z2281⟩,⟨Z3183,Z7590,Z3183,Z3183⟩⟩,⟨⟨(R u16 Z686 16),(R (R (R Z4542 u60 60) u96 96) u124 124),(R u16 Z686 16),(R u16 Z686 16)⟩,⟨(R u4 Z1822 4),(R Z5449 u86 86),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u45 (R u39 Z2397 39) 45),Z6444,(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,⟨Z3417,Z7772,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3686,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1165,(R Z4959 u86 86),Z1165,Z1165⟩,⟨(R u39 Z1999 39),Z5592,(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨(R u113 Z2604 113),Z6680,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z321 u8 8),Z3886,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1411,(R (R Z5091 u86 86) u96 96),Z1411,Z1411⟩,⟨Z2199,(R (R (R Z5740 u60 60) u96 96) u124 124),Z2199,Z2199⟩,⟨(R u113 Z2927 113),Z7257,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z545,(R (R Z4315 u86 86) u87 87),Z545,Z545⟩,⟨(R u93 Z1591 93),(R (R Z5224 u87 87) u96 96),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u45 Z2309 45),Z6168,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3245,Z7697,Z3245,Z3245⟩⟩,⟨⟨(R Z771 u80 80),Z4596,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1846,(R Z5474 u86 86),Z1846,Z1846⟩,⟨Z2469,Z6535,Z2469,Z2469⟩,⟨Z3472,Z7795,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3735,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1307,(R Z4980 u96 96),Z1307,Z1307⟩,⟨(R u72 Z2069 72),(R (R Z5635 u60 60) u124 124),(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨Z2705,Z6706,Z2705,Z2705⟩⟩,⟨⟨(R u65 Z447 65),Z4095,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1470 29),(R (R (R Z5112 u60 60) u87 87) u124 124),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2229,(R (R Z5786 u60 60) u124 124),Z2229,Z2229⟩,⟨(R Z2995 u124 124),Z7360,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z565,(R Z4403 u87 87),Z565,Z565⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5266 u96 96),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u109 Z2326 109),Z6231,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u56 Z3284 56),Z7726,(R u56 Z3284 56),(R u56 Z3284 56)⟩⟩,⟨⟨(R u16 (R Z799 u8 8) 16),(R (R Z4683 u60 60) u124 124),(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,⟨(R u45 (R u39 Z1873 39) 45),(R (R (R Z5507 u60 60) u86 86) u124 124),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u49 Z2505 49),Z6566,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3536,Z7818,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R (R (R u4 Z164 4) u8 8) u20 20),Z3793,(R (R (R u4 Z164 4) u8 8) u20 20),(R (R (R u4 Z164 4) u8 8) u20 20)⟩,⟨Z1347,(R Z5010 u96 96),Z1347,Z1347⟩,⟨Z2151,Z5666,Z2151,Z2151⟩,⟨(R Z2781 u120 120),Z7001,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z495,(R Z4148 u96 96),Z495,Z495⟩,⟨(R u93 Z1492 93),(R Z5141 u96 96),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2251,Z5842,Z2251,Z2251⟩,⟨(R Z3048 u124 124),Z7539,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨Z601,Z4487,Z601,Z601⟩,⟨Z1763,(R (R Z5419 u86 86) u87 87),Z1763,Z1763⟩,⟨(R u109 Z2359 109),Z6382,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3335,Z7746,Z3335,Z3335⟩⟩,⟨⟨(R Z959 u20 20),(R (R Z4728 u60 60) u124 124),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1947,(R (R Z5532 u87 87) u96 96),Z1947,Z1947⟩,⟨Z2522,Z6606,Z2522,Z2522⟩,⟨Z3589,Z7846,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3649,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z1091 u86 86) u87 87),Z4928,(R (R Z1091 u86 86) u87 87),(R (R Z1091 u86 86) u87 87)⟩,⟨Z1976,(R (R (R Z5569 u60 60) u87 87) u124 124),Z1976,Z1976⟩,⟨(R u113 Z2558 113),Z6654,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u72 Z277 72),Z3874,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1380,(R (R Z5055 u60 60) u124 124),Z1380,Z1380⟩,⟨Z2180,(R Z5718 u96 96),Z2180,Z2180⟩,⟨(R u56 Z2845 56),Z7154,(R u56 Z2845 56),(R u56 Z2845 56)⟩⟩,⟨⟨Z522,Z4219,Z522,Z522⟩,⟨(R (R Z1552 u86 86) u96 96),(R (R Z5184 u60 60) u124 124),(R (R Z1552 u86 86) u96 96),(R (R Z1552 u86 86) u96 96)⟩,⟨(R Z2291 u124 124),Z6080,(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨Z3206,Z7609,Z3206,Z3206⟩⟩,⟨⟨(R Z718 u80 80),(R Z4547 u96 96),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1826,(R (R Z5457 u86 86) u96 96),Z1826,Z1826⟩,⟨(R u109 Z2412 109),Z6503,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3428,Z7776,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3710,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1172 u24 24),(R Z4964 u86 86),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z2030,(R Z5599 u96 96),Z2030,Z2030⟩,⟨(R u113 Z2614 113),Z6684,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u88 (R u72 Z382 72) 88),Z4056,(R u88 (R u72 Z382 72) 88),(R u88 (R u72 Z382 72) 88)⟩,⟨Z1416,(R Z5096 u86 86),Z1416,Z1416⟩,⟨Z2211,(R Z5745 u96 96),Z2211,Z2211⟩,⟨Z2942,Z7271,Z2942,Z2942⟩⟩,⟨⟨Z550,(R (R Z4327 u86 86) u96 96),Z550,Z550⟩,⟨(R u16 Z1612 16),(R Z5234 u87 87),(R u16 Z1612 16),(R u16 Z1612 16)⟩,⟨(R u109 Z2314 109),Z6200,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3261,Z7703,Z3261,Z3261⟩⟩,⟨⟨Z776,(R (R Z4612 u60 60) u124 124),Z776,Z776⟩,⟨Z1852,(R Z5479 u86 86),Z1852,Z1852⟩,⟨Z2478,Z6540,Z2478,Z2478⟩,⟨Z3495,Z7802,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3741,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1315,Z4990,Z1315,Z1315⟩,⟨Z2083,(R (R Z5644 u60 60) u124 124),Z2083,Z2083⟩,⟨(R u113 Z2719 113),Z6712,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z471,Z4104,Z471,Z471⟩,⟨(R u29 Z1475 29),Z5118,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2233,(R (R Z5799 u60 60) u124 124),Z2233,Z2233⟩,⟨Z2999,Z7388,Z2999,Z2999⟩⟩,⟨⟨(R u16 (R u4 Z570 4) 16),(R Z4419 u87 87),(R u16 (R u4 Z570 4) 16),(R u16 (R u4 Z570 4) 16)⟩,⟨Z1735,(R (R Z5282 u60 60) u124 124),Z1735,Z1735⟩,⟨(R u45 Z2331 45),Z6256,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R (R Z3313 u96 96) u124 124),Z7733,(R (R Z3313 u96 96) u124 124),(R (R Z3313 u96 96) u124 124)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4698 u60 60) u124 124),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u109 Z1906 109),(R Z5515 u87 87),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2509 113),Z6578,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3543,Z7826,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3806,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1352,Z5022,Z1352,Z1352⟩,⟨Z2158,(R (R Z5677 u60 60) u124 124),Z2158,Z2158⟩,⟨(R (R Z2786 u86 86) u120 120),Z7018,(R (R Z2786 u86 86) u120 120),(R (R Z2786 u86 86) u120 120)⟩⟩,⟨⟨Z499,Z4168,Z499,Z499⟩,⟨(R u93 Z1498 93),(R Z5146 u96 96),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨Z2260,(R (R Z5851 u60 60) u124 124),Z2260,Z2260⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7543,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R (R Z616 u68 68) u80 80),(R (R Z4504 u60 60) u124 124),(R (R Z616 u68 68) u80 80),(R (R Z616 u68 68) u80 80)⟩,⟨(R u39 Z1783 39),(R (R Z5425 u86 86) u87 87),(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨(R u109 Z2363 109),Z6412,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3351,Z7750,Z3351,Z3351⟩⟩,⟨⟨(R u84 Z971 84),(R Z4907 u87 87),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1951,(R (R Z5537 u87 87) u96 96),Z1951,Z1951⟩,⟨(R u49 Z2526 49),Z6612,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3595,Z7850,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3674,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1114,(R (R Z4934 u60 60) u124 124),Z1114,Z1114⟩,⟨(R u39 Z1984 39),(R Z5575 u87 87),(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u49 Z2578 49),Z6668,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z291,Z3878,Z291,Z291⟩,⟨Z1394,Z5061,Z1394,Z1394⟩,⟨Z2185,(R Z5723 u96 96),Z2185,Z2185⟩,⟨(R u56 Z2857 56),Z7166,(R u56 Z2857 56),(R u56 Z2857 56)⟩⟩,⟨⟨Z534,Z4234,Z534,Z534⟩,⟨(R u29 Z1556 29),(R (R Z5191 u60 60) u124 124),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2297 45),Z6092,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3211,Z7624,Z3211,Z3211⟩⟩,⟨⟨Z722,Z4568,Z722,Z722⟩,⟨(R u4 Z1831 4),(R (R Z5462 u86 86) u96 96),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2435,Z6516,Z2435,Z2435⟩,⟨Z3455,Z7782,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3718,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u29 Z1266 29),(R Z4969 u87 87),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u39 Z2035 39),(R Z5606 u96 96),(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨Z2626,Z6692,Z2626,Z2626⟩⟩,⟨⟨(R (R u72 (R Z401 u68 68) 72) u80 80),(R Z4067 u87 87),(R (R u72 (R Z401 u68 68) 72) u80 80),(R (R u72 (R Z401 u68 68) 72) u80 80)⟩,⟨(R (R Z1438 u20 20) u60 60),(R Z5101 u86 86),(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨Z2217,(R Z5752 u96 96),Z2217,Z2217⟩,⟨(R Z2970 u60 60),Z7286,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z557,(R Z4350 u86 86),Z557,Z557⟩,⟨(R Z1628 u24 24),Z5253,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u109 Z2318 109),Z6214,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3267,Z7710,Z3267,Z3267⟩⟩,⟨⟨(R u16 Z783 16),Z4651,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1861,(R Z5493 u86 86),Z1861,Z1861⟩,⟨(R Z2486 u80 80),Z6548,(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3503,Z7808,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3761,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1322,(R (R Z4999 u60 60) u124 124),Z1322,Z1322⟩,⟨(R u109 Z2121 109),(R (R Z5651 u60 60) u124 124),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2734,Z6982,Z2734,Z2734⟩⟩,⟨⟨Z480,Z4115,Z480,Z480⟩,⟨(R u93 Z1484 93),(R Z5127 u96 96),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2238,Z5806,Z2238,Z2238⟩,⟨(R Z3021 u60 60),Z7393,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨(R u16 (R u4 Z576 4) 16),Z4447,(R u16 (R u4 Z576 4) 16),(R u16 (R u4 Z576 4) 16)⟩,⟨Z1753,Z5296,Z1753,Z1753⟩,⟨(R u45 Z2335 45),Z6276,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3317,Z7737,Z3317,Z3317⟩⟩,⟨⟨Z900,Z4703,Z900,Z900⟩,⟨Z1930,(R (R Z5521 u87 87) u96 96),Z1930,Z1930⟩,⟨(R u113 Z2513 113),Z6585,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3568,Z7833,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3829,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1356,Z5028,Z1356,Z1356⟩,⟨Z2162,Z5697,Z2162,Z2162⟩,⟨(R u56 Z2796 56),Z7033,(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨Z503,(R (R Z4178 u60 60) u124 124),Z503,Z503⟩,⟨(R u29 Z1502 29),Z5158,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R Z2268 u60 60),(R (R Z5860 u60 60) u124 124),(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7553,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4519 u96 96),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R Z1812 u103 103),(R Z5433 u86 86),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u45 Z2383 45),Z6424,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3357,Z7760,Z3357,Z3357⟩⟩,⟨⟨(R u84 Z1017 84),Z4911,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1960,(R Z5542 u87 87),Z1960,Z1960⟩,⟨(R u49 Z2530 49),Z6617,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3615⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31680 ok31680)
