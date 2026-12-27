import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s18121 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 86871082516496) (lf 57349) (lf 57349)) (node (lf 8707655931444491223180) (lf 15570526312) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 53332287348761) (lf 8560226107782356140102) (lf 53332287348761) (lf 53332287348761)) (lf 17249067233)) (node (node (lf 79174032212100) (lf 10469507100) (lf 79174032212100) (lf 79174032212100)) (node (lf 2056381) (lf 1130537661385048152) (lf 2056381) (lf 2056381)) (lf 53332555800657) (lf 3342663)) (node (node (lf 114910844559501) (lf 9371909855430677545006) (lf 114910844559501) (lf 114910844559501)) (node (lf 1026937276495052932) (lf 7231862344203410636812) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 7449927751) (lf 3359103)) (node (node (lf 10551960982613777399822) (lf 1071941932593037320) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1071978771065159822) (lf 17181474884) (lf 1071978771065159822) (lf 1071978771065159822)) (lf 7986913395) (lf 13086752820))) (node (node (node (lf 1335435) (lf 109960827043856) (lf 1335435) (lf 1335435)) (node (lf 131404458746023) (lf 1044925283906158628) (lf 131404458746023) (lf 131404458746023)) (lf 761883) (lf 3211535)) (node (node (lf 86321394720907) (lf 10603626526) (lf 86321394720907) (lf 86321394720907)) (node (lf 4094074909) (lf 7674521149379438624776) (lf 4094074909) (lf 4094074909)) (lf 1153045214564909264) (lf 3318163)) (node (node (lf 46732801155093) (lf 954873077803057216) (lf 46732801155093) (lf 46732801155093)) (node (lf 57729259987013) (lf 7674521155976508391444) (lf 57729259987013) (lf 57729259987013)) (lf 16040960235) (lf 89620666875928)) (node (node (lf 88255274414894044026257412) (lf 936833944040112140) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 5839167571) (lf 17181769832) (lf 5839167571) (lf 5839167571)) (lf 69826975162455) (lf 139646432993344))) (node (node (node (lf 11074084997) (lf 1008900880973791256) (lf 11074084997) (lf 11074084997)) (node (lf 3288702993) (lf 140754334040102) (lf 3288702993) (lf 3288702993)) (lf 1663131) (lf 3408159)) (node (node (lf 87420906365067) (lf 9371954882630858309662) (lf 87420906365067) (lf 87420906365067)) (node (lf 2089151) (lf 1153012773199069192) (lf 2089151) (lf 2089151)) (lf 1990887) (lf 3228009)) (node (node (lf 10671546515) (lf 9371900862525073948744) (lf 10671546515) (lf 10671546515)) (node (lf 57729796874249) (lf 1153011674626949142) (lf 57729796874249) (lf 57729796874249)) (lf 1958119) (lf 117653516083224)) (node (node (lf 7046750217) (lf 1130522263658627092) (lf 7046750217) (lf 7046750217)) (node (lf 134704470204565) (lf 8560181053094384680996) (lf 134704470204565) (lf 134704470204565)) (lf 17114783959) (lf 15033720928))) (node (node (node (lf 9597689991) (lf 14362001432) (lf 9597689991) (lf 9597689991)) (node (lf 1564839) (lf 1044942876092203076) (lf 1564839) (lf 1564839)) (lf 6510338079) (lf 3375425)) (node (node (lf 1187857) (lf 9371909854331165917228) (lf 1187857) (lf 1187857)) (node (lf 1663171) (lf 8560226073697495678984) (lf 1663171) (lf 1663171)) (lf 15906709733) (lf 3277173)) (node (node (lf 253979) (lf 10402988040) (lf 253979) (lf 253979)) (node (lf 8560226109437932765320) (lf 114360350015526) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 16040730801) (lf 900827138461597726)) (node (node (lf 26941055082509) (lf 11007123492) (lf 26941055082509) (lf 26941055082509)) (node (lf 119311441748167) (lf 8560172052492199690288) (lf 119311441748167) (lf 119311441748167)) (lf 2056435) (lf 702640708586242064)))) (node (node (node (node (lf 286739) (lf 94567664025616) (lf 286739) (lf 286739)) (node (lf 26941189316623) (lf 15973179502) (lf 26941189316623) (lf 26941189316623)) (node (lf 53332287234073) (lf 1153049061915164752) (lf 53332287234073) (lf 53332287234073)) (lf 3195139)) (node (node (lf 109960827576454) (lf 7822320292945868685340) (lf 109960827576454) (lf 109960827576454)) (node (lf 1466539) (lf 1130534363923857512) (lf 1466539) (lf 1466539)) (lf 1585320401457315920) (lf 3244369)) (node (node (lf 936845489248256140) (lf 139646432968756) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 98531217821732469624815622) (lf 90169483231246) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 15638257863) (lf 3506559)) (node (node (lf 999903581552459918) (lf 140754333794312) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 53331750363153) (lf 135253218738246) (lf 53331750363153) (lf 53331750363153)) (lf 16577880275) (lf 123158389325876))) (node (node (node (lf 7158066364012550996100) (lf 123154966773776) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8781442908838841073806) (lf 882796796832153638) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 1810643) (lf 3162391)) (node (node (lf 95117487743109) (lf 1008893184392560670) (lf 95117487743109) (lf 95117487743109)) (node (lf 499741) (lf 107761266884616) (lf 499741) (lf 499741)) (lf 827459) (lf 3473761)) (node (node (lf 117108525670533) (lf 17046683712) (lf 117108525670533) (lf 117108525670533)) (node (lf 44535120453641) (lf 118757188632596) (lf 44535120453641) (lf 44535120453641)) (lf 1639370194860933164) (lf 10939269144)) (node (node (lf 125355399856260) (lf 1098963530625744908) (lf 125355399856260) (lf 125355399856260)) (node (lf 16309215443) (lf 17181818990) (lf 16309215443) (lf 16309215443)) (lf 1684411689229664342) (lf 954873077803057219))) (node (node (node (lf 13221601413) (lf 109955995041816) (lf 13221601413) (lf 13221601413)) (node (lf 11879702673) (lf 1130531061630828592) (lf 11879702673) (lf 11879702673)) (lf 794717) (lf 3326245)) (node (node (lf 96216999387271) (lf 8264925065921484406828) (lf 96216999387271) (lf 96216999387271)) (node (lf 1441187619047702576) (lf 9002803816279254106120) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 1990819) (lf 3244397)) (node (node (lf 118208171532423) (lf 123159664394326) (lf 118208171532423) (lf 118208171532423)) (node (lf 119311039013063) (lf 96768029491236) (lf 119311039013063) (lf 119311039013063)) (lf 1958063) (lf 139651063988248)) (node (node (lf 7046832137) (lf 1107970730417373204) (lf 7046832137) (lf 7046832137)) (node (lf 9002984002601856041108) (lf 1153049058962374692) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 2023657) (lf 17046683715))) (node (node (node (lf 10134610055) (lf 1144030862041055256) (lf 10134610055) (lf 10134610055)) (node (lf 1107989973884518550) (lf 1130537660042870852) (lf 1107989973884518550) (lf 1107989973884518550)) (lf 15101321431) (lf 3506497)) (node (node (lf 44531361898505) (lf 11677466670) (lf 44531361898505) (lf 44531361898505)) (node (lf 11953868501719538221060) (lf 1153049057083326472) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 15906676933) (lf 3277175)) (node (node (lf 1269899) (lf 1130494775062216712) (lf 1269899) (lf 1269899)) (node (lf 1663051) (lf 135251071254566) (lf 1663051) (lf 1663051)) (lf 17248919761) (lf 963857187447791646)) (node (node (lf 90671650296583557193433100) (lf 11812429872) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 118211661586583) (lf 9003056039848619868208) (lf 118211661586583) (lf 118211661586583)) (lf 208914457788476) (lf 900799095143333904)))) (node (node (node (node (lf 1204357) (lf 79169132593168) (lf 1204357) (lf 1204357)) (node (lf 91277957943850287122169870) (lf 2097307) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 14564384981) (lf 3350935)) (node (node (lf 9597722763) (lf 123155772080156) (lf 9597722763) (lf 9597722763)) (node (lf 2056363) (lf 1130534364192292972) (lf 2056363) (lf 2056363)) (lf 141302345490641) (lf 3539285)) (node (node (lf 1543675923) (lf 14227767348) (lf 1543675923) (lf 1543675923)) (node (lf 118210990497927) (lf 118756785979406) (lf 118210990497927) (lf 118210990497927)) (lf 16577781959) (lf 734173610343907344)) (node (node (lf 319523) (lf 10403020812) (lf 319523) (lf 319523)) (node (lf 1712329) (lf 135253889826896) (lf 1712329) (lf 1712329)) (lf 7852564533) (lf 1335360))) (node (node (node (lf 4630585349) (lf 10469212184) (lf 4630585349) (lf 4630585349)) (node (lf 1450033) (lf 1130522264866586662) (lf 1450033) (lf 1450033)) (lf 1827027) (lf 3424537)) (node (node (lf 774698310208405636) (lf 7896107270340352737310) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 4362592303) (lf 129751499767816) (lf 4362592303) (lf 4362592303)) (lf 942187) (lf 3162467)) (node (node (lf 116558702747780) (lf 1008923970718318656) (lf 116558702747780) (lf 116558702747780)) (node (lf 48933703852101) (lf 17181081620) (lf 48933703852101) (lf 48933703852101)) (lf 1957999) (lf 109955995164696)) (node (node (lf 11745419399) (lf 1044920335231418382) (lf 11745419399) (lf 11745419399)) (node (lf 48933972254741) (lf 7231871364596804927524) (lf 48933972254741) (lf 48933972254741)) (lf 2023667) (lf 1144024264971190339))) (node (node (node (lf 1105927) (lf 524312) (lf 1105927) (lf 1105927)) (node (lf 1990835) (lf 1130537658700693552) (lf 1990835) (lf 1990835)) (lf 761885) (lf 3391789)) (node (node (lf 11745239183) (lf 11543248940) (lf 11745239183) (lf 11745239183)) (node (lf 175926223028272) (lf 7969876220142187741192) (lf 175926223028272) (lf 175926223028272)) (lf 7852597349) (lf 3162479)) (node (node (lf 13745439023113) (lf 9371954912317672259668) (lf 13745439023113) (lf 13745439023113)) (node (lf 128107132035269) (lf 118758262374436) (lf 128107132035269) (lf 128107132035269)) (lf 17114718383) (lf 900827138327379996)) (node (node (lf 1400875) (lf 1130494776001740822) (lf 1400875) (lf 1400875)) (node (lf 65426915254355) (lf 7969786164642314584102) (lf 65426915254355) (lf 65426915254355)) (lf 2007273) (lf 1144030864524427348))) (node (node (node (lf 13356032135) (lf 8264852999531353325596) (lf 13356032135) (lf 13356032135)) (node (lf 516147) (lf 1130517868967493702) (lf 516147) (lf 516147)) (lf 1827031) (lf 3195205)) (node (node (lf 44533509398541) (lf 1144009971319963694) (lf 44533509398541) (lf 44533509398541)) (node (lf 125908377215173) (lf 91268860657676) (lf 125908377215173) (lf 125908377215173)) (lf 15369543845) (lf 3187075)) (node (node (lf 121508719730837) (lf 891797947497889800) (lf 121508719730837) (lf 121508719730837)) (node (lf 14027415751) (lf 127555160834096) (lf 14027415751) (lf 14027415751)) (lf 17248886961) (lf 13087637548)) (node (node (lf 103915728511141) (lf 13288128539) (lf 103915728511141) (lf 103915728511141)) (node (lf 9076798002144061571222) (lf 1153030369411907652) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 1720444884026638398) (lf 5829873768000938803216)))) (node (node (node (node (lf 1204359) (lf 9664200720) (lf 1204359) (lf 1204359)) (node (lf 97318524477583) (lf 882795697320525860) (lf 97318524477583) (lf 97318524477583)) (lf 14564368585) (lf 3178761)) (node (node (lf 1155085) (lf 8264916051025648255006) (lf 1155085) (lf 1155085)) (node (lf 4362575917) (lf 76974940848136) (lf 4362575917) (lf 4362575917)) (lf 141302345441489) (lf 3359067)) (node (node (lf 1220629) (lf 1008922871206674484) (lf 1220629) (lf 1220629)) (node (lf 8486466154191170060422) (lf 17181032462) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 1908967) (lf 13087408144)) (node (node (lf 1368227) (lf 792718755963994124) (lf 1368227) (lf 1368227)) (node (lf 1712273) (lf 17181638744) (lf 1712273) (lf 1712273)) (lf 16443547861) (lf 116553870237760))) (node (node (node (lf 4630683653) (lf 1008893184392282136) (lf 4630683653) (lf 4630683653)) (node (lf 4362477615) (lf 1130533259983028262) (lf 4362477615) (lf 4362477615)) (lf 1728715) (lf 3473693)) (node (node (lf 25840603766799) (lf 139648580960286) (lf 25840603766799) (lf 25840603766799)) (node (lf 8523341871) (lf 7969732104954111623176) (lf 8523341871) (lf 8523341871)) (lf 1990885) (lf 3309923)) (node (node (lf 47830836387863) (lf 117661166649416) (lf 47830836387863) (lf 47830836387863)) (node (lf 48933166948361) (lf 108861718052886) (lf 48933166948361) (lf 48933166948361)) (lf 17114718443) (lf 548888)) (node (node (lf 2617548809) (lf 738675560972320788) (lf 2617548809) (lf 2617548809)) (node (lf 102762089264516544363790356) (lf 7969786163542802956324) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 16577781975) (lf 14228676692))) (node (node (node (lf 2617368583) (lf 13422362648) (lf 2617368583) (lf 2617368583)) (node (lf 11363464594523139899412) (lf 1130512371275055172) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 123160135106716) (lf 3424565)) (node (node (lf 10671480967) (lf 123156845821996) (lf 10671480967) (lf 10671480967)) (node (lf 614467) (lf 7969885227341442498568) (lf 614467) (lf 614467)) (lf 7315693637) (lf 3285391)) (node (node (lf 1261021641035644936) (lf 1130481580922486792) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 119311039013001) (lf 134151425392676) (lf 119311039013001) (lf 119311039013001)) (lf 17248936169) (lf 86865915412510)) (node (node (lf 15772000427) (lf 1130522263792844822) (lf 15772000427) (lf 15772000427)) (node (lf 65426781003799) (lf 8560262118987189125158) (lf 65426781003799) (lf 65426781003799)) (lf 2105561) (lf 1008923977362178134))) (node (node (node (lf 4899086345) (lf 7379481341585722294300) (lf 4899086345) (lf 4899086345)) (node (lf 1564861) (lf 140754334302278) (lf 1564861) (lf 1564861)) (lf 1826975) (lf 3211591)) (node (node (lf 97316511015053) (lf 117659421818926) (lf 97316511015053) (lf 97316511015053)) (node (lf 1026937276696404162) (lf 114358605185036) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 7986815079) (lf 3416479)) (node (node (lf 990895282651873420) (lf 1130522262853320712) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 16040648847) (lf 114362363281476) (lf 16040648847) (lf 16040648847)) (lf 1071986469257216176) (lf 13087653934)) (node (node (lf 130304812884133) (lf 16846028880) (lf 130304812884133) (lf 130304812884133)) (node (lf 1777753) (lf 8560262135479863541828) (lf 1777753) (lf 1777753)) (lf 9445881521099197104318) (lf 7822122127965194256400))))) (node (node (node (node (node (lf 90117) (lf 9371657637358869921808) (lf 90117) (lf 90117)) (node (lf 8707709976289488486540) (lf 16846225512) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 48934106505241) (lf 8560262136579375169606) (lf 48934106505241) (lf 48934106505241)) (lf 2105569)) (node (node (lf 900799099506311300) (lf 1008892084880932892) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1564843) (lf 1130538760896692312) (lf 1564843) (lf 1564843)) (lf 12986944728738600517712) (lf 3293515)) (node (node (lf 114910844559497) (lf 9371954891426951331886) (lf 114910844559497) (lf 114910844559497)) (node (lf 1630279) (lf 7969732107153134878732) (lf 1630279) (lf 1630279)) (lf 7986798663) (lf 3383707)) (node (node (lf 855771350710796430) (lf 1130534357481406472) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1071978771065127054) (lf 114362497499206) (lf 1071978771065127054) (lf 1071978771065127054)) (lf 7986896979) (lf 109962102112308))) (node (node (node (lf 1597579) (lf 7822320286348798918672) (lf 1597579) (lf 1597579)) (node (lf 131403384938639) (lf 1062939682415673380) (lf 131403384938639) (lf 131403384938639)) (lf 778323) (lf 3244303)) (node (node (lf 95117487743115) (lf 1008893184392462366) (lf 95117487743115) (lf 95117487743115)) (node (lf 499765) (lf 90169080578056) (lf 499765) (lf 499765)) (lf 1153045214430691536) (lf 3375457)) (node (node (lf 29139004465157) (lf 14227767360) (lf 29139004465157) (lf 29139004465157)) (node (lf 40136939708425) (lf 90169885884436) (lf 40136939708425) (lf 40136939708425)) (lf 9224444023324234301610) (lf 86865915133976)) (node (node (lf 94569074278532) (lf 1044920335097200652) (lf 94569074278532) (lf 94569074278532)) (node (lf 14430150867) (lf 130857722298476) (lf 14430150867) (lf 14430150867)) (lf 13798732086116386390102) (lf 139651063988288))) (node (node (node (lf 13221568645) (lf 900815587817930776) (lf 13221568645) (lf 13221568645)) (node (lf 35737416605713) (lf 1130511270421233712) (lf 35737416605713) (lf 35737416605713)) (lf 9224371956932425629850) (lf 3440927)) (node (node (lf 96216999387275) (lf 783720897457799212) (lf 96216999387275) (lf 96216999387275)) (node (lf 12819226783) (lf 7231916385199915925512) (lf 12819226783) (lf 12819226783)) (lf 1990891) (lf 3309929)) (node (node (lf 118208171532435) (lf 117661971955796) (lf 118208171532435) (lf 118208171532435)) (node (lf 57730333745161) (lf 7969930271034297679894) (lf 57730333745161) (lf 57730333745161)) (lf 16040911023) (lf 123151745310744)) (node (node (lf 3288637449) (lf 1044920335634071572) (lf 3288637449) (lf 3288637449)) (node (lf 9003002018649834406084) (lf 1153030367264423972) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 2023669) (lf 15033172035))) (node (node (node (lf 10134560903) (lf 15033171992) (lf 10134560903) (lf 10134560903)) (node (lf 1368215) (lf 1130531062973005892) (lf 1368215) (lf 1368215)) (lf 8523604055) (lf 3408193)) (node (node (lf 26939175854093) (lf 9371954890327439704108) (lf 26939175854093) (lf 26939175854093)) (node (lf 1728707) (lf 1153035862943596552) (lf 1728707) (lf 1728707)) (lf 15638241477) (lf 3162487)) (node (node (lf 1286299) (lf 16845438984) (lf 1286299) (lf 1286299)) (node (lf 8560262138234951729288) (lf 127554489745446) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 17248919785) (lf 10940039198)) (node (node (lf 59926672416805) (lf 16845668388) (lf 59926672416805) (lf 59926672416805)) (node (lf 122610110881991) (lf 7969930285327948841008) (lf 122610110881991) (lf 122610110881991)) (lf 2056427) (lf 711647907975200784)))) (node (node (node (node (lf 548883) (lf 8264916043329066860560) (lf 548883) (lf 548883)) (node (lf 61026184060967) (lf 16846274670) (lf 61026184060967) (lf 61026184060967)) (lf 12691792317210438565960) (lf 3219847)) (node (node (lf 109960827576452) (lf 9371846795140289593372) (lf 109960827576452) (lf 109960827576452)) (node (lf 1466523) (lf 1130537662458789992) (lf 1466523) (lf 1466523)) (lf 1585320401323098192) (lf 3260753)) (node (node (lf 936845489248256136) (lf 13422362676) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 14430052551) (lf 91268994875406) (lf 14430052551) (lf 14430052551)) (lf 15638257831) (lf 3539327)) (node (node (lf 8191210140077751713934) (lf 1130481581190922252) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 184723389874192) (lf 17181491270) (lf 184723389874192) (lf 184723389874192)) (lf 9224480056519836713138) (lf 139646432993332))) (node (node (node (lf 1089541) (lf 139647641436176) (lf 1089541) (lf 1089541)) (node (lf 8781505959783715651726) (lf 1130511269750145062) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 1810635) (lf 3277079)) (node (node (lf 95118293082253) (lf 1144001175226941470) (lf 95118293082253) (lf 95118293082253)) (node (lf 12684992669) (lf 114358336749576) (lf 12684992669) (lf 12684992669)) (lf 876647) (lf 3490145)) (node (node (lf 85771907383428) (lf 963886874261880896) (lf 85771907383428) (lf 85771907383428)) (node (lf 57730333745223) (lf 127553281785876) (lf 57730333745223) (lf 57730333745223)) (lf 15906726061) (lf 4496818200)) (node (node (lf 1026915284114751620) (lf 1130537656284774412) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14430134419) (lf 135256305746036) (lf 14430134419) (lf 14430134419)) (lf 1684415537855905878) (lf 954873085252239432))) (node (node (node (lf 11074183301) (lf 426008) (lf 11074183301) (lf 11074183301)) (node (lf 11879686289) (lf 1062946279485440048) (lf 11879686289) (lf 11879686289)) (lf 6510321693) (lf 3227943)) (node (node (lf 9731956871) (lf 11543150636) (lf 9731956871) (lf 9731956871)) (node (lf 1441187619047702576) (lf 1153018270757289992) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 8929278100447367282850) (lf 3260781)) (node (node (lf 14429708439) (lf 139652339056726) (lf 14429708439) (lf 14429708439)) (node (lf 114912455614601) (lf 107763145932836) (lf 114912455614601) (lf 114912455614601)) (lf 17114718443) (lf 878288799225069596)) (node (node (lf 1333091880531165192) (lf 140754333892628) (lf 1333091880531165192) (lf 1333091880531165192)) (node (lf 9003002017000365523092) (lf 1153055656032239652) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 2023641) (lf 17047249022))) (node (node (node (lf 11208351879) (lf 1008923970718318616) (lf 11208351879) (lf 11208351879)) (node (lf 516157) (lf 1107993270875504708) (lf 516157) (lf 516157)) (lf 1843423) (lf 3522881)) (node (node (lf 44533509398543) (lf 954858784151830574) (lf 44533509398543) (lf 44533509398543)) (node (lf 11953940559313576148996) (lf 78074720927756) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 15906676901) (lf 3309943)) (node (node (lf 10478164998020038606868) (lf 1130500272620437512) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1486246156182241290) (lf 17181229094) (lf 1486246156182241290) (lf 1486246156182241290)) (lf 17248919729) (lf 1144001175226966046)) (node (node (lf 90673421238059478307651620) (lf 16845766704) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 135804116066455) (lf 7674737355146901635140) (lf 135804116066455) (lf 135804116066455)) (lf 1711431637323710524) (lf 9663873040)))) (node (node (node (node (lf 1335429) (lf 900799095143563280) (lf 1335429) (lf 1335429)) (node (lf 97318524510375) (lf 2097403) (lf 97318524510375) (lf 97318524510375)) (lf 15101272279) (lf 3449251)) (node (node (lf 13624254603) (lf 139648446742556) (lf 13624254603) (lf 13624254603)) (node (lf 2056347) (lf 1130537662727225452) (lf 2056347) (lf 2056347)) (lf 123709890961617) (lf 3359063)) (node (node (lf 10134659219) (lf 14362001460) (lf 10134659219) (lf 10134659219)) (node (lf 15503909063) (lf 127552879132686) (lf 15503909063) (lf 15503909063)) (lf 15503777959) (lf 89619861766160)) (node (node (lf 352291) (lf 738675560435449868) (lf 352291) (lf 352291)) (node (lf 14027399313) (lf 17181573200) (lf 14027399313) (lf 14027399313)) (lf 7852433461) (lf 548928))) (node (node (node (lf 1409392645) (lf 1008892084880637976) (lf 1409392645) (lf 1409392645)) (node (lf 3288719405) (lf 1044926383417786406) (lf 3288719405) (lf 3288719405)) (lf 1827019) (lf 3375389)) (node (node (lf 774704907278172292) (lf 116558836432926) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 4362592287) (lf 134149546344456) (lf 4362592287) (lf 4362592287)) (lf 942147) (lf 3195235)) (node (node (lf 1237015) (lf 1144031961552699456) (lf 1237015) (lf 1237015)) (node (lf 57729796874309) (lf 7969930269934786052116) (lf 57729796874309) (lf 57729796874309)) (lf 69826438324271) (lf 109964249595928)) (node (node (lf 15503581351) (lf 1130531059349127182) (lf 15503581351) (lf 15503581351)) (node (lf 64327403610133) (lf 7969741127546529169444) (lf 64327403610133) (lf 64327403610133)) (lf 17114783975) (lf 1144024269602144328))) (node (node (node (lf 2617319431) (lf 116553870213144) (lf 2617319431) (lf 2617319431)) (node (lf 64324987412517) (lf 1130538758212337712) (lf 64324987412517) (lf 64324987412517)) (lf 15101305045) (lf 3457325)) (node (node (lf 10671480971) (lf 1008900880973955116) (lf 10671480971) (lf 10671480971)) (node (lf 175926223011888) (lf 8560172030501967134728) (lf 175926223011888) (lf 175926223011888)) (lf 7047258181) (lf 3211631)) (node (node (lf 48929945346069) (lf 9371954913417183887446) (lf 48929945346069) (lf 48929945346069)) (node (lf 114912455598217) (lf 127554355527716) (lf 114912455598217) (lf 114912455598217)) (lf 16040960233) (lf 10469531676)) (node (node (lf 3154485291) (lf 1130500273559961622) (lf 3154485291) (lf 3154485291)) (node (lf 65426915254343) (lf 9002803832771928522790) (lf 65426915254343) (lf 65426915254343)) (lf 2007257) (lf 1144030862041055299))) (node (node (node (lf 1122313) (lf 9371657643955939688476) (lf 1122313) (lf 1122313)) (node (lf 516123) (lf 1044943975603830854) (lf 516123) (lf 516123)) (lf 17114587351) (lf 3227973)) (node (node (lf 44533509398537) (lf 109962840309806) (lf 44533509398537) (lf 44533509398537)) (node (lf 117111478853765) (lf 96766418878476) (lf 117111478853765) (lf 117111478853765)) (lf 9003074085041038983332) (lf 3219847)) (node (node (lf 846763051944411276) (lf 936833943771676680) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 16040730823) (lf 135251742343216) (lf 16040730823) (lf 16040730823)) (lf 15638077617) (lf 107214061174830)) (node (node (lf 97318390243469) (lf 13288824902) (lf 97318390243469) (lf 97318390243469)) (node (lf 9076770979996205891734) (lf 7969930296323065118788) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 9445881521099734106334) (lf 702640710196887568)))) (node (node (node (node (lf 1335431) (lf 954842291477413904) (lf 1335431) (lf 1335431)) (node (lf 131403519221927) (lf 891802896575283236) (lf 131403519221927) (lf 131403519221927)) (lf 15101272265) (lf 3211529)) (node (node (lf 15944059559947) (lf 7895990176750040891422) (lf 15944059559947) (lf 15944059559947)) (node (lf 4362575901) (lf 78074452492296) (lf 4362575901) (lf 4362575901)) (lf 1013431976714764496) (lf 3391835)) (node (node (lf 29139004465171) (lf 1008923970718318644) (lf 29139004465171) (lf 29139004465171)) (node (lf 1646665) (lf 7231862345302922264590) (lf 1646665) (lf 1646665)) (lf 1908965) (lf 963859940119330832)) (node (node (lf 1400995) (lf 1130500272888872972) (lf 1400995) (lf 1400995)) (node (lf 15101206729) (lf 129757942218856) (lf 15101206729) (lf 15101206729)) (lf 134706416615636) (lf 116561319460928))) (node (node (node (lf 4630814725) (lf 1144001175226662936) (lf 4630814725) (lf 4630814725)) (node (lf 3288719377) (lf 1130534359494672422) (lf 3288719377) (lf 3288719377)) (lf 2056403) (lf 3490077)) (node (node (lf 9961376916589078724614) (lf 9371900839435329765406) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 8523341855) (lf 8560027915313891016712) (lf 8523341855) (lf 8523341855)) (lf 1876163) (lf 3342691)) (node (node (lf 47830433718279) (lf 123158724870216) (lf 47830433718279) (lf 47830433718279)) (node (lf 57729259970569) (lf 135249997512726) (lf 57729259970569) (lf 57729259970569)) (lf 1958123) (lf 1597464)) (node (node (lf 7046750245) (lf 747682760227078164) (lf 7046750245) (lf 7046750245)) (node (lf 102762974726248130400632852) (lf 7305793448880598712356) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 2023655) (lf 14362001443))) (node (node (node (lf 4764852231) (lf 954873077803057176) (lf 4764852231) (lf 4764852231)) (node (lf 11363716799950764785684) (lf 1130517868833275972) (lf 11363716799950764785684) (lf 11363716799950764785684)) (lf 1826911) (lf 3359035)) (node (node (lf 11745222791) (lf 139649520484396) (lf 11745222791) (lf 11745222791)) (node (lf 680003) (lf 8560181037701221892104) (lf 680003) (lf 680003)) (lf 7315693605) (lf 3482023)) (node (node (lf 1261056275853262856) (lf 698139315229851656) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 128107668906121) (lf 135250937036836) (lf 128107668906121) (lf 128107668906121)) (lf 16040927409) (lf 107212987432990)) (node (node (lf 11745452171) (lf 1130537656955863062) (lf 11745452171) (lf 11745452171)) (node (lf 65426780905495) (lf 1153049059096592422) (lf 65426780905495) (lf 65426780905495)) (lf 1908953) (lf 1144031961552699459))) (node (node (node (lf 4899151881) (lf 9371729701549977747484) (lf 4899151881) (lf 4899151881)) (node (lf 1548467) (lf 1044949473161969744) (lf 1548467) (lf 1548467)) (lf 17114587295) (lf 3227975)) (node (node (lf 97316511015049) (lf 123156980039726) (lf 97316511015049) (lf 97316511015049)) (node (lf 954873085387358340) (lf 118756651761676) (lf 954873085387358340) (lf 954873085387358340)) (lf 7047274567) (lf 3441021)) (node (node (lf 8117414155484147122316) (lf 1044920334828765192) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1071978771065159878) (lf 118760409858116) (lf 1071978771065159878) (lf 1071978771065159878)) (lf 1153052362329948336) (lf 1144009973803499566)) (node (node (lf 130303739076749) (lf 14496784472) (lf 130303739076749) (lf 130303739076749)) (node (lf 53332287348821) (lf 1153040265016705092) (lf 53332287348821) (lf 53332287348821)) (lf 9408965512754617893054) (lf 9371648630159615164432))))) (node (node (node (node (node (lf 548871) (lf 6420241635954756255760) (lf 548871) (lf 548871)) (node (lf 8707709976289488437388) (lf 15838961772) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 53332287332425) (lf 1153040265150922822) (lf 53332287332425) (lf 53332287332425)) (lf 3162371)) (node (node (lf 900799099506311300) (lf 1144000075715313692) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1564827) (lf 140754334449752) (lf 1564827) (lf 1564827)) (lf 1585320401457348696) (lf 3178833)) (node (node (lf 936828446616682632) (lf 524340) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 12027736550504451858498) (lf 8560027917512914272268) (lf 12027736550504451858498) (lf 12027736550504451858498)) (lf 6912794663) (lf 3408255)) (node (node (lf 999886538786652302) (lf 1130537656016338952) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1071978770662473870) (lf 118760544075846) (lf 1071978770662473870) (lf 1071978770662473870)) (lf 7986896947) (lf 1335348))) (node (node (node (lf 1335443) (lf 116557896908816) (lf 1335443) (lf 1335443)) (node (lf 7010555477762724118670) (lf 1107975678689460260) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 12765570287955020955674) (lf 3457297)) (node (node (lf 95118293049483) (lf 1144001175226843166) (lf 95118293049483) (lf 95118293049483)) (node (lf 4094009373) (lf 91268592222216) (lf 4094009373) (lf 4094009373)) (lf 843877) (lf 3408225)) (node (node (lf 46732801187861) (lf 14362001472) (lf 46732801187861) (lf 46732801187861)) (node (lf 48933703852103) (lf 108861583835156) (lf 48933703852103) (lf 48933703852103)) (lf 1941613) (lf 94568939094040)) (node (node (lf 125355869642914) (lf 1130531059214909452) (lf 125355869642914) (lf 125355869642914)) (node (lf 16309199059) (lf 135255768875116) (lf 16309199059) (lf 16309199059)) (lf 1684415537856004198) (lf 13423370312))) (node (node (node (lf 10000375941) (lf 11677319192) (lf 10000375941) (lf 10000375941)) (node (lf 4362477585) (lf 1130512369932877872) (lf 4362477585) (lf 4362477585)) (lf 1810525) (lf 3490079)) (node (node (lf 9731956875) (lf 95669054717996) (lf 9731956875) (lf 9731956875)) (node (lf 17114325167) (lf 7674638242969750470664) (lf 17114325167) (lf 17114325167)) (lf 1925315) (lf 3178861)) (node (node (lf 14429642899) (lf 123159530176596) (lf 14429642899) (lf 14429642899)) (node (lf 128106595147973) (lf 1153040261929697302) (lf 128106595147973) (lf 128106595147973)) (lf 2089199) (lf 123158389325848)) (node (node (lf 7046832165) (lf 1130531059751780372) (lf 7046832165) (lf 7046832165)) (node (lf 8117540287063797563540) (lf 8560262117887677497380) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 17249001705) (lf 15033983072))) (node (node (node (lf 11208302727) (lf 17046683672) (lf 11208302727) (lf 11208302727)) (node (lf 2023591) (lf 1130533261996294212) (lf 2023591) (lf 2023591)) (lf 6376054815) (lf 3440961)) (node (node (lf 44531361898509) (lf 900815587817979950) (lf 44531361898509) (lf 44531361898509)) (node (lf 1613893) (lf 8560262102494514708488) (lf 1613893) (lf 1613893)) (lf 15638241445) (lf 3211639)) (node (node (lf 1302683) (lf 738675560167014408) (lf 1302683) (lf 1302683)) (node (lf 8560262142083443769480) (lf 129753513033766) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 15906709713) (lf 13087522846)) (node (node (lf 59926672416781) (lf 11141341222) (lf 59926672416781) (lf 59926672416781)) (node (lf 135804250415303) (lf 8560226095687728234544) (lf 135804250415303) (lf 135804250415303)) (lf 208914994790460) (lf 79168327057424)))) (node (node (node (node (lf 77978150488493595035746308) (lf 783705504295010320) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 61026184060943) (lf 16510050422) (lf 61026184060943) (lf 61026184060943)) (lf 123709622509781) (lf 3227907)) (node (node (lf 1006739467) (lf 116558702215196) (lf 1006739467) (lf 1006739467)) (node (lf 2056371) (lf 1130538761970434152) (lf 2056371) (lf 2056371)) (lf 123710025179345) (lf 3391829)) (node (node (lf 936845489248239752) (lf 954873077803057204) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 13490512007) (lf 96766553096206) (lf 13490512007) (lf 13490512007)) (lf 16040911047) (lf 89619861536784)) (node (node (lf 1335331) (lf 698139315498287116) (lf 1335331) (lf 1335331)) (node (lf 1513262256791027728) (lf 118761215164496) (lf 1513262256791027728) (lf 1513262256791027728)) (lf 2007157) (lf 109964249595968))) (node (node (node (lf 872488965) (lf 9371900831738748370960) (lf 872488965) (lf 872488965)) (node (lf 8781505959783715618958) (lf 936839992360697894) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 2056413) (lf 3326231)) (node (node (lf 95118293049477) (lf 109961766567966) (lf 95118293049477) (lf 95118293049477)) (node (lf 12684984476) (lf 118756383326216) (lf 12684984476) (lf 12684984476)) (lf 942183) (lf 3514795)) (node (node (lf 116558702747794) (lf 1008922871206674496) (lf 116558702747794) (lf 116558702747794)) (node (lf 48933166964745) (lf 134150351650836) (lf 48933166964745) (lf 48933166964745)) (lf 15906676909) (lf 13086752792)) (node (node (lf 1368103) (lf 140747891376140) (lf 1368103) (lf 1368103)) (node (lf 1744981) (lf 17181868148) (lf 1744981) (lf 1744981)) (lf 17114783987) (lf 963880277192015939))) (node (node (node (lf 13221666949) (lf 123151745187864) (lf 13221666949) (lf 13221666949)) (node (lf 97318457409680) (lf 1130533260654116912) (lf 97318457409680) (lf 97318457409680)) (lf 761941) (lf 3326247)) (node (node (lf 96217938927759) (lf 954857684640104492) (lf 96217938927759) (lf 96217938927759)) (node (lf 175926223028284) (lf 7305793433487435923464) (lf 175926223028284) (lf 175926223028284)) (lf 1876069) (lf 3309933)) (node (node (lf 14429642887) (lf 139653010145376) (lf 14429642887) (lf 14429642887)) (node (lf 119310502125705) (lf 108862657576996) (lf 119310502125705) (lf 119310502125705)) (lf 16040943791) (lf 89620667072540)) (node (node (lf 1333122667527847944) (lf 16845553686) (lf 1333122667527847944) (lf 1333122667527847944)) (node (lf 9003002018649834291348) (lf 1153056755543883812) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 17248985321) (lf 963886874261880899))) (node (node (node (lf 13355835527) (lf 1144037459110920216) (lf 13355835527) (lf 13355835527)) (node (lf 499755) (lf 1130538759554515012) (lf 499755) (lf 499755)) (lf 17114603743) (lf 3547567)) (node (node (lf 26939175837705) (lf 963865983540789294) (lf 26939175837705) (lf 26939175837705)) (node (lf 97926681115941660810297348) (lf 6051207673089068548108) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 16443547845) (lf 3342711)) (node (node (lf 10478164998020038606860) (lf 882790748243132424) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1925323) (lf 114361021104176) (lf 1925323) (lf 1925323)) (lf 15906513073) (lf 94568939257900)) (node (node (lf 97318390292645) (lf 13154607172) (lf 97318390292645) (lf 97318390292645)) (node (lf 9076798002144061571270) (lf 7969885260326791331908) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 2089087) (lf 954842291477086224)))) (node (node (node (node (lf 1597573) (lf 954842291477315600) (lf 1597573) (lf 1597573)) (node (lf 97318524510351) (lf 747687708499165220) (lf 97318524510351) (lf 97318524510351)) (lf 14564384969) (lf 3514795)) (node (node (lf 13624270987) (lf 8265096193911231774748) (lf 13624270987) (lf 13624270987)) (node (lf 9224227824150015983770) (lf 1130537662861443182) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 141302345474265) (lf 3424599)) (node (node (lf 14161191059) (lf 15033172020) (lf 14161191059) (lf 14161191059)) (node (lf 14430036103) (lf 129751902421006) (lf 14430036103) (lf 14430036103)) (lf 1908841) (lf 89619861864464)) (node (node (lf 417827) (lf 747682759690207244) (lf 417827) (lf 417827)) (node (lf 1843409) (lf 127557845188696) (lf 1843409) (lf 1843409)) (lf 13724904574675183108148) (lf 1597504))) (node (node (node (lf 2483134469) (lf 10603446296) (lf 2483134469) (lf 2483134469)) (node (lf 35737416622125) (lf 1130531060959739942) (lf 35737416622125) (lf 35737416622125)) (lf 2056415) (lf 3391773)) (node (node (lf 1171471) (lf 117658348077086) (lf 1171471) (lf 1171471)) (node (lf 8523358271) (lf 135249057988616) (lf 8523358271) (lf 8523358271)) (lf 106994141370981130044981282) (lf 3228003)) (node (node (lf 17044108140563) (lf 1144037459110920256) (lf 17044108140563) (lf 17044108140563)) (node (lf 44535120437257) (lf 1153040261795479572) (lf 44535120437257) (lf 44535120437257)) (lf 69826438291503) (lf 286744)) (node (node (lf 1035923583015338118) (lf 1130485979774369812) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 64327135043605) (lf 8560036937906308562980) (lf 64327135043605) (lf 64327135043605)) (lf 17114783959) (lf 14227767331))) (node (node (node (lf 4764803079) (lf 117653516058648) (lf 4764803079) (lf 4764803079)) (node (lf 64324987412501) (lf 140754334122032) (lf 64324987412501) (lf 64324987412501)) (lf 15101304989) (lf 3457327)) (node (node (lf 11745222795) (lf 109962706092076) (lf 11745222795) (lf 11745222795)) (node (lf 565315) (lf 1153029265873731592) (lf 565315) (lf 565315)) (lf 7047258149) (lf 3244399)) (node (node (lf 48929945346057) (lf 698134917183275016) (lf 48929945346057) (lf 48929945346057)) (node (lf 119310502109321) (lf 129753378816036) (lf 119310502109321) (lf 119310502109321)) (lf 17248936173) (lf 954852741669879836)) (node (node (lf 11745468587) (lf 882790749182656534) (lf 11745468587) (lf 11745468587)) (node (lf 48934106488855) (lf 8560172046994641551398) (lf 48934106488855) (lf 48934106488855)) (lf 17248887001) (lf 1144030866671910996))) (node (node (node (lf 1677860873) (lf 94568469331996) (lf 1677860873) (lf 1677860873)) (node (lf 417835) (lf 1130531063107223622) (lf 417835) (lf 417835)) (lf 14967038111) (lf 3293509)) (node (node (lf 10035389090457605750792) (lf 7822320302841473335342) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 125907571875973) (lf 107761535320076) (lf 125907571875973) (lf 125907571875973)) (lf 1892455) (lf 3375485)) (node (node (lf 990878240020267148) (lf 1130517864806744072) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 14027382927) (lf 17181311024) (lf 14027382927) (lf 14027382927)) (lf 17248690353) (lf 11677319203)) (node (node (lf 130304007577765) (lf 16845946950) (lf 130304007577765) (lf 130304007577765)) (node (lf 9076798002144061472918) (lf 8560226106682844512324) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 9445881521099734106302) (lf 7379400270195359711248)))) (node (node (node (node (lf 1597575) (lf 1008885487811166224) (lf 1597575) (lf 1597575)) (node (lf 105015240155279) (lf 1130512369127571492) (lf 105015240155279) (lf 105015240155279)) (lf 1008925627905638600) (lf 3244301)) (node (node (lf 24740957921293) (lf 8264925058224903012382) (lf 24740957921293) (lf 24740957921293)) (node (lf 532541) (lf 81372987424776) (lf 532541) (lf 532541)) (lf 1153045214564942040) (lf 3490139)) (node (node (lf 29139004497941) (lf 1144037459110920244) (lf 29139004497941) (lf 29139004497941)) (node (lf 44535120453701) (lf 7305649321597894688782) (lf 44535120453701) (lf 44535120453701)) (lf 1908937) (lf 1144003925214478352)) (node (node (lf 1466531) (lf 882790748511567884) (lf 1466531) (lf 1466531)) (node (lf 14027399313) (lf 130857453863016) (lf 14027399313) (lf 14027399313)) (lf 2023543) (lf 117653516083264))) (node (node (node (lf 9463472261) (lf 11543085080) (lf 9463472261) (lf 9463472261)) (node (lf 35737416622097) (lf 1130537658029604902) (lf 35737416622097) (lf 35737416622097)) (lf 1728667) (lf 3522845)) (node (node (lf 9961448974183116652550) (lf 8265105202209998159902) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 1564847) (lf 1153011673687425032) (lf 1564847) (lf 1564847)) (lf 1876131) (lf 3178857)) (node (node (lf 10256777027746147745798) (lf 139651399532616) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 57730333810761) (lf 7231862349700968775702) (lf 57730333810761) (lf 57730333810761)) (lf 16040943791) (lf 116559171977240)) (node (node (lf 3288653833) (lf 1130494775867523092) (lf 3288653833) (lf 3288653833)) (node (lf 134704470319301) (lf 8560172045895129923620) (lf 134704470319301) (lf 134704470319301)) (lf 2023639) (lf 14362001475))) (node (node (node (lf 4764917767) (lf 963880277192015896) (lf 4764917767) (lf 4764917767)) (node (lf 11363716799950764670996) (lf 972885282054144068) (lf 11363716799950764670996) (lf 11363716799950764670996)) (lf 6510338135) (lf 3391803)) (node (node (lf 11745353871) (lf 8265096202707324796972) (lf 11745353871) (lf 11745353871)) (node (lf 1614019) (lf 1153030365385375752) (lf 1614019) (lf 1614019)) (lf 7852564549) (lf 3178869)) (node (node (lf 1261056275853246472) (lf 1130484879457419272) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 8560262142083443769540) (lf 17181212708) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 17248936145) (lf 900806791724818462)) (node (node (lf 15772016811) (lf 1130538756467507222) (lf 15772016811) (lf 15772016811)) (node (lf 103366625961301253300994070) (lf 7674728336952530599984) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 1153056760913527000) (lf 1144031966183538774))) (node (node (node (lf 79791760533807327459983364) (lf 900805692213329948) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1548459) (lf 1130531063778312272) (lf 1548459) (lf 1548459)) (lf 1843297) (lf 3260743)) (node (node (lf 97316510998665) (lf 139649654702126) (lf 97316510998665) (lf 97316510998665)) (node (lf 1026930679425286276) (lf 127552744914956) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 7047274535) (lf 3506557)) (node (node (lf 1302559) (lf 1130531058946473992) (lf 1302559) (lf 1302559)) (node (lf 999913480043151502) (lf 127556503011396) (lf 999913480043151502) (lf 999913480043151502)) (lf 1153052362061512880) (lf 10939269172)) (node (node (lf 6936768500368374268044) (lf 16846094424) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 48934106603545) (lf 1153049061109858372) (lf 48934106603545) (lf 48934106603545)) (lf 2105599) (lf 711647909451644944))))) (node (node (node (node (node (lf 155659) (lf 774698305040252944) (lf 155659) (lf 155659)) (node (lf 1433647) (lf 16846258284) (lf 1433647) (lf 1433647)) (node (lf 53332287332377) (lf 8560262142076933308496) (lf 53332287332377) (lf 53332287332377)) (lf 3187075)) (node (node (lf 109960357789828) (lf 109961632350236) (lf 109960357789828) (lf 109960357789828)) (node (lf 2056383) (lf 1130533264412213352) (lf 2056383) (lf 2056383)) (lf 1585320401457348688) (lf 3211601)) (node (node (lf 7674638247921714299016) (lf 123151745286196) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 12027736542807803314182) (lf 9076536751577721241612) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 16040927463) (lf 3473791)) (node (node (lf 999903581552459926) (lf 1130538755527983112) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1712209) (lf 127556637229126) (lf 1712209) (lf 1712209)) (lf 16443662547) (lf 116559171977268))) (node (node (node (lf 1597587) (lf 117657408552976) (lf 1597587) (lf 1597587)) (node (lf 8781505959783715651750) (lf 1130500274633703462) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1827037) (lf 3522833)) (node (node (lf 86321394720901) (lf 10603724830) (lf 86321394720901) (lf 86321394720901)) (node (lf 499757) (lf 96766150443016) (lf 499757) (lf 499757)) (lf 942181) (lf 3440993)) (node (node (lf 117108525670547) (lf 15033172032) (lf 117108525670547) (lf 117108525670547)) (node (lf 57729796874311) (lf 114359142055956) (lf 57729796874311) (lf 57729796874311)) (lf 7315742765) (lf 10939170840)) (node (node (lf 1026915284114751620) (lf 1062934733606715404) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14295916691) (lf 135255903092846) (lf 14295916691) (lf 14295916691)) (lf 1684415537856004182) (lf 954873083104755784))) (node (node (node (lf 11074117765) (lf 1144009971319816216) (lf 11074117765) (lf 11074117765)) (node (lf 11879702701) (lf 1130522265537675312) (lf 11879702701) (lf 11879702701)) (lf 6510321749) (lf 3522847)) (node (node (lf 87420906365063) (lf 7895990184446622285868) (lf 87420906365063) (lf 87420906365063)) (node (lf 17114325151) (lf 7969786148149640167432) (lf 17114325151) (lf 17114325151)) (lf 1925283) (lf 3195245)) (node (node (lf 10671546503) (lf 139652204838996) (lf 10671546503) (lf 10671546503)) (node (lf 110514274869385) (lf 91270471270436) (lf 110514274869385) (lf 110514274869385)) (lf 17114718383) (lf 139646432993304)) (node (node (lf 7046733833) (lf 1130537656821645332) (lf 7046733833) (lf 7046733833)) (node (lf 9003002018649834406036) (lf 8781695104366632828964) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 2105591) (lf 17046986878))) (node (node (node (lf 13355786375) (lf 1008922871206674456) (lf 13355786375) (lf 13355786375)) (node (lf 16577257623) (lf 1130534361507938372) (lf 16577257623) (lf 16577257623)) (lf 8523603999) (lf 3473729)) (node (node (lf 26939175854089) (lf 11677368366) (lf 26939175854089) (lf 26939175854089)) (node (lf 11953940565910847266882) (lf 1153040260990173192) (lf 11953940565910847266882) (lf 11953940565910847266882)) (lf 16443613413) (lf 3252619)) (node (node (lf 1269907) (lf 747682759421771784) (lf 1269907) (lf 1269907)) (node (lf 8560262142083443753096) (lf 130853024677926) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 15906709681) (lf 954849988058832926)) (node (node (lf 59926403915789) (lf 16845684774) (lf 59926403915789) (lf 59926403915789)) (node (lf 119311441649815) (lf 8560262124484747264048) (lf 119311441649815) (lf 119311441649815)) (lf 208914994659388) (lf 79169132363792)))) (node (node (node (node (lf 1106053) (lf 8264925050528321617936) (lf 1106053) (lf 1106053)) (node (lf 61026049777679) (lf 16846340214) (lf 61026049777679) (lf 61026049777679)) (lf 119311441764553) (lf 3326211)) (node (node (lf 5033287691) (lf 117658213859356) (lf 5033287691) (lf 5033287691)) (node (lf 1400987) (lf 140754334580840) (lf 1400987) (lf 1400987)) (lf 141302345490649) (lf 3424597)) (node (node (lf 1204243) (lf 1144024264971190324) (lf 1204243) (lf 1204243)) (node (lf 127008023060679) (lf 114358739402766) (lf 127008023060679) (lf 127008023060679)) (lf 16040911015) (lf 734172510832263184)) (node (node (lf 303139) (lf 1130484879725854732) (lf 303139) (lf 303139)) (node (lf 1513262256791027728) (lf 127557308317776) (lf 1513262256791027728) (lf 1513262256791027728)) (lf 7852679221) (lf 524323))) (node (node (node (lf 1409359877) (lf 900805692213133336) (lf 1409359877) (lf 1409359877)) (node (lf 8781505959233624260750) (lf 972868789379727398) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 1810587) (lf 3408153)) (node (node (lf 702640716170477700) (lf 7822320294045380313118) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1564735) (lf 127552476479496) (lf 1564735) (lf 1564735)) (lf 843843) (lf 3539297)) (node (node (lf 116558232961156) (lf 1144030862041055296) (lf 116558232961156) (lf 116558232961156)) (node (lf 57729259986953) (lf 135249863294996) (lf 57729259986953) (lf 57729259986953)) (lf 130307833233580) (lf 109962102112280)) (node (node (lf 10847144907794593103878) (lf 1130511268139532302) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 64327403610181) (lf 17181884534) (lf 64327403610181) (lf 64327403610181)) (lf 16577880279) (lf 963880284506996808))) (node (node (node (lf 13221798021) (lf 109955995140120) (lf 13221798021) (lf 13221798021)) (node (lf 1466515) (lf 1130534360165761072) (lf 1466515) (lf 1466515)) (lf 6241820701) (lf 3457321)) (node (node (lf 10671497359) (lf 1008900880973856812) (lf 10671497359) (lf 10671497359)) (node (lf 1441187619047702576) (lf 7674728314962298044424) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 7315726437) (lf 3342701)) (node (node (lf 963857191810515078) (lf 9371909876321398472788) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 128106595147913) (lf 114360215797796) (lf 128106595147913) (lf 128106595147913)) (lf 17114718439) (lf 107212853215260)) (node (node (lf 1333122667527831560) (lf 738675561106538518) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 1761367) (lf 7674638259462424887334) (lf 1761367) (lf 1761367)) (lf 2105589) (lf 1008922877850550356))) (node (node (node (lf 13355901063) (lf 86871887822876) (lf 13355901063) (lf 13355901063)) (node (lf 499739) (lf 140754334285892) (lf 499739) (lf 499739)) (lf 15101321375) (lf 3178821)) (node (node (lf 44531361882121) (lf 1008901980485582894) (lf 44531361882121) (lf 44531361882121)) (node (lf 11953940565910645915652) (lf 90169349013516) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 16443547813) (lf 3449251)) (node (node (lf 103914386137229) (lf 1130511267736879112) (lf 103914386137229) (lf 103914386137229)) (node (lf 1663115) (lf 118759067680816) (lf 1663115) (lf 1663115)) (lf 17248886993) (lf 11544059948)) (node (node (lf 130303739125925) (lf 16845930564) (lf 130303739125925) (lf 130303739125925)) (node (lf 8191327264458147414166) (lf 8560181070686570725444) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 1720444884563509310) (lf 1143993478645219344)))) (node (node (node (node (lf 1138823) (lf 1143993478645448720) (lf 1138823) (lf 1138823)) (node (lf 105015240155303) (lf 792723704772952100) (lf 105015240155303) (lf 105015240155303)) (lf 15101272277) (lf 3547567)) (node (node (lf 7453250302387237781643) (lf 94568603549726) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 4362575925) (lf 140754334679156) (lf 4362575925) (lf 4362575925)) (lf 141302345474257) (lf 3277145)) (node (node (lf 7748434236364146507923) (lf 17046683700) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 15503777927) (lf 135249460641806) (lf 15503777927) (lf 15503777927)) (lf 1621353597059760200) (lf 10939924496)) (node (node (lf 1351843) (lf 1130494775330652172) (lf 1351843) (lf 1351843)) (node (lf 15101206673) (lf 135254426697816) (lf 15101206673) (lf 15101206673)) (lf 16443662549) (lf 116559171977280))) (node (node (node (lf 4630618117) (lf 954849988058529816) (lf 4630618117) (lf 4630618117)) (node (lf 26941189365777) (lf 1062940781927301158) (lf 26941189365777) (lf 26941189365777)) (lf 1826971) (lf 3440925)) (node (node (lf 17043571204103) (lf 123155906297886) (lf 17043571204103) (lf 17043571204103)) (node (lf 4228243487) (lf 17180983304) (lf 4228243487) (lf 4228243487)) (lf 1892581) (lf 3260771)) (node (node (lf 47830433718291) (lf 116561655005256) (lf 47830433718291) (lf 47830433718291)) (node (lf 57730333745221) (lf 90170020102166) (lf 57730333745221) (lf 57730333745221)) (lf 1648378493627318318) (lf 1335320)) (node (node (lf 3288653861) (lf 10403086356) (lf 3288653861) (lf 3288653861)) (node (lf 102762974726248130400632900) (lf 1153012775078117412) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 2089207) (lf 14228414548))) (node (node (node (lf 1543626759) (lf 123151745286168) (lf 1543626759) (lf 1543626759)) (node (lf 64324987297813) (lf 891820488761327684) (lf 64324987297813) (lf 64324987297813)) (lf 14832803997) (lf 3391797)) (node (node (lf 96217938911367) (lf 117659287601196) (lf 96217938911367) (lf 96217938911367)) (node (lf 581699) (lf 7674737322161552801800) (lf 581699) (lf 581699)) (lf 7852630117) (lf 3260783)) (node (node (lf 48929945329673) (lf 1130480481410842632) (lf 48929945329673) (lf 48929945329673)) (node (lf 128106595131529) (lf 130852890460196) (lf 128106595131529) (lf 128106595131529)) (lf 16040960177) (lf 1144021518205829148)) (node (node (lf 11611234443) (lf 1130511268676403222) (lf 11611234443) (lf 11611234443)) (node (lf 65426915254295) (lf 8560226090190170095654) (lf 65426915254295) (lf 65426915254295)) (lf 2105577) (lf 1008923970718318659))) (node (node (node (lf 40133852274697) (lf 783712101364776988) (lf 40133852274697) (lf 40133852274697)) (node (lf 11584834534455200006170) (lf 1130533262130511942) (lf 11584834534455200006170) (lf 11584834534455200006170)) (lf 2089183) (lf 3162439)) (node (node (lf 79724190736521) (lf 116559910174766) (lf 79724190736521) (lf 79724190736521)) (node (lf 125908377182341) (lf 108861046964236) (lf 125908377182341) (lf 125908377182341)) (lf 7449944167) (lf 3391869)) (node (node (lf 990895282651873428) (lf 972862740790706184) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 16040730767) (lf 108864805060676) (lf 16040730767) (lf 16040730767)) (lf 1153052362330144976) (lf 11678277678)) (node (node (lf 103915460010125) (lf 13959913552) (lf 103915460010125) (lf 103915460010125)) (node (lf 9076798001593970114710) (lf 1153035866970128452) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 9445881521099733975230) (lf 85771570872336)))) (node (node (node (node (lf 1204363) (lf 1143993478645547024) (lf 1204363) (lf 1204363)) (node (lf 131403384971431) (lf 972867689868099620) (lf 131403384971431) (lf 131403384971431)) (lf 778333) (lf 3162383)) (node (node (lf 9887652990688889487364) (lf 9371729702649489375262) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 4094074925) (lf 7674512142180183867400) (lf 4094074925) (lf 4094074925)) (lf 1153045214564942032) (lf 3539291)) (node (node (lf 46731190542357) (lf 13422362688) (lf 46731190542357) (lf 46731190542357)) (node (lf 48933166964805) (lf 8560027918612425900046) (lf 48933166964805) (lf 48933166964805)) (lf 7449976939) (lf 1144021517400522768)) (node (node (lf 3557138469) (lf 891797947766325260) (lf 3557138469) (lf 3557138469)) (node (lf 15101206673) (lf 135255500439656) (lf 15101206673) (lf 15101206673)) (lf 69826975260759) (lf 117660831105088))) (node (node (node (lf 10000343173) (lf 963864884028997656) (lf 10000343173) (lf 10000343173)) (node (lf 4362477613) (lf 1130538757541249062) (lf 4362477613) (lf 4362477613)) (lf 2056395) (lf 3359007)) (node (node (lf 9961448981879765196806) (lf 9371909846634584522782) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 1564831) (lf 7969741112153366380552) (lf 1564831) (lf 1564831)) (lf 1925351) (lf 3211625)) (node (node (lf 10256777031044682629126) (lf 7896161336625625464904) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 48933703852041) (lf 8560027923010472411158) (lf 48933703852041) (lf 48933703852041)) (lf 17114718439) (lf 116553870237720)) (node (node (lf 7046832167) (lf 1130511268542185492) (lf 7046832167) (lf 7046832167)) (node (lf 134705007206597) (lf 8781532974780047196196) (lf 134705007206597) (lf 134705007206597)) (lf 16577880279) (lf 14362894422))) (node (node (node (lf 4765048839) (lf 14227767320) (lf 4765048839) (lf 4765048839)) (node (lf 1466535) (lf 1130522266879852612) (lf 1466535) (lf 1466535)) (lf 8523620447) (lf 3350935)) (node (node (lf 6420178585566483398790) (lf 8265105209906579554348) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1630403) (lf 7969930263337716285448) (lf 1630403) (lf 1630403)) (lf 6778560549) (lf 3228021)) (node (node (lf 237595) (lf 1130485978969063432) (lf 237595) (lf 237595)) (node (lf 7969930299079227113608) (lf 96768163708966) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 17248936113) (lf 900806791725080606)) (node (node (lf 1417261) (lf 11006148635) (lf 1417261) (lf 1417261)) (node (lf 103367511432038939215151126) (lf 7969876242132420296752) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 2089211) (lf 1144037459110920259))) (node (node (node (lf 110510650499207) (lf 1008892084880834588) (lf 110510650499207) (lf 110510650499207)) (node (lf 1548443) (lf 1130531064315183192) (lf 1548443) (lf 1548443)) (lf 53332690018385) (lf 3293511)) (node (node (lf 114908697043081) (lf 8265105211006091182126) (lf 114908697043081) (lf 114908697043081)) (node (lf 8412670170696942895236) (lf 135249326424076) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 7986864231) (lf 3539325)) (node (node (lf 10551960982613777399830) (lf 1130533257969762312) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1071971074081079438) (lf 135253084520516) (lf 1071971074081079438) (lf 1071971074081079438)) (lf 1153051262549885104) (lf 4496818228)) (node (node (lf 8707709976289488486564) (lf 15570108443) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 53332287348809) (lf 7969930297422576746566) (lf 53332287348809) (lf 53332287348809)) (lf 17249067233) (lf 7379409277394614468624))))))
set_option maxRecDepth 524288 in
private def p18121 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x36306800c8c0b1814006460f8c1e003265ac163198d32361968cb48357065c0d54c6f833231ba1d2c5e10749177e2ef8c8c98eb017c63a46d185ba1b42245c1630915045e0b381168b1717842c545f38bbe17ca2fbc5df0bed17e62ef85f882e7058c0b9417582c605d20bdc16302f506a60cb81a8834b065c0d241a7832e069a17dc2dd05f5148e2f1852286330b7c18c41a3832e068a0c2c1650309062e0b2818a830705940c14c198552306217ec2dd05f90be616e82f88aa311dc2a843eb8a220faa65dc06b197511ce16084728c87177c321464985ba1922102c0fd010106d60328199043206d2100c20104fa0812673c42b070133962a4857899c703ec0404ce181f6022266fc5490af9327e01c8c9e99bb109c215837c998313a466042218086021a10fc19918de087c110825e8c9b197c3264cb3807e336a12fc25f0529320627d8c808c5b32cc3164cdb80ca021a66cc2bf0305335e21c83f6842706640da825f04251a3637c868c993f0b542698c9e99ab309c1644ccf85ae333a176c2d505d9334e27d830699a303540144ccf87aa0c2262ac093088515462a88c5487d70b7c03783eb06311bce28f86b38a6e12d436986f30d6532ae02682fc8daf1ba436c86d698b70ad4376c45f18b5002627f851f0b521b9437686f30cbe1acc31684b5001204f2363c6f30d8d0e0e655837f86fe10cc1c1461f8de2187a36ac6e70da933360f284d91979196e0688088894b1c0c32d8276879b129418343c9879210a41e64ccb807e021a664c5bd07e50bfe16e82fe998f115c0ba4cb1887210cc1f646718ce21bcc02f8cb0998b00e41d8811105da04f433786298de218a2661c43907d9330616e804905f91b8e33f86e30b5132fe1038536997b147c2944cbb8432314265cc5010a6d32de2d684ca996b01546564cb38cbe1bb2375c6f30d6612d2371c6a10dd51b762d486dd0de21b8a658c67918e9186e16a803105d916ae31a86408b4f186c33844ad8b5612b42d34caf806231b2656c2d70a060f4c1844cab84363142654c5810b51329e61e8678994b19fc65285168c0f181c3374ca58d421b0a651cc670d7931b616a84dd075e0bb21fac2df068e31b21f9c3f308620fd2650c3a307e1327e1d882ec89db0b742764c9d8a060f6c1844c9b80c6021a311c6e70c453266007814e8c571b643154c9786b60222630c39718c132560b0845f057617bc606817e992711c418583ec99230e54647c46b093d323623b85450be530fe1628c3e877f16dc1df45a589f213442c085170d7a1bc437185a4975b2eb45ae82571661322e54e8ab304ae2a8a644c197008e068a643c2b308c217021cdc39b0836180c25046538db6194a0d5c4f10355321606980289907044c0a74c818c0e1af263fc113025d31f604880de98f711c42214c79812202c2251c42708560dea250c4a3084e12820c4c2c3031105e60b1817898ef024405743a5874a162a33bc19b03ae00a2303c6070cee0c1a63ac505060f0b5c1834c7385ae017c18446e18db21b82638c1990a1e132a637c50f00ca06d230dc6f30c35186633b86f10c310ede1db86fb0d1f1bbc3474c6d80860bfa2c4c4cb0bc216242214c6b85620b2a634c29b0599179614e85e485d70b54175430585ae0c12633c6f10ced31966328c6716c606dc5a94c67838a06fc5a34c6596922dc40dd8b5e8b0f17842c34c6385aa134c19982ea98c311ac24d45878b0e110a575caeb01e2038c5874aeb95d603ac57c464388f60b1c2fc45c18c861212239c5df08e617042fb4c5f8562313262ec4870c870b3c2a5c6ab0d5a19a20c3c165030d0f7e1ef86130c8504c61b685e308ee152c2fc82830a4504b609680110261022e0cb804109de06a2044c08b001e0222305c06301111826006860b0c11316e2438c598be2315e38086a28c631bbc3184c55858a17ea629c199036917d60cc851303690efe16085f4877b0ef41df844298a3066428581b4989f094414a4c4d853a0b3a2fdc5df0bf50c0616e830098970b740cb804f00511b4627482f88ceb1bc4368464989e2013c17e46118d4219d210bc6110c91025e0b480968427085c10982948d2f1b6434b4c4586ea0dcc11546178c8e121c30b86ae8c7f311431f4c498a6208aa245c4550915311e06e822a988b1c0c3514c438252049c0144c4183aa08aa0c4c47902ca03740c44c3f8bbe11dc2a885f88c3b19cc373861c8d931b9c3644c3d8de619c261dc6c90dce19ca349c7030d2530e631a86a48ca31be432846958dee1a92309c6130d2917d62ef85f4986f19c437986be8c7712d431d86c4986b196437786fa9867075411342d185a21bf2618c075154d08be1348289045d30be0cd819d052930b60ea8202985706ec5ad4c29983a0b32613c6630c6b1be431a4c25983a0b2a32bc6f90cad308e17082e3088530861d083de983f057c228816a983b1bdc3314c1b825e05d260cc4510bcd13b627682fe8cd7185c33546b18c0e1ac425a46558db6195260bc113005130560b2818898270e8c1e346f78df21bda608c661181f1c0c31f4c0d8e12191635686448e031c0c380463b8de21ac230ac7010e061982245c2ab02f10b4e158829b02be08d4167809d0cd205b4168c6150c7505de0b1817684d70b4c13582d08913058423082b302fd107e245841f0911302e291828f0885) (ReplayFast.packedGroup 6 0x68a1a2c34505f91bc627781a88dd313940d346d5874631ea176c3b105d907de0fb81a28d030104100467b89ca06a2325c283040518ae0f981a68c53018c04046238082068a310c043010918761a680868c130194040458388e20fb2276c067069e0212258c479030d12b602183570109088e11186f0890301746674007800e2c22218c03707190f36242860d0d490e361c586870d0a30f463383cc870707742654209886210e41c0410f87ae16a205fc6850715016621b844106f9001e02c810f00b6001c18d8b5106b60d545a98b4b09f6134c6528306811f01943814059821e016c5a7830300b20194003831b07f20824172835d0a16314c10380bf04ca098c4ef8b5b09da32b4047867d0d2e102c1d78608817f043c1818059169e01943818b02811f11fc240805b0a0632b41e9867b0cfa188c36a869f017e02f42d484ad011e12c42c182bb0c1a1c1465c85f0841308240038b4b06ae2d4a104c10f00b6001c18d84fb060e319c35e8007063613ec28b84d119c62d620bec30306fd043e08786211699043e087817d1699043e5a68b4f041203ac02c800706360d1c087838d0d121b045a584d30a2e13e41328b5a821f0d1c289806518a60af416f80eb046206645a5854909a6081c18d838316ae08ac01e84f703b6145c01486bf0d7a043c61e861f0c5219b45918cab166e015c05e800305da101c30e4621800e0d345a8420980b201945a78209160608145da461d87f604f2104cb49000e082402c8065040a2d3c003838386362d341a38383169505f60be800684132d340bec34f16a502ee61b851680b32c245a38b4f00b22c0c05d8007063605f41ad835716922d2c5a8805b18ea082433d8623017a000c33c8c3d18da18262e88b5882fb05f40df8b5282fb01645a4409f89b2023401b81e5013e187417540bb800e02ec02c8c64829f06fc5e24135827e318a02cc0590ae22d7205dc34f1699016602c8135000e02ec5a38b4d16a62c0418d8c7518ce1af45a584d30a2d02ee1aa8b5080b32c245a3813516022d3c003831b00b20fe4003831b169a13b463a8b5d0cfa1a7c2e385cf16b632a45ac405980c608145da8b4d05ae31d433c867b0c4601640c88aef011a02ec0be814f1906043c6628b228c0b09f40bc43c1899e145a09ac00700ce0c6c5a78135040a2ed45a9838395de0886019813f8ce61a241c54135800e0d1c5a54007800e01940448087007a1b6c6744033806e318a003cb09168e001c110803318ea1a04326850500b604d209bc4dd05d904d60d782091691001e0038cc7169900ce0038cc71439001e5848c65168e1ba411081350112038409b80fd169a0e0c02b8c750cf619f4311862b006602ec003808d027e18241ed85cb160d00ce1108b4f18ea19f434f867916020b5c02b86e916a604e4577803315da00fc5a583c116b22d742e38ca916b50e0e42e83db07aa2d6c2e58b50826f1ba459b413584421ba45a78067163e022404380e10056010c01e803f0d6a2cdc02b8383026a22c43af81370eba0234577413580ae2d4c5a3813502722bbc5a581910f5a0234302438380ae1cc45a38aef16ae00cc046820f0c4202f2110c22118362d3c2ed8b1d19e62c6a110c64b00ca1b6c1108065010e00f404483830211088632580650db62d3c1108b04977f09e4134400d801a02f2325c64b0bb6306a5d8c043167d2c0e0758b488c97192c64e4b0189fa14145e0464b8dd22d3c03386d9163e0c6427a8b0300ae021c0448043007a03845d88b01011a2efc10780bd0c46192a5dfcbc706662efa581c221160533ce0218cf180ce021a60dcb4f1836019c36c8cd899df15246294ced812602ba675c03d0109329e0328084993b32745a74b3f89c60bf259ec3b5126d18163028c628ebb02ec3ae800d8c460032581cb3f06662cf2576c03709f6318c65383088c0f13ec303421b843631ba304caed07aa2c0a019c05903222c8c5778b37022200cc046860899d31c0c08444ed969a2d441ea8b3687830f042764ce38b9e2d72663c0670db128762ad837e9437286c50e8442845f0af41174bbb851209a21e6c3cd05d51816302866e8dd3018c64d80110dd12ed658480e515dd192e32581ae960b331c5e0833317752c06582833316012c7e2868318963b2c7c1938b1c96372c7c1998b1a97632ed41998bb099b32d4c19e8b50998f0c9c18e8bbc998b00cc3044cab82261ba264fc43108720df264ecb53064e2d3260dcb51064a2d32050c0a10051302e2378c148e070dfc37cc21b0de3143c62946ef88f20b1c60a46e9829e1b9e15f847918291b6e28983188db3142418c46bb82a6331235cc2dd19551ade0b18c1a8d6b059466c46ad8bc6302a102c03d04091aae0308ce28d430b5c64e416b82be05aa0c0c161030106860c781a082db057c0b642e785aa0b9a174c2d505d10bbe16a82ee82ff05840bf41af832206ba184c2d7061119b619b8c9e8c8f19b4323463d8cda18f2313c66d0c4d1976356865c8cbf1ab4355460f8cbe183a1b5c6a106d519fe350867e8c9f1b6c32746258db6189232cc6ef0cb1183637c860c84ef1be413b46838e061a0a34fc6d90dd11a2637386888c0b1bc430244b58d7612d234ec6b909691a6e35b84b48d331ad425a44258d3e1092341c6990849197634e84248c1b1a6c212436b8d060daa13bc65d04ed)) (q (ReplayFast.packedGroup 6 0x270c485811d024a01f42d382e88517143c500828b086e10f413185db04ca0fc428e86d885171b3c4b386cd0a12068416f89e9051e059c142842f087a05a4695819718962c0c2ed896d12b60f144bb83b10516089c4c0820b11ed0a2e270828b087a148426585d10b92162a367c6cd0d5a27a40b3842f087a05a428081bd1a56312c58185db14520f144dd8a2f0762043441246cd8a1e27a44bd81bd14651ab62878a010c2315940d0450f93d207244b0450181e603b44d044db888210dc1bd430980aa0c2225fc52118e1085e25f852e834327a40d08a0483c703c440441a184fe0a3c10181e30342136c4b08217007e01040f284e3137206dc4dd850f19dd138e0b18875107a0474465421792aa010c020803f0ee2264c0e289a3042e17344d64217931a264c4ce842f087a26a41e5821689b726440d081e309b6138c280861103920ddc4d8461183921844530804f03862882308c0ed0646027a280c373039229ca271c0ed03ca01cc13f828f0406043440444db8386136c0398d2b04fe0a3c1018b2289b7079413f828f04062c8c13f828f040610dc21e826304ca273c51285db143e0fc41eb8155107d068613f828f040606840e181c909b6264c59189a289b70a3c14284db034208ac13f820301da0794068880885df1b3430882ea83430a3c14284db044e10bc21b8441087a1ab40f18013002a0a2c0d082ef05ca25940e2897b0a16138c13284cb0ba2162a177c1a112aa079413f828f04060a1426d822b1412147c103896d199a1b1433a80d1101232e44b841a1851e0a1426d822b01a2078c0208771008609fc1478203050a136c1138a09086e10f40d08965038a29841328263192e29ac4ea8a5d07e20f5c46b41a1851e0a1426d81e300821dc42178441007e147c1138207005609fc1018437087a06844c98ccd0d8a202433a80f10a6e2d3c2808c451435085e1da82571199068626c851f02c621d429486c50d9a1b3c33a8611042e14dc17781a109fe049413289c892e30a3c142895512e203c4622897292cb2654027804312c926564b680411431136e4ca84db1332259469581c918a6142c510499989b6265469581c3038a314c285897a918b118468a44db83c609fc1478203132a28243b884db118a082c11d8a15134e202226dc1b709b600fc28f802b02c6231443a852904761b3c4048217134e068441e811d13752656504816902ce312c0f18041005609fc1478203133225540de899518a6142c0e489a2933307944cc84d9199a2314366820b0476184440482eb134e259c19a83991459269e629850b073215e24ccc96d037a28a4629850b039229823b8c7711a52269a3b8c1e103ca288a0f1c27f051e080c0f18a4b133228dc50b81e70ee128de13f828f040634c20f1c27f051e080c51b81e31a6634d2698c16702d234c269ac995036e06fc4c986e9134534ce0f287709a63069c0cb84bb005134be15982cc8ee3059c0b4876f0ee200a2695cd2b036e070c4b34d2b942a06f44b24d279a4e07140df8a149a4f28840db8a32946f09fc147820303c6059c0b48a371a4e00a40cb8d2a9a4f09fc147820303c628dc6938d2b836e288a0f1c16702d2066401484bb03c6269c69581a7144534ae0f0877083c734ac0f187709a5b07144d14d2b897634ac0f287709a57069c4c94d2983c6264a693c4bb034d139e27484e70785349623a85bd02960fc204ac457012a0244221828102f1348e2258bc68293050c0a480289a43117c0af844b0c19347e0ed822a9a3b0afc23a814b030d346e15f8147030534662258d0f1872121a313c6270d5d345e21c843307e134560c08d138c7e1212688c701181e0aec68181810a6202d41c24cd788e2335c1c2440f874611c4185840f19260fbc64ac59d02663252687c2a5013a05b2455c45f08c222aa686cbf515c20c8c6004bfd866a0ccc5744bf797ee2b541a08bfc9a17032c18a837e9a130e841fe83ba845b16dc2ef4229845a0a0c1144d0781a21524124822a88e717f423945518b6a1542682c601058b151c16285f88c2b18542f74cf799ee1bea681c2bb08ce17c2680c36f012d33fe27581a6989302d46244c1b88aa306a67ec4eb0349324622a8c9099f711b42ff849c99f311546744c3f8bfa30fa67bc68f077532ae1b78caa99eb14b429584ca99e70ad42f74ce98c063242671c603072a1282667c453198f105c6304cc58546164c2f34cad8152028c0144cab818a025a654c2cb183a17a261ac6031869096e151825b0bcd327623583950935323e1558c8e874f0e9c08b46918c7a1a42647c4551695320e0fe8c7b89d606a263ac3a307dd31b618984ca986b0e5c2504c1b872e323a5acc2c316b1305e15d85ef181a06025e3c11d02d5096e61a825a97830a0c0ff4bb58cba1c225a8c41716a12d660668c0a96a3114c24e462f8c5e05625a6c041010d2d2e05581788c5f18d43174b378096068a591c4e503492c7e0d281a3096e003c6294b1d88aa05e258dc041034d1ae627186b8960f01a460b4137876a04da111c06b04452c1627781a487c313c41f04b03809619ea580c047020d2bb6278804f0351287602586f093bf012417d43e389e2013c18043e1809e0bfa1b8c37107c60f84221475f809e19ea1a2c4e306891d7637f85ea89bf137c175421380e2084a381c1f1042612dc0d441f183e2) (ReplayFast.packedGroup 6 0x132a31ec451055218f42b146f1808e1bc260bc2e305ba0f0a609c0e9154d07ae14c81ea802f005c00780b0981b119c15d817e978f00f4653428585760a12512c47114492ec629880b504512d8650a85f083b7076c680419b8336066411349b993722d820a3c147028200a25b0c2291a3e06c40144b4b955e2a940dd8aa296270a641674b0b87020dfc1b68c6c96131f043e2802893332664477823d046e234a579c2b5059d2bae2088c1295d301d40ac49b1983a30623aec9b112e118f631e875c8c870e443214ac1887610b41e24a7b984e0b321efc3a108ca0f7a530c44f14c129ce63e800f18ed29ae227829b14c3047c0b54a5d848a08ec4774a578552307a291ccf50a46132a502c2bb08ce28146814a4b86422b5a51bc18700d23052519c03d010128be185847106f5288e5118ac0934711c44d1462f855218bc60f4a2d8366089a50fc24703aa0b0c50f4a2987fa3082512cc9f07dd288e55e81bb15d1288614e85e6943f15246234a1b88e21b6a321c51d06c9142e32185390a1528660ee85229347268c1f74a178b3a177a2fcc5450bf128564bb870a94130c2c1bf4a05981a05fa500c635048627a633182ce93ab06cc61949cf9a063124142498188ce26024e4c5310af1036606c8c848bf311dc2fc49c388a217a24ddc2b7030126e606d8cd0936f1144154816b13630b4460c49ad88a20b4a4d4cc3b0a51150e6088180870710542a1428f848a2dd213ec28904fa0a3c1c149a788a22242291c36d0a45148615384510a4225c24d1c43906f5268657e81bb15e1267e5c78b4f03762d824cecb0b161206ec5894383985e0e0c14a4999847a090c46446e9808e1ba24cacc2704d50efe2ab856b077d264e5758af316da039458649918bfa169a4c6c2dd05be0d724c0c0b903011b8660882c88093012418045fb88f60b1c2fd469b8b2a1b8434d497b847a317a404c457101125de33582cc92e7306408c858d079108b62fe822c8c57011c315497188a2343a2ddc5b10b76132a29dc53b0a82132a4b6c4710701150e18583f28a7b14f42a184ca88630c74218434f86860d3a04ac1630129084e289821292cf13dc1e0435b80aa0d6a04fc0e3013d25962338c1689bf0a845e34035806a137a176c03905d90dae16c836a8ee3119c3b845638552158a2a7c4770a9d00ee01d84de92b711346624955867232ba09bc039026d23361558b4a83ef011c0fb46a180ba1a820c5c479031520fe1ab8bb08db701c436d41ab809e06aa412c2bb181e1c04233877102fe167409983f0901305dc0bc809118851fce23386f50dfe303c380866b0302340c1068c5e8ee30aec2f745f7889a047c154816a858311b416085f683170b0c06e818a8db3117c24246cf88ba112c24245478a8e1b362fe86428d5b052c35a43df87be05fa34ac465027205fa32dc0cf0209184623c80cf182917d624285f398ae17ba2e4c47b058e17da2d9c54b090d169e2a286428ac711440b6454f8a9e16cc2f945218c7a1bfc2f4450f8b6632da285c2c708f6190c2fb853f196d136e15f8186869f134c05d8cae83f313ac0fc81a682d30d3c5d8416782ce05a426d450193da27ec18f89f289c713a402484190601138627087e5023e1fca270c12502421f8226dc197008e00a2220c6950bd110f618d864883f7011c0fd44378dc216520fdc4eb03f6069a217c04103ea33fa1adc323060d0ba607f8cea851702d41be428588ce060213fc517186e00ca110c451055217a20d0cc110599016603885f4805b16d41f6402b805a00ac020805904fe27a2015c02d010200ac0168135873a021a02cca010c2200ae0d0802b00b204d42a98a7a826b00b40d0813503c713ac0f0c041035104d602c813513d10166016835b0332140402c828503c20c9c1998a5683c305a40b3835b0332078401489e90056088c0f180f102121c620f0c9e900b206841ad802d03321404015855303c603c411081e0850b27a402c835b005a06640b3816905be00a4020827f838a27820f0c041051501660d0835b005a06640158553044627a40f1828f02ce09fc0b4805905be00a4020803f03fa28844e181e109c5078e01581a103c6154c4d141e393d20d6c0158223005a06642208167086e05a40f1804100520b7c1be41e3838a264a015c43d005a0d6c0cc89e902ce05a40158a7b09b60b7c0148041026b07145a7402b805a0d6c0cc844102ce10dc0b4802b008204d2015c9e9005a0d6c21e802b051e09fc14281fd09b617d4115850b01a2078a145ca61038a286209ac02905be0dea015c1df05d2143c0cc850109c200ac19989a303c22882015c1990a0213840b38169051610bc16f80290056142c07881e1026a2882285cd2d132510f6220802d06b60a3c21b82850a16314c115843d06f5143e4d081e1169d1386270899c887b0d3c32d435b93d206841ad8d270ac62842217c441086e10bc21e899f03c2286a280c16702d20b740218028898f131c29744e183c228621adc9f702d2059c0cb802d008200a427089e902d2059c0cb80410052312c4f6842f087a0c743d289e5037e28041ad8b03078a27ec4db83b10f71138616f89f285d30104698428b8606136a016c1a113d2143c356828b005a154c26d402d934625ec53d8a730a020154194802d02ce058c0b481c31442065c625836114c2221c3d280290096))) (q (q (ReplayFast.packedGroup 6 0x644358851f15121574547441d90b6107403a839f1045258e1d683b51ace271230dc4dd00de04dc30d89c5075a359a365ca0300de140c26985170d7a319c35089cc8c9b140c18b806f14fe297c269864d13b23294350464d862e29fc2b289790382098c51845658082297c269850300de10b421d808b07862a0428b86bf0d7a30f46338d650d42270463f89d88a2301041ac8c9a89eb2a5c5378d65139512de02581a8887b15b45034437820602221f2c9550cde319c1ad43178ae6146461b84e50bc60a442f08281032e132c2b280150406069a172c29105020c5a037caed05ca01bc4fa8963064627ba172c06f06360a4414080410cf6068c57681a909d60b9453a8a5901120c5e07f810304050b9657680410cf601bc18d831707ca0b9407f808887cb01bc57680410cf60c5c081831b01110c5e52c8a63063a29f2172c2910502068c0d484eb0405045e64d8ccb022d01be037843d13dd0a4e51a81bd149106be3658581086d01be16f85e30bc2065c03784cb062e065c2f085e305be01bc265850d09ea10d4216843f052614446758d6d06660cdc19d84d305aa0c6c0d7897912ea25a44c3898306ea256410782e5032215b44bf851f0a6e1b4c37585810ba6261218cc57513110b960df896a835f065c16f8291051a10ec0208bc5034e326c6658117005232b4655406f9ada0ccc19b833b063601444ba804119e1014627784eb09a60b541ba806f00a201c4033896912f225fc4c2895909fa0dcc4c1851f041e06bc2e58986835f06442c084b5023719340d7406f896e0dd427784eb09a60b541728281085a10ec18c83731ade0104025804712f225fc4c28959130625741e5817b12ae01bc1f284f70a3e0ed4046895f130e223448887b500ae160408d84b49adf021c4b14d6d9406048e0cb84e5024535ae0188c6299d7178c2f082df19d535a62248d5c9acf012c63f4d65864204da666c5d90afd048e2f185e105be048a63cc04703e629c607c8c7894b716e41f64a5994b60c9c1998a5894b729c41908a5a980b135c1d782e689a3134c2688a68860f0f4c28185a880030c7426c830700020baa136cb4b038e07045a34211859e09b41084bfb8566118462e4bf180c6332a56acad515ba2fc419c8c0495ab2b54573832317f52b5618f832d15a931ce1cc81088dd307cc37445058a0a31ca177c03705de3332558c1e71561185615a84630c2a2bca6b1c103010910ae21c842b078517ce22f85f29ac3019462945ab94ae16ac0bf4d5f89be16ac34a45098a1209aa6aec45f053a0ad42438d2392ee1aba67bc95b0b2633da628c06b18a1344615c85f4978f03f45e349a78892269a50cc2a11a45076e06a81da8a9b153450c492188ce34421c6c31d07191aee16a86ba909f35744908407109d3576204840510a52f5e0e281b717ad356e2de83ec8fe70ac43f94c5988be3164242406f87ce01ba661c47119853566568833315c9355e152816c8883110424248bf88be118422e88be9aab11242424d5388be11844014d5185661a52634c2b318d1353e36d837e937702e44dd4d4d886a10fc1c043ef88e20fba037c06f063133ae28984ca961f11843198635181e1a940c080eb090d2c366758a9b8812101442f43eb961a0fac54d80f3161d328e15f8c148a47259c651835a83b3132c0ec85229a97117c62e4d3b95a234ec5724d49896e0c626a3c43908560f1a126c189049917ce2f984869a8b0dbc1be4d438a9609aa6a0c435087e0dea69fc19718c934f619d8bf299d733ac3f44d399a722fe41918c029a770c8456c4d39865e0cec5f64d37888e248a579c29d15e534d6275852e96e3101c49b47e78fce101c40d492b954e2dc40e08b5e90ab215442984011255215620383fb10a934ce15a8d149a63112c223888c9a5b117c15a829d0b8117d622f85f49a570a746974b1b85fa004c26544c7897a131a2fdc4eb1635085e25b821687d72c3407380eb15550b1e23b85fb058e0fac0c34d29856e23a2689cbff180e0cbc56f4cc399860dea609cb9509f62e12024c4e900912f16033804101092c365868c1316d92afe2308d1302fd2ae65e28ab90376071c55f4ab9957207045d94bc5978a2b940dc8bd8900f08dc4764805900a201a406c65f090d201e40388c304822032402c2451009349e14e82cc9a2b0a746128a2080f301e407a4d0988c20acc31fc4870c7e060267fc38911e533be23082b31a29201611c823f100933ae203882299cf09342bc4807847608cc4034cd188ae233260ec5971839331615f861098fb0ad415988c093870aa431a86f70ac6270c04c8c7c99730e8c4124cb7808202021bbc37906ee0d7255ec19f1579260615c898098af047462b4caf833e2d22653c4711049062e0a5818a8bd30a742f44c978b5e0ea41f645898b5e16e467a45118a221622642c1211a1117ae15185ea884310842f44995932a137a63ec525040131de022812a98e3109c6734b61856a2d82057cc490be1007e00f8011015d273e6078701139d31b62c9844d0242096a62bc1211129312e61082d112b531261548a14985f29ec26f460f88223282284cc2f0cc1048e28484ca8237046c091860e988f0acc1674c3b83c607f261bc0470cf50e961288597074930be60782848c5f04743174c218542113c092816a939f0aec4e74c1f802200640404c1d8b32) (ReplayFast.packedGroup 6 0x2ec631403980de00e401b81e1017601bc17383ad051a0ebc4d589c701fa0642146c31713810786033834d19962f1407e898e826f0154028806f12fa260c4b7813712ae07841e086c10d120a344b481bf09ea25aa146c0710df2088c4b5895901d60e2a0f0c97d09fa13e44b48265130d04de26780330ce630f436486bf0a2e12ac27e852912d2079403886f912d50156028806f00aa25f44b784f7026e25ac0f08957034e00ca0f0c0510a620e1c63c8d4c826f01442988525026d045e0df8a2a80ab01bc02a84f7022e133c02086c705c9069e61e81178d7e0f0202ac0410a3e14940378a6309b207845248117034e18ac0ef80551349045e29281e11492019c02082df05220a3421d819709de0bb41a68117178a00a407e8caa85db2a2c53184d9008201bc53f8c050ce61b24172ccbd03be068a0f0c53100a204de1c382310af101460288001026e29d42eb8a78826f048c501805180a227e400089f506e6282a028c9f900a209fc09b84f703c2147c267806f05ca1afc35e8c3d0cea27ac18182ed12de099c27a8956860732fc02c42ed987a0784267806f038228ac13384f5132d02f62f084ef143a02f2172c1e1099e25d209bc001026e29142ba8a78826f0a2c4f5405193f209fc028804100ce0d2c043405180a207244b7405193f209fc27b81e1099e01bc17781c912ae1bc44c280bb09ee01bc09b895d096e0b944bc834900a109fe00089f483c300040f08a770ad229e20f0c197024609fc54384eb0ada33ac5248a35037a07844be427f887a09fa145c34b02062f1213fc291050e09fc4f581bf13cd09fe6228058817b174c176405b8bc634d202ac9a904cd0006184806f0bc617840cb83e500021394001c50709a2132a000c3e500aa09fc00081fb083a269414585111315000613f83e506c601bc18c855f06062a1c52489a5000226cc1118a35037a13744be400189b2016c075838b071a1a1c34280030d8e30f4633861f000202f425582330a510c0e1f283190abe09fc02a8303087e10d41be851184460d6c2888a27039213744b44511838206fc4b584dd80c203dc65b435b933606fc4cb431984fe0f9402a8303087e10d42bf831909ba0a2c2888c79132e07041ad89568a23262c27ac1f319110a2e181843f086a0a2a26ec303087e10d44d2804703e629c41be427f87ca0d8c02a830300de10fc21a84dd063209fc5438a3509b219c4133427f86c601bc13f44dd86c60f940378555151e09fe27d84d304fd10c602d80e50861134628e87a486c70d8c1f2c30300aa35021b1c36314c613940cb85e10bc6141c265801503510d8e03784fb06c626bc1a7867f0d860f94521841d0782299220ec5e309d607d429743e580de07244b7808b09a2145a1b1c4fb00de0d8c52181c9037e25bc515808b04ca134453685170d7a319c350826313ad0d8e02a830306b625bc0e08a2b044635021adc0410d550d3e02d8cd28633088c1be4317850210b40c8812d01fa05e2184c05513f1099e01b82ea826b1afc35e8c3d18ce000202fc51d1319015602a83f90bc20c2418b813514c6017c4be8055151625543378c67191a2a342e38a8e826b13ec02f805500de04d44b781c1039228ac52185610ada299c53289670d7a319c646848114da099c4eb413580aa0fe42f08135061313bc50e82ed9582166a09ac05500be13ec269806f026a13ac2b684b709ba07241a78a50826b015402f84fb00de04d4172898503922942172c3af061104d602a84fb00be04d454983e512fd04d602f80550ac20c6427d806f026a148c54a413589f60d3a02fc08b062e280c02a83f9087610b41e1804100de13ec268805f14d204d424089db04c618a451e8103037e294209ac06f0cf230f417689c7096e064427582e5166d017e1b1835b00be171c09a8a55037e290209ac06f09f601542408679187a0fe421d842d0786040c0c884f480bf0d8c02a83f9087610b41e1804100aa01bc20e813513a2017c0df89d3020606444da86070cd904d60208063026a18a220ec9d7145618a40df810314850d6e1b1805507f210ec21683c3083a0d6c1d783b313ae359c4df435b86c6107402a83f9087610b41e18041062e15941e9843506060fe421d83ed0a220d6a2b2c9dd147e18a40df810314a514461fc806313a206fc4e985750bb91076143828d026609a21b1c05509f60fe421d842d078601bc032826506c6120433e869f083a0ebc5368581060d10761ea843506060fe421d83ed06b70104037835a86c710d4181805507f210ec21683c304ca0fb4032804100de098c4ee89d707a60ebc1adc93f073a020202ac055141e172c02a8a830b8e2a120c8c041183e04ba02ac3170606064402a8a7f0aca0d8a02ac1910a060c5c03785d306b20d6c02a897d130a134c28b86bf0d7a30f46338d650d4225744af8d67075a107202ac35b062e01542ec8a8e80ab0154281806f09a632044ba435b8bb229ba0c8c64d13de174c281831700de1b2c288819109a6186c1d68d6712c626144ba86bd18ce0d6a4bac06f0a2d0d6e281835a92c7134c28183b50a2e1af4633835b12b9186e0c88503083913764c2895d017604da20ec06f0613134c28b86bf187a0b9a0c8c3170d9614442e9850305ae01bc216843b151625f426e85810c3619bc6338309079e258c20e83cb096e13ac1318a87146a)) (q (ReplayFast.packedGroup 6 0xe2e1fc805e870b0ae42a4877286e700040ff436397fa2fda0f2c2a503ca05b21afc457182d0d6e040835e869335446088d2e86470c8c399425f84be0b7c16e8b7917060c845c7432388021eba18fc44b05362fea162c449053a2fea149c2dd05262e0209fc02d0e95037e1978ace804717f423b82c505be007417080230a8a0e1409f85a701bd04fe1cc813e86330adc6af413f85be0b8423b813e862f308434883ba84b7096c37f827112ed0c3e2c98b2c804f009c00e801500462c22184c2a3184a256a181cc2702d50a4e16f8b8b05260c845d042ed9872107a175cab703722daa173c6a50dee256a168ccf30b3a0b42171c45f19e509fe0e281b717b1099e2378455093903fe18d8015003a021c16f82dd01fe099c13f856f15a909fe69c832d06860ce45f7426781fe099c2b782e305be0b7413f831f06562b4a133c2df05ba2b5207fc0ff04cd0b8e16f82dd1a750b4616f82e30b0509fe566833715b5099e16f82dd04ce2b4456c831d15bd099e16f82dd04ce0ca419a8bec84cf0b7c16e8bf306462ffa09bc2df05c6356a05dc0bb00dd045e1618c1480ab01540168ce908aa0e6c3a8405585be0b7408b826700aa14044f9831d026d099e16f89f506420c741498a0280ab09fc08b82e105c60b4402a848f092a110a02ac2df04ce0a4c02a42d185c20b8c2488497088509fe08b82df1716078418f81371731045e08b82df05ba27bc5c08b7713da0c941688b7a805b00b418d82df05ba09fc14982e716ee2df419782eb15510b9e016827f05260c6c173832306422abc175c01d002a021a173c02d05be09fc1498b8717160cdc2ec8b8485270b7c1498b830ade2e2a149c2930636007400a832305ce021c55b42e785260c7c2ea856f17190a4e16e8b810ade2de213fc02d05be0b740f0825f0baa099c5bb832516f5099e198831d1709097e16f82dd04be2ddc1938b7c84bf0c741998b8683c30b7c16e8b81063a2e2a07fc0ff05be0b740f041fb8676292a0f0c1e1159a0c9456741e186620c7c56b40ff867203fa0c9c1e114ad048e0c9819504ed00b6016812303f61f3c62587888247097c0918137826e27dc4fc82d11725048e0fd826704be09fc14981230f710a4e5c68497173109fe133827f024627f44fd846b184509fe3dc81fb8f4a07ec20c87a483f70e4402f419187260a32016c25f08a20644243845b0059064613387a505ba1a940c881fb0f71099e3d2839104fd00b616f82e3083e121c1fc845d08be1efc01687ca83f710640fd411784ce045c16e8491092e27bc4f68c2284ff097c133c2dd16f1097e3d282a908a2099c13f825f07f2105420d84190fb21d143e783a105250b4624a848f18450a3616f82e108f20a32149ca61023e18dc34783b8851b033c1be425f84ce0fe4228828d0d4a105412f428d84ce18d414685f70e7509fe3d2826704fe0a3620c87b884ff1e9413383f908a20644352827f082a1f1412fc25f090909fe20d8267870e017a130c2b50599097e22f845d08b60e1c16f82e1027e1f720fdc6350dee25cc52b41e185a208820c8c6350dee295c1da8c18827f15141bd41378932284424c848d0926284c6114123875e0ec44db411785ba2e0207fc2df05ba0cfc1968bea806700cc19980ba81d3098412f40e781fe28ca05ecb6f155a039c588406f89b2099a02ac055172a2e341938b8480b7016c59c83d71711016e1ea83d31675015602a8b8f06562e0a02ac33d064a2e1a028c453093500ee18e8671007500e61aa864880070aa4614822080032bb4028838704fe000c02c807105ce065c13f800319d61334091800100a201bc01c8a63149200c417580f3027d00e60cb827f000633ac266800100a201bc4f78d6b187a1afc0e482650072294a001c00104fe048c00182930382279a001c00304fe048c000805100de0154531803109b20bac3398689071609fc091800100a203a407789b318f2269202ac00100aa0704515405580a2000c000806f1ad630f435f81c1078213dc0c88a3a800709fc091800100aa2a1c00181c11471000e02a827f00b62a4403886f90005016e001805500a209fc02d8a3900b214c41c382e480b7015413f8123150e07040004055883a000a01cc4f90a2d000e001827f024600040cb8a49149a07042758ceb144d000e13f812305be00042f08197039206f45438a3500b6144c67a400180a20e1c0378197000213940918d410bc617840014001800227d401c8055017a281c16f85e30bc2065c275841d19d6132c28681e0817b065c05e8a6509d610746758117148502f603784f700a2134c28b86bf187a00cc0cb8a0703f613ac20e8ceb06b5015601c82df00de178c14885e1050e10b421d8197150e25f4275841d19d6132c5248a350a1a2a24113820b11e60d341878a7f11f221141fe80bd078623da01cc055026e280c4f7805100ce0e1c01c8059051a0b9e37c82e584323532146c03900a214941c385790a92016201cc4cf00820b7c03785e30bc210b421d81970072078428684cb09de0a345138a3d05ca28c41e18c05075e069c33984ab0d9214a411f892285cb28f4033842d08760d3466589bd07962cf2146c06709fa06fc52881a70c3a291a0d3c1a71809078651d81bf149d00e650584cf0072279a0c8c55f148100e627e81970bc2178c16f850d099613bc028806f0072) (ReplayFast.packedGroup 6 0x13764d882cc899f0a6c53d8a6a89970a145d88d0288a72b9c5a28151166910f6203843c861f112468a42c188c226ea0a7c5d7033234fa058c51d18c9020e0a78bb28043020c0108715199e1ca43be84bd00260094264859b025e0c3c3cb4021897a004c01284c90f0a00842cd812f01621cdc09087b68163132c59640218162115414e8083082e33ec229870d0e3a008469783490cc20b0438d44538162115466342c188d232e2058c4bd00260094264812b0162166c26782c10e9a1e1c08f860316610b061608121023a1d52160cb2d0b261374133c5ff058102c60418453082e33ec66787130e1a1c3c23b871c8043004c0128267082e04bc22a81770556004c01286b7004202c422a817704f218443b142ff8c06306a133c45518c21c44301826681070e6c25e801319c6105c17f8025025e13242cd80e10036020c301819709f2140403b8bad0e4d14060cb8aa9153a322c55983b50f0d13e60098025025e12f4264859b0e5e1e0c3d3830f82420c3a267c4cf0e7913be0cc819704db09b45a58b6303722d4a272c199032e2d745b581bb036e2e842b98b7489bb1d5423b87d089b30ad4268c4bf12b5133e3938c4b0e4113161508c2e897f1bfc335825e8977038425d84bf01c20664009801b032e133c5778af1048213140dd81b915fa2a6427684ad0ae62bdc57a803b15f1133e0708013004202c2265c7850b261eda25fc0e1097e090426284bf01c2004c00d8081099601d439b44cb8332065c5a58aa30ace2ac225fc0e1097712fc39280750026006c040823109762ada25fc0e1097e13160cc8b5f032e2d24009801b0372020455344bf848a1db225dc199032e2a9c2b88b4a80bf0af40ea822b02c60aac14a824f04a2017c05280ad005103d607a8627090d06860d0817e89570acc11e86e113750b0e1618c0a894704e42008abe893b033c35a449b944a0dfc0998531140912662008484892f11e460a8a37075d125622e843c82870eac0a183f0892710043674491853a32a2247c29b013a28046ab405f83aa0894616805f03f912360ea80a501aa3402181c29b0606098223bc2b508b70a5c2288c2e889f0ad42fa4317889e049418b4443993e324a220c4fb09a60c8428b40158122011400a443f982a09e40bc42c18b6e0b021dec587077a166a21ec44709090f6e35083db0dc5005600a8b068877005458d41d9802a076221ac0151839051e00a8146885b00542c4441d802a26e220cc01516150f9600a853a81b3005406c427d802a09f21eac0150a150ebe00a8808870b0054287437b802a33d21afc0150a790d6e00a85ba829300540a44323802a310a172c01519590b8600a867685bf00542654029802a00a216ec24904510b46224845f08810a4e2268cf6851b010c17d416d9116243c625894082cf309c579413f827e059c4f58a130aea04fc0b6800113ce06ec4f1413f827e280a106c0fd011105b60b68a13041a157c4f5420d82da27ac6a082e500b105b609f8a0302cf071400089e2827f175c509413785660a6c225816d0c6a2c3c4f440ff92f630444c040a1802a029c050405590aa015202fc01509d612fa015c01502ce00aa008c01119310156496893107fa215a016c92b005a2abc0de8b62805b07240df8aa4804f0ad4011c243162500761c3880c802b009c016829307f203fc02a80150ea2008c3ab84490a3a007200ac29307f200541af844900bd007616f82dd003a0d7202fc29300460a3402a805f003b0e1c6ae40158b1a008c02a829307f2112451086f50dfa1c0432f801508b604dc1c2401580aa0a4c1fc80ff027e0b7c00e801505ba121c1c3820d06b60c8a106c387004603fc16883af0f65015614983f9005a1cb43a7840700461e6c3d1835f08be1e042c682a30892179c37a86fd181e197c243805505be0b841c3820d06f50a4e1498794841b11c423c820c85270f5409f80230e3e11241228d4305250f5615a8449053a0f4e69186d887831124696429380aa0b7c17082928717112c36c854b04c10a4e242841f08b60e1c1bd428d8e92101c3ea425f852e0b32106c72d0f461d6c1dd879e83c319ac697419199de321c1068c58819b11d4066413f827e03fc0f085d50732097a09fc027027e1e340c880230f461d6c15d872d00aa0b7c1708393145e0dfc3cf8449016a1004462413f851a04fc3b0805505be0b841cc83c106f602d42388323089233ba09fc05505be04fc1c984a2827f112402a84c509760b7c16e839306fe04fc466852f0a3a0d8407d8578827f0b7c02a839306fe02d409f838b19dd0a361cc828c83c307841494261853609821e0c05505be0f021e5c0ab03f90f061cc837e87770aec34a43b9944606e40e38bda85d70bac5ae43b18baa2eba1c2c45f08ba1f721b9c0d104510bbe26c82ee85db0a441b94181864e0d0456640558302009e02a8026842311341d0812119ed017e1fc80ff00be1eac203873283030bb4108828d0eca0e1422f82ed0a620b7c1708d0305761c243228181016a0df423887bf0d2a1cea108c719070a117c176853105be0b842a48779057217c438387090e161954322866b13021d9423c837d016a1e5411e8210875f105402f43ad825e05ea1c6c6e11aa10e1601187ca85db008c1c3855d05da0e4414987b285db11241c3853118b60e14376411785da2862066c0cd022d)))) (q (q (q (ReplayFast.packedGroup 6 0x9b2012c54908e200cc0688024806700cc114403787461044238831314b50096012803588e200ce20885bd04c63282012c411074616f4649808908e20fb41898025057a1524113828903ba10d42c5827d0a3600b2018c59903b22c12012c549004a004c0cd402f874631c42738418802f115c1918aea801b00bc5bf804d173e005c18d832106660cec19b8b8917222ad45cb803116e60034145831e806301345cf802f16fe005c19d8ab506422e24033831b009d005e0188ba50066005c55a4033809a2e7c0e481c716e6015c5ad401780622e940198b69002e01345cf802f16fe019401b8b5b038a2dcc10d834d1712081457f80350cde319c669826300ba2cea01bc031174a00cc5b48a0d141e01042fd81f903de03a2019c04d173e07040dd81bf156a2d6c2178b72806301345cf802f16fe00c45b981c9037e071455a8b6916b600cc57f809f05de172c58b403381162eac0328017009a2e7c0178b7f141a283c0fb821f174e13dc0198b89069a023a019c03301ce2e42019c04d173e13dc017813516fd00c600b802f16fe01345cf803116d207040dd8ab516b6086c020834d06b21aac5c48b91162e10c427a8afe8063005c0178b7f009a2e7c269803100a62d6c0e38ab504360194102835915fe00cc5c84031805e2dfc0268b9f09a6283401886f9174e13dc148804701762bfa018ca0d141e003c0f880390345005e0178b7f009a2e7c2698a0d006e2ad40e481c1038e2dcc5b48b5b00a600c45c88057174a145c35f8c3d00de2bfc02381f30202005c148405789d607d40d2403180ae2e240268b9f005e2dfc01884410d7e30f46314057809a2e7c0e48b7300a6071c5ad81c116d200bc5bf84d3141a283c10981f700662bfa029c04d00e22e7a01bc0371712014c5b4804d173e00bc5bf807d16b607145b98bc715fe338421b805680fb014c2cd8b6880af2c5c2188b90809f0714043804116b500de01b8b73009e014c66d8b68809f01345cf8041009d00de0298b690db60f3c2898a1b00ca06640178b7f009a2e7c2698bc7036a016458b81db001a2e5c01b8b2f04c62cec02b86ba806f00fc5f88029022a0fc2006c059040e144c0da8b170db632cc1f38b2f1676044402b8bc715fe02340178b7f006e0b5450685bb01122d6c070818f0019014e0298b5b008201f46788b88811f069c5cb407d805e2dfc0298b5b009a2e7c0df8b73085e2e9403e8aff00de19bc633808919c2040c0de407d809a2e7c0df820d16e5014e02681bb173d01362eb8bae805f014c55a802f107e2e7a017c053156a03bc1a98169005e01f45ad81c516e601340478b68809b01f4615402f80fa2d6c0298ab5038a2dcc017804d0d5501f603e802e82d3014c55a8169068e03bc5cf4053805e05f45cf805316062d6a029c17d173e070c0298b7282fb2bb40e38b5a81df00bc03e8b5b038e06ec55a8cb316d101f627884b680e313ec0388b88805f00bc077403983da03a2017c03916d201f40be8ab5005e071c5cf417d80860d5466d4039805e2e7c615807d005e2e7c0e08039156901f603e80ef95da2d6a03ec02f173e01f40e38ab480e313f427b8b69174e01c437c407d972e03bc5ad81a9171200bc5cf84fb02fa1354652802f173e13ec021807d16e6120459d8c9b0c520d4c07d81bd97220d3c58b41a980860d1c678417d808601f45b9802f173e0c6c195833d17122e440338d6281df13c402181a880fb00bc5cf8aed009f07145ad402f80a62dcc0178b8902d22ad4027807c805f014c5b9802f17220d4441f8649156a01f60e18b5a805f01f4017405b8d921b7a017c02f070e05f2029c571175d00be597835700d20184036806b16762ad45c48b6902a200bc1a58b5b037a2dcc1d88b9700b60cb402986190a0901f62ac8bae80a71ba457f805300fa03bc2b98b90809f013c1a2435786ae1d7c5ad435786962da42e48cbb16e60d5c0e1862115690d5e65d8b7306ae070c55a45cb84462e9a2e4c0d118a10d2e0db8b730696018407d84ac869706e455a4135826a110210dcb970a2a0c6c5bf821b17120d74081834b16d213ec304803f165e19b43378c670902098c59d45bb80ca0104148434b89f606ec5ad8041085e18a45d28b3b090219e461e806f15fe07cc311421b86360d2c5c8821b16d213f40dd8b5b085e022c5d281a71755086e03384d304362e9c27b8033040a2bfa02dc06900da016a2d3c2471859166e0208cda815f0ad422f80ae8b1302d40998a248b0f0a6c2e0458381d62bca2b4c29b0cc2198c60786350912054c0b5419b857a066a2b2c297069107ee19981fa883b0194519414388ea050a1a7c327069d09f6141827c85db0a04176419b8336107220cc471083107661f281d885230004381427d852209f21eac5fd07a91586128858a8abb0acc011454b8cc2097a2a1cd2309090f2e15583ca8a031404697420b83322dac0cb8b5d0416083c5ba8b1901f606e455b453d83322dac0cb8b5d036e2dd218fcc2b16d1039614d82b308c20c7c16780e50a8514ee0cc819713422bba297c2b51a95110e18584428a530ad4158877a8a4706640cb8b6716ae06ec5ce45118332065c2eb826c896b16442c784b48a1f17f42e4446d88da3412286c3a30a1716f464945078b3a324a280c661181e1c0426544d18da614da138c4d104e231b227cc4491441) (ReplayFast.packedGroup 6 0x34843528487070e057c1e683f90c821c143ac8d03030a0a1460687710a621e7405a81330b3a024a0a0c3a3194d04f61d58028822b0e8c6924101855602ac0bd401582de04a40bc801500e201b408a400582d200143e14095897e17a2002c0050ea5024e68b896c80fb1e64203872a806f044401b8c9507dd00160a0809500fa112425984af01261d1c395873f07f61d042da81010e46118400685a30c5a0012080c5b50a1d024e20384010fa61e643e685b50126143c3b3409388920b6c16c816108c21a0c3308d2a80fb0fe416a8101027a1d1c049874107fe01f4398413d87f20b542048401027a024c3d6807d8bfa01f41788b80812711ec04985b50746063c1f6413d8f62024c3ed410188920b6c16c81010ed61e843c5816108c20acc341854a820304f422482db05b206340b084610d060404330864102921cac3a0848907ae16dc006418d8e4610043b44149880234ac3ce413d8b6a0442005c29d0892096c27c400580160014159813d029102560a080950f7a100439c418585b60b640b08bb50576063204ac45f089205041fc82db05b21ce4204840702fa1ea468e876702c20aec34186a308be112416d82d9090e0e1c04a860d0e0a051e2f785f10b3a14c40a3409585ae0c2c4f8409388ea0e8c22b8163012a2bac0bb83c502ea166413c828105e60ef40c3809300a5025623a83a3024e04a40bc809500a600a4188811482f311d41d1845702c6061460a843f00a60a1c62a41418282069c0cd81b502f21dfc224845f035106d63c9844905b60b6422f83cd04de121435286f70bce09cc2fa84b3095e12a40da86dd0b29070e2ce8110837f0e8c2088d24834f05040df8169034e11cc3eb41a7834e11cc4c88768837f05043ed81690fbe069c68e876a834f11840d341bd848e33920dcc2ab02e5069e0b082d905b611241e64179889a05e20a0c1a702d21d0c22e81bd0e55025e06382bf08ae060c60a81410866028404b81a4818f031c68d41a7833611740d38139037206f622481a9853a06a20dcc1330eb20afc25841b5852e06a616d82d90a8609cc1e641a783360b5c16d845d07ba184c3538d54834b013c65a419d857e02ea0cdc1690f8506660338d4907e9065e235860316a1063e3778379058d00be234802e80a3105c028418d829205fe1eb877082fb16f4088417985aa0b6c4ad8593076d05c65bd828d155905a667184170736104c30182d505ae2e2c5c082fb05f2003c6a4415d8536335426f408586160fbc4d18a2507520eac2ac837701120bd4042414f88de115424f414982c20b6c16c84250c8e05fa0a3c30b196228ba09ac30b0935045623a8c74821f01d40ae408384fe020a023c1d504f6093c0ff85a7008e00a201bc03708ae058c0874111806e11c422b816308220e8c1f6810f862a04fc36a836d06de004a080c2d905b6183207ec40712b60a4c37e84230cbe10f204bc0a10c0a025a077c46f011e061a074c23d18b9039e14c852e81b70aac0bc40d981b2036c417812510b5036e08e81211111036643e8849023e243206ac581021d005e07b8a328027004c00b40bb8026125a00ac0130029017e009805e8143004c050409f80260762047c013028d0236009842c8117004c20c408980260f92042c01301b101f600983d480e3004c1d7406f80260e12032c01306f50176009835e80af004c1ad405380260522027c0130645013600982e48077004c16f4029802600a201cc5251391004e009814f002614f2019cbf706c6302419d8ae280432e840dd8b6a8027004c12487770042004c0cc819716d62d7410581bb1752156c5d040218042004c12582490332065c2af856b0ae200ec07e853b0a4626743bb8033041e00e45a3403b8ae213ba01cc1e70edd00d61dc8a23176e07045e44021802603ec0cc81970099006e23084aa802700840cb8b5d03322dac009801b05d613940dd8b93174213b42568b8b00762e02010c0210f821e442ba85710332065c4cf871709761c5c1c4829d0bfa11242b88231031a077c123852909220b3c68a86610f8e1c0426b845f0be20b8c27f851f197a160436286c70d621afc16c82db0a2e27fc34140338332065c5aa8b65162a06ec1078b9b0ab62e8a018c449092100be1d1840d07e1009601b83a3082211c42a48025006200bc28e85730a36159c1c08c710a9a00cc21a842b0d72351a019c4c9087617441e1402f874611c4208802f192600941248ca10c1600c401a80370065005e21a80168067091c2a480330aea1774582826c80670e041b680330a22013a019c435007209b2017c031004a091c20885490b5e171c019804f005e15da019c471004a091c12484110b8616bc01a8037072215b42a6803305be00e427982f704da0214033860b18e900e602981a28067065c00d8013006500c601282470492152410c80db042a0874018813f082212f4009819d032e0e8c01c851d010a015c14a82fd0ba20f241e181710559015e4f089e50372258201cc1970072013c20883a308e2171c6508c930c1609b2027c4c70aed00e60098197072200ca018c025049200dc01c830b009e165c21a80310a9a159c2b5808916ba2e840e38ab6809f035406d80390616009410c82470492104423885bd19420514014804f00a706ac02583c8809f182c026c26d0ae20baa01cc411074611c46ad4033810a)) (q (ReplayFast.packedGroup 6 0x1ab4692814b1992050c586842900da0f0416881af046214940f08201009605ea0f6c29d056a117c1fc8542825f017c40c403982fa017c01c812f0fde101c416412f882a04bc02f80390fce0ad422f829d0b3a28542f74039882a0c6c02f84491a3a354c24286a50d5e147437b866b172a00e440f84f90b4a16f400640398a3a07b415a8af3053a35a41188387007107b640d895b102104be0978c9283d30ad412f40df9a1a07ec06f8bea803b007438441e5871224f20f0c42907560eb20ecc3130b720fca07ec12101f907261c4891e83870ea42c540e9852e03a20d7c0a5035d059e23883ef192a0fb202fc17d00bd006e14e801b004a211a02fc1d900be24a409fc2b308c2219409f86af0cd6097c48b413f887a251a02fc1d900be00de20883a3006d017e0ec816708920aec23081df01fe04bc0bb83f9157e33bc24285f518b204fc09980b50d5e1674298866b19ae0c5412f88e700be08c4579417788e20aec23080b7104a1984351825f087a2442097c2ab08520eac06d8177015a04ba05bc44901fe070c05b884a83870f3c224800882cf076407584490822059c322870903861dc20b3c285016a059c1c38389026a247a0b3c461090e050435140eb9a6e07240f086a4816f0aec05b80eb061e01f42c987b4816f0a144b286410c8a1bdc38484f90bd2256c68185810b22147c65e87b509fe059a004c46118b6121c68486a30d4a02dc37b87010ee2303c24484f90bd2160426b800883c31bdc0edc92312b624120ecc1d31a3a22e40e383a308220ad422f88351142112414e825f0cc2150c380840905c6141c45641c7906a22840e382b508be0a5c2a184071165074e68e88a68393117c2428923080e21420e3c4471165071603383f2802b0aac22b841101b600540bb4085872202120dac4610c2e0b0200cc019001e04ba0d7c0ad005106a603a815a833b11344a140ef86d6067202dc861104e2494122892500b603bc236894b03120ad414e82cf0cc2303c38083950a9222d41428771181a02d42ce813306fe08bc1cd86da834f178462741798c060a3a0b3c6c9034d03be492882700b6059c0bc80ef0c6a198c4bd88f8800b001425a4009800a00220d3c0050d310676002869c833700143754195800a1ac20bcc05b124a209c301817911f222d407f8267129505e61ca814f111d059e0ca88270c0605e40cb88f91296250c11e816714d506563018c91111d063e15982b11135039e155804481ab11342c985ea8177047c2d5409d88a2137a02dc05b1291024615f82ab0175016e430809100b6209c492809d070e0e2406a844908f2037450f854918e208241bf893911ae0e04186824306de039c4a58d33078216341fc84071286013c1e340e78bda039a06ac82701aa2644413824303be0e241c388f9129624e4158897b08be00c433085250e0205be2f8851d0a62339a06ac0d5047a23e206ac991000a112447c894b0f760ac44bd845f1a6600c433084d70e0217c42f785350a6632f42c0863a813b209c06a809c81cf1524366894a81ab090c22480e71322252a04ec09d053a209c2248a1f048a14bc2a388e0813b0a74413844913220354470809d118d0356413824505560a7441384490a5e24044bd86690cbe107c203819d129d027611e852e81232184413805b0122264444781df124a09144a58449132a0aa422f82b51a660f045798031080e198426b870116c232f40d782e28123264444781890892235c048890105a624ca048c9710c6a1a9433186390ca61484293875d09ae18cc048809d0552057c22f8af3087a035447640ef92e2235a06ac0050e0208dc15c81d3094a17c42f781e9032a161429a82530d35016e413805b10d622f4116893112360a74159895308ce03fc5b081a104be23fc29881330cc2199c15e8c0f0e02193c1428771016a167411781ad048a01d40e5819f11be075412389ce80b703bc61f805b10c1009e00284490566090c01384911a2a198426b85270e020b8c681858109fe1aca02dc82701de22d449288bf01aa091c4a581df104e05bc1c3818f087a016c05a80eb07d6264c5798661181e1c0420e84ca80b70acc224828512ca190460786450dee198438484f90bd2097c681858109ae32f402d859481ab252c22482b3040e05bc0c78d5511ae090c01384911a2a19842938c0f0e0230341718d0309fe14dc36b80d4831f1a8c3578c0f0cd6160c142416f848a0b12077c22d01dd03c62fe816e81df209c45f88b501e203ba09bc29d003503be499829d01dd03c647c80ff1249039609b80e501c603c468440ef920212ac49940918486201a022c455163a05dc02282bf01de0244605418d80ca011a0c2c23915e500e622482d1007231620bcc39502df177c2a285ad0a9e019404f851b0aed05a611a8c5e8293114431986f503ca088203ec00508ce0aec14b82cf0cc21c042f885ef09fe0c3c018858f0b221bca002c07d0f9226440a4819b000a06340a48168800b0524002876902d301f4239876a800b00140a487590336112c22e81a8829300141548793000a057c16c82db0336112c23081e1084904561fc809280fb066c22f800508960b6c16c8d210d4a057c1e683f9029205a4395807d092604543ce41698336001416d82d91a42198c130414985b60b640cd80051a42198c130819b08be001422582db05b2) (ReplayFast.packedGroup 6 0xe640858109025e342c01e808681c70af4071412f81a20392059c109021600f405940e383aa341a049c415088501fe1198cae809711c4307403781c6024c2398d1d009601fc22480eb025e04d42048407115a00dc49b4135879e1b6462c85f50d4a13fc37b83c1144217a426b85810a3e16a437286c7033632f411a8774825f23f449e88b9053a10246438cef046a02d409788da80ff012c68e809308e603ac0718449108a219441a8859053a00dc54d819080973474049847301d6038c02583870616112420a807f026a117c0a387090e16197c335843d04be04f401b88a0827b34ac4594135917204fc203817d128d01fe2398d1d082a0c2c0258387012621144328835026e1474321813502ce1fac02f807f018a04f20a0c40916e1038e049829d0892012c071847301d63474069c2cd0cc219a4380865f01a6050449e88b9081211842a1414188be1b6421e83f9081224dc0a088ac81a70e1c1e7831b061605ec28e841506ba017c18084cd01a611fc2038147128d038e049829d0892012c1c3884510620ac4239886501c620d40c881150fe60fe431a85e702d616341d9811910be0f240a0840f0c9219840b482cf107a08c44e140e3889220c40718845012600243f582d310790616225856882ef0fec24a417187fa08420b6c3470331005e030801682a30a6c26e414b856606820a1c5410b720c4c661413f99de162455f411785620ad4159889e81d70ac415a88fc8127012c1c3844901d6045c4748851114e247c15b840908e624a46888c59022a231455f859d0a621bdc05a81330125045623087050c821a943b88d03181a0a14242859d0a6204cc05a8114822f012c07581c901c62062075c31b00960e1c1e7830b082a214428e86430a1a0d7402184cd01a6101c49140d3970a304c5ca8ca50609012e68e84730096034c08b844901d5045e2248d5d113d034e474804b8892012c08b804b08e6347406988b8825f002412580ab18e5012e2398d1d0096112c69b88a7125200dc440404b9a3a11cc45584870d461a9460786f7025e0ae437685f30a6216740e9804b036a303405a813310320e64049c0930822076a097c4731251045e22f84870d5e19ac0c240d388c2121c357866b01a503ae23084870d5e19ac69540e587262822071c0cf0d590366223885e81a708e4135402b83aa00aa05ec0bd169d010e0218300817b2f5c5e781bb17c900ae0d880bd00560a5205ec2510366063205bc3a9016d027e04f8946816f16fc2b0409f922e03f4432408381062ee45e881bb17cd023623884150a3a0e44185857d0afe325c2a08064810b2ccc56f81511685020610184eb03f901a61a18337159d017e1ae804306c9014e2be857b0a320192010c30b1345007628183da803708f4635401588960392006c3e104010026004841107460054692801a80130054006805f002a11cc00480eb00a50026006800906160e4420a851d06ca0d7402183e316ba1824010400988fa005468e800d025a2cc4034845f08b234c45088a1308e611c41e7808101b20e1c00484871732113c35186a50b3a303c31a801d06e20fdc21c8921038d01a62398069048e0a3a040c12d17260784598405f825a017c598400d802a003405b801b882211cc00d8819115611241d18471125202043518825114d020624381c9081e229a034c449017a039445c401b8892104423984710036354c03482b501020e44207814718921fc2040c44900d20ad46a98411013e16f46508133010a0a5c04084c503421f8a040c7e101021fc2042c7e50ffa02062048abe80d3200c159808c8037009420884730036117c15a8081070e0e24034840f028e3124437408188be1124040401b88220e8c48b80bd0036142c49e81e50109006e00d883a817b21ec09b8872816f06fc006409f8fd21fd423b8812811b1fbc3fd84c5102d021620481168103121c357866b048a2bca034c449053a01a467f888710b2242c11e815c80d3117c243852f0d4a08f431a884310f2137c4724053925e24246258884801b1764006401d8266007460681c7114d00760a5801d027e21942fb8884803b229407e883a801b11c400a800d06160e4428e864306ba010c00e806907c60c04296805280d3157c04089a300d20dfa029cce5040229cc097401d87220c2c238808500a6034c6a24009871210142048869001220da006c01502863474224847303be027c427800d016e167404685c502da05dc22f801d19e5027e0968b2903da03642ba856f16de2e5404f8b85062a0dd458880bd01c60ba457d409f86420cbc0b8400d802a050c68e847308e2077c42780b702da00340ec83f10752019404f851b02ee0e1c6b44177837a07ba006c1df028602dc06c800d025a0f3c0bb8b250a060c1433e867f0d3e1b0c18384a70b02145c59685cd165505de1f48176816f10142048869016e20da0bbc16d02ee22b20f7c84f025a2a6c0b680d9053a117c5938cff095622b20f6c12d16522e340f0c38901b105ee1d184110a15052e45d8489125d050e0968b0d00be2ca2097cced06f9017e27087f90fda047440a404b88c218fa00ac473002900e60a681450051005602f882b0072017c224812f002a012c0a180370ffe10243f14143853a01b615a83d28097112415a845f161a0a742a14015802a04bc01c805f08920aac14e81ed0b7a))) (q (q (ReplayFast.packedGroup 6 0x4a62c6863c824f091c619411199122cdc0ba40d3853e067c12e40a38a92030c0688d4e80fb0e8403e406d845a034c0058851024e002400580a31096218414b813d022201b2093ccc50237002c41a406987f201a207ac44d01e9036606c80268147112401340a18146028208ac51d19c90446607870102fe3032087c2e702ed04165e98ac903822fa2072c00901c9040e1948c0281fb010458040f187f6217a072c00b10c1038e005884481a7001443240cd88960ad424740bf8b620e92037c44b0b0d01ae005884a80670acc1c6402b88a2057200eccc5049601bc118801d00e600ac28a8915124e31f414e82cb0cce193c07181ce8057092c46c824b003a03ec08189150c46067c003819f169e16f4049893b16ba176466c401d849600742b88b23122a1474019401d8492092c037823100562c7c48a801d073a15d4019c93b004e01ec55e88d8803b098c58f826500b206b44938027122a31f414e82cb0cce193c46c819f039601ec49d83650bb2174c5e18bcd168200745e5402b80d6092c01581ab19120e6401380330bb20d9c49d807b006b01a40664033806615dc05f893a8057092c124806f046200d42ba80d3004e249c48a8c7d053a0b2c3308c0f11b2067c07880e50d161a5c184840b005622da078cb4f067e03c2072c0e1033e0e3c5a740bf817e0d82035c2490496155c2b6821701ca0164629806b06fd03c619e8aba81d709ec5df40e5849615ac67e803481c7067c46c406981c601a401b40e386620cf419f8ad281af2b84689832b15ad03366ac8ade803b160400e406f819a15c41df851b00de177a066c399077e15142fe8576818f22640cf88a2818709242a483728183030c68f40bf86f20412050c1d719550226301814e80df04c4037402790c6009c04480a110a102d62a480528143038c3f5824702f102264318089004d027e28d852d0afd02264288845072a02243f5823d01e2065c432885f089a34cc2c9884a8113323c418819701c901f62c9831680f30224029402790c601f4236802710a220f43f58865056a01e44188451091d01e6301885108da21943f5824308aa2bcc33086670cd2303c3808625013e20d40a782c307360e1c05a807910b1027e0b084670ee230341428d03016a14c42358395032e32741c0885f08260da4226805b07b21972023c119008d009e4288027107902562098c34804f11b44328b59106a058414c811104920af417f8831004e11444e781d102a20c0c4258255094901f6431807d10a220f442287eb19f226b4418407d90c6214441e8845046a317c33186350dee180c0cb8c1b10be20c42b18a57044230640f383b516ba06ac5c0403797ea301c19c8ae0805735446948694801708b4002c44900120014005894b01ae1a8c3578c0f0cd6354445c80a1122e027c12f804f04d603ac415802b0486236a005c00501420ad400580d70d5e19ac693400b8012002c02d891304e2013c4a1400b801600dc06b88a10d5e19ac0f4400b856a117c02d87bb122622d4070829d03d202542a18b6102961984334851f0812054c380865f00160b8c24385910b1e13fc0ca80be800b24a40508009124a241406b86a50dee00dc06088a703b6234402788190f1e035c35386310d52193c35286f708020a8c16885e709ae163c29380050f1e035c354864f0802117c15c8d1118b216840ca86bd046e067c03e4005833e090403a81a90396073c09d84fd0236001203ec07500fa073c1c485168183229c04881da814311240508009053a030444780cd1125030606080d70d4a18d426f891708020e2a060c94b08ee244a050c449014101c603886328143028406b86a50c6a049c44040a18012249204bc297059101c63498a28809f031c04b80c100e20694027827b014e028404783a681eb164c642402b848e0afc155816503aa00aa06bc45d093100ee29f803a81a717642eb8ab8819b10040364047852e08fc0cf81eb04ea0962015c02b034e14b4032805d145900ae12381d5057e0aac0b185a703fe0bb4052802b052a089406b8046819304cc26d407d89061a9c31886a90c9e01d411d810f01ea095c025c20f039500de15d84a280130324025800910c9009e33081491625002602588510e6a00dc103807d00121fac41e8027031620d203ec04b10a21cd401b820701a620f40668835109608fc03e40d3806e092402580811062034c072c85f1896212a069c03703aa0af40258851074610446928835139e1984130404b806e154401b818b0096045404f82b508be1124072800901fa0b3406985b2822b009401b40e5806e154401b804b019a044414e80d1004a15240728449013e05041e94111856a0acc45c40fd85320a5c465404b8b7a012c07e8111124503f607e89048097045409781290fee002443a803700960624437404b88c2157433086690b7a303c32f8489087a04cc025888c825304bc08a80370252062422580091002225c24782b50aa222e208ac12f001200dc40c88d11102112c68786350312229c2308d190aa20e1c08a892882530a6c2258461056604d42a1412789be2412014c129005204fa064c551006d020612482bd02c60aac0ea80ab185a02040d3806500ba2752014c127018603240144001800200aa09fc2bd04920b7468f81b1009d04f63308d2e826b0a6c0c28d2e825f00dc12480d10a92) (ReplayFast.packedGroup 6 0x6a04dc12f01e208cc09d809b16922c8c0888b050c462c7c22b81050b2605a2028c11b0245011613c8bc0803b0074235839700a2007417f80c7008a02ec49240c7849203ec07c80bb008a063c0138231018e223a07dc0bb008a250a05dc0bb186a007205dc413003901160228249004e03e400e8231025a065c30180fb116602ec06382af0bf2045a05dc0fb10dd011600e8c3501760fe40a5812b0492009c125801d05fe04e42328045056e24a430085df0b3a0f7c491404590ee230c47888eb054a01143008a16817704b4440802702560aec0a580bb1245052e667801c825b0bfc00e412b81f2229a07dcd51053a303c3308c4681f3007423780fb01f2328a07dc0fb003a0e7c32d40fb803a11bc07d8ca2800300045ef8be302962b1a06fc0df01e208cc09740dd81ba04aa08eccc5001503760918451045a1b9c06e819b023904ae091822d0316114408ec027098a006a04ecc690cc618d41a4809d0279046e08e801a82270524078813b0632058203bc12d00ee056a05ec6f7084209da00fcb27003e2be2035c189048a08ec4744001800204c407f8ac280032b140008bdc80670a74248844d033a00cc459403f807e044c031806b025502e614182790171020e04180bd023603fc5ea8be1036e2ef2000c3390001052e19a8000826f0ccc0004131867e0002096c40300010496193800082430c94000411f8682000208dc33d000102d612380b4801b277c00640a38732028a087c24b079503fe198800081cf05740bf845b02bd038e2268451021d037e11f823902f1035e1cc8ce480ef01dc00040d3812a0de42be4085810a034c0a981571541034e5998b2102aa2a7a01ac03506ce000203dc07b000103361b280d7000102561b080df000101c637d81210cb2034a022c07114c10006000891e806304b4598401f803e31da017c1391409000606682670001000e29585390af5000649e8001110e33e406640018006000415a8451091e2352001c003104100064858045012a221c01380cd04e200040cb88ae80030a5c0188003019a119c255802f000223d204ac477004d011606682b501ce221c22884c5004d00c600180cd053a00c43f4847704e2221c41182ab005e01143ff402f856a097c330870108ce15943b8802f029500c64098003800602540664003819a30d406684170c060e7c01880e308c603341cf80cd082e180c15a829d16c214c42ed857d0aee08c429280030922221c226814f115d038e15a80cd1162217449f814f01c500c60188026805f04cc2ce802f00b5038e267888680630a741a48938800b00140988141024a05aa002c005023e046a012c01b0062038414b82450066016c012827102dd00c60c280ff052e038415980970066198402d8c0f08e604dc0718031050904de15980970cc2303c4c080e481ff239c11680ff026d02e664180b8828f0a74153812e824f049c09d829b0235049e14b82a1024d040e1238c4081af035c0a3810303022b620d2c15d140a04da0d0c19b01e20ae4077419b856a0ac4071411f823e04fa03cc09f00f1066608e81928303051c1938ae4828f035c081833d064a2b6a081c341067e040a06bc0d71a260d0c1968c0081bf051c06f81fb0301051e06f8147066a0c7456d414795a60ca45f740d981b2051c097847702f50036368800c832b0afc04784b083231b6c01280588177119409c80ba831b0a0c61d80b8800b001462b401d800a0072013c005004d062e0028c7c830b001452e417f800a20e20bdc005108105e600288c882ef001444e416f800a25120b5c00510cd05a6002892c82cf00144a84165800a237a0b1c00512910586002893082bf0014438415d800a228a0a8c005115105260028856828f00144674141800a213209fc005123104f6002891a827700144834137800a247209ac00510d904c60028832825f00144694127800a220a091c0051121046e002887e821f001444a40f1800a23ba077c005126903a600288c081cb00144a640e3800a240a06cc00511c50336002893a80bb017413e822a818f0a6c66a8a6a817309e43254069800a01a2057c005116d01a6467895b11b900de00288cf0612237201ac03500d202bc01b833517f102be1a08d3c81370014469819f120d01b60368005133101be00280c680db001440e880b046a203a035c2ab05c206bc0fe4031800a02e447d40238b62158200dc0051229005600288fa801700144144009924e00160368131001600140778009107a03344284009801621440048015143e046a002c00b106208b4002884b01ca038c097801b10a2112415a845f0012081c39a883d0486008c69980310c2a19842c8858f0a4e1684380819b09a217c2000c2ab02c6000200dc2ab02c60024000c48d0a92091c0ea82bd034e049c0d9800100ca07fa004c22d000a211411680050262038c428800901ca01bc41840098136038c07081310572117c035800900b61124151810f01b20244428801b047a02bc3308491070e0e24380852502de216206cc0e10012016c42980d9052e08f407840e380da1faa057c2b101d1026e03680e3023501be0af82b908ba08f44bd861500de198c2cf85a107a202bc69085330dee18d4154856318320884091809a81c7038c077800b026e2142077c00b0fd5026e04d84d701dd04c6005812f845a2192078c0f10b81)) (q (ReplayFast.packedGroup 6 0x3fc00f40058012002c00e8003005a0024005801d0732000c0868007000a01641118095019a15e42718cc0800f000c004800b07320074085400380020024005800700a20014004800b003a0e6400080070006068400b800f004e00340918127134e004404e80e68023001400b811302a1003600780010012002c0068cd1003500360078027053a0032007c0050b7a003c298855518de17640088013029a0712009c5bd00020024005801d00260a2414181d704d2051401c804d0d01004e2de8009001600741cc8001040607fc07b84431699004600080090016009c00e8399000e000c039801701d60aac09981230c5e0692007c0010012002c00e8399000e175c2ec857902860192003c009001609442d8800f000e070c2e785b104a2070c1cc801d0ba215f2003c011017e004c29280068027003c004800b073200742eb8578801f0024005822d000214c400785cf016e008c0178429119a0372007c0010012002c00e80bf000a12e402184c11ac216c41288399001e00440e1808d010e02a402082010aa6174c0414011800200240058005098235842d88251098612e400b801d002602a400880eb031a015a009c0010012002c00284c11ac2094405f84c309720e6400e8025006202ac05c8057007e06e2003c017000e00ec0b04007804e001411681a1002e001c00a400f80020024005801d017e00142608d610b62094426184b90732003c031806100ce006401280eb00ae337464f8045031a04042c58525013204a409140038bfa027c0014007847200ca000c22d028e001406f80170012002c00e8013000200540108b4900de00f41a48006804300240058399003a06ac0d1862301fa2c8c06985d90069004e002800900160e6400e80f1025e04ec03f81ab19fa188c5918ccd0069000600280df0001001e0b2807f02790016009800900160e6400280210a3615240688209000e008c04540218012002c00e800501ad004e004800b000a0e6400e81150145001e004800b073200742bd85cd0af1001600385530ba2175c2ed851d0a2a00dc13181ad0012002c2928399000a004c01481910792009c41f808508a604c40908adc8027051c009802b059a198c33386f70c9e17a4034844d02d601ec11f81cc800b00240058399016a020405f8004800f002400585250732012c2ec804f009200d400380f700420204002c123000a064a010c147002600ac16686630ca2195c37b85e900d2111422680e302ea011c09f4013829204bc09d816901aa164c03840078012002c1cc804b0bb2012401a81e3009e007415e8555018200dc13181b1020608ac02980070012002c1cc801d057a030408180530212029c0108086800f00240058c3f0732005c00d800701ca01bc233801280a70024005801d01650126027800900160e6400e804902120024068800a809f0024005804b01a2013a014c0090016046401481930245013e01b81b3017e0194004800b003a0af42aa80c10b9e17641cc805d09d20f2401480b2809700240058399003a337a01bc0090186002a017c01702a203bc0a4802f02c1006e0a4805502c1003600b80af0692058a000c02701ca013c06e800902fa014c00a800b0732007400d80c50196012c03d8037001a02ac155805b15961764000405b999605ca025c5bd06160e0c20a851d00be00e200dc17d0b7a024c0048015053a0b2c33186f70016007403d8037014202ac155804b1692043c10081d10a4a02f42f282530035012e00e8107031a078c07e859b040600e45dd4037853a0b2c333864f0cc21c0400b80af006e142468180bb0095014e14e82cb0cce193c004800b073203440618549010206b4504801b00f6031c0e54013853a0024005801d03ba0af45b08531018214040d881b3004e006c1a4827102c6004c0b74051803a0e6403c402598f619ec2bf40098012005c0138025015d00ae02782b3056230fc015404f802e062a015c01702ed007e2ed8aac802f08b4029801f0012062400b806d009e048c06c82350029005e00480270312068400b81230056006a00fc053003e002c0278123004e014429280dd033204ea028c01f00160e6400f800b003a01440548201019e03f2028c01f00160144050808e80a3007c24e800a803f002402981bf01c2016c01380e100a60afc23c8a1f0122068409180510036061c52b81330c6e18d4318866300ee056404b839101da03cc00f405582d205c409d4053823a038400d806b00a6005c0b481231a3a016c02a807c80d7014c035816b045a059c23b8017024501ae11684d904e204d2029c0090016014c0ae80250281014e116805311661364074405380160094013403b845a04ec0b4815101de05241dd86410d1a03d2018c0050061000e001803b00a5015e02b8268807b05040cf817a802f022403a801701c200f404d824c807b0384056824c802f01d404480e1057e005c0358c31004d005e00b803d0c52060a04dc0a5032902266628cf9001501d66628075091603e403a8cc501360e1c044409b81360e545b6409b8916093203accc5001601ac01380750556036c0b98427001204640c4899103423134332863101922ba203accc5049a3314005806b004e264415f8d1d00b611e40c48187034204cc131814701360b2433280750c622a9c03b8623016103e60c48804818f067c01b40bb833e) (ReplayFast.packedGroup 2 0x6001c00185d90bb60014005800100122e4c5d08137023e2e040b68ab68013000c2ec85db000a2e4c5d081251715001e00480068003105c000400b88260002004c6030001001e2508000800b106c0004003872a0006004800b003a0e640008003021a02a401380050a3a2cfc03d8aa91556)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18121 : (runProg 6 (evenMask 217) (s18121,get4 s18121 0) p18121).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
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
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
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
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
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
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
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
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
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
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [12] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 51] [12] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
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
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  intro h16 h20 h38 h56 h62 h64 h80 h84 h91 h92 h102 h103 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := (R u91 Z1360 91)
  have u28 := (R u92 Z1413 92)
  have u90 := (R u124 (R u92 (R u91 Z1443 91) 92) 124)
  have u96 := (R u124 (R u92 (R u91 Z1446 91) 92) 124)
  have u76 := (R u124 (R u92 (R u91 Z1449 91) 92) 124)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have good : Claims4 f s18121 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4775 u38 38) u102 102),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1144,(R (R Z6326 u16 16) u80 80),Z1144,Z1144⟩,⟨Z2249,Z7770,Z2249,Z2249⟩,(R u120 Z3298 120)⟩,⟨⟨(R (R Z188 u76 76) u84 84),(R (R (R Z5139 u38 38) u96 96) u102 102),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u93 Z1488 93),Z6644,(R u93 Z1488 93),(R u93 Z1488 93)⟩,Z2446,Z3651⟩,⟨⟨Z395,Z5576,Z395,Z395⟩,⟨(R Z1763 u102 102),Z6949,(R Z1763 u102 102),(R Z1763 u102 102)⟩,(R u49 Z2587 49),Z3880⟩,⟨⟨(R Z748 u16 16),Z6014,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u103 Z2027 103),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u103 Z2027 103),(R u103 Z2027 103)⟩,(R u49 Z2895 49),(R (R Z4428 u90 90) u96 96)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4859 u38 38) u102 102),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1192,Z6378,Z1192,Z1192⟩,(R u45 Z2301 45),Z3384⟩,⟨⟨Z275,(R (R (R Z5238 u38 38) u90 90) u102 102),Z275,Z275⟩,⟨(R u29 Z1506 29),Z6771,(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R Z2486 u80 80),Z3756⟩,⟨⟨Z475,(R Z5710 u96 96),Z475,Z475⟩,⟨Z1821,Z7180,Z1821,Z1821⟩,(R u113 Z2708 113),(R Z4050 u76 76)⟩,⟨⟨Z908,Z6070,Z908,Z908⟩,⟨(R u45 Z2084 45),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z3016,(R Z4551 u96 96)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4961 u76 76),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u20 Z1213 20),(R Z6448 u64 64),(R u20 Z1213 20),(R u20 Z1213 20)⟩,(R u109 Z2326 109),Z3462⟩,⟨⟨Z328,Z5306,Z328,Z328⟩,⟨(R u93 (R u91 Z1592 91) 93),(R Z6817 u64 64),(R u93 (R u91 Z1592 91) 93),(R u93 (R u91 Z1592 91) 93)⟩,(R u113 Z2512 113),Z3795⟩,⟨⟨(R u91 Z550 91),Z5773,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1837,(R Z7319 u64 64),Z1837,Z1837⟩,(R u120 (R u103 Z2819 103) 120),(R Z4099 u76 76)⟩,⟨⟨(R u20 Z999 20),Z6208,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z2182,Z7533,Z2182,Z2182⟩,(R u91 Z3044 91),(R (R Z4602 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R Z5023 u38 38) u76 76) u102 102),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u92 (R u91 Z1391 91) 92),Z6546,(R u92 (R u91 Z1391 91) 92),(R u92 (R u91 Z1391 91) 92)⟩,(R u45 Z2386 45),Z3614⟩,⟨⟨Z353,Z5498,Z353,Z353⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6857,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u113 Z2549 113),Z3847⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z5970 u16 16) u80 80),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1867,(R (R Z7415 u16 16) u80 80),Z1867,Z1867⟩,(R u120 Z2876 120),Z4216⟩,⟨⟨Z1107,(R (R Z6294 u16 16) u80 80),Z1107,Z1107⟩,⟨Z2217,Z7646,Z2217,Z2217⟩,(R u109 (R u93 Z3150 93) 109),(R Z4733 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4804 u38 38) u102 102),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1154,(R (R Z6334 u16 16) u80 80),Z1154,Z1154⟩,⟨Z2260,(R Z7807 u64 64),Z2260,Z2260⟩,Z3319⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z5150,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u93 Z1493 93),Z6660,(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R (R Z2460 u16 16) u64 64),Z3691⟩,⟨⟨(R Z403 u80 80),(R (R Z5607 u90 90) u96 96),(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1789,(R (R Z7068 u16 16) u80 80),Z1789,Z1789⟩,(R u113 Z2604 113),Z3885⟩,⟨⟨(R Z774 u80 80),(R Z6028 u64 64),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z2048,(R (R Z7459 u16 16) u80 80),Z2048,Z2048⟩,(R u113 Z2933 113),(R Z4452 u90 90)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4871 u38 38) u102 102),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1197,Z6410,Z1197,Z1197⟩,(R u109 Z2314 109),Z3422⟩,⟨⟨Z285,(R Z5263 u96 96),Z285,Z285⟩,⟨(R u62 (R u29 Z1510 29) 62),(R (R Z6783 u16 16) u80 80),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,(R u49 Z2493 49),Z3761⟩,⟨⟨Z503,(R (R (R Z5724 u38 38) u96 96) u102 102),Z503,Z503⟩,⟨Z1825,(R (R Z7195 u16 16) u80 80),Z1825,Z1825⟩,(R (R Z2757 u38 38) u56 56),(R (R Z4078 u76 76) u96 96)⟩,⟨⟨(R (R Z933 u84 84) u90 90),Z6090,(R (R Z933 u84 84) u90 90),(R (R Z933 u84 84) u90 90)⟩,⟨(R u109 Z2121 109),(R (R (R Z7485 u16 16) u64 64) u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R (R Z3023 u27 27) u60 60),Z4563⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4981 u76 76) u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u120 Z1237 120),Z6472,(R u120 Z1237 120),(R u120 Z1237 120)⟩,(R u62 (R u45 Z2332 45) 62),Z3496⟩,⟨⟨Z332,Z5426,Z332,Z332⟩,⟨(R (R Z1627 u16 16) u28 28),Z6826,(R (R Z1627 u16 16) u28 28),(R (R Z1627 u16 16) u28 28)⟩,(R u113 Z2519 113),Z3813⟩,⟨⟨Z556,(R (R Z5802 u38 38) u102 102),Z556,Z556⟩,⟨Z1849,(R (R Z7399 u16 16) u80 80),Z1849,Z1849⟩,(R u120 (R u103 Z2823 103) 120),(R Z4120 u76 76)⟩,⟨⟨(R u20 Z1008 20),Z6226,(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨Z2186,(R Z7556 u64 64),Z2186,Z2186⟩,(R u124 (R u92 Z3087 92) 124),(R (R Z4619 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z5041 u76 76),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u91 Z1412 91),Z6560,(R u91 Z1412 91),(R u91 Z1412 91)⟩,(R u109 Z2409 109),Z3618⟩,⟨⟨Z360,(R (R (R Z5533 u38 38) u96 96) u102 102),Z360,Z360⟩,⟨(R Z1734 u38 38),(R Z6873 u64 64),(R Z1734 u38 38),(R Z1734 u38 38)⟩,(R u113 Z2554 113),Z3855⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5980,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1871,(R (R Z7421 u16 16) u80 80),Z1871,Z1871⟩,(R u120 Z2880 120),Z4231⟩,⟨⟨Z1116,(R (R Z6302 u16 16) u80 80),Z1116,Z1116⟩,⟨Z2230,Z7675,Z2230,Z2230⟩,(R (R u62 (R Z3182 u61 61) 62) u64 64),(R Z4741 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4827 u90 90) u96 96),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1172,(R (R (R Z6346 u16 16) u64 64) u80 80),Z1172,Z1172⟩,(R u124 Z2271 124),Z3328⟩,⟨⟨(R u65 Z221 65),(R (R Z5160 u38 38) u102 102),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1497 93),Z6676,(R u93 Z1497 93),(R u93 Z1497 93)⟩,Z2469,Z3715⟩,⟨⟨(R u1 Z408 1),(R (R (R Z5618 u38 38) u90 90) u102 102),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1800,(R (R Z7075 u16 16) u80 80),Z1800,Z1800⟩,(R u113 Z2615 113),Z3982⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z6042 u16 16) u80 80),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u120 (R u103 Z2062 103) 120),(R (R Z7466 u16 16) u80 80),(R u120 (R u103 Z2062 103) 120),(R u120 (R u103 Z2062 103) 120)⟩,(R u62 Z2964 62),(R (R (R Z4518 u38 38) u96 96) u102 102)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4912 u38 38) u76 76) u102 102),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1201,Z6424,Z1201,Z1201⟩,(R u109 Z2318 109),Z3434⟩,⟨⟨(R Z296 u102 102),Z5271,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u29 Z1555 29),(R (R Z6788 u16 16) u80 80),(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u49 Z2499 49),Z3765⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R Z5738 u96 96),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨Z1829,(R (R (R Z7201 u16 16) u64 64) u80 80),Z1829,Z1829⟩,Z2787,(R Z4083 u76 76)⟩,⟨⟨(R u91 Z979 91),Z6146,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z2151,Z7491,Z2151,Z2151⟩,(R u124 (R u91 Z3029 91) 124),Z4587⟩⟩,⟨⟨⟨Z88,(R (R (R (R Z5003 u38 38) u76 76) u96 96) u102 102),Z88,Z88⟩,⟨(R u93 (R u91 Z1293 91) 93),Z6484,(R u93 (R u91 Z1293 91) 93),(R u93 (R u91 Z1293 91) 93)⟩,(R u62 (R u45 Z2339 45) 62),Z3528⟩,⟨⟨(R u103 Z336 103),(R (R (R Z5455 u38 38) u96 96) u102 102),(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),Z6841,(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,(R u49 Z2524 49),Z3818⟩,⟨⟨Z567,Z5846,Z567,Z567⟩,⟨Z1856,(R (R Z7404 u16 16) u80 80),Z1856,Z1856⟩,(R u103 Z2833 103),Z4152⟩,⟨⟨Z1042,Z6244,Z1042,Z1042⟩,⟨Z2192,Z7571,Z2192,Z2192⟩,(R u124 (R u92 Z3093 92) 124),Z4670⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5068,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u29 Z1473 29),Z6572,(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u109 (R u103 Z2419 103) 109),Z3633⟩,⟨⟨Z369,(R Z5541 u96 96),Z369,Z369⟩,⟨Z1752,(R (R Z6933 u16 16) u80 80),Z1752,Z1752⟩,(R u113 Z2558 113),Z3866⟩,⟨⟨Z716,Z5994,Z716,Z716⟩,⟨(R u103 Z2004 103),(R (R Z7428 u16 16) u80 80),(R u103 Z2004 103),(R u103 Z2004 103)⟩,(R u120 Z2884 120),(R (R Z4336 u38 38) u102 102)⟩,⟨⟨Z1132,(R (R Z6313 u16 16) u80 80),Z1132,Z1132⟩,⟨Z2238,(R Z7740 u64 64),Z2238,Z2238⟩,(R (R Z3235 u61 61) u64 64),Z4751⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z4850 u38 38) u96 96) u102 102),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1180,Z6362,Z1180,Z1180⟩,(R u124 Z2282 124),Z3351⟩,⟨⟨Z247,Z5217,Z247,Z247⟩,⟨(R u29 Z1502 29),(R (R Z6716 u16 16) u80 80),(R u29 Z1502 29),(R u29 Z1502 29)⟩,Z2478,Z3733⟩,⟨⟨Z459,(R Z5633 u90 90),Z459,Z459⟩,⟨Z1815,(R (R (R Z7081 u16 16) u64 64) u80 80),Z1815,Z1815⟩,(R u124 (R u120 Z2659 120) 124),(R (R Z4016 u38 38) u102 102)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z6054,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u120 (R u103 Z2066 103) 120),(R (R (R Z7473 u16 16) u64 64) u80 80),(R u120 (R u103 Z2066 103) 120),(R u120 (R u103 Z2066 103) 120)⟩,(R u124 Z2986 124),(R Z4527 u96 96)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4932 u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u20 Z1206 20),Z6432,(R u20 Z1206 20),(R u20 Z1206 20)⟩,(R u109 Z2322 109),Z3455⟩,⟨⟨Z308,(R (R Z5284 u38 38) u102 102),Z308,Z308⟩,⟨(R u29 Z1568 29),Z6799,(R u29 Z1568 29),(R u29 Z1568 29)⟩,(R u113 Z2508 113),Z3773⟩,⟨⟨Z519,(R (R Z5755 u38 38) u102 102),Z519,Z519⟩,⟨Z1833,(R (R Z7298 u16 16) u80 80),Z1833,Z1833⟩,(R u120 Z2815 120),(R (R (R Z4087 u38 38) u76 76) u102 102)⟩,⟨⟨(R u20 Z992 20),Z6178,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z2158,Z7505,Z2158,Z2158⟩,(R u124 Z3033 124),(R (R Z4596 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R (R Z5012 u38 38) u76 76) u102 102),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1328 u28 28),Z6536,(R Z1328 u28 28),(R Z1328 u28 28)⟩,(R (R Z2381 u102 102) u126 126),Z3566⟩,⟨⟨(R u103 Z344 103),(R (R Z5476 u38 38) u102 102),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6849,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u49 Z2528 49),Z3823⟩,⟨⟨(R (R Z586 u16 16) u28 28),Z5960,(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨Z1862,(R (R Z7408 u16 16) u80 80),Z1862,Z1862⟩,(R u120 Z2871 120),(R Z4211 u96 96)⟩,⟨⟨(R u93 Z1077 93),Z6268,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2205,Z7612,Z2205,Z2205⟩,(R u124 (R u92 Z3097 92) 124),Z4676⟩⟩,⟨⟨⟨(R u20 Z160 20),Z5105,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R u93 Z1484 93),(R Z6600 u64 64),(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u109 (R u103 Z2423 103) 109),Z3644⟩,⟨⟨Z382,(R (R Z5553 u38 38) u102 102),Z382,Z382⟩,⟨(R Z1759 u102 102),(R (R Z6938 u16 16) u80 80),(R Z1759 u102 102),(R Z1759 u102 102)⟩,(R u49 Z2577 49),Z3875⟩,⟨⟨(R Z721 u80 80),Z6004,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u103 Z2022 103),(R (R Z7445 u16 16) u80 80),(R u103 Z2022 103),(R u103 Z2022 103)⟩,(R u120 Z2889 120),(R (R Z4388 u38 38) u102 102)⟩,⟨⟨Z1139,(R (R Z6320 u16 16) u80 80),Z1139,Z1139⟩,⟨Z2242,Z7748,Z2242,Z2242⟩,Z3261,Z4761⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4783,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1145,(R (R Z6328 u16 16) u80 80),Z1145,Z1145⟩,⟨Z2251,Z7776,Z2251,Z2251⟩,(R u124 (R u120 Z3307 120) 124)⟩,⟨⟨(R Z189 u76 76),(R Z5143 u96 96),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u93 Z1490 93),Z6648,(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R Z2456 u64 64),Z3668⟩,⟨⟨Z398,Z5580,Z398,Z398⟩,⟨Z1765,Z6952,Z1765,Z1765⟩,(R u49 Z2589 49),Z3881⟩,⟨⟨(R Z771 u80 80),Z6016,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u103 Z2028 103),(R (R Z7453 u16 16) u80 80),(R u103 Z2028 103),(R u103 Z2028 103)⟩,(R u49 Z2907 49),(R Z4430 u90 90)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4861,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1193,Z6382,Z1193,Z1193⟩,(R u45 Z2302 45),Z3385⟩,⟨⟨Z276,(R Z5242 u90 90),Z276,Z276⟩,⟨(R u62 (R u29 Z1507 29) 62),(R (R Z6779 u16 16) u80 80),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,(R Z2487 u80 80),Z3758⟩,⟨⟨Z476,(R (R (R Z5718 u38 38) u96 96) u102 102),Z476,Z476⟩,⟨Z1822,(R (R Z7188 u16 16) u80 80),Z1822,Z1822⟩,Z2731,(R Z4055 u76 76)⟩,⟨⟨(R (R Z930 u84 84) u90 90),Z6078,(R (R Z930 u84 84) u90 90),(R (R Z930 u84 84) u90 90)⟩,⟨(R u109 Z2110 109),(R (R Z7479 u16 16) u80 80),(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R Z3020 u60 60),(R Z4552 u96 96)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4969 u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1215,Z6456,Z1215,Z1215⟩,(R u109 Z2328 109),Z3463⟩,⟨⟨Z329,(R Z5420 u96 96),Z329,Z329⟩,⟨(R u93 Z1593 93),Z6819,(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u113 Z2515 113),Z3799⟩,⟨⟨Z551,(R (R Z5796 u38 38) u102 102),Z551,Z551⟩,⟨Z1838,Z7370,Z1838,Z1838⟩,(R u120 Z2820 120),(R Z4103 u76 76)⟩,⟨⟨(R u20 Z1001 20),Z6210,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z2183,(R Z7538 u64 64),Z2183,Z2183⟩,(R u124 (R u92 Z3082 92) 124),(R (R Z4603 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R (R Z5024 u38 38) u76 76) u102 102),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u92 (R u91 Z1394 91) 92),Z6548,(R u92 (R u91 Z1394 91) 92),(R u92 (R u91 Z1394 91) 92)⟩,(R u45 Z2394 45),Z3615⟩,⟨⟨Z356,Z5502,Z356,Z356⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6862 u64 64),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u113 Z2551 113),Z3850⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z5972 u16 16) u80 80),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1868,(R (R Z7417 u16 16) u80 80),Z1868,Z1868⟩,(R u120 Z2877 120),(R (R Z4218 u38 38) u102 102)⟩,⟨⟨Z1108,(R (R Z6296 u16 16) u80 80),Z1108,Z1108⟩,⟨Z2220,Z7660,Z2220,Z2220⟩,(R u109 (R u93 Z3151 93) 109),(R Z4734 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4808,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1155,(R (R Z6336 u16 16) u80 80),Z1155,Z1155⟩,(R Z2263 u60 60),Z3320⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z5156,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R u93 Z1494 93),Z6664,(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R (R Z2461 u16 16) u64 64),Z3692⟩,⟨⟨(R Z404 u80 80),(R (R (R Z5608 u38 38) u90 90) u102 102),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R u103 Z1796 103),(R (R Z7069 u16 16) u80 80),(R u103 Z1796 103),(R u103 Z1796 103)⟩,(R u113 Z2605 113),Z3886⟩,⟨⟨Z776,Z6032,Z776,Z776⟩,⟨(R (R (R Z2053 u38 38) u39 39) u56 56),(R (R (R Z7460 u16 16) u64 64) u80 80),(R (R (R Z2053 u38 38) u39 39) u56 56),(R (R (R Z2053 u38 38) u39 39) u56 56)⟩,Z2942,(R Z4467 u90 90)⟩⟩,⟨⟨⟨Z35,(R (R Z4875 u38 38) u102 102),Z35,Z35⟩,⟨Z1198,Z6412,Z1198,Z1198⟩,(R u109 Z2315 109),Z3427⟩,⟨⟨Z287,(R Z5267 u96 96),Z287,Z287⟩,⟨(R u93 Z1534 93),(R (R Z6785 u16 16) u80 80),(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R u49 Z2495 49),Z3762⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z5732 u96 96),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1826,(R (R Z7196 u16 16) u80 80),Z1826,Z1826⟩,(R u120 Z2764 120),(R (R Z4079 u76 76) u96 96)⟩,⟨⟨(R Z934 u90 90),Z6092,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R u109 Z2122 109),(R (R Z7486 u16 16) u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R (R Z3024 u27 27) u60 60),Z4564⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R (R Z4982 u38 38) u76 76) u90 90) u102 102),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u120 Z1243 120),Z6474,(R u120 Z1243 120),(R u120 Z1243 120)⟩,(R u45 Z2333 45),Z3501⟩,⟨⟨(R u103 Z333 103),(R (R (R Z5434 u38 38) u90 90) u102 102),(R u103 Z333 103),(R u103 Z333 103)⟩,⟨(R (R Z1628 u28 28) u64 64),(R Z6828 u64 64),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,(R u113 Z2521 113),Z3814⟩,⟨⟨(R u91 Z557 91),(R (R Z5806 u38 38) u102 102),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1851,(R (R Z7401 u16 16) u80 80),Z1851,Z1851⟩,(R u103 Z2827 103),Z4124⟩,⟨⟨(R (R u20 Z1010 20) u28 28),(R Z6232 u64 64),(R (R u20 Z1010 20) u28 28),(R (R u20 Z1010 20) u28 28)⟩,⟨Z2187,(R Z7565 u64 64),Z2187,Z2187⟩,(R u124 (R u92 Z3088 92) 124),(R (R Z4620 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5042 u76 76),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u29 Z1468 29),Z6562,(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u109 (R u103 Z2410 103) 109),Z3619⟩,⟨⟨Z363,(R Z5535 u96 96),Z363,Z363⟩,⟨(R Z1735 u38 38),(R (R Z6886 u16 16) u80 80),(R Z1735 u38 38),(R Z1735 u38 38)⟩,(R u113 Z2555 113),Z3856⟩,⟨⟨(R Z694 u16 16),Z5984,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R (R Z1894 u38 38) u39 39),(R (R (R Z7422 u16 16) u64 64) u80 80),(R (R Z1894 u38 38) u39 39),(R (R Z1894 u38 38) u39 39)⟩,(R u120 Z2881 120),Z4251⟩,⟨⟨Z1117,(R (R Z6304 u16 16) u80 80),Z1117,Z1117⟩,⟨Z2235,Z7733,Z2235,Z2235⟩,(R u62 (R Z3183 u61 61) 62),(R (R (R Z4742 u38 38) u76 76) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4828 u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1175,(R (R (R Z6348 u16 16) u64 64) u80 80),Z1175,Z1175⟩,(R u124 Z2274 124),Z3333⟩,⟨⟨(R u65 Z227 65),(R (R Z5164 u38 38) u102 102),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1498 93),Z6680,(R u93 Z1498 93),(R u93 Z1498 93)⟩,Z2472,Z3716⟩,⟨⟨(R u65 Z434 65),(R (R (R Z5619 u38 38) u90 90) u102 102),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u103 Z1808 103),(R (R Z7076 u16 16) u80 80),(R u103 Z1808 103),(R u103 Z1808 103)⟩,(R u113 Z2617 113),(R Z3998 u90 90)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z6046,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u103 Z2063 103),(R (R (R Z7467 u16 16) u64 64) u80 80),(R u103 Z2063 103),(R u103 Z2063 103)⟩,(R u62 Z2965 62),(R (R (R Z4519 u38 38) u96 96) u102 102)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4916 u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u20 Z1202 20),Z6426,(R u20 Z1202 20),(R u20 Z1202 20)⟩,(R u109 Z2319 109),Z3451⟩,⟨⟨(R Z298 u102 102),(R (R Z5278 u38 38) u102 102),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u29 Z1556 29),(R (R Z6790 u16 16) u80 80),(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u49 Z2502 49),Z3767⟩,⟨⟨Z512,(R Z5742 u96 96),Z512,Z512⟩,⟨Z1830,Z7265,Z1830,Z1830⟩,Z2802,(R Z4084 u76 76)⟩,⟨⟨(R u91 Z980 91),Z6148,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z2152,Z7494,Z2152,Z2152⟩,(R u124 Z3030 124),Z4588⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5005 u76 76) u96 96),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1316,Z6488,Z1316,Z1316⟩,(R u109 Z2356 109),Z3531⟩,⟨⟨(R u103 Z341 103),(R Z5459 u96 96),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),Z6842,(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,(R u49 Z2525 49),Z3820⟩,⟨⟨Z569,Z5856,Z569,Z569⟩,⟨Z1857,(R (R Z7405 u16 16) u80 80),Z1857,Z1857⟩,(R u120 Z2867 120),(R (R Z4155 u38 38) u102 102)⟩,⟨⟨(R u29 Z1044 29),Z6248,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z2197,Z7575,Z2197,Z2197⟩,(R u124 (R u92 Z3094 92) 124),Z4671⟩⟩,⟨⟨⟨Z141,Z5072,Z141,Z141⟩,⟨(R u29 Z1475 29),Z6578,(R u29 Z1475 29),(R u29 Z1475 29)⟩,(R u109 Z2420 109),Z3635⟩,⟨⟨Z372,(R (R Z5542 u38 38) u102 102),Z372,Z372⟩,⟨Z1753,(R (R Z6934 u16 16) u80 80),Z1753,Z1753⟩,Z2574,Z3868⟩,⟨⟨(R Z718 u80 80),Z5998,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u103 Z2009 103),(R (R Z7432 u16 16) u80 80),(R u103 Z2009 103),(R u103 Z2009 103)⟩,(R u120 Z2885 120),(R Z4380 u96 96)⟩,⟨⟨Z1133,(R (R Z6314 u16 16) u80 80),Z1133,Z1133⟩,⟨Z2239,Z7741,Z2239,Z2239⟩,Z3258,(R Z4755 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4852 u96 96),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1181,Z6366,Z1181,Z1181⟩,(R u124 Z2285 124),Z3352⟩,⟨⟨Z249,Z5229,Z249,Z249⟩,⟨(R u29 Z1503 29),(R (R Z6733 u16 16) u80 80),(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R Z2483 u80 80),Z3735⟩,⟨⟨Z465,(R Z5638 u90 90),Z465,Z465⟩,⟨Z1818,Z7085,Z1818,Z1818⟩,(R u124 (R u120 Z2665 120) 124),Z4026⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z6056,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u120 Z2073 120),(R (R Z7474 u16 16) u80 80),(R u120 Z2073 120),(R u120 Z2073 120)⟩,(R (R Z2997 u90 90) u126 126),(R Z4528 u96 96)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4936 u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u20 Z1207 20),Z6436,(R u20 Z1207 20),(R u20 Z1207 20)⟩,(R u109 Z2323 109),Z3456⟩,⟨⟨(R Z322 u39 39),Z5297,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨(R u29 Z1569 29),Z6800,(R u29 Z1569 29),(R u29 Z1569 29)⟩,(R u113 Z2509 113),Z3774⟩,⟨⟨Z521,(R (R Z5756 u38 38) u102 102),Z521,Z521⟩,⟨Z1834,(R (R Z7305 u16 16) u80 80),Z1834,Z1834⟩,(R u120 (R u103 Z2816 103) 120),(R (R (R Z4088 u38 38) u76 76) u102 102)⟩,⟨⟨(R u20 Z993 20),Z6182,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z2159,Z7522,Z2159,Z2159⟩,(R u124 (R u91 Z3034 91) 124),(R (R Z4597 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z5014 u76 76),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1330 u28 28),Z6540,(R Z1330 u28 28),(R Z1330 u28 28)⟩,Z2382,Z3589⟩,⟨⟨(R u103 Z345 103),(R (R Z5480 u38 38) u102 102),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6850,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u49 Z2529 49),Z3830⟩,⟨⟨(R (R Z590 u16 16) u28 28),Z5962,(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨Z1864,(R (R Z7409 u16 16) u80 80),Z1864,Z1864⟩,(R u120 Z2873 120),(R Z4212 u96 96)⟩,⟨⟨(R u93 Z1082 93),Z6284,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z2209,(R Z7622 u64 64),Z2209,Z2209⟩,(R u124 (R u92 Z3098 92) 124),Z4691⟩⟩,⟨⟨⟨(R u20 Z161 20),Z5114,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R u93 Z1485 93),Z6606,(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u109 Z2424 109),Z3645⟩,⟨⟨Z385,(R (R Z5554 u38 38) u102 102),Z385,Z385⟩,⟨(R Z1760 u102 102),(R (R Z6939 u16 16) u80 80),(R Z1760 u102 102),(R Z1760 u102 102)⟩,(R u49 Z2578 49),Z3876⟩,⟨⟨Z722,Z6006,Z722,Z722⟩,⟨(R u103 Z2024 103),(R (R Z7446 u16 16) u80 80),(R u103 Z2024 103),(R u103 Z2024 103)⟩,(R u120 Z2890 120),Z4418⟩,⟨⟨Z1140,(R (R Z6322 u16 16) u80 80),Z1140,Z1140⟩,⟨Z2243,(R Z7753 u64 64),Z2243,Z2243⟩,Z3263,Z4767⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4799,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1147,(R (R Z6330 u16 16) u80 80),Z1147,Z1147⟩,⟨Z2253,(R Z7781 u64 64),Z2253,Z2253⟩,Z3317⟩,⟨⟨(R Z190 u84 84),(R Z5147 u96 96),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u93 Z1491 93),(R Z6652 u64 64),(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R (R Z2458 u16 16) u64 64),Z3689⟩,⟨⟨(R Z401 u80 80),(R (R (R (R Z5599 u38 38) u90 90) u96 96) u102 102),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R Z1786 u39 39),Z6953,(R Z1786 u39 39),(R Z1786 u39 39)⟩,(R u49 Z2591 49),Z3882⟩,⟨⟨(R Z772 u80 80),Z6020,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u103 Z2029 103),(R (R Z7454 u16 16) u80 80),(R u103 Z2029 103),(R u103 Z2029 103)⟩,(R u49 Z2908 49),(R (R (R Z4434 u38 38) u90 90) u102 102)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4869 u38 38) u102 102),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1195,Z6394,Z1195,Z1195⟩,(R (R u45 Z2312 45) u61 61),Z3395⟩,⟨⟨Z281,(R Z5246 u90 90),Z281,Z281⟩,⟨(R u29 Z1508 29),(R (R Z6780 u16 16) u80 80),(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u49 Z2490 49),Z3759⟩,⟨⟨Z478,(R (R (R Z5719 u38 38) u96 96) u102 102),Z478,Z478⟩,⟨Z1823,(R (R Z7193 u16 16) u80 80),Z1823,Z1823⟩,Z2734,(R Z4062 u76 76)⟩,⟨⟨(R (R Z931 u84 84) u90 90),Z6080,(R (R Z931 u84 84) u90 90),(R (R Z931 u84 84) u90 90)⟩,⟨(R u109 Z2115 109),(R (R Z7481 u16 16) u80 80),(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R (R Z3021 u27 27) u60 60),(R (R Z4556 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4970 u38 38) u76 76) u102 102),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u20 Z1218 20),Z6460,(R u20 Z1218 20),(R u20 Z1218 20)⟩,Z2329,Z3465⟩,⟨⟨(R u103 Z330 103),(R (R Z5422 u38 38) u102 102),(R u103 Z330 103),(R u103 Z330 103)⟩,⟨(R u93 Z1594 93),Z6821,(R u93 Z1594 93),(R u93 Z1594 93)⟩,(R u113 Z2516 113),Z3810⟩,⟨⟨(R u91 Z554 91),(R (R Z5797 u38 38) u102 102),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1847,(R Z7382 u64 64),Z1847,Z1847⟩,(R u120 (R u103 Z2821 103) 120),(R Z4104 u76 76)⟩,⟨⟨(R u20 Z1002 20),Z6212,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z2184,Z7546,Z2184,Z2184⟩,(R u124 Z3083 124),(R (R Z4604 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R Z5028 u38 38) u76 76) u102 102),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u92 (R u91 Z1395 91) 92),Z6552,(R u92 (R u91 Z1395 91) 92),(R u92 (R u91 Z1395 91) 92)⟩,(R u45 Z2395 45),Z3616⟩,⟨⟨Z357,(R Z5511 u90 90),Z357,Z357⟩,⟨Z1712,Z6863,Z1712,Z1712⟩,(R u113 Z2552 113),Z3852⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5974,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1869,(R (R Z7418 u16 16) u80 80),Z1869,Z1869⟩,(R u120 Z2878 120),(R (R Z4220 u38 38) u102 102)⟩,⟨⟨Z1111,(R (R Z6298 u16 16) u80 80),Z1111,Z1111⟩,⟨Z2223,Z7661,Z2223,Z2223⟩,(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R Z4738 u76 76) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4815 u96 96),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1158,(R (R Z6342 u16 16) u80 80),Z1158,Z1158⟩,Z2269,Z3321⟩,⟨⟨(R u1 Z195 1),(R (R Z5158 u38 38) u102 102),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1495 93),Z6668,(R u93 Z1495 93),(R u93 Z1495 93)⟩,Z2466,Z3708⟩,⟨⟨(R Z405 u80 80),(R Z5610 u90 90),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R u103 Z1798 103),(R (R Z7070 u16 16) u80 80),(R u103 Z1798 103),(R u103 Z1798 103)⟩,(R u113 Z2613 113),(R Z3974 u76 76)⟩,⟨⟨Z830,Z6034,Z830,Z830⟩,⟨(R (R Z2055 u39 39) u56 56),(R (R Z7461 u16 16) u80 80),(R (R Z2055 u39 39) u56 56),(R (R Z2055 u39 39) u56 56)⟩,Z2946,(R Z4516 u96 96)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4888,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1199,Z6418,Z1199,Z1199⟩,(R u109 Z2316 109),Z3430⟩,⟨⟨Z290,(R (R Z5268 u38 38) u102 102),Z290,Z290⟩,⟨(R (R (R Z1552 u90 90) u96 96) u126 126),(R (R Z6786 u16 16) u80 80),(R (R (R Z1552 u90 90) u96 96) u126 126),(R (R (R Z1552 u90 90) u96 96) u126 126)⟩,(R u49 Z2496 49),Z3763⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R Z5733 u96 96),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨Z1827,(R (R Z7199 u16 16) u80 80),Z1827,Z1827⟩,(R u120 Z2773 120),(R (R Z4080 u76 76) u96 96)⟩,⟨⟨Z936,(R Z6098 u64 64),Z936,Z936⟩,⟨Z2136,(R (R (R Z7487 u16 16) u64 64) u80 80),Z2136,Z2136⟩,(R u124 Z3026 124),Z4567⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4986 u76 76) u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1248 u84 84) u96 96),Z6476,(R (R Z1248 u84 84) u96 96),(R (R Z1248 u84 84) u96 96)⟩,(R u62 (R u45 Z2335 45) 62),Z3506⟩,⟨⟨Z334,(R Z5436 u90 90),Z334,Z334⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),Z6839,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,Z2522,Z3816⟩,⟨⟨(R u91 Z558 91),(R (R Z5810 u38 38) u102 102),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1853,(R (R Z7402 u16 16) u80 80),Z1853,Z1853⟩,(R u103 Z2829 103),(R Z4138 u90 90)⟩,⟨⟨(R (R u20 Z1014 20) u28 28),(R (R Z6236 u16 16) u80 80),(R (R u20 Z1014 20) u28 28),(R (R u20 Z1014 20) u28 28)⟩,⟨Z2188,(R Z7566 u64 64),Z2188,Z2188⟩,(R u124 Z3089 124),Z4651⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5050 u76 76),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u29 Z1470 29),Z6564,(R u29 Z1470 29),(R u29 Z1470 29)⟩,(R u109 Z2411 109),Z3620⟩,⟨⟨Z365,(R Z5536 u96 96),Z365,Z365⟩,⟨Z1736,Z6918,Z1736,Z1736⟩,(R u113 Z2556 113),Z3857⟩,⟨⟨(R Z695 u16 16),Z5990,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z7426 u16 16) u80 80),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,(R u120 Z2882 120),(R Z4326 u96 96)⟩,⟨⟨Z1122,(R (R Z6310 u16 16) u80 80),Z1122,Z1122⟩,⟨Z2236,Z7734,Z2236,Z2236⟩,Z3211,(R Z4744 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4831 u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1177,Z6350,Z1177,Z1177⟩,(R u124 Z2276 124),Z3337⟩,⟨⟨(R u65 Z233 65),Z5173,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 Z1499 93),Z6692,(R u93 Z1499 93),(R u93 Z1499 93)⟩,Z2473,Z3719⟩,⟨⟨(R u65 Z441 65),(R (R (R Z5620 u38 38) u90 90) u102 102),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u103 Z1809 103),(R (R Z7077 u16 16) u80 80),(R u103 Z1809 103),(R u103 Z1809 103)⟩,Z2628,(R Z4006 u96 96)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z6050,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u120 (R u103 Z2064 103) 120),(R (R Z7468 u16 16) u80 80),(R u120 (R u103 Z2064 103) 120),(R u120 (R u103 Z2064 103) 120)⟩,(R Z2970 u60 60),(R (R (R Z4520 u38 38) u96 96) u102 102)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4928 u38 38) u76 76) u102 102),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1203,Z6428,Z1203,Z1203⟩,(R u109 Z2320 109),Z3452⟩,⟨⟨Z300,(R (R Z5279 u38 38) u102 102),Z300,Z300⟩,⟨(R u29 Z1557 29),(R (R Z6791 u16 16) u80 80),(R u29 Z1557 29),(R u29 Z1557 29)⟩,(R u49 Z2505 49),Z3769⟩,⟨⟨Z513,(R Z5746 u96 96),Z513,Z513⟩,⟨Z1831,(R Z7277 u64 64),Z1831,Z1831⟩,Z2805,(R (R (R Z4085 u38 38) u76 76) u102 102)⟩,⟨⟨(R Z985 u84 84),Z6172,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z2156,Z7495,Z2156,Z2156⟩,(R u124 Z3031 124),(R (R Z4593 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5006 u76 76) u96 96),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1317,(R Z6492 u64 64),Z1317,Z1317⟩,(R u109 Z2359 109),Z3540⟩,⟨⟨(R u103 Z342 103),(R (R Z5464 u38 38) u102 102),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6847 u64 64),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u49 Z2526 49),Z3821⟩,⟨⟨Z574,Z5954,Z574,Z574⟩,⟨Z1859,(R (R Z7406 u16 16) u80 80),Z1859,Z1859⟩,(R u120 Z2868 120),Z4162⟩,⟨⟨(R u93 Z1070 93),Z6254,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z2198,Z7591,Z2198,Z2198⟩,(R u124 Z3095 124),Z4672⟩⟩,⟨⟨⟨(R u20 Z158 20),(R (R Z5093 u38 38) u102 102),(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R u29 Z1477 29),Z6580,(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u109 Z2421 109),Z3639⟩,⟨⟨(R Z378 u16 16),Z5544,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1754,(R (R Z6936 u16 16) u80 80),Z1754,Z1754⟩,Z2575,Z3873⟩,⟨⟨(R Z719 u80 80),Z6000,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u103 Z2010 103),(R (R (R Z7433 u16 16) u64 64) u80 80),(R u103 Z2010 103),(R u103 Z2010 103)⟩,(R u120 Z2886 120),(R (R Z4385 u38 38) u102 102)⟩,⟨⟨Z1134,(R (R Z6316 u16 16) u80 80),Z1134,Z1134⟩,⟨Z2240,Z7742,Z2240,Z2240⟩,Z3259,Z4758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4854 u96 96),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1182,Z6368,Z1182,Z1182⟩,(R Z2290 u76 76),Z3375⟩,⟨⟨Z261,Z5230,Z261,Z261⟩,⟨(R u62 (R u29 Z1504 29) 62),(R (R Z6749 u16 16) u80 80),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,(R Z2484 u80 80),Z3739⟩,⟨⟨Z471,(R Z5646 u90 90),Z471,Z471⟩,⟨Z1819,Z7086,Z1819,Z1819⟩,(R u124 (R u120 Z2671 120) 124),Z4046⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z6062,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u120 Z2075 120),(R (R Z7475 u16 16) u80 80),(R u120 Z2075 120),(R u120 Z2075 120)⟩,Z2999,(R Z4531 u96 96)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z4957 u38 38) u76 76) u102 102),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1209,Z6440,Z1209,Z1209⟩,(R u109 Z2324 109),Z3458⟩,⟨⟨(R Z323 u39 39),Z5298,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u93 (R u91 Z1590 91) 93),(R Z6805 u64 64),(R u93 (R u91 Z1590 91) 93),(R u93 (R u91 Z1590 91) 93)⟩,(R u113 Z2510 113),Z3793⟩,⟨⟨(R Z536 u27 27),(R (R Z5760 u38 38) u102 102),(R Z536 u27 27),(R Z536 u27 27)⟩,⟨Z1835,Z7310,Z1835,Z1835⟩,(R u120 Z2817 120),(R Z4094 u76 76)⟩,⟨⟨(R u20 Z995 20),Z6184,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z2170,Z7525,Z2170,Z2170⟩,(R u124 (R u91 Z3035 91) 124),(R (R Z4599 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z5015 u76 76),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1333 u28 28),Z6542,(R Z1333 u28 28),(R Z1333 u28 28)⟩,(R u45 Z2383 45),Z3591⟩,⟨⟨(R u103 Z346 103),Z5489,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6855 u64 64),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u49 Z2530 49),Z3842⟩,⟨⟨(R (R Z591 u16 16) u28 28),Z5964,(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨Z1865,(R (R (R Z7410 u16 16) u64 64) u80 80),Z1865,Z1865⟩,(R u120 Z2874 120),Z4213⟩,⟨⟨(R u93 Z1083 93),Z6288,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z2211,Z7644,Z2211,Z2211⟩,(R u124 Z3099 124),Z4692⟩⟩,⟨⟨⟨Z163,(R Z5117 u90 90),Z163,Z163⟩,⟨(R u93 Z1486 93),Z6608,(R u93 Z1486 93),(R u93 Z1486 93)⟩,Z2435,Z3647⟩,⟨⟨Z391,(R (R Z5558 u38 38) u102 102),Z391,Z391⟩,⟨(R Z1761 u102 102),(R (R Z6940 u16 16) u80 80),(R Z1761 u102 102),(R Z1761 u102 102)⟩,(R u49 Z2579 49),Z3878⟩,⟨⟨Z724,Z6008,Z724,Z724⟩,⟨(R u103 Z2025 103),(R (R Z7447 u16 16) u80 80),(R u103 Z2025 103),(R u103 Z2025 103)⟩,(R u120 Z2891 120),(R (R Z4426 u90 90) u96 96)⟩,⟨⟨Z1142,(R (R Z6324 u16 16) u80 80),Z1142,Z1142⟩,⟨Z2246,(R Z7758 u64 64),Z2246,Z2246⟩,(R u124 (R u120 Z3295 120) 124),(R Z4771 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4802 u96 96),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1148,(R (R Z6332 u16 16) u80 80),Z1148,Z1148⟩,⟨Z2255,Z7797,Z2255,Z2255⟩,Z3318⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R (R Z5148 u38 38) u102 102),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u93 Z1492 93),Z6656,(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R (R Z2459 u16 16) u64 64),Z3690⟩,⟨⟨Z402,(R (R Z5603 u90 90) u96 96),Z402,Z402⟩,⟨(R Z1788 u39 39),Z6957,(R Z1788 u39 39),(R Z1788 u39 39)⟩,(R u113 Z2602 113),Z3884⟩,⟨⟨(R Z773 u80 80),Z6024,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z2030,(R (R Z7455 u16 16) u80 80),Z2030,Z2030⟩,(R u113 Z2927 113),(R Z4442 u90 90)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4870 u38 38) u102 102),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1196,Z6404,Z1196,Z1196⟩,(R u109 Z2313 109),Z3399⟩,⟨⟨Z284,(R (R (R Z5259 u38 38) u96 96) u102 102),Z284,Z284⟩,⟨(R u62 (R u29 Z1509 29) 62),(R (R Z6781 u16 16) u80 80),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,(R u49 Z2492 49),Z3760⟩,⟨⟨Z492,(R (R (R Z5720 u38 38) u96 96) u102 102),Z492,Z492⟩,⟨Z1824,(R (R Z7194 u16 16) u80 80),Z1824,Z1824⟩,(R u62 Z2743 62),(R (R Z4070 u76 76) u90 90)⟩,⟨⟨(R Z932 u84 84),Z6082,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u109 Z2116 109),(R (R Z7484 u16 16) u80 80),(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R (R Z3022 u27 27) u60 60),Z4562⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4978 u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u120 Z1231 120),Z6468,(R u120 Z1231 120),(R u120 Z1231 120)⟩,(R u45 Z2330 45),Z3467⟩,⟨⟨Z331,Z5425,Z331,Z331⟩,⟨(R u93 Z1595 93),Z6822,(R u93 Z1595 93),(R u93 Z1595 93)⟩,(R u113 Z2517 113),Z3811⟩,⟨⟨(R u91 Z555 91),(R (R Z5801 u38 38) u102 102),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1848,(R (R Z7398 u16 16) u80 80),Z1848,Z1848⟩,(R u120 Z2822 120),(R Z4119 u76 76)⟩,⟨⟨(R u20 Z1005 20),Z6224,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z2185,Z7553,Z2185,Z2185⟩,(R u124 (R u92 Z3085 92) 124),(R (R Z4618 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5037 u76 76),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u91 Z1406 91),Z6556,(R u91 Z1406 91),(R u91 Z1406 91)⟩,(R u45 Z2398 45),Z3617⟩,⟨⟨Z359,(R (R (R Z5512 u38 38) u90 90) u102 102),Z359,Z359⟩,⟨(R Z1733 u38 38),(R Z6868 u64 64),(R Z1733 u38 38),(R Z1733 u38 38)⟩,(R u113 Z2553 113),Z3854⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5978,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1870,(R (R Z7419 u16 16) u80 80),Z1870,Z1870⟩,(R u120 Z2879 120),Z4227⟩,⟨⟨Z1114,(R (R Z6300 u16 16) u80 80),Z1114,Z1114⟩,⟨Z2224,Z7667,Z2224,Z2224⟩,(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R Z4740 u76 76) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4821,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1167,(R (R Z6344 u16 16) u80 80),Z1167,Z1167⟩,Z2270,Z3327⟩,⟨⟨(R u1 Z207 1),(R (R Z5159 u38 38) u102 102),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u93 Z1496 93),(R Z6672 u64 64),(R u93 Z1496 93),(R u93 Z1496 93)⟩,Z2467,Z3710⟩,⟨⟨Z406,(R Z5616 u90 90),Z406,Z406⟩,⟨Z1799,(R (R Z7074 u16 16) u80 80),Z1799,Z1799⟩,(R u113 Z2614 113),Z3978⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z6036,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z2056 u38 38) u56 56),(R (R Z7462 u16 16) u80 80),(R (R Z2056 u38 38) u56 56),(R (R Z2056 u38 38) u56 56)⟩,(R u62 Z2953 62),(R (R (R Z4517 u38 38) u96 96) u102 102)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4911 u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1200,Z6422,Z1200,Z1200⟩,(R u109 Z2317 109),Z3433⟩,⟨⟨(R Z295 u102 102),Z5270,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1553,(R (R Z6787 u16 16) u80 80),Z1553,Z1553⟩,(R u49 Z2497 49),Z3764⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z5737 u96 96),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1828,(R (R Z7200 u16 16) u80 80),Z1828,Z1828⟩,(R (R Z2785 u102 102) u126 126),(R Z4082 u76 76)⟩,⟨⟨(R Z962 u27 27),Z6132,(R Z962 u27 27),(R Z962 u27 27)⟩,⟨Z2150,(R (R (R Z7488 u16 16) u64 64) u80 80),Z2150,Z2150⟩,(R u124 Z3028 124),Z4568⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5002 u76 76) u96 96),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u93 (R u91 Z1292 91) 93),Z6480,(R u93 (R u91 Z1292 91) 93),(R u93 (R u91 Z1292 91) 93)⟩,(R u45 Z2336 45),Z3512⟩,⟨⟨(R u103 Z335 103),(R Z5438 u90 90),(R u103 Z335 103),(R u103 Z335 103)⟩,⟨(R (R Z1630 u16 16) u64 64),Z6840,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,(R u49 Z2523 49),Z3817⟩,⟨⟨(R Z560 u76 76),Z5842,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨Z1854,(R (R Z7403 u16 16) u80 80),Z1854,Z1854⟩,(R u103 Z2830 103),(R Z4148 u96 96)⟩,⟨⟨(R (R u20 Z1015 20) u28 28),Z6238,(R (R u20 Z1015 20) u28 28),(R (R u20 Z1015 20) u28 28)⟩,⟨Z2189,Z7570,Z2189,Z2189⟩,(R u124 (R u92 Z3091 92) 124),Z4656⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5064 u38 38) u102 102),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u29 Z1471 29),(R Z6568 u64 64),(R u29 Z1471 29),(R u29 Z1471 29)⟩,(R u109 Z2412 109),Z3632⟩,⟨⟨Z366,(R Z5537 u96 96),Z366,Z366⟩,⟨(R Z1737 u38 38),(R (R Z6932 u16 16) u80 80),(R Z1737 u38 38),(R Z1737 u38 38)⟩,(R u113 Z2557 113),Z3861⟩,⟨⟨Z714,Z5992,Z714,Z714⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z7427 u16 16) u80 80),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,(R u120 Z2883 120),(R (R Z4334 u38 38) u102 102)⟩,⟨⟨Z1128,(R (R Z6312 u16 16) u80 80),Z1128,Z1128⟩,⟨Z2237,Z7735,Z2237,Z2237⟩,(R (R Z3234 u61 61) u64 64),(R Z4750 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4837 u90 90),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1179,Z6354,Z1179,Z1179⟩,(R u124 Z2280 124),Z3339⟩,⟨⟨Z244,(R (R Z5213 u38 38) u102 102),Z244,Z244⟩,⟨(R u29 Z1501 29),(R Z6708 u64 64),(R u29 Z1501 29),(R u29 Z1501 29)⟩,Z2475,Z3729⟩,⟨⟨Z455,(R (R (R Z5624 u38 38) u90 90) u102 102),Z455,Z455⟩,⟨(R u103 Z1810 103),(R (R Z7080 u16 16) u80 80),(R u103 Z1810 103),(R u103 Z1810 103)⟩,(R (R Z2649 u56 56) u60 60),(R (R Z4014 u38 38) u102 102)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z6052,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u103 Z2065 103),(R (R Z7472 u16 16) u80 80),(R u103 Z2065 103),(R u103 Z2065 103)⟩,(R u124 Z2975 124),(R Z4526 u96 96)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4930 u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1204,Z6430,Z1204,Z1204⟩,(R u109 Z2321 109),Z3454⟩,⟨⟨Z305,(R (R Z5280 u38 38) u102 102),Z305,Z305⟩,⟨(R u29 Z1567 29),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u113 Z2506 113),Z3771⟩,⟨⟨Z516,(R (R Z5754 u38 38) u102 102),Z516,Z516⟩,⟨Z1832,(R (R Z7293 u16 16) u80 80),Z1832,Z1832⟩,(R (R Z2810 u39 39) u56 56),(R (R (R Z4086 u38 38) u76 76) u102 102)⟩,⟨⟨(R u20 Z990 20),(R (R Z6174 u16 16) u80 80),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z2157,(R Z7500 u64 64),Z2157,Z2157⟩,(R u124 (R u91 Z3032 91) 124),(R (R Z4594 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z5007 u76 76) u96 96),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1327,Z6534,Z1327,Z1327⟩,(R u109 Z2362 109),Z3564⟩,⟨⟨Z343,(R (R Z5475 u38 38) u102 102),Z343,Z343⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6848,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u49 Z2527 49),Z3822⟩,⟨⟨Z580,Z5956,Z580,Z580⟩,⟨Z1860,(R (R Z7407 u16 16) u80 80),Z1860,Z1860⟩,(R u120 Z2870 120),Z4188⟩,⟨⟨(R u93 Z1076 93),Z6256,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2199,Z7606,Z2199,Z2199⟩,(R u124 (R u92 Z3096 92) 124),Z4675⟩⟩,⟨⟨⟨Z159,(R Z5104 u96 96),Z159,Z159⟩,⟨(R (R u29 Z1483 29) u61 61),Z6584,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,(R u109 (R u103 Z2422 103) 109),Z3642⟩,⟨⟨Z380,(R (R Z5552 u38 38) u102 102),Z380,Z380⟩,⟨Z1758,(R (R Z6937 u16 16) u80 80),Z1758,Z1758⟩,(R u49 Z2576 49),Z3874⟩,⟨⟨(R Z720 u80 80),Z6002,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u103 Z2013 103),(R (R Z7444 u16 16) u80 80),(R u103 Z2013 103),(R u103 Z2013 103)⟩,(R u120 Z2887 120),(R (R Z4386 u38 38) u102 102)⟩,⟨⟨Z1138,(R (R Z6318 u16 16) u80 80),Z1138,Z1138⟩,⟨Z2241,(R Z7747 u64 64),Z2241,Z2241⟩,Z3260,(R (R Z4759 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4858 u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1187,Z6374,Z1187,Z1187⟩,(R u45 Z2297 45),Z3382⟩,⟨⟨(R Z270 u38 38),Z5234,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u29 Z1505 29),Z6756,(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R Z2485 u80 80),Z3741⟩,⟨⟨Z472,(R (R (R Z5708 u38 38) u96 96) u102 102),Z472,Z472⟩,⟨Z1820,Z7089,Z1820,Z1820⟩,(R u49 Z2682 49),Z4048⟩,⟨⟨(R u20 Z894 20),Z6066,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u120 Z2076 120),(R (R Z7477 u16 16) u80 80),(R u120 Z2076 120),(R u120 Z2076 120)⟩,Z3011,(R Z4532 u96 96)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4960 u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u20 Z1212 20),Z6444,(R u20 Z1212 20),(R u20 Z1212 20)⟩,(R u109 Z2325 109),Z3460⟩,⟨⟨(R Z325 u39 39),Z5302,(R Z325 u39 39),(R Z325 u39 39)⟩,⟨(R u93 (R u91 Z1591 91) 93),Z6811,(R u93 (R u91 Z1591 91) 93),(R u93 (R u91 Z1591 91) 93)⟩,(R u113 Z2511 113),Z3794⟩,⟨⟨(R Z538 u27 27),Z5768,(R Z538 u27 27),(R Z538 u27 27)⟩,⟨Z1836,Z7314,Z1836,Z1836⟩,(R u120 Z2818 120),(R Z4095 u76 76)⟩,⟨⟨(R u20 Z996 20),Z6196,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z2179,Z7527,Z2179,Z2179⟩,(R u91 Z3041 91),(R (R Z4600 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R (R Z5022 u38 38) u76 76) u102 102),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u92 (R u91 Z1388 91) 92),Z6544,(R u92 (R u91 Z1388 91) 92),(R u92 (R u91 Z1388 91) 92)⟩,(R u45 Z2385 45),Z3613⟩,⟨⟨Z347,Z5494,Z347,Z347⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6856,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u49 Z2532 49),Z3845⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5968,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1866,(R (R Z7411 u16 16) u80 80),Z1866,Z1866⟩,(R u120 Z2875 120),Z4215⟩,⟨⟨Z1095,(R (R Z6293 u16 16) u80 80),Z1095,Z1095⟩,⟨Z2212,Z7645,Z2212,Z2212⟩,(R u109 (R u93 Z3147 93) 109),Z4707⟩⟩,⟨⟨⟨Z174,(R Z5122 u90 90),Z174,Z174⟩,⟨(R u93 Z1487 93),Z6632,(R u93 Z1487 93),(R u93 Z1487 93)⟩,Z2440,Z3649⟩,⟨⟨Z392,Z5572,Z392,Z392⟩,⟨Z1762,(R (R Z6944 u16 16) u80 80),Z1762,Z1762⟩,(R u49 Z2586 49),Z3879⟩,⟨⟨(R Z747 u16 16),Z6012,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u103 Z2026 103),(R (R Z7451 u16 16) u80 80),(R u103 Z2026 103),(R u103 Z2026 103)⟩,(R u120 Z2892 120),(R (R Z4427 u90 90) u96 96)⟩,⟨⟨Z1143,(R (R Z6325 u16 16) u80 80),Z1143,Z1143⟩,⟨Z2247,Z7769,Z2247,Z2247⟩,(R u124 Z3296 124),Z4774⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18121 ok18121)
