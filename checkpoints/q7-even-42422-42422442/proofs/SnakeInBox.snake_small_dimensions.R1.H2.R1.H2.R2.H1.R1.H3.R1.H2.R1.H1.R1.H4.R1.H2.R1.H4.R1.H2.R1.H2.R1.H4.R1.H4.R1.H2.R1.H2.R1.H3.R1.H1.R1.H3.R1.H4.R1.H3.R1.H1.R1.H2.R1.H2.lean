import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1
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
private def s18656 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 7896125292435443646508) (lf 548869) (lf 548869)) (node (lf 12282388627) (lf 108863463030854) (lf 12282388627) (lf 12282388627)) (lf 761883) (lf 3457357)) (node (node (lf 1138699) (lf 100060793143350) (lf 1138699) (lf 1138699)) (lf 417835) (lf 7047274567) (lf 6442737680)) (node (node (lf 5973155863) (lf 96768029392923) (lf 5973155863) (lf 5973155863)) (lf 1646665) (lf 1108019665060905138) (lf 10939760704)) (node (node (lf 828759099600830600) (lf 1098975076034707476) (lf 828759099600830600) (lf 828759099600830600)) (lf 14027423944) (lf 3514795) (lf 98960341893136))) (node (node (node (lf 1597587) (lf 819750793988456494) (lf 1597587) (lf 1597587)) (node (lf 134702591025301) (lf 891813887195267128) (lf 134702591025301) (lf 134702591025301)) (lf 14832804045) (lf 3408225)) (node (node (lf 13758472325) (lf 954873077803057216) (lf 13758472325) (lf 13758472325)) (lf 4362592303) (lf 1621353597059760200) (lf 810743594935025710)) (node (node (lf 1810573) (lf 9076626821371245559816) (lf 1810573) (lf 1810573)) (lf 128106595147913) (lf 65428660084791) (lf 112161125564492)) (node (node (lf 15771984011) (lf 7305739397988488773654) (lf 15771984011) (lf 15771984011)) (lf 48933972254741) (lf 3490067) (lf 918844280247222288))) (node (node (node (lf 13221601413) (lf 918829987938271278) (lf 13221601413) (lf 13221601413)) (node (lf 65424633159703) (lf 1044942872669519940) (lf 65424633159703) (lf 65424633159703)) (lf 1990885) (lf 3457387)) (node (node (lf 149534722342920) (lf 117656066375744) (lf 149534722342920) (lf 149534722342920)) (lf 1728707) (lf 7315742797) (lf 98966986031156)) (node (node (lf 15369347237) (lf 792714907673067532) (lf 15369347237) (lf 15369347237)) (lf 13758980235) (lf 16577880247) (lf 116554675683395)) (node (node (lf 8707709976289488486564) (lf 96768029818916) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1098995421161226388) (lf 3457325) (lf 6641611587432091074604))) (node (node (node (lf 11208302727) (lf 98962489475124) (lf 11208302727) (lf 11208302727)) (node (lf 35737953558581) (lf 9076870070726705397868) (lf 35737953558581) (lf 35737953558581)) (lf 7047258149) (lf 3219847)) (node (node (lf 14295408773) (lf 963882478765523020) (lf 14295408773) (lf 14295408773)) (lf 8412634141899923931268) (lf 7449927759) (lf 100066497888310)) (node (node (lf 15503646887) (lf 6789068429939049660430) (lf 15503646887) (lf 15503646887)) (lf 130306155323533) (lf 14020088513050675347516) (lf 810742494416699408)) (node (node (lf 131403384971407) (lf 828759099599945766) (lf 131403384971407) (lf 131403384971407)) (lf 135254360342726) (lf 3408193) (lf 810742499248603180)))) (node (node (node (node (lf 1106053) (lf 963864884029276204) (lf 1106053) (lf 1106053)) (node (lf 64324987412517) (lf 129756332163180) (lf 64324987412517) (lf 64324987412517)) (lf 614427) (lf 3457359)) (node (node (lf 13624254603) (lf 7896125297933001785398) (lf 13624254603) (lf 13624254603)) (lf 1466539) (lf 7986798631) (lf 810742495423397932)) (node (node (lf 5973155849) (lf 107758045659163) (lf 5973155849) (lf 5973155849)) (lf 57730333745223) (lf 64329148440629) (lf 963880277192015939)) (node (node (lf 1044936280432230536) (lf 114359142121492) (lf 1044936280432230536) (lf 1044936280432230536)) (lf 1728595) (lf 3211529) (lf 100059853537296))) (node (node (node (lf 2483101701) (lf 819750796135940142) (lf 2483101701) (lf 2483101701)) (node (lf 6936804533563976614036) (lf 1062963873617641528) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 6510338127) (lf 3514795)) (node (node (lf 43431850270731) (lf 954875276826345536) (lf 43431850270731) (lf 43431850270731)) (lf 1441187619047702584) (lf 1908965) (lf 107214061436974)) (node (node (lf 1228942) (lf 8560172030501967134728) (lf 1228942) (lf 1228942)) (lf 1044949476249747652) (lf 1684411689229533238) (lf 112158508154947)) (node (node (lf 59926403964941) (lf 7305793441184017317910) (lf 59926403964941) (lf 59926403964941)) (lf 102762974726248130400632852) (lf 3178789) (lf 963882476215304208))) (node (node (node (lf 7231862348606289805445) (lf 954858784957300782) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 93696104703966975552176150) (lf 114362497564742) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 1990887) (lf 3441009)) (node (node (lf 12013707411) (lf 963880277192065096) (lf 12013707411) (lf 12013707411)) (lf 46734412128261) (lf 8389500973) (lf 98964368547892)) (node (node (lf 99517413499013) (lf 936838891842076684) (lf 99517413499013) (lf 99517413499013)) (lf 59928551661581) (lf 16577896633) (lf 117654187327523)) (node (node (lf 8707709976289488437388) (lf 1107982276363206692) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 65426915254343) (lf 3457327) (lf 783720898397323308))) (node (node (node (lf 13355835527) (lf 7896125296833490157620) (lf 13355835527) (lf 13355835527)) (lf 12416639157) (lf 6778560549) (lf 3441021)) (node (node (lf 5838659603) (lf 116556554731598) (lf 5838659603) (lf 5838659603)) (lf 47834058006599) (lf 131407344877742) (lf 10939383872)) (node (node (lf 11879637157) (lf 114361021612046) (lf 11879637157) (lf 11879637157)) (lf 8117504253868195217548) (lf 2023663) (lf 94563234840592)) (node (node (lf 1071953480082866318) (lf 7305793449980110340134) (lf 1071953480082866318) (lf 1071953480082866318)) (lf 48934106603593) (lf 3522881) (lf 7896026213243641315372)))) (node (node (node (node (lf 1597573) (lf 963864886579478572) (lf 1597573) (lf 1597573)) (node (lf 93089501971846011145191444) (lf 129754184122456) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 1728715) (lf 3424597)) (node (node (lf 24740152582149) (lf 100062001217590) (lf 24740152582149) (lf 24740152582149)) (lf 8389140541) (lf 15638257863) (lf 94568939372588)) (node (node (lf 1261056277933637640) (lf 936838891573641224) (lf 1261056277933637640) (lf 1261056277933637640)) (lf 48933166948361) (lf 13724904574675183108148) (lf 109964249792584)) (node (node (lf 3020251147) (lf 738672808166719510) (lf 3020251147) (lf 3020251147)) (lf 16309199059) (lf 3326221) (lf 100063880069136))) (node (node (node (lf 2483200005) (lf 954858784151830574) (lf 2483200005) (lf 2483200005)) (node (lf 9002857884217955877012) (lf 936857587298123844) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 1585320401457348696) (lf 3309923)) (node (node (lf 9961593105863866925062) (lf 116553870327872) (lf 9961593105863866925062) (lf 9961593105863866925062)) (lf 1597507) (lf 16040960235) (lf 900818886352986164)) (node (node (lf 1368227) (lf 8707754990291166740488) (lf 1368227) (lf 1368227)) (lf 1044949476249747592) (lf 16577880279) (lf 117660831105102)) (node (node (lf 11068532857727317475340) (lf 1098960780235833366) (lf 11068532857727317475340) (lf 11068532857727317475340)) (lf 134704470319253) (lf 3326245) (lf 117653516173328))) (node (node (node (lf 4764803079) (lf 95665833902126) (lf 4764803079) (lf 4764803079)) (node (lf 135801968418967) (lf 9076861042636729712710) (lf 135801968418967) (lf 135801968418967)) (lf 1925315) (lf 3539313)) (node (node (lf 14161436819) (lf 954873080487510088) (lf 14161436819) (lf 14161436819)) (lf 125907840344261) (lf 130307497500845) (lf 918834384642531382)) (node (node (lf 1368103) (lf 1098975075497836556) (lf 1368103) (lf 1368103)) (lf 114912724082885) (lf 2007273) (lf 117658683932758)) (node (node (lf 11142328842320922066958) (lf 936857585150640164) (lf 11142328842320922066958) (lf 11142328842320922066958)) (lf 65427317907527) (lf 3424565) (lf 783720901484331052))) (node (node (node (lf 1122313) (lf 98962489589812) (lf 1122313) (lf 1122313)) (lf 516157) (lf 15906676933) (lf 3383707)) (node (node (lf 14429642899) (lf 963886874932985940) (lf 14429642899) (lf 14429642899)) (lf 98531217785703672605851654) (lf 24696963176) (lf 117658683621440)) (node (node (lf 11879637129) (lf 114358739468302) (lf 11879637129) (lf 11879637129)) (lf 8707854109071898083468) (lf 3195139) (lf 94566321848336)) (node (node (lf 11879694508) (lf 9076861025044543668262) (lf 11879694508) (lf 11879694508)) (lf 5973401673) (lf 3342661) (lf 918828887084367916)))) (node (node (node (node (lf 1597575) (lf 7527082325669036064814) (lf 1597575) (lf 1597575)) (node (lf 101716973740181) (lf 7305793459875714990136) (lf 101716973740181) (lf 101716973740181)) (lf 6510321741) (lf 3359067)) (node (node (lf 11610988683) (lf 963870384137617462) (lf 11610988683) (lf 11610988683)) (lf 12685058221) (lf 16577781959) (lf 94568939520044)) (node (node (lf 1220749) (lf 1062946278210371592) (lf 1220749) (lf 1220749)) (lf 128106595147973) (lf 16443547829) (lf 112155421147203)) (node (node (lf 11611234443) (lf 114361021677590) (lf 11611234443) (lf 11611234443)) (lf 8929188018558074372242) (lf 3457297) (lf 116553870213136))) (node (node (node (lf 10000343173) (lf 900815589428756526) (lf 10000343173) (lf 10000343173)) (node (lf 65424767508519) (lf 9002902928456405270596) (lf 65424767508519) (lf 65424767508519)) (lf 942183) (lf 3260777)) (node (node (lf 9346855575561) (lf 963886874261880896) (lf 9346855575561) (lf 9346855575561)) (lf 680003) (lf 16040943787) (lf 954862087988478004)) (node (node (lf 10773348923200854310916) (lf 1062924286098604040) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 7181279307) (lf 2023607) (lf 8322138179)) (node (node (lf 130304007577771) (lf 828759099465728036) (lf 130304007577771) (lf 130304007577771)) (lf 134704470204565) (lf 3309863) (lf 116556554731536))) (node (node (node (lf 4764917767) (lf 819754096549871668) (lf 4764917767) (lf 4764917767)) (node (lf 1107986675685277846) (lf 135253889826904) (lf 1107986675685277846) (lf 1107986675685277846)) (lf 1876069) (lf 3277175)) (node (node (lf 5704687637) (lf 112158508171340) (lf 5704687637) (lf 5704687637)) (lf 125908377247941) (lf 130307430383788) (lf 963870386754863158)) (node (node (lf 10847144912192639614982) (lf 7305793435686459179020) (lf 10847144912192639614982) (lf 10847144912192639614982)) (lf 112713566560397) (lf 135256306679992) (lf 10939760736)) (node (node (lf 131403519221931) (lf 1071971071530221604) (lf 131403519221931) (lf 131403519221931)) (lf 103367511432038939215151126) (lf 3359035) (lf 810742496161595436))) (node (node (node (lf 9740205138888510980100) (lf 963869282746941492) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 516147) (lf 15369543845) (lf 4295254032)) (node (node (lf 963870385950048390) (lf 74772696489992) (lf 963870385950048390) (lf 963870385950048390)) (lf 127007083520135) (lf 16443662547) (lf 10939531328)) (node (node (lf 11879620745) (lf 792723704303091732) (lf 11879620745) (lf 11879620745)) (lf 12322920480632667160590) (lf 3350935) (lf 95662746484752)) (node (node (lf 7717969971) (lf 1062950678941237304) (lf 7717969971) (lf 7717969971)) (lf 6510288969) (lf 3293511) (lf 94564442964012))))) (node (node (node (node (node (lf 548871) (lf 918828888426643500) (lf 548871) (lf 548871)) (node (lf 16308953267) (lf 1107994371796418630) (lf 16308953267) (lf 16308953267)) (lf 778323) (lf 3490125)) (node (node (lf 1006739467) (lf 100062001102902) (lf 1006739467) (lf 1006739467)) (lf 94905178124558540946620442) (lf 7047274535) (lf 10939531280)) (node (node (lf 3825377289) (lf 96768030105636) (lf 3825377289) (lf 3825377289)) (lf 48933166964805) (lf 2007157) (lf 8322048064)) (node (node (lf 1044936280432230564) (lf 936849887495389204) (lf 1044936280432230564) (lf 1044936280432230564)) (lf 1712332) (lf 3547567) (lf 98961281417232))) (node (node (node (lf 7158066364012550996100) (lf 7379517380278345973806) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 103915996881045) (lf 9076689898154307928120) (lf 103915996881045) (lf 103915996881045)) (lf 1810645) (lf 3440993)) (node (node (lf 13758734477) (lf 109957605818432) (lf 13758734477) (lf 13758734477)) (lf 4228309039) (lf 15638257865) (lf 95662008434734)) (node (node (lf 1810621) (lf 7305793433487435923464) (lf 1810621) (lf 1810621)) (lf 128107132035269) (lf 65427854778423) (lf 112156629106755)) (node (node (lf 8633859947400709554314) (lf 828744800714293270) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 64327135043605) (lf 3522835) (lf 954873077803057168))) (node (node (node (lf 11074183301) (lf 918829989817319470) (lf 11074183301) (lf 11074183301)) (node (lf 93694038668630720082395158) (lf 1098986069003272260) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 1876163) (lf 3285391)) (node (node (lf 149534722326536) (lf 8322285632) (lf 149534722326536) (lf 149534722326536)) (lf 1613893) (lf 7315742765) (lf 98962489499700)) (node (node (lf 12148056197) (lf 6789068428839538032652) (lf 12148056197) (lf 12148056197)) (lf 15772246155) (lf 16577781975) (lf 116561319559252)) (node (node (lf 8707655931444491223180) (lf 1044931881579905060) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 9003002017000365523092) (lf 3522861) (lf 6715398563727063498796))) (node (node (node (lf 13355786375) (lf 98964368523316) (lf 13355786375) (lf 13355786375)) (node (lf 3825655861) (lf 9076897092324469669996) (lf 3825655861) (lf 3825655861)) (lf 7315693637) (lf 3375485)) (node (node (lf 14295670933) (lf 112158508318796) (lf 14295670933) (lf 14295670933)) (lf 8412670170696942895236) (lf 7449731119) (lf 100063880175670)) (node (node (lf 100617059360903) (lf 792723703900438542) (lf 100617059360903) (lf 100617059360903)) (lf 130306960629957) (lf 14020088513050675216444) (lf 819749693805658128)) (node (node (lf 131403384938639) (lf 114361021808678) (lf 131403384938639) (lf 131403384938639)) (lf 135254360342678) (lf 3440961) (lf 819749694476828716)))) (node (node (node (node (lf 1138821) (lf 94566322126892) (lf 1138821) (lf 1138821)) (node (lf 31339638464533) (lf 130855843790958) (lf 31339638464533) (lf 31339638464533)) (lf 104576584825608356753915930) (lf 3490127)) (node (node (lf 13624270987) (lf 918834385984782390) (lf 13624270987) (lf 13624270987)) (lf 12617924778) (lf 6912794663) (lf 819749701120606252)) (node (node (lf 1261038683465875464) (lf 107760394633284) (lf 1261038683465875464) (lf 1261038683465875464)) (lf 48933166964745) (lf 68727329300533) (lf 963880284506996808)) (node (node (lf 1044936280432214152) (lf 9076861015148939018260) (lf 1044936280432214152) (lf 1044936280432214152)) (lf 5839167571) (lf 3293449) (lf 918834384642424848))) (node (node (node (lf 4630585349) (lf 819750798014988334) (lf 4630585349) (lf 4630585349)) (node (lf 9002857885867424759972) (lf 1107999869891428408) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 6376054863) (lf 3539297)) (node (node (lf 43431850270727) (lf 963882476215304256) (lf 43431850270727) (lf 43431850270727)) (lf 175926223028284) (lf 1908937) (lf 819754099167117364)) (node (node (lf 303139) (lf 936857583271591944) (lf 303139) (lf 303139)) (lf 936859236700815496) (lf 13798700558169410289718) (lf 116553870327875)) (node (node (lf 59926403915789) (lf 882787996242837526) (lf 59926403915789) (lf 59926403915789)) (lf 102762974726246480931749908) (lf 3195173) (lf 112156629106704))) (node (node (node (lf 1105927) (lf 954858786836348974) (lf 1105927) (lf 1105927)) (node (lf 93696104730989123407757334) (lf 1044943972181147718) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 1892547) (lf 3457393)) (node (node (lf 14161191059) (lf 109957605867592) (lf 14161191059) (lf 14161191059)) (lf 97926681079912863791333380) (lf 7315497005) (lf 100066497396790)) (node (node (lf 125906229502117) (lf 828759097855115276) (lf 125906229502117) (lf 125906229502117)) (lf 12249124504285601153092) (lf 2023657) (lf 117658683703382)) (node (node (lf 1433647) (lf 936849888569131044) (lf 1433647) (lf 1433647)) (lf 48934106488855) (lf 3506479) (lf 7822203208151649861676))) (node (node (node (lf 11208417415) (lf 918833286473154612) (lf 11208417415) (lf 11208417415)) (lf 12416639157) (lf 15906709733) (lf 3473789)) (node (node (lf 5838921751) (lf 117654187327566) (lf 5838921751) (lf 5838921751)) (lf 56630151028807) (lf 7449976937) (lf 5235040320)) (node (node (lf 11208532105) (lf 1062946278613024782) (lf 11208532105) (lf 11208532105)) (lf 8707800064226900869260) (lf 2015470) (lf 954857684640038928)) (node (node (lf 1071953480082833550) (lf 882796792335859750) (lf 1071953480082833550) (lf 1071953480082833550)) (lf 5973401685) (lf 3547567) (lf 819749696624312364)))) (node (node (node (node (lf 1138823) (lf 94566322274348) (lf 1138823) (lf 1138823)) (node (lf 93091568025198314593337380) (lf 135251742343256) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 14765670602) (lf 3359063)) (node (node (lf 42334217707533) (lf 100063880265782) (lf 42334217707533) (lf 42334217707533)) (lf 4094074925) (lf 16577847527) (lf 94563235029036)) (node (node (lf 1261056277933621256) (lf 6789149491433807593480) (lf 1261056277933621256) (lf 1261056277933621256)) (lf 57729259970569) (lf 16443662549) (lf 109962102538312)) (node (node (lf 3154468875) (lf 792724803948953622) (lf 3154468875) (lf 3154468875)) (lf 14295916691) (lf 3211535) (lf 109955995140112))) (node (node (node (lf 4630683653) (lf 963865983540789294) (lf 4630683653) (lf 4630683653)) (node (lf 9002857885867424645268) (lf 891820484265033796) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 193520556818524) (lf 3342691)) (node (node (lf 11745222795) (lf 117653516173376) (lf 11745222795) (lf 11745222795)) (lf 565315) (lf 15906726091) (lf 918833285130903604)) (node (node (lf 1400995) (lf 114358336815112) (lf 1400995) (lf 1400995)) (lf 1044949476249731208) (lf 16577880247) (lf 6443089987)) (node (node (lf 11068532865973856059404) (lf 9076861016248450646038) (lf 11068532865973856059404) (lf 11068532865973856059404)) (lf 134705007206597) (lf 3162407) (lf 6443089936))) (node (node (node (lf 2617368583) (lf 819754092523339828) (lf 2617368583) (lf 2617368583)) (node (lf 135801968320663) (lf 127557308317784) (lf 135801968320663) (lf 135801968320663)) (lf 1925283) (lf 3277173)) (node (node (lf 945853788350218387) (lf 963880279742267464) (lf 945853788350218387) (lf 945853788350218387)) (lf 112713432342661) (lf 130307833233612) (lf 100060793167926)) (node (node (lf 30239724199943) (lf 1107982274752593932) (lf 30239724199943) (lf 30239724199943)) (lf 130306155323595) (lf 2007225) (lf 117656066375747)) (node (node (lf 11142328850567594852366) (lf 114360215863332) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 65426780905495) (lf 3522869) (lf 6715425585324827770924))) (node (node (node (lf 1140924423) (lf 98964368638004) (lf 1140924423) (lf 1140924423)) (lf 499763) (lf 15906676901) (lf 117660831105059)) (node (node (lf 12282159239) (lf 963886876812034132) (lf 12282159239) (lf 12282159239)) (lf 98531217821732469624815622) (lf 24696946792) (lf 117653516083264)) (node (node (lf 12416508041) (lf 9076861011850404134926) (lf 12416508041) (lf 12416508041)) (lf 61028197523471) (lf 3219847) (lf 810743593928343568)) (node (node (lf 1466419) (lf 891813893100847160) (lf 1466419) (lf 1466419)) (lf 53332287332425) (lf 3162439) (lf 94563235004460)))) (node (node (node (node (lf 1204363) (lf 7896017207143898185774) (lf 1204363) (lf 1204363)) (node (lf 99517816152213) (lf 936856486981173304) (lf 99517816152213) (lf 99517816152213)) (lf 8389402717) (lf 3391835)) (node (node (lf 13758472331) (lf 100063880413238) (lf 13758472331) (lf 13758472331)) (lf 1548469) (lf 16577781927) (lf 94564442988588)) (node (node (lf 1548437) (lf 7305739390291907379208) (lf 1548437) (lf 1548437)) (lf 110514274869385) (lf 16443416757) (lf 963882476215304259)) (node (node (lf 15772000427) (lf 96767090294806) (lf 15772000427) (lf 15772000427)) (lf 1744981) (lf 3490065) (lf 117653516058640))) (node (node (node (lf 11074084997) (lf 918829986730311726) (lf 11074084997) (lf 11074084997)) (node (lf 65424767508503) (lf 9076689904751377694788) (lf 65424767508503) (lf 65424767508503)) (lf 106994141370981130044981282) (lf 3309929)) (node (node (lf 1224988445433233416) (lf 116554675683392) (lf 1224988445433233416) (lf 1224988445433233416)) (lf 1614019) (lf 1071986469458493610) (lf 954862082686738484)) (node (node (lf 10773348927598900822020) (lf 1098953083654438920) (lf 10773348927598900822020) (lf 10773348927598900822020)) (lf 5167996939) (lf 16577781943) (lf 963886874261880899)) (node (node (lf 130304007577741) (lf 882802294994272292) (lf 130304007577741) (lf 130304007577741)) (lf 1098999269653364932) (lf 3326247) (lf 117654187327504))) (node (node (node (lf 4765048839) (lf 918833285130879028) (lf 4765048839) (lf 4765048839)) (node (lf 1107986675685179542) (lf 1108015264664830060) (lf 1107986675685179542) (lf 1107986675685179542)) (lf 7315726437) (lf 3342711)) (node (node (lf 12147925139) (lf 954875277631717452) (lf 12147925139) (lf 12147925139)) (lf 117111747289221) (lf 1957999) (lf 100066497658934)) (node (node (lf 12282355879) (lf 114358605250572) (lf 12282355879) (lf 12282355879)) (lf 121510062301381) (lf 1024123) (lf 8322285635)) (node (node (lf 131403519221927) (lf 1098992669294493732) (lf 131403519221927) (lf 131403519221927)) (lf 103367511432038389123694614) (lf 3391803) (lf 7822230229749414133804))) (node (node (node (lf 13490004103) (lf 963869284625989684) (lf 13490004103) (lf 13490004103)) (lf 516139) (lf 9003074085041038983332) (lf 4496818192)) (node (node (lf 3825393685) (lf 74775045799944) (lf 3825393685) (lf 3825393685)) (lf 963880284776317062) (lf 16443662515) (lf 6442999872)) (node (node (lf 15637815461) (lf 936838892378947604) (lf 15637815461) (lf 15637815461)) (lf 12322920488879339945998) (lf 3416479) (lf 963865983540641808)) (node (node (lf 12282405043) (lf 1107986675215024184) (lf 12282405043) (lf 12282405043)) (lf 778333) (lf 3342663) (lf 94566322012204))))) (node (node (node (node (node (lf 548875) (lf 918828890305691692) (lf 548875) (lf 548875)) (node (lf 8929043885775664726162) (lf 13960085592) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 778315) (lf 3539277)) (node (node (lf 9597722763) (lf 100063880151094) (lf 9597722763) (lf 9597722763)) (lf 1548467) (lf 7449927719) (lf 6442999824)) (node (node (lf 5972860937) (lf 101166881374235) (lf 5972860937) (lf 5972860937)) (lf 57729259987013) (lf 68727329415253) (lf 918844288233209928)) (node (node (lf 1044931881714614408) (lf 882786896731209748) (lf 1044931881714614408) (lf 1044931881714614408)) (lf 1712328) (lf 3383707) (lf 98962489376784))) (node (node (node (lf 1089541) (lf 7527091332868290822190) (lf 1089541) (lf 1089541)) (node (lf 134702859460757) (lf 114361558040632) (lf 134702859460757) (lf 134702859460757)) (lf 1810637) (lf 3473761)) (node (node (lf 1171471) (lf 109959484866624) (lf 1171471) (lf 1171471)) (lf 1441187619047702584) (lf 1908967) (lf 95662746656814)) (node (node (lf 120958896734348) (lf 936856483759947784) (lf 120958896734348) (lf 120958896734348)) (lf 114912455598217) (lf 1684411689229664342) (lf 112163273048140)) (node (node (lf 1417261) (lf 8707691947592964833302) (lf 1417261) (lf 1417261)) (lf 102762974726248130400632900) (lf 3424537) (lf 109957605818384))) (node (node (node (lf 13221666949) (lf 963865983540903982) (lf 13221666949) (lf 13221666949)) (node (lf 93696104730989123407855654) (lf 1107993268392230980) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 1876131) (lf 3375473)) (node (node (lf 82814444134824463330082835) (lf 918844281589432392) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 46734412161093) (lf 7315693645) (lf 107214464090164)) (node (node (lf 15369412773) (lf 936830095748923404) (lf 15369412773) (lf 15369412773)) (lf 1053954476615417994) (lf 16577650871) (lf 116559172304980)) (node (node (lf 8707709976289488486540) (lf 1062946280089419812) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 1098999269653250196) (lf 3359023) (lf 783720897457799212))) (node (node (node (lf 10134610055) (lf 900818886755680308) (lf 10134610055) (lf 10134610055)) (lf 4362543159) (lf 7852564549) (lf 3391869)) (node (node (lf 954862087049461892) (lf 963886874261880910) (lf 954862087049461892) (lf 954862087049461892)) (lf 8412670172895966150788) (lf 16040943791) (lf 109955995164736)) (node (node (lf 127005875364007) (lf 936838891976294414) (lf 127005875364007) (lf 127005875364007)) (lf 121509793800333) (lf 14020088513050138345532) (lf 94562295316496)) (node (node (lf 792729753094504590) (lf 1062946280223637542) (lf 792729753094504590) (lf 792729753094504590)) (lf 135254360244374) (lf 3473729) (lf 7527091331768779194412)))) (node (node (node (node (lf 1204357) (lf 954857685445673004) (lf 1204357) (lf 1204357)) (node (lf 64325255864357) (lf 134154378674292) (lf 64325255864357) (lf 64325255864357)) (lf 1810643) (lf 3539279)) (node (node (lf 909820592747806859) (lf 918834387863830582) (lf 909820592747806859) (lf 909820592747806859)) (lf 4362575925) (lf 16040927463) (lf 94568939257900)) (node (node (lf 1261056275651919880) (lf 13959364635) (lf 1261056275651919880) (lf 1261056275651919880)) (lf 57729259986953) (lf 68727329169461) (lf 109962102308936)) (node (node (lf 1400875) (lf 792723704437309462) (lf 1400875) (lf 1400875)) (lf 5839151123) (lf 3326217) (lf 100060793061392))) (node (node (node (lf 2483134469) (lf 918829986595995694) (lf 2483134469) (lf 2483134469)) (node (lf 9002857885867424759956) (lf 1107986671322464312) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 1585320401457348696) (lf 3162467)) (node (node (lf 43433863553039) (lf 112156629106752) (lf 43433863553039) (lf 43433863553039)) (lf 175926223028280) (lf 7315742795) (lf 98966985769012)) (node (node (lf 319523) (lf 891787498916200456) (lf 319523) (lf 319523)) (lf 8560226109437932765320) (lf 1684411688424226870) (lf 116561319460942)) (node (node (lf 11068316684945203691532) (lf 891795195497594902) (lf 11068316684945203691532) (lf 11068316684945203691532)) (lf 134704470319301) (lf 3260709) (lf 112158508154896))) (node (node (node (lf 1006706695) (lf 963865984212058158) (lf 1006706695) (lf 1006706695)) (node (lf 135802102669463) (lf 1098987168514900038) (lf 135802102669463) (lf 135802102669463)) (lf 1892515) (lf 3482023)) (node (node (lf 12013723795) (lf 109959484915784) (lf 12013723795) (lf 12013723795)) (lf 97926681115941660810297348) (lf 68726792233005) (lf 100060054945846)) (node (node (lf 125906229436549) (lf 114361021595660) (lf 125906229436549) (lf 125906229436549)) (lf 12249052438445024641036) (lf 2023609) (lf 117654187327555)) (node (node (lf 61026049777679) (lf 7305793448880598712356) (lf 61026049777679) (lf 61026049777679)) (lf 65426915254295) (lf 3522863) (lf 7895990184446622285868))) (node (node (node (lf 13355901063) (lf 918833288352202804) (lf 13355901063) (lf 13355901063)) (lf 1515703) (lf 15638241477) (lf 3506557)) (node (node (lf 47832446984211) (lf 117656066375758) (lf 47832446984211) (lf 47832446984211)) (lf 56630687948871) (lf 202317522370664) (lf 116559171977280)) (node (node (lf 15637733541) (lf 936849887092736014) (lf 15637733541) (lf 15637733541)) (lf 8707854109071898132620) (lf 3162371) (lf 963864884028997648)) (node (node (lf 1071952929991475342) (lf 891803991590617126) (lf 1071952929991475342) (lf 1071952929991475342)) (lf 53332287348809) (lf 3195205) (lf 819749698503360556)))) (node (node (node (node (lf 1204359) (lf 6715425586424339398702) (lf 1204359) (lf 1204359)) (node (lf 93091568025198314593337364) (lf 1099008063262589036) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 1810525) (lf 3424599)) (node (node (lf 9887797105876965343236) (lf 954863183003811894) (lf 9887797105876965343236) (lf 9887797105876965343236)) (lf 8389107765) (lf 16040911047) (lf 954857689941966892)) (node (node (lf 221203) (lf 828759097586679816) (lf 221203) (lf 221203)) (lf 57730333745161) (lf 16443662517) (lf 109959484866627)) (node (node (lf 7181033515) (lf 828759098526203926) (lf 7181033515) (lf 7181033515)) (lf 16309215443) (lf 3375377) (lf 112155286831120))) (node (node (node (lf 4630814725) (lf 95663954591790) (lf 4630814725) (lf 4630814725)) (node (lf 1499191) (lf 8560181070686570725444) (lf 1499191) (lf 1499191)) (lf 193520556818520) (lf 3178857)) (node (node (lf 11745222791) (lf 6443089984) (lf 11745222791) (lf 11745222791)) (lf 581699) (lf 15906726059) (lf 98966985883700)) (node (node (lf 1466531) (lf 1044949471886901256) (lf 1466531) (lf 1466531)) (lf 1663051) (lf 2023655) (lf 13087014990)) (node (node (lf 11068532865973856010252) (lf 792724804888477732) (lf 11068532865973856010252) (lf 11068532865973856010252)) (lf 121510330671253) (lf 3211559) (lf 8322138128))) (node (node (node (lf 4764852231) (lf 7527091336166825705524) (lf 4764852231) (lf 4764852231)) (node (lf 828762948696850582) (lf 129756331606104) (lf 828762948696850582) (lf 828762948696850582)) (lf 1990819) (lf 3309941)) (node (node (lf 1220629) (lf 109959485063240) (lf 1220629) (lf 1220629)) (lf 117111478853765) (lf 130307833233580) (lf 954863187500105782)) (node (node (lf 56628540203047) (lf 936849886958518284) (lf 56628540203047) (lf 56628540203047)) (lf 114912724082829) (lf 16443580601) (lf 117660831416406)) (node (node (lf 11142328850567594819598) (lf 1044949473765949476) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 103367511432038939215151174) (lf 3359031) (lf 810742495222071340))) (node (node (node (lf 1140924421) (lf 954862083492184116) (lf 1140924421) (lf 1140924421)) (lf 499755) (lf 16443547845) (lf 98960543219728)) (node (node (lf 14429642887) (lf 116556554829908) (lf 14429642887) (lf 14429642887)) (lf 127008023060679) (lf 7986913395) (lf 117660831105088)) (node (node (lf 15637733513) (lf 792716007721582612) (lf 15637733513) (lf 15637733513)) (lf 12322920488879339946054) (lf 3293443) (lf 819750793317302288)) (node (node (lf 3691421747) (lf 114361558761528) (lf 3691421747) (lf 3691421747)) (lf 6510288981) (lf 3211591) (lf 954857684640202796)))) (node (node (node (node (lf 1335435) (lf 810743596881182766) (lf 1335435) (lf 1335435)) (node (lf 134702322573461) (lf 882806687940509752) (lf 134702322573461) (lf 134702322573461)) (lf 8389369941) (lf 3318163)) (node (node (lf 112711552835723) (lf 918844280247222336) (lf 112711552835723) (lf 112711552835723)) (lf 1548461) (lf 15503777959) (lf 107213927219244)) (node (node (lf 1810581) (lf 936849886690082824) (lf 1810581) (lf 1810581)) (lf 128107132035271) (lf 1103514964915290292) (lf 963882483530252364)) (node (node (lf 11745452171) (lf 1098975076168925206) (lf 11745452171) (lf 11745452171)) (lf 64327135158341) (lf 3522833) (lf 6442975248))) (node (node (node (lf 13221568645) (lf 7822338317239982850094) (lf 13221568645) (lf 13221568645)) (node (lf 30239992635415) (lf 114362363347012) (lf 30239992635415) (lf 30239992635415)) (lf 1892581) (lf 3342697)) (node (node (lf 1224988445433233416) (lf 116556554731584) (lf 1224988445433233416) (lf 1224988445433233416)) (lf 1630403) (lf 1941613) (lf 963869287243235380)) (node (node (lf 12148121765) (lf 1107960283043397640) (lf 12148121765) (lf 12148121765)) (lf 5302214667) (lf 16577650871) (lf 963886881576763476)) (node (node (lf 130303739076749) (lf 891809494249029668) (lf 130303739076749) (lf 130303739076749)) (lf 990909030104334484) (lf 3375405) (lf 117656066375696))) (node (node (node (lf 9597689991) (lf 98961281515572) (lf 9597689991) (lf 9597689991)) (node (lf 1107986125593821334) (lf 1108015258624950360) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 7852597349) (lf 3449251)) (node (node (lf 14295408787) (lf 954875279510765644) (lf 14295408787) (lf 14295408787)) (lf 125907840311429) (lf 7449960527) (lf 100062001127478)) (node (node (lf 11745419399) (lf 1098992667683880972) (lf 11745419399) (lf 11745419399)) (lf 130306155323589) (lf 1007723) (lf 13087244384)) (node (node (lf 131403519221903) (lf 1107999868549251108) (lf 131403519221903) (lf 131403519221903)) (lf 118211661586583) (lf 3350935) (lf 7896017206044386557996))) (node (node (node (lf 13490004101) (lf 98964368785460) (lf 13490004101) (lf 13490004101)) (lf 516123) (lf 7449944167) (lf 5235040272)) (node (node (lf 3825393673) (lf 96766955577364) (lf 3825393673) (lf 3825393673)) (lf 1035937878814244998) (lf 16577880243) (lf 13087014976)) (node (node (lf 12416589961) (lf 114361021661204) (lf 12416589961) (lf 12416589961)) (lf 12322920488879339913230) (lf 3449251) (lf 95663954444304)) (node (node (lf 12148170899) (lf 114362364067908) (lf 12148170899) (lf 12148170899)) (lf 761939) (lf 3457353) (lf 900814489917128748))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 954857684640317484) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1482805) (lf 127557308907624) (lf 1482805) (lf 1482805)) (lf 778267) (lf 3359055)) (node (node (lf 11476770955) (lf 900819987475267638) (lf 11476770955) (lf 11476770955)) (lf 1548459) (lf 7986798663) (lf 13087014928)) (node (node (lf 5973155861) (lf 101166881923128) (lf 5973155861) (lf 5973155861)) (lf 40136939708425) (lf 68727329415221) (lf 109956397858883)) (node (node (lf 1044936279761125512) (lf 891794095985967124) (lf 1044936279761125512) (lf 1044936279761125512)) (lf 14027423944) (lf 3178761) (lf 98964368424976))) (node (node (node (lf 872488965) (lf 7896026214343152943150) (lf 872488965) (lf 872488965)) (node (lf 134702322458773) (lf 1044949475108126776) (lf 134702322458773) (lf 134702322458773)) (lf 6510338135) (lf 3490145)) (node (node (lf 25839664226315) (lf 112155421147200) (lf 25839664226315) (lf 25839664226315)) (lf 1441187619047702584) (lf 15638241481) (lf 95663954616366)) (node (node (lf 1237135) (lf 882780299661443080) (lf 1237135) (lf 1237135)) (lf 128107132035209) (lf 1684411689229664310) (lf 112161125793868)) (node (node (lf 59926403964965) (lf 9076626829067826954262) (lf 59926403964965) (lf 59926403964965)) (lf 102762089264516544363790356) (lf 3473689) (lf 109959484866576))) (node (node (node (lf 13221798021) (lf 95665833754670) (lf 13221798021) (lf 13221798021)) (node (lf 93696104730989123407855638) (lf 9076861041537218084932) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 1925351) (lf 3408241)) (node (node (lf 10134659219) (lf 954873077803106376) (lf 10134659219) (lf 10134659219)) (lf 55531042086981) (lf 8389501005) (lf 98966986260532)) (node (node (lf 15369281669) (lf 792723703766220812) (lf 15369281669) (lf 15369281669)) (lf 1679437) (lf 2023669) (lf 116556554731587)) (node (node (lf 8707709974640019669132) (lf 1098975077108449316) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 1761367) (lf 3408175) (lf 7527055302971760164908))) (node (node (node (lf 11208351879) (lf 900818887963639860) (lf 11208351879) (lf 11208351879)) (lf 4362543157) (lf 7852564517) (lf 3416479)) (node (node (lf 1237015) (lf 116554675683406) (lf 1237015) (lf 1237015)) (lf 1630279) (lf 16040911023) (lf 112155286855744)) (node (node (lf 8486322024707295297670) (lf 828759097989333006) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 8707854109071898132676) (lf 114852565098911132447113276) (lf 918828887084204048)) (node (node (lf 1071953480082866342) (lf 1107982276497424422) (lf 1071953480082866342) (lf 1071953480082866342)) (lf 53332287348821) (lf 3506497) (lf 819749695416352812)))) (node (node (node (node (lf 1335429) (lf 963864884700430380) (lf 1335429) (lf 1335429)) (node (lf 64324987297813) (lf 135253890302070) (lf 64324987297813) (lf 64324987297813)) (lf 1810635) (lf 3391829)) (node (node (lf 1155085) (lf 963870381587415094) (lf 1155085) (lf 1155085)) (lf 4362575917) (lf 16577798375) (lf 94562496806956)) (node (node (lf 1261056277933637652) (lf 13959651416) (lf 1261056277933637652) (lf 1261056277933637652)) (lf 57730333745221) (lf 64328208916533) (lf 109957605818435)) (node (node (lf 3154485291) (lf 936838892513165334) (lf 3154485291) (lf 3154485291)) (lf 14430150867) (lf 3195149) (lf 100062001020944))) (node (node (node (lf 4630618117) (lf 95662746632238) (lf 4630618117) (lf 4630618117)) (node (lf 9002839869819446395028) (lf 9076861034940148318264) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 1585320401457348696) (lf 3195235)) (node (node (lf 43433863536647) (lf 112158508154944) (lf 43433863536647) (lf 43433863536647)) (lf 175926223011896) (lf 109412288176133265261412394) (lf 98960543318068)) (node (node (lf 1351843) (lf 8560181037701221892104) (lf 1351843) (lf 1351843)) (lf 1044945627757707400) (lf 2023667) (lf 117653516173379)) (node (node (lf 11068532865973856059428) (lf 114359276339222) (lf 11068532865973856059428) (lf 11068532865973856059428)) (lf 117112149942421) (lf 3309861) (lf 116553870327824))) (node (node (node (lf 2617319431) (lf 963865986091106350) (lf 2617319431) (lf 2617319431)) (node (lf 100617327796375) (lf 1107994367903858758) (lf 100617327796375) (lf 100617327796375)) (lf 1990891) (lf 3506545)) (node (node (lf 14161207443) (lf 954873078608461896) (lf 14161207443) (lf 14161207443)) (lf 117111747322053) (lf 130307900154029) (lf 900819985864613942)) (node (node (lf 8412526040113556504708) (lf 1062946278478807052) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 12249124504285601153036) (lf 16577798329) (lf 117660831187030)) (node (node (lf 11142328850567594852390) (lf 936856485638996004) (lf 11142328850567594852390) (lf 11142328850567594852390)) (lf 47834326425623) (lf 3391797) (lf 783720899605282860))) (node (node (node (lf 13356032135) (lf 963869282075787316) (lf 13356032135) (lf 13356032135)) (lf 1515701) (lf 16443613413) (lf 3539325)) (node (node (lf 12282159251) (lf 8322285646) (lf 12282159251) (lf 12282159251)) (lf 47834057990151) (lf 24696963180) (lf 116553870237760)) (node (node (lf 12416589991) (lf 7305793436785970806798) (lf 12416589991) (lf 12416589991)) (lf 8707854107422429315212) (lf 3187075) (lf 94564442800144)) (node (node (lf 11879702701) (lf 114360350081062) (lf 11879702701) (lf 11879702701)) (lf 6510288983) (lf 3293509) (lf 900814488306450476)))) (node (node (node (node (lf 1335431) (lf 810743594733699118) (lf 1335431) (lf 1335431)) (node (lf 101716973740197) (lf 1108015262517346412) (lf 101716973740197) (lf 101716973740197)) (lf 6510321749) (lf 3539287)) (node (node (lf 9887797121270128132100) (lf 963870382258569270) (lf 9887797121270128132100) (lf 9887797121270128132100)) (lf 8389107757) (lf 16040911015) (lf 963864889196724268)) (node (node (lf 221195) (lf 114361021562888) (lf 221195) (lf 221195)) (lf 12101460469257547055112) (lf 16443547861) (lf 109964250021960)) (node (node (lf 11745468587) (lf 891809493309505558) (lf 11745468587) (lf 11745468587)) (lf 14430134419) (lf 3408145) (lf 5235015696))) (node (node (node (lf 9463472261) (lf 95665833639982) (lf 9463472261) (lf 9463472261)) (node (lf 31339772698647) (lf 8707755023276515573828) (lf 31339772698647) (lf 31339772698647)) (lf 193520556802136) (lf 3211625)) (node (node (lf 95667109314694) (lf 8322138176) (lf 95667109314694) (lf 95667109314694)) (lf 614467) (lf 16040943819) (lf 98961281540148)) (node (node (lf 1351717) (lf 1044909887320686600) (lf 1351717) (lf 1351717)) (lf 5302231115) (lf 2023639) (lf 10939760718)) (node (node (lf 97318390292621) (lf 936839992964333604) (lf 97318390292621) (lf 97318390292621)) (lf 134705007206549) (lf 3260711) (lf 116554675683344))) (node (node (node (lf 2617434119) (lf 819754094670823476) (lf 2617434119) (lf 2617434119)) (node (lf 1107986675685277862) (lf 130855843250264) (lf 1107986675685277862) (lf 1107986675685277862)) (lf 8929278100447367282850) (lf 3211639)) (node (node (lf 3556941843) (lf 963882476215320652) (lf 3556941843) (lf 3556941843)) (lf 125907571875973) (lf 130307833036972) (lf 954863182198366262)) (node (node (lf 10847144907794593103878) (lf 8707691942095406694412) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 130305886871749) (lf 1908921) (lf 8322285603)) (node (node (lf 97318524510351) (lf 1062963872275464228) (lf 97318524510351) (lf 97318524510351)) (lf 103366625961301253300994070) (lf 3424567) (lf 7527082324569524437036))) (node (node (node (lf 4899086345) (lf 954862085371232308) (lf 4899086345) (lf 4899086345)) (lf 499739) (lf 16443547813) (lf 100060054863888)) (node (node (lf 14429905047) (lf 117656066457686) (lf 14429905047) (lf 14429905047)) (lf 118210990497927) (lf 7986896979) (lf 6442975267)) (node (node (lf 12416589989) (lf 675621313871790100) (lf 12416589989) (lf 12416589989)) (lf 12322848423038629232654) (lf 3318163) (lf 95661806960656)) (node (node (lf 3557187603) (lf 101166881636408) (lf 3557187603) (lf 3557187603)) (lf 5973385289) (lf 3260743) (lf 963864884029161516)))) (node (node (node (node (lf 1335443) (lf 810743598760230958) (lf 1335443) (lf 1335443)) (node (lf 103916265447573) (lf 936857586492817464) (lf 103916265447573) (lf 103916265447573)) (lf 8389369933) (lf 3375457)) (node (node (lf 11610988677) (lf 109956397858880) (lf 11610988677) (lf 11610988677)) (lf 4362592311) (lf 1908841) (lf 94568939749420)) (node (node (lf 1548429) (lf 8707691939896383438856) (lf 1548429) (lf 1548429)) (lf 114912455614601) (lf 2023543) (lf 112156629106723)) (node (node (lf 15772016811) (lf 1107982275423682582) (lf 15772016811) (lf 15772016811)) (lf 64327403610181) (lf 3391763) (lf 8322023440))) (node (node (node (lf 10000375941) (lf 7896125293534955274286) (lf 10000375941) (lf 10000375941)) (node (lf 65424633258023) (lf 1044949475913433156) (lf 65424633258023) (lf 65424633258023)) (lf 1925349) (lf 3359083)) (node (node (lf 149534722342924) (lf 117654187327552) (lf 149534722342924) (lf 149534722342924)) (lf 1663171) (lf 8389501035) (lf 963869282075697204)) (node (node (lf 11611185285) (lf 9076861008551869251592) (lf 11611185285) (lf 11611185285)) (lf 15772262603) (lf 16577880279) (lf 116559172075604)) (node (node (lf 6936768500368374268044) (lf 114361021792292) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 1098999269653364884) (lf 3391789) (lf 8322285584))) (node (node (node (lf 10134560903) (lf 963869282075672628) (lf 10134560903) (lf 10134560903)) (node (lf 1515577) (lf 9076861061328427384936) (lf 1515577) (lf 1515577)) (lf 7047258181) (lf 3187075)) (node (node (lf 12147925125) (lf 963882476886474828) (lf 12147925125) (lf 12147925125)) (lf 7822338331541218279556) (lf 7449960495) (lf 107214598307894)) (node (node (lf 12282290311) (lf 9076861010750892507148) (lf 12282290311) (lf 12282290311)) (lf 130306960662733) (lf 14020088513050675347548) (lf 783720896249823248)) (node (node (lf 131403384971431) (lf 9076861023945032040484) (lf 131403384971431) (lf 131403384971431)) (lf 135804116066455) (lf 3375425) (lf 810742497369554988))) (node (node (node (lf 109960357789828) (lf 918834384642506806) (lf 109960357789828) (lf 109960357789828)) (lf 1007679) (lf 7986815079) (lf 117653516083216)) (node (node (lf 5972877321) (lf 96766956363796) (lf 5972877321) (lf 5972877321)) (lf 1035945575395639430) (lf 16309182643) (lf 8322023459)) (node (node (lf 15637815433) (lf 1062946279015677972) (lf 15637815433) (lf 15637815433)) (lf 100949364644899552838074382) (lf 3482023) (lf 95665833492496)) (node (node (lf 16308936883) (lf 114362498285638) (lf 16308936883) (lf 16308936883)) (lf 761931) (lf 3391821) (lf 918828887218683948))))))
set_option maxRecDepth 524288 in
private def p18656 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x12e4e989bf122205d45868b2b0096277423f8065018e0934036816f157226dc11a812d009e05642dd85dd0c7a0882126c06502ea012c4ee847f16562c344e98911093e27441988051163a0f242fc870b0c3a09b431d8ab915b212842958009139e116417189da80cb244458d89d280972cac5868911049a29fc4bd8ab9009601b4035806513a226dc4b282f113a929fe4e981051221082e1058413019e0e621dac0cb08250ebe1da83ae8bf70acc166458d825a0562178c12d02ea120415a858d0b16177430e85fb0c7a16e4178815703962c444eb84e313b2124c59349d582322524583857b817201e20b3c06b0262094c0b3422195b212844e7845d13b6088455f454f8af6183a295c45d15f91246259841282eb2d040ba830113aa124415e8a7f162e27542aa89db0a9e277427a8b430912274c0968057079a090429586590c8616dc0ac4a7f94fe263a5a1c9d51682124415e817506022d0c4db4b1796822754248817506020af458b806305f90b8e1dc82e2962f272c4888b41162e2d121e2c04f09120f125a2cb4102ea0c0455789d4968701bc17e4b4193a205d44ea89d3061624440bf89be967f11941d18510967b18bc4bd4b3b807a01fa2ecc6710bb20a0a595c98f16432cac488417593aa05d42ab8b20967307641454b3785360a2a590c9cb161a017c59b898e961b272c5868910889f113c274462f807201fa296c4ab00fd05d6590891113aa05d415e849106420bf21e2caf109ea14ac31785ba878314f412d4175964224444ea855702e90d961e0840d078905d64e88175136e272c4e9852d00b60d9259bc10113a52cd615d82e2966710fc2744b1388220f8210fc21f04320a2a1b2cb1d06ca2bc60968af0960b0ad41208b05163e0d9658985f886b30d941ac84129663072c05b4b2f86ae104a596c52f08ad2c8659089d48c5f177432d45ef8cc218bc21d45778aee17ba590c9d302122c82595c0ff13a52ca6096804f15e312245784b27896213a2592c48d09d12c8e1e3823501f12c862ab89ca8a5b152c4ee4529833e0a2a21cc52d087214a258fc12d0916056258ec2b5090e0f241794b1b820a25ea58cc0eb05e52c5e03680fd131d2c5611080e4962718742dc4b1188b61282587cae30c690e7e1598465073e0b32586c10913a52c2e1c783e296130e841664a75857629d2583c029004e2522582c48707a60bca119c61d0b1500c60958030845f08cc142822e8caf10ec292862f0cc2195a581c4d910c60a5c3ea44d985220a3414787e089af136421f84d69603156c20f809315aa13340d98aff8cd6170632685c08b8717ac2e14afd8902128257dc18f03a52be623c814e95ef094c12681828117022c01143af875e104a275ca5714a613ac52a4a0b818e0392503c0e30459126e5048a0b09d6281a0b3c49b02cd197605b8199010a071a2ebc65d0bad2bd61c8850095e704cc0cc802295e308e40ac4653856a016c17945ad8b5a190c3294aef8262125c22b4aed94e218d21d2c3a515d719a4308c65d0c2129b62ad8a6c95d30a8415346658cca15ee2bd862108612b9e148856095cb106c2af42cb85660b2a571c65f0be504e609581388ac3156c2b04ae180be01fa56fc1830316057403f4add8ab60a542b04adb89d213e60cb828a841713e4209403184161184018813a95b3117c18784a0959b2b342184ad788420b3c1b44ac185422b0256ac297099a1592569c29115a3106c2138acf88662b361558acb8c4e18a42f3442d882e0fcc2164573883e131c5364571800e15cc2b845a5896e0d1217fc06d05fd0f7e32e85a485ff0af41ef849905fd2b262308138876713a425881c6875b0eb41d98412958f080c1454ac588420db2561c04501c92b0614882aa957f011455ec3b901c92aee32f86349573031c07c4ab7871e104a55ac47106c60b9232acab3094115de2bb8654956716ac31b4ab18c3a17ba2d5c6610b550c7618e8aaf89222ab22d8c0c9051515e62bc85b085f70af417d4aad857a0bf2555c13f0045157e2ad855e9553059c24b8aa7893615aa552c13102cd2a8e0cb81ef03d1181e30386710c3d2a8607080dd00452a7e21083bc953b0af417f46158c2a10ca24ec131093a059a54dc4db097a13ba2e9c6710c0d160e2c185d28c2719842f646098ce2184a2bfc57f0c1116fe33385be8c2b29a4310457d8afa185254cc5ef0c3a16ba54bc4ab06652a562f686610c6d2a4e25884d48ba3174432e86689523065c0f343b18762104a325c57f0c952a3e14481ec951b04cc09a828a9517065c0e24a77853e29da544c645054d166e2f380bf0b0316042cd43618532065c0f7813d150e0d840e04a87827a0a640df4a85842a2a0e2f085cf8cce173a540c2bf0582104a1aac35508250f661c583d894d729ac2794a7f80da0bf253ec4c9036529ee0fd8a67832e0a64145464781aa043a322ca690bc116162ad8297099213bc32286470b0a15ec30386650aca0fec5334a79853204f40e3482385420a7c4114a7783ea091a53ac47505c529ce2d48a718cbe16ca316c2a70bd3160c2f445cd8b0617322b7c56f0c5a10ea2e4c64d0b91171633885c494df0e3c1df4a6d89de1594535c64714d3199c3324a6787fe0dea157c43b0c6a197c31642ad885210ca138c2af04e20ab221bc4e309e110d621b83fb08692996132829f0559) (ReplayFast.packedGroup 6 0x120c11385ff14c6117452e83150c61089e0b789f1006224fc07f8a5f090625cc180857b0b0e29c4026858d046618ec1138323145d1126224844e844f05bc4f88483020a011411b89b30942031c230845d13be298c1138abc864705bc4f88031127e25cc07f8a5f090615ec50b82330c7618cc25040ff81fe0c8c52d40ff820a2974018893f01fe2944185846d12e602e40418027008a08841a380958af616242b6809481ff0c6452e8031127e2abc03680ff136518de0f8817b034a04e44ef463388c205dc4ef447988f218ca27dc4fb040905be0b78a1685bf010416f42e388f2011c166408981120b8a1b5c9b3006203f449f416f82de28bc018836b127d02060408127136518c6318857b804e01342bd4633808e2cd2318c2330c761282082c10513150c76018893f02320c72314c0450bfd040623681008b5f08342d745f180da2aba2d7c4670275162e19f84ba8af307ec12c437186222972082c031020a24fa1b5c10914b90c764c58105820a2972126c31d14b5040618c8220810300c449f80ff14b9014e2f88579027500c650b863302fa28bc0298101131605fc0bc8a5f13be120c01884610ca9014e180808112e6014c080898b14ba05fc52f830909062944031817d02f228bc4ef80310b5229c40ab81cd08b22982080ca5d007202044b981011366017c063824d14a2015403f830102fe05c40bc8a5f13e2277c23085f2849b017c1b8807e820305f40808a2e810305fc52f836b148e02041878a5c81030dac523817913be05fc52f817d145e020401c824c86d705e44ef817f14be11842d7817d145e05c44f8805d0b160c0418d8a5106d6016c0ac8635046e18a44d9801b0be516be24186328103017403f817f02e2297c4f880810906006c1b586350c5229441b8c31f14b5020652d837112be05c40bc89df005a11844f8848300ba01fc18f8a5100b618c404085f3136509364c580310b5e2ac41268a5c86e3296c02e803700fe021402e837114c211f4180831f14a218c4314863382e227c2318c63506d50dc60ee80b686d705e44ef846109410bc6241815681db0dac20783708103122c02d812d056a29c4571862905e20bcc04080ed000d18a6245805b14e22cc40ab462783c6125c552439b88620e6c310461d8aea18e21dcc20315e90ec60cf8456841704741d8820a83470ee416640878972021c0d1461b892a2a7230cc54d1391183e22f84a08c1711942fd460383fa034a300c41106d117fe1dc8a748bfb0d0404645b985fa16e22fcc56d0b25082e540820a8ae7156c2b945ed852e2c022f5c1311551177614b8a7c84a701ac12943c584720f12095c12b1591176e2ad8ad48acf156c2b3413b825604ea2eac26114ed0bce15a82f282af04b40ab45638ab6158a2b2c55b0ac90936187824c818b17ac062459d8bd616721ccc629073116ee31486268b6718a430545a58c52180a2c8c5dd0b210bf630e82fc896b193425a45a38c9a18022d0c64d0bf9166632685988737199c1cd42838cce0a0a1a2c6670689167e33385fe895f19c4257440b8ce2102a2c7c6710ba915d632186588adb19842c740078cbe001a257c63f095d12d632084ae887718cc21d449d8c6210ea205c61908150e6e30d840a8507176c14140c58b4603121ccc5a101890d162cf80c4800f15b400342fd8aea001a178c05b163d0b960978af885c70afc2d241a38266068a170c2bf0689053e097814e85bf0aec16f42cd85760b92102c13504090896160839884430aec170406f80de12720bac28904ad012e02589d1044a01544b281270969012e025860f009608844db81750736272a0bac17500960c6c4e7845f0602120c25a82ff13ba0b8c029812712c908864db82bd009612d402f82fd089a12544e989d90b66272c0ba8483057a012c25a805f044225942fc89cf061e2b64178863712f6198401c80c70bda0b3401145b3809612d402f81071679088602584b502ea120c096805f00a607340ab85bb0bba18f456c8ab483930c3c1784159890604b411081588387070c14381c8896b012c25a839b82fa26fa166c04b007205d422f82b3003602144a4802f059a0e7c1cd8b1513b512d64e9898f0202272a126c0330499116624a8aac844b012c4e989bf044a25ec083817d1395089602585b3131e26fc0ba8039018e275422c845d08b6117c4ed89d7139e0ee4072821d044a0a2c0dc84b509a927562d9898f018e012c02f817513a2274c1848a950be712044ea8abb15f916ce0ba89d113a60c2454a81010b662c144e5845d13ba15244ed45b3825a120415a8afd0c6a197c2d985f31632056255acb3b139d2a564db860f0095094e063825294ff17742dd49d5825a0ad42d985f302b22c8c179425384a603e2488c03915c1183e0b889be8bf3012c2c5c03d00ba01fa295c00b016d0bc60198ad9152a0932171caf104432bb4250404b922205d4025831513a50196333860e8097244417189b7009e05d417189b70906088415e804b13a6244453f897b1642263c1ee852b139e0bc4032452b82ea2b64178c63b0c3a162c09389d512c90b8e586816f137d0936159845f1611088602583c713a624440ba849f13a20cc415a848100a20bcc2fc861d0c7614ac08289db12f62bf456c8459139e0aec02282e280cb01140ba84a11622116422e89d713b60ee41728ab5165d)) (q (ReplayFast.packedGroup 6 0x139c2b484db16862d342538b48969b2d245a5c5190ab12d2614c8a67151a07fc22b4b47883e2d1620e88da96870a442b98724968310940924b3f811e049259ec15d016a07aa59dc0db00452cd60318009007a2a7419845818b02179a598c8db0c6620321d8ca8d07620a2a596c2a116592cbe1378192965b0a7c4144b2b83fe0a2a10bc299042d2c965408af296471974591806906612c8e02e865c808301041664b21803603e258fca6d1637107445d4b1980ba04a2031c3330652018c54e4b1785a20e0a58ac421155d085e0e0821705152c4620e84c90ac92c36071812496130a4431f4b0589ce115a56ec217038d064e56e819287b702b4060419390fa21840c983db103a12f44308ac10bca192c5824ad5812618c21edc4bd10fa0a44584886b15aa147c29b853910f2215c14f82ab0bbe17842f1860914d20f7c2b2856107f60ff420e850310ea0b3c1b280d504ca03ac1ed810b05ce01c4583c4ab065d2b5643e8b0d097a0a445838ad508d61354272856a961b2c2443584bd05221b0436284cf09a2285c58385650ac22b5420a841d0a06128c43a8457059e0e441dd4b078cd6192c57c4ad58ac2140c2ac4a5d899a297231ec093017d064e430829115aa207456085e114d218fc4358b0d10c22b540c9881c8b23066c2c5419385222b042f08a690c7e179432585990bbe17140d282a1060221c427180ad086e13bc0e980bf0182075422d819300ea120c04b84a10b2218f256ac86105222c244358ad50fbe13245838b0d884a1f7c2648861052215942b0841d0a0621d416783650776104408c836e95ab2b54584c291098e18fc583c66b0cde192c2f482ab053e215c29c8af895bb2b7443e4b01853e2a2256ec25f10c209c42f2864b15ba12f45804b0589de138c4384b018a9a2be256ec86104be09c42f2864b0a9a2b743ef8afd89922be62778af189b615aa56ec86115ba2074150854d0522097c13885e114d218fc43585df0b8a15ac26d829d014621c405681d3031a2af4570c177038d2b76430829104be09c42f08a690c7e2b564358ac9832e2afe0f78abd853a028c0e24abb89ca162a55cc2910c6617b4337827b156b17a41554a6b898e29ac31f4ab183de2a2a557c29901c6028c092463f898e18fa556c0e315292aa60a2818a954b136c0e74a9985a211ea54ac2cf06c9059622b853302ca095a53ec14508ad29de14481c694eb086c0e3453b826e06c2299c5330a76115a52ec0930365294609e818a9397146c4e5466188462972307c42714a1117622e898e8abb0a54330444f8532113a062c11501890e6608a8398895f157425744b58aba12d21a2c1150689041602d8104806710743074031806600c231bc2970c6d0b965448adc834711d40d14047808e0b92314c1250c521992539c419086529c60708124939707ec07189ca94c717a45604a6182b6095252fc28f05492976071851b077d0dc60fe837094b70fbc21a4a5187ce0f62523c289050a28be09e81c086e3079c0f4808506e10c8e14c826f027a0c8c22745cd808a0ebc2e64a178a6a2cb21abc22901b62bca125c35706c6104a124c24b04f20922178c04f05e1068e02281a28bf700d423485fa93e3017c55c49df82ee08b24eec469006a0b2c54c81388c2b18542b249db892a13a22bbc577167d276624b81db164d275e539813893ab17042f249d3892a2c9a4e8c53707c1198606c8660939f12c459249cb84d608b24dfc4b115dd26de0978131030526ce15d82bd065d263e23f84a0931711c423783ba92f714f407b83e292e70a7c12185d78552175c2f14965896e104a4afc133026207924a4c0f101ea008a1dec38f077924fe0ce81e88ce3106431846678b3a18aa0dac0a1024906c60da8275036119961c280ec8cc31074286856715d60ea61c583eb0751197e04484128cb3127c2ac414f88ee053a2edc4190cca176a326c38b0815190e0ad825a8c83063c2f646118c2219a217dc1d305f60dea31fc41f0ac918ee2e281d28c73063c0d94637899a107c2b34633883e176a318c337069d184630883a882c7058c12a462785fa1272307c2950a1a158a305c4bd038d17fe17383e08ba307ec11645cd88e22cd22d2ca890ac516260af82548b0f0a9c2bdc6450ac91556170834a86d70a541b5856281a708041c980d2889f04f4115439f866e0dea1b8c06700450dae2e8821486470a240e0431d83ea176217dc5cd0c190b862d2866c849b0b8420942338cd6168c1a7422782b607920b7c06d05f50416245815681ff0324102408180ce189a015c081005501e614185c703a50136034845880630e8c305402b844e00c449f8973009a03fc523802b020a01e4119863b02de09343078a5e849b00c449f8973009a089c07f8a470056041403c824d0b12184c18e416f849a089c018893f12e6013407f8a470056041403c85890c2605bc4f8848314be0c76018893f0056155452e839f14c509360b789f106460c74245848314a2297c036824c863b089c018893f12e6013407f8a470056041403c82330c76161c53885890b5605bc4f88157142e072c52e836b14be0c7431b436b89062b62191c36b145d0c7607f8a4708d2117c4ef8a5f02f6285a082c031127e25cc05c8104844f00c449f80ff06e2291a07fc0ff020b0c744af40ff820a01140b789f112e600c449f80ff14be) (q (ReplayFast.packedGroup 6 0x7ec22784159662145415f84570a66058412b43db81e61622191c1b7027a1d7414c832303f608a406f80db07b601c403b88d50956061c0af8af305150c8e0db8323027a0f6c038807711aa12ac040818687b709c42f28599036e0c8c5b8885086c3035408580e7088d0c8e09e81b70532065c0f781bf01460c8c1328a7b11350c8e1c189f4836f09bc10380bb036e065c14c813d03de070454380a3013e2b7c23584d308a2114c258837114cd06de14c8207017604f40db81fb04d2113c11480d501c60a4419186690cde0f7c2f48ac11072212403b83f70a722ccc08643238a06158c2b08415083e107425e88db014618a20dbc20701760a4459681b7055617942cc82651052221c03b83db112106e60738128836f2cb414882a50bc229a40db826f027a0a6404081830aa20c8c1af8b53168d06de1378b2d05220a942f183df0bc229a42ef858f027a081c05d8299036e06e403880770e1a1c4431f88c501020a2c051818703fe29e425484a5099e115a0dcc13d036e0d8448941b7853206dc0dc835f161a140c2b1863f082a107431488da86c30a640408a8d06c20a2a489c299110e18fc4458b17084a2abc06a8b7711290d8609e836102fe244c2a8854b045e248406a824102150d860f98361145e1564281851b0ac618fc5a24a2f8a3e14dc12380eb145d0d8614c8b170146087453c83610ab12dde1fb8112968f06fc0e080a3097a2d1c2b24b75813e06fa1ecc3eb07b12dce29e80f704b12dc61ed88ee96df2a1c1448228961b108c58645ad84ca0aa2288c5ad0a212db62f08ac096d707f4063822896d30a442b149b38a8a15aa0d6c9b3035929de14c8a7704512d2627384e516912d9e0478093024a10944714b658a3205141174aa78b3e18c20f6c1430451079e2738aa703cd059e54084570966139c0f6408182ce02042b54b63832a137c0e94b5f89b6147c2b54b418bca0a921b8c28906e12cee206841106dd2cde09a8b4e9667039c12c4b318532052c28c822a8b0316040604b2f8992063c0d74b1781462d0256ac14b0a3208ba54cc49f09e1281e0fe8a66896702d425940cb8c660b8406541b581be06d20c5c18300c2062a4d9c1370451269603380b68d5302940944661813e008a32fc07b004500c627a80308bd70484051865e8327036c06f802282e30a6c50340cb883e133456a40bb81962cbc0c981710bd607c42b585370a8e152c29c8291165a0aac2f285990bc229a429781670cc2060c0c4814500e201ec05d86a9084a2a0450b833f08260a6c556822d01b60892354c2910c7e135c1b18803099227e205dc28503fa086c07c8129014a02ec0478125084610942bb45eb852215ac29c8b2d0556151c2f28599027a08bc29c854b0a6e059c0c3807113e2111e223812882cf059c2f5806702510d8625e84d1099e0d820b8c0cb02e214d621e8b3282e3064c59780cb0ad205c429a84ab05222cb415585e114d22d2c2ac4081810217ac03581288a6b07ec12b8131092e12ac29a85588b170a442bb866f0bd22b043e78ab9108115de31f880316222cc229ac2910a2a2d2c33785e915821aa422b84b9166d05c62b4817109560a4426d8b2d0556177c2e985e114d21564281851b0ac60ffc1fd841d1092239c105c0ad06f505c614c81fb04b2095c035813d089e12ac11485150a6a26cc0b8820a8a6b125c0988457057f066c145420b818e12ac0c5807d05162bcc16082bf057a0f84105436384ca222a065c57703262cbc065856a86c3159450b8415150107ae0ae807b030d032e29c85350a96151c5a8836106c607ac0a2822f06be032a23dc32f162e0cc21afc289050e08aa065c445088612ec54e847b09ae11c4031832f06a60d7c03e8171082607b406584b38166008a23dc4bb028a1114221847b15320b5c1c1833102e212cc0f641eb83d611142218145045e062c03e89f1025212ce0598b3a83d702d40f5812886c70d84330836284a714e4297853516a2285c1d8819f03fa12ec07c41eb83d207ac144828704a608b21aec33106ba0cba1b1c53916a20d8c00c802108a21a7436f874f01f21354264826501d626921b1c52f0a6a152c2a38b51142e0d8c25944bb816a05740f644b3942e067c2c584ba86c7135c2598b5f06be0d8c0314b5f88260a6c55683b103fa08925a5c5030a362d2a5acc1ff0a012d2e2b0856309921074406457783262cbc2b48b59094e2d2a018c57700612d660c98b2f0ad21394273836116b22d7c5b0c4ab0ab12d7e14885030a2a2d6c26485610cc219bc22b85e90dbe2d7614f82aa96b71a6434e845696b315a45abc1fb169b056c12b4b43883a29b259ac2650fd5198614d8a8c875f1324401436196860ebc14c836109a2133c5a8856b151a152c29a8a1705762a041af806286c32d340cb8abb16a20a642b58a8d0a9614d450b82bb06c2018a223c0a501810ebe5a18661075e10f4238846b16a20e0c03143af96861984269844709662d442b585470a960e0c0318b35075e2d5609e822e96a70a640718423024a06f41174b518a6e15aa517c63f11bd19860f78a2e8977152c29a8537142e12ec2088661166b0e0c0318b35059928be0cb8299145d2d3e0fe8022969b052c253851915312d0e5a18b4d09a22d3a5a6c42516992d3e0cb8299084a028c53381c7043604925a6c4e509ce2a045a44b4389ca) (ReplayFast.packedGroup 6 0x1840f982890bba0794094815101ce090a030c02b1186226c14f803f1026099452f85e307be17842df8905120e0a3c3ae8759053608fc145818d033a0a0c0d6894b16ce035406f80db0966008c4b380b9122a042c030823d13c100ae11f803f040e00ac09a828903fe07f40b883710286079c05d81b909ca0e1455c8b4508ae05342d684b30f9e04645b241b9807e0a2411f856b03d2152c59a838509ae126a0a1c03f047e05c41b88291051207cc24b87eb028607940a881b912e50dc614481350ff21bf414b84c903ce0dc426d84e516322c7a1b8c28903d22cd40f6caa5116905c60ff8289026a08fc01f817103da079c24984e50a322adc22b4171843a1fe437e84c902e225fc4fc8107142105c610e81350536135c2378425036a2a4c1b8812480570a6c11f803f040e14a4015856702e208b411580df01b6047408c812f08e602ec54084790b5a12cc33283870f9d159e01f823f0536140c0f6828b031a123c5a2849309ce146428a83b08927151c2b541ed8a06146c2d2402b85361fe437e86f9099207b4015822d0456037c06d81190c4e12cc4a7896b01720a2c5048919033a197c1c2402b91061bf42948b4313f20a2c0ef85190a2a27941d88239092600aa0f6c6f90dfa0a6c0f6822d01be036c259893f167a008a0f6c7f909921be437e829b0a060a2c0c6819d03da2cf4599848f004622ec45680db083a109459f8566968711bc26a45dd807e204c11f80a50bba2cd60fe8135068e06d45a284b2829b037c0a6822e956f2ae45a2414383fa04d434e84b301be050c1174aa5819622b22d2c7f9092e1fac406829f052210742d2447388e613520b2c1fb0a3214540b24a79871e108416783ba92d303cc0778022922f108455b47cf922e25a405c894c8d53039c35445dd8c7a238a2dec29b0b5a037c01b81248b5b017403f41b5884a0a6c0da423f84de08fa0f6c29b01be07b224bcb350ff10fde14782aa847f00fc2d681f107ee204c461818f05420a3c15585df0bc2171411f853902fe15ac0a88aa4847f16fc147829b0102226c132890513c2241c14181f3047e08f40d689fb132a252c2a5853716ce27c40c443f785360fdc0fd853902fe0a2c2b584970b1712e427443f78b5a0fdc01f81f109920a5c0c7855b053602042c58423161a2ccc3e7808f0aca177420085bd0b7e2db453c458b810216b41fb803f03e213240c785ed052e081c2c584250f9e159420e88bb112a02ec5608265119e17944f080770b32192c06081cd09dd1f3e14b818f053619ac2e085dd165e023c09b812501be06040c1805d0a59162e2c588ac87ef00fc14d82070ff20a4405d8ac10ffa17842f285e300ee29a42cc83df0186030431f808f014a200c5868129084a2034073812507ee035408645ad807e1f3c42884c9052e0a6c1038835017620e403b8b470b5a14e44e5856b1092136c5a14b47807e1f3c14b829b0bc2179453485990aca030c20e808f161a21225a2ca81084a1c92599c51b02e12b7e28d842315bd11de114847704592bfe03680f8835b0a6c04781190359159e14b81b315fe159a592c1fb05152c660718171045e07fc53e4adf81c629ba557c093099a06c2313c473152516b659685ad105105560aa81530c4d2a4629c825894f307cc0fd85d90546220a52ec645055528be21083668c6f0f7c086458980ee1ff2247c2970c6e2bfc52e41bb81ee04a20c5c0990376062c01143578b32030a10bc48d091d06de05680be830b065c0f781c082bf03cc0778b24829702e448a408b872a14c428a8b58807f06dc045803f06ae1bf437c8a6702ba057a01fc08b032e0d5c0f28a91007e06dc37c86fd05322d245038217029611ac25981bf006e0612223c54d0ad500fe045819706ae079454881b70df21bf414c80b501662d24503814b096607040df803f08de29e21abc1ef011509560fd8254811709bc04542c5858a28f20afc28903fa111a045c08b036e0a6437e86f90b1204f451781fb02be08a406f8356945f02042c4c08b027a060451781b70df21bf41ab805d80ba017c0944357827a0a642c48a8705120d5a247c48f0ad529e614c822f045a05245a74a2f827a0a6401c803716dd022e137808a924303042cc85a692270894209471184360a2a191c2990292037c114408b811606dc37c86fd064602020bfc1fb0a72095a045c1b70df21bf419181b7027a022c0388077030e12ac451408b836e1bf437c808b0ad6136c09e817f0e22061c25484a50aa2113c11781ff03fa038c08e8457044a2592388c6f90dfa04f414c87110512066411480df01b627c458c80228e230a6414581fd0c521c44094417f8ad606dc37c86fd027a0a64490828b03fe05fc0c384a9094a154422b822f0962046453c417f82fe244a490c299051206640cd835f04522cc428a80df08ae252424a83e4922715ac26d81b70df21bf409e82990e2204a407a858914f212c4489807f01be2b5458b84d2922701f44a48559011a0d0428c84d28e231be437e813d014a0174060859d0ca213bc25e8a790b13027c2c4408b827a14dc297854b0a8e061c227822f03fa038c06f811d13e20894094841300ba022a386c077114519865b5862980be03e22c4c299023202645a78228888f2a1c04c8660882b0c04250432383f6113c14c8414836f09bc0db875d0eb20a6419182651136)))) (q (q (ReplayFast.packedGroup 6 0x249c2288443057a0c0c4c283e90372134c38e8930930b0af44938303061e24bc16087438a960f821f4c9e50e9e0fa43a1471d8e3a131c3aa492786020aec49383851309274649982bd057628f41838a48930b261415e82bb124a24ae181892a930b0c444c2499b86020064008807e8d8b0af416089d0837310840dc46878d0e00ac362470b87de1c2a4c2c2bd05760c2c518446394260f4c4cd42cb930a040c50e4117852e132420d8564805f118c017411580b62c72017c02f0595001e08a8117000d0e46096839085970d241654a7d898e1852538c4cb09921eb210dc21b01fd128624184a08c03108430083c2849f0a241274a6b852e132430a4a678532299c15f84e88ca7122c329491b94422864188891a94c30fd44684a5d8822103c1dd454f88420eea1d4c417084e153c1d442e5851a1324172498b85320a2456e4491931612442694a4b852213242bd83f694830ab4519c4ef0c96189250fc69d0bcd1846019850d0c2128462f4827082ff09ac0bf49f98a362ab20cfc19f1575272e14d89ca8be7016c2f9461588361852450c3f907ea22824f2c3ed07e61cf223ac4750599277e31987648cd30fe433449738822103c1df496b886a259e565827092bf0a6c586495780ee0442189c313147925564aa8a41060e292a182c955124e0c144964955861a0c4c519494f87ea1e6249fc41b082e22f2489c3f507de22e20fec1fd03fe244a48cc29b166e08b4115812f03250d9e2128366922b04bc098818691ff2924529830d126523f62a0856691cf106c20c88ae91bb0a6c3d1ca8d169e0a2a322c64504e11c361488a5d16d11b7e20d8419082e237234ec5bb086919a61fa87a28cbf0a3c1488770862f0fe403b83168b031604138463d884e0f52289c7c5052e20da009c0131641075e28981d68c4f04a4128828a8bdb09bc5b2446f827e2dd2128c2510bd908f614f823c8017002c23745ed819a13f22eec87507d621e227ec4fd0409175e14e8b168bab108c14e809f14e1171e169836e89db0a3410a44858906121427645bd8066239a2d2c2010b4916e614885648a6314c41ca83e08b57063c14982828b4b09b4530420982060ea20d7c5bf050608240d743af875e238c2658812875f131c1d7425784da095a11ec26104791626210836f0b120db205bc01b002a02da2cdc5371615164e29c856a8a4f15d429341518252054412d4589859e0e12123c263048d101e0e982fb0b8e101c141431d85460c722bbc4ff072e08122b3c20304ad14b60fa8566830314b40c0456784c225ca29dc33508251466286841d01b20daa28bc2950c7d054605281508937080412c415182a2074224bc37f0e650e4615a8390891f166c13841a98352176223dc24b0775053e0c1814f031111e605684e306f511ce47e88ff050511be00480b68723016c2dc810486e312ac0c4436383ba07c21b0c393072208121abc29f14bd053e01d814e84ab05440e7424f849e07920eac2030a262bd20e8c1d504f60742129c14308222b5a11fc385009508f62eb85d48463145c289816283d3156426d8a9883cf0a7c15441d78a2e115a0dcc2c105760eea0d6c955123a02e44b64191851e06ba0b7c9df0461052e4a5814b12cd058e2728b0481970a3c0d940bb92e2256c05c893280e708b4021822a807f01dc060402b805609ac11f815b02fd00ae039802b017601dc46a823f00e2230c01f8813051e226c132829f054a179432585e10b7e1d743ac829b04de12ac06581ad025206440ed81d909ca139c0c38b2b14f9032e40988e309ae132c0498957036213bc08c813709b6124c11740bb918600fc409828f1136099414f82a50bc60f7c2f285990536058a039c207037201cc44180770176221a039c1b9047e00ac14d826f007e081c0398291053e0aac2f085e50b7e29a43258b4b01960d1c0da80bb151a06b45a28589070a05c4094894902de075c13284c909de25b41b98a1e83af01dc46540cb85220a6c01f85770c7e2c340718803011e08bc264853a80e701c411f829b039600fc10387f90dfa1be438684c900ea01cc25580cb115a07a4335864b035a04a427784db032315ac12982ff08f5032e14b863f019629ac2f6866b032216642e0863d155e02c4230813b0b56164a0dcc23f005600fc10381b911061fac36d86df1572222c21281b5017606b444888870b7a0e1409481711292075c44b41b9847e00ac14d826f040e2a340dc8347084a06d45a281ad025205c44a481e7017616f41c282651239079e0738425053600fc45f81e703d219a433583df0b32030c0478b0d024a22ec06a83eb021907a63fc84c9052e2d2c2b28aad1635079e45f88b5114616f41c281d782de0ba449541ad8536075c0d641b9807e081c26b81b905220a7c05d82ab0bc229a431f83630aee200c21184c90b7a247a0dcc7f9115a0a5c049863f06ae19aa0d6cb35051505c60ce809b0bf905961f888be805709bc015416386c22d9c061414d871e050e1678a9e805708fc14d802b03f614a40a187590eba05940b14143805608fc0fd829b007e058c281828b031a050c34e848f1689050e0fd8163028605320b1c14303f6018414d822d01be036c08e8a8100460674145414d853614a40b241438262257c093825480c303cc0b1402b847e00fc01588131136230c14f826514be177c2f2858f0b32) (ReplayFast.packedGroup 6 0x113422284550de20ec4341802b0d821d6437c8453001e005c376811b16b61a6455c81310e421b6c1308357053e0af42f282e50e7e192c2818a9509de13cc26d849f00fe111c48a46f183e21bb614e8a8c8dd3106c15646e185322c920c2c0a50b0105060a081848db3075c36ac4230b9229ba365cabd097a1852363c0b50166008c34385a48307062401d81828d7b0e3c4bd46b9801a002407c46b5852e19142b24487890e2532356c3e70df91646188892a826314e40984543801a150a160c26b058106be267859082ab0a4c0d7412d825a05520c5c09f031508f6146823c8a5b0a3429646ab852e2cba306c2a107f60ffc1bd82fb0c1a09d455a43e987d210c2276c26103ea13b234fc41b0af510ee285850708751a5e12f82708d2b0a84525468b8ad60774094451984d22d5a26ac26108e70a44580856284f31dc413c8518826304c409a82568617106c5b441a9883610c20c0c4290dd104be06c8472803f06040d485530e0209bc356826d0d9607d412f801f0a321bb200fc26f0d5a09b437c842312321b2c00b801f025e29bc37880f901d60fbc4bb89b1041e26420d4c1810aa624640c0826f04da097c26c8a8d023e048c3a5830b14de1a5422384db03521a2c37086d909920fbc03141a988a6111426a812f053e07d415285df03521a5c569869e8d2b136435586c70d7a0a7c568430b89b20c2c35586c70d720a7c20d83f5159a10a435a430b8d2a1b5437080d906151a562298445025e0a7c0fa869506ae177c26a81a88d2b1a543b8869e8353237447d820f120624044a381a913891d2e36086db0eb20a7c3a58a6f057a1cfa3a5c6db002e007c09780f90e9603ac4ba898d041e267248dc41b1495246608d8a8c92270fd438248ff88361c3246ec8dd142923ee4bc8941035625fa47cc11f05151d563aa86ab04ce1b2a11cc29714f908de47c82370472265211bc241046e278247cc9fb046e267a46ec9510356271a34cc75909921a62153c66b0cde17042f480cb04f60a9a0c0c131001e005c0978181136d1f5e0fa85188f4709b45b047718eba00ca3b3c07716ed1d7633785e906091d5613182650d591d3e36382670e01091e0fa82468e8729c43b384c70ee11cf6060866708650e8e01587a486070e8c47f892b0606248a39ac42b05d20df2398c66701811cb61f784308e4b109c382471d872e03c41f1454380360054008453f8a8614fc22b457b852215ec155423b86321562027c029009e275c2c64237847608dc4f34239933e08e44c94095810602e404a47178962125422b470b81da011c0254705882e10c237ec38b084e0f5a008c01112311bd60088b368d8b00443d1469d802223720c9c0110325075e00881d68d0f00444b441638022058a118c0110461062e008818a89670044259467380222d221d8c011076118de0088a168c5b00444df4533802214ca308c011129117260088aa08b6f004457945af80222bba22bc01108ad008e00880228b470a842e48b408aff1074308453d8a7a132426387d68a7b21b426587e0827300a409c452785e22bb422e41c1802207140e0808515550a1e144828704510b2e48982ca8a23004447e8162859722ec1f588be802300441654305851a0c12256c53d0859121e0d58a0888a310741c580d90c21112e0728124888710a421743c385420aaa031ca3308690046362801108a2110c1e184d30706018c38587170e0a0aee2638a5480c7112c15d84ab00c51196146846384ce079a216c26d0c850fb621785a30c490fa656582a887a315fc312842e878b02b41cf43c3884a2a021b5c42107850c2e2868980860b099c15442eb86d619bc13c862c85971bf4165828d0d0d0b2e34386fd04ce1bf413885e114d21d7431f8b44858307ec54842bd852a2a2401942b1948e113a106c29116b906e61378b5482db188453480328043118c50040119336004200cc69d0cd9004615d82bd05620e8c1e8820d0aa2152c00c816d0d8a0044165401983720ac415e82bb0042293c52689ed09ea2ca411c8489003100861838a45148627ac24384f5165208e400cc5270b6d0046008820d06be0044158802100320a6c59280f901fa0baa008c02100220aec160830501c90b2e158820d020606e415e82bb05960c1c4c342eb83720ac415e82bb135a0c1c4d5420d83720ac415e82bb14420c1c50e41b985760af415883a308a2110c185831107a2246c2a58551147628e410686c507d206e426982eb146d083627a831106160af415d83ed07e60f144f4816d139a00a423385af041a14421e8c2bb057a0ac42ab83a392aa0c2c18a831114690c0e181830912510c1621183ba85630af415d82b107460c142a8893687470ac449382bd06060c3c2a8892e85d71c94263875c8563249c2288443057a0ac41e382eb06060fb41f481b90e4a134c3ae84c712610bae15e892d05620bac17483a303721cb21d1c30107022742175c93b124e0e8c15d82bd060a24dc158892d05d2152c49e83d307a21cd421686370c450ac649382bd130a24b449d84650e3a1d0c3a7873d073a1cc421482eb0e9e105c33982bb057a0c1449b88f911f60ac42a5842d127a187c31086f50eaa13d432b840b14d20a4425685648e870af416083e1130a0aec15e83050a9624da38ec443130a0aec15e8305126e114416081b909a624e43a1871c930b)) (q (ReplayFast.packedGroup 6 0xe3c4bd85030dba07d4239820d053e069a129c00100561b0c13380fb0e9a0fc4387875b052a0ad402f80010eb6175c0a182cf152a094c34d8411145e140c04784bd054e2b9a05cc00105660adc39183d107aa0d3202fc11900021bec000875b00be0a8435380b9056b0ef4391405f8002038c361826701aa1d6c16a872301721a9c02f874d071e25ec34286dd158217842e784ed0a0629e438780770e6602b42c0405f80020b5439180b90d4e038c36182670eb6108c07d82b3056a0fc438782cf0756297419f834103ae01fc02f82f9143226a42a483cd14750eae167836f097a1a1439984e3015a18342bd405f80fe01b402f8b068173000407080dd01f60acc15a816702e201fc1bf874d07e21c3c167812900ba1a14036892312de02e44ac437f826204a216ac0010eb6131c16a424d8336066412642d580021d6c20f80e30d861d742dc42b9950613b2000c0fb00020ae416a42eb8136028401142d587ea1d1a15cc00101f6108c1fc83ef0e2a1d4c1c7859b0a6e104c39c80b10ad60d0426d872908320ae2058c42301ea04c403f82d48007132435a400181f60fbc20d80010cfe14dc2b580030cf90016148841b05d60c2a000c0fb07de106c00086f30a6e15ac375800389b60ae2000c0fb07f20fd41f783bd00021cec384871b13f21afc13382710bce16ec374872e800303ec1fc83f5077a106c29b856b09b60ec415c80010bc229a45b4850306fd00061de80fb158209c412f81090002165c2ce8a690ca22da427885030cb1000600280030002030406180b10bf2025a15cc2ad0c0e125a141c2b3057214340198aeb0755084e2118a6e834f178420083d10506173c53485d7042615840d3869a88af04c458543a5853e0fa21bfc7190e5629e438340fb81f60e9438186fb0de614dc20d856b09b60dfc37543a5874a1d6c3a98537086a187c2e9856b09b6125c39c43a5874a1a1433f85370ad6136c20d867d06ff10a41bf43a5877a0e9422b841b0522156c15c82b7086a18ac2f482ab04fa0e6c214872e88af14dc2b58457143e136c56084350c3e174c24b86a488af15ac26d841b052210d430f86210c56174c53485e9092e16e438c84bd09921a4c155829d01460a7c54586d301ee1a2a1d2c7230e9a00ac3618537084a15ac1d28741071e166c1f08965082603d424a81d70682115a24bc2b5056e10a41ba43ed872e03c406d860287ab023c0498125053a1a6a1e8c41b083e1c8a1d2c41d07490dfe15a82b707a20dd207dc0fb07aa0fb407580e7084e0dfc24b86ef0cf61b9c381855b08360acc15c82b5056e10c41cd86250b420c5c37282cf1211125e07380eb06fe125c20d874701d61b8c4e586c90afb099c4b54497884e15f415982b50862125c31285a10afe0c5c33b89cb0ce915fe2bf89cb0da227e4367457f892e0acc15c82b70d661ac4167857f12120e6a2bfc2b3121515f621386d7092e1aec21382b9056a10c430f862b0c1217a431e851f0af90dfe21382b9056a1064218861f0c5618242f4863d0a3e0dfc37786d7092e1aec2bec6970af10dfe20c84310c3e174c1bf808f12be1a1c24b86750832125c047895f0862187c2e982b5056e024c34486b70afe1a341ba80a50afa1a82343c419056a0adc33d80930d1e1bac2bf868d06ea0294351857d89b62a8a24bc28d04ce0ae415b83e904fa09fc1cd437f85660adc20c837e87db0f5421382b505720f5c2be862314b50f5637d86870d86099c13885df0ba618241ea842b0e650f5615c82b5056e0f5c1ea80e70a3e04a42b580a509b6125a1bfc3ed069903ee07d837e8d1b0ad415b80ad085e181c1bb40fb883a0e9415982b901f60e9c03286210e4a18de34386c281f710741d2855b05720ad415b80fb0d5e1b0c14884270e0a0e6c30f862b04fa18242f4863681f71a1c21380fb0e091a1e015868481f70ae415a82b70c3e18ac304840b0bd20f5c13e827701ce03ac07d82a905821b321bfc2b9056a0adc3ad84270e0a187c2e9860907ae0f54073851f025215ac05284db06fe1ce2341c33f00a518ee1ea8b5f06e918de1eb80fb05510e9615982b9006614341d2461180ee24ca2fdc29109c615ca2aac0eb04790ef6148841f0aa90b5616a83bc8b9307ec5b9455585660adc26385550c7d15fe15a82b706ed14fe05682a10852183456782ad04ea18ec30f453386f60ffc21745118a0629a4185440382ce04a21dac351076a2b0a113c3f5006615fc33684030b76244a042c1ef044d00d60f180851349007e01a801e89670f341e489a087470e8c4334017898e005a234c9a1134e0f244d1400f801e1b6222bc00f0da9115600786c688a7003c38b444d801e14fa0e0c00f0381111600785108327003c0c941d7801e075a118c00f0d0d058e00781628317003c1184181801e062a0b3c00f096505360078166826b003c31b4133801e14ca098c00f0c2101fe00785c880a7003c22b4023801e008a00fc5fb08d2014a007c00f0dda007a00ec29f1495005e20f857a801f04c403f8701001e04cc00b801d151a1cdc214869d02361d3c13885e70b7629cc21a8a5b12261c9c1fc87510e8a05343894131826201fc37881ef0d1a0604535413180fe003c0998017003a1a74376813102690ec61488357883609862648a6c826b106c3aa82710bc2179c53485bb055a045c348407f826a) (q (ReplayFast.packedGroup 6 0xf7424a81af082613a41a98ac8872b14c4230820508f90bde29b871d0ad60a7424b83e307ca04a424a82f7069e04941ca8383072e2a5c022840308950e5e1a7829d00720e5c2db8403027a0eca1cac29d092e04941f1839507ca11c424183f2809b15ac02681288a0f273c0c34501898e13ba279c26704e10b163dc87ad058a1e9a251c26b0b9112861fa87b8893b0c143c344998f321e7c0198780892f10341f14493851229d2241c4d1099e014a204c409004511f615f845688e7106c20b87b888e3175c06d81b5053a01a423885b7165511c60da85d70146109414e8069032616dc1a08711038e1344267805305ea0e14237c3690b9a0db2236c7310869112e16682e308da11c4591422d8a8e1534116409f81ea04c42db808c8133026404f4397881a0e5c2254461958600e419744578946129c029422781b2089a0bbc1c702ee0712226c205057d06be4b281ae887703d40938131081316dc2fe43f38e3a0f8c5618b3a813f027c09843d1832e07bc1e843db8336071a004c0090a5603921eac3950a010f4614e846e869f02641a743bd8b6e0a2a162c3f305890ec602181c6802b098c3eb4009802a0024072434b81260d2a1c9c2a50c690ace15981e4869f027c011434b89960d3a153c393054d0c8e094827b82e208c20d9c28f0832024c265827b14e610141a786050bd2170c0d9427b851e188431585bf0bd206ce0d9827b07ed0b9606c810e8367024c26581b2850f138c57d426984d204f40fd8b25050e0f6c191819901b6008a14bc29705c90bf60cb829916562b540b182d480f3102403c421b853a028c2eb828b0436071a178c98b14cd0006000843a800f0004003412d800204b2172c00109390abe00085ee854b00042b7429780020bf213cc0010ae109160cc823083fb131c1a74191866a0db20c2c0770185053614b8b108197138c056858480c30adc03080cb0002072c45f802b10f2099c47b82910e9209e413888f10bbe17842f2858f0b9e29a4325863f11be23ac0a6880f09922b9c27984ef0a0e142c26d84dd09c215ac32b843b0a7229fc44b829f03ea091c12280e705e205560c28128829b0a740cb85d50146175c14580d501ba07cc1088167026e189c0e38a9b0ad5032e03082b7109a000447b88bf05220a84015887904ce0a942f2864b0bbe17143a488eb09c602b421b84ef0c1a16040e88b6308b61c3403b84830942141c157409785220a8415285e10ab6292c264818f05ca10040aa4061877a025c15b80610123106c52580030762045c264827b04ce19ac33685c10c9616ec065819109e610d40488461027611f41fc865480c30ef404b81fd0522106c1a5814d1012200421486e9159e1884315829f14d217a43f4830b04e2140c13380610fb905361a582910836065c0a683d107aa10a40f786ca87ab0a740cb828b0696106c148814d07a2175c06480d510de099c113896b04e223941fc85e50baa2324325816707aa189c2b543d191ae115c434414d94f6053444488d7053e10a4567434b8522106c53e84c70ae610a42bd84db053e15ac29c888e83fb0adc0fe87cd075620220fec2b703fa0f4421280a3089a0d2c422881b08af1ba4133896686970adc20d82a107560d2c386869f10de140c25e82670b1225ac20883f907760b3c464444d83fa0f442128291083606d458a834b108a10a4567829f104e1b840af82c086970eac56088e50696179a1e8c83f0756235a1cec26512d50d2e2dd83f5086907f6148841b098e29b42bd84db05420a7c2b58539104d025e1de88b30852025c1a687f7032e1ba430f86210b3e29a40fe885f052a0f420fec4290836156c0a688ab098e29f419b86710abe0d2c13b808f0816257c1ce88b8829b281c0cb829d16561b8414580a30bae109458a81b5043607f40b381c706820cfc09484d10d8a01ac0a643d18c2a29f425e8abf115501860da829b03f609ac2e880610a86064c19ec16702e1025e15b88b3085220cc05686e90c3e18942e98599069a06dc060802700ee138c17f839f06f60df4329833d0bea15b404b43bd856e230447684290756213c1e88433077a18ac146828f0bd221ec4088a6514f622621e8c2b7118223b41d5884f08520ffc20b841911e623841e885df0bca179c2e9864b0b7610d41fc88d3089a029405a80b306f601fc26d8493152911364fc887b0252039c1ea856b0a3e14e411e889887ab0b3c26d818b09de2a5452e84bd023216221e8c8c114ca09c444c8267139621ea1dec433159e18ac14f85e9113209c429c82670a3221ea1d5c4e30a7d0d5e14b8356869b10a453542ff8dd202b430f85c503a10be614a8a7c85ab04d42b542b7856e1eec21487b0856f0adc3dd42b3819a0aca15bc7bd08361e6c1488a6b14fa1db415a86150f520a743bd84bd01462ac215ac2a1159d0ace03580f8854f03740a141a78932069a141c44d08ad08de11a8081046d094e28d8a78834f2a7417f819d80d204a207dc19d0461017e2a0856a800300043ad805f0e8218dc20e80d9050502e6133827880bf0004342800100561b0c02f86fb01f6069c3a6825307e21c3c05c82a1053e1a9c36e8539070615ac0c58a948173000407d802b0d86069c3a683f10e1e108c02f86fb04ce1d6c18285e10b3e02e42eb8a950d36140c17241a78002108c02f86fb04ce1d6c14a855b14de) (ReplayFast.packedGroup 6 0x6cc20c8743029210a45198a7282931e3400e87b4807b2d4426d804505be0294166803d0852052453942df808a10640dd803d085229cc310862b14d217a40468108807b202c3f3829f002d00de022841905ea00f40498037116e132c16f82ac807b1e5c214803c85eb10643fd87f3098e2902171c96705590b7e553862085af221444082e310a50b3607b84ac85930a4453e42c782b6061a15ac9df0f3d09a645b82f910b9090627183568033006408b4037883200da11dc7630bb61e420a4c61f0ba6052211cc28f05222012119c29d04d107f620f81fc812b009c04a422384461c420dec299092506061f38724829f0fac2284123808a0182042c197010904861f783a8823f06f40c0408d898e16e201ec0450079022616482c7052d015e5608872807b015c3ca4037847218cc26684050465007e01b801f007a210c11d883b085210cc31585e9041a209435e883d044e128c40c403d806e007c1508045007a1ffc48d88d8807b10a401e841b05220ad201ec429054220141478031159e177c29b8b5107fe1b7c2e984db071e17fc1ba4037808a007c01e80370f92211c55c8778806f106421484330c3e18ac2e985e9006e010411c808c80831f44415828f16b900f6022801f011200f408f843507ea01043d78ab9100d047e531862a807b202c01885e516a2192c26d803c81131064214808908660a44147861f0c56174c2f48037021329943f6408d841a1f0a044c41908520ad2018c2a107ed007e00f804500621e5a02bc79f04721d9200fc0450852239c26b84330c3e174c1c181f1003e00dc50488af09921fc2020c6bd003d00de4d981bb09b600da01ec4cb09dd00ee1478ae8806f02940a44031916e00c4417401f808a007c1e38537010207c41c189e3141e122409389990482015c21c865b14fe1632018c8a70c821fca017c553029d007e0188383008a07c429b808102522d4426b8041007a007c0908089023e00dc0438119082612ac16b838f07ba0ca42f682cc803f01140f88383007a0c041e38a05003e0f841c7894d13fe278c17e8a0f1412122c2fa85f70c2615d4017852513fa13d417b8a0c803f1c74224830106360bd41ee84e9096e259425c808d023a048c1458131040a00ec103804b12fa27f41d0801e807b00f43e74041870607c4187403d82420224209838f07ba0cc419584a7008100c61908383008a07c429b812916a200c42d68911006e00ec01e804b07c210341c781250dbe0a6c26b8487129a25f450489fd0a7a0d2410787e5100a13543f840318a6e01140f88383061e1f3c08c81210112047c04382d7040e2b7c50282df114227f42c8810912fa00c4507432182522d4418ac0f508b10c3e26b8743141107064d9854503810b5e16b8412860f13f41de42fd93c6194c4ff41e3837603dc0e0c1e304b502f621a86670179006e2db81c0801b006c00680b706fd0bde01e847485e3120c0e342c58336008c1a182c485c710a417c42d78aee0a2a162c023069e023211dc41b0832210a10fc315061e249210ec3f501b210bc10885830c5508662d78174835f0a7c150877483470e3c1f0806d161505de214833706ed02762a289b307ca136c173837c809b102404e8022808b05dc022804c829310a41cf404d8a6e0bdc0264101838a070c02185b6808b14dc2b580f501e20a740a4804506a606bc10f849515860c64533821d04321562022c10108e615ac07a809901e219a41c2891108b224cc21a895b1492049c08e8b130c42027c2378a6901be011424c82c5147a16e418383490f41052608084730a6e15ac07a80f7013203c4073829d0bae0c841c1840d081e049c1f0809f08b2125417881a30116299c0a48289038e12c44e9845308ae0bf416b825f066601c408883df0bc6188c138843108521e5a0d1c4950a6e0a74171823b0632068a178c5370ad60c8420683e1092a03c42078099053a049c04f810108e612844a782f114ce052414481c7097a12c44e985b905fa19bc12f8a1085e314dc2b58321081a0f8424a80f508b203c4207809901ee0a74093809f05c612ac11d42e3888210fc1028ada84770a7417883950ab1040608081778b3614dc1c783e100da108c20985d5053a0b8c17a832101ba01fc2db834f06820d0c0eb8491077605dc11d4321853a026409242e3871e0f8403684590ad5042641188ff14c101be0378186820314dc14e856b0e3a0404026809901ee03d422c853107c22c4c2068127013e049409383850ad60a7448880df0086081415f828b032e02042748217030e097c02283690dbe02ec4508303104609c42f385bb055a233446382bd10c9013602683e4820314dc38e856b053a0bdc04c80f7035e0d4c08085d7024a103c093809f02120b8c16b831905e2156419083958a3a13ec27c84488643022c2298a7685e3125414e82f107a2112422684e885e31254045845305e1042608481a386422a5a084c07d0665040629b856b05ee0d4c24a81af01ea1c7414e8109072a068c56180450202156410c8a66872b14dc38e821f89560ccc01c85b701ca087c145821d0ab1042617b81af01320c0429b871d034a0d1c21d82d3024e00e402183330aae02ec02589dd14360424492435381ee026438e829d07c22c4c2068125024e027c06f8394835f03dc04c85370e3a15ac14e8383084a175c21d81b5072a))))) (q (q (q (ReplayFast.packedGroup 6 0x212a134c3ab04d2048c11983ef12d60994449426985420eac14d82690c3e18ac2e285e907ee299413887ed04be2c9429c859309b605d2134ca5b086a01841fa8adf11d109561328427053e0a4420d82f6801f2d4429b84e70346003a122cb27087a2a4a076c0ed158a0b64341423b843e24ca115c54b0ad5087e10f808c844711fc27a822308b905960b288a284471874292420987920f4c08741e5814a08c409441cf87d600f20d9c0bd00a5017e224805e835303b41b682db0682008a0cac267150a0c1201dc28f007505d60c6825502e903e619c84df0982065425740d38856193201dc63913aa00ea05ec15b04da04cc2b3408d947e294c188893480b70a7427c403181a6008a009c057006200dc00f806107de016c009839d115d004e00f8061006e00c402b805b083603f4310862b14d217a410680f9006e00c402b801f00c20fbc02d80eb083603f43108a690c460f7c31585e9041a1e54046826f053604f405e812900261ae45b580230c5201ac0c384ab070e184444e40bd8f2a04f40d2841b01fa188c1ef862100ca0fbc05280bd01aa038c08688a900ee0e0c1c583a713ba012a05ec13d04de106c07e862114d201941f781b90a06146c57288a9097a082453b808f01790236137811112ae01c444e84ab01f204f4528818703de020202dc3ef084e223443f841b03520a44310862b14d217a42dc830b078612f4281882504de0bf40f782b080af007c03083ef084e00c401b805710aa21b442d841b0522016a02bc06107de0234075826300ae11942f3811f8b76296a02bc06107de109c45788e700ae1e5414a80fd0846187c31086230c1229a41ef85630222255c087850300e2227406a84ab077e0e241eb82e702130e0c198408d811a21fa02dc2df0749015e45588af10b6053c4544031803e015c03089cb006e1b7c07e86210c5629a42f4805b046600c42dc84c90211016e02b89cb0dbe007c03080fd0c4229a401b88af046603e202bc037003e01841f78a5b0c4218ac53485e900b6047c02b8159883616e208fc11f04e2099c042853c823f15f440c8ac110d9016e52d862114d214e42b584db046a216c47388af0f2a0a5407c85630a16229c02d80851059016e312864b0c3e174c21380ad05fe13c439a837d00b60562018c539046614640184109958214e428c87c681f3045c3f840af85da0bbc14b408d85be25aa039c3ef0af9015e2be886c80632014018884280830a6413581fb0ba201cc11582bf1662088c0998244806f106400f81cf003e00dc02b806107de109c020811f011a04241478b5d036608ea046c41901fa189432583ef0a7215ac26d896b0a3213bc133853c8083106407e862114d20234057804100620422057c41901fa188453483ef046a14e42b584db015e03e417240af883203f4312864b0c3e174c2e284270062202c1cf8437066e02ba046c4190119015e20c801f00ae073e2f381cd8b7603f40304057803e00dc030842700ae0b2404284f3053a13e40cb8a6510b2281c1e881ef02ce03320bbc2310805015e1f7842700ae047c4b58a6504ce20ac119881e823f109c164405785420c1416480570466299408f84e31125015e15080570756127208fc8930a7e1e4207ec4270e5902be057837505d20a84567827509de073c22d815881f3132c03140cd856604a2028c2a1060900de20c801f00a20334030842707de10bc310859f14d2106401b833709ae0e0c1a582bb0ff503360288123084e0fbc20c842f0c3e174c304801f07060a7418d80fd032e13e40f780f9019a281c339826f148e2a1c254811e81f30fbc4878176819b136c14e84f9032e048c213801f04d20e7c0528129019a03e403581ef03c905de1f78427083215ac2238a570a3e069c2a58547121a29240e68277066e0dcc1cd897102ee0c8213bc88109d603ac5a983d9116107361f782d704a203ac4d740fd88320fbc213842f0c4229a42cf808101fa20bc41b833714fa07f428b855b04ee023c40b839b12be0e2c41840fd883210bc312864b0c3e174c15a84db088e28944f781cd0e7a25c407e8321824e26ba18dc41902460fbc213842f0c3e174c312864b0a7215ac26d82b5010a20dc2638062856b0f1428088b682ef039c1e78129014a05da028c051003e0ad415b42f981aa038406e810f01ce100a15ac419084e0fbc218862114d20ad2062c14702c50226075803c80a3106400f831b05f201843c4842707de10c430f86210c4618ac0328a6907be1e7c263863f0abe09cc13b85030372156c30480eb07de109c33c841901aa038c086879907161ab43078505074e102c06280510a460ce419d80888637007c15b83ef0f3e131c03184db0b250be600f82b7084e1e0417c879e861f0fbc4b542f787de0fa2172c08d0fa103ee07d8b24848b09142bc408587a2115404242399416126c07241c381b204820a4c1c503860a240cc813f0462096201bc8b70c661fca00fc037029201145a885370472136c00f82fd04ca0a7c0f385e70b760b941ff86df05ee0e3c2ff42fd8f161f94048888c85ef08e415485df0bce174c2dd82e507f6106c1ba88d885cb10cc21482e485eb09941fa896a803f0b3400f42df84ce0b7a0a4c037008a0522172c8d914961ffa16fc26510a9052645787f1069a229a01ec26305c900de00f8b5109b6011401b803d059a) (ReplayFast.packedGroup 6 0x188c25e8a6907be16242b1833f0a0606a416c8351026a15ac274848d092a156412f83ef14b2082452440af884e22dc41b83ef015a138c21a846d03fe187c31280770c9e174c2cc88a501370b3c0c54089884e1e7c3bb879708360a5427182ad0c2a187c31084bd0ba629a42c48563066a140c1ba81a905d206f2032c061059624fc21384310c460f7c312864b0c3e174c31081cb040e004c03280e5016a08940a2838b0dfe1fec0e180d90a12143c04d83350682022421385390b2604f4216817709b607cc073802509de0dec1ba8345098602a405740e5853a175c05181970b62039402181c7097a134426784ef026a2bc2032c013084a05bc05a814501b201920b7c4270026109449f84310c4a192c2cc861f0ba6081c2eb80a301aa019414a81450c2a22c441884bd015a062c271837b02de0642032c93f084e10c4312864b0b321884032861f0ba622f445b883707160e9c161818a8137109c009893f0862188c1ef86250c9616643108065117a03641d382c3013602260448884813710942c984db09de12f41b780a10135072e3cf81450f31026e047809b03ca02fa0dec2cf0f25043604780a10136045c05f4005922e043452e8a9f01aa140c00241b78ec208d43c34177840205da0c5c4e3036e062c277808f066a12f459d8412835f01dc1fc81e8835329742c441938a3e091a03cc079080d03f645b888501fa1fea0c5c4290415062621081a8827b09b409e40bd888202f20c0c0191039015e068805682f7105c10e416f86b60ed204fc0f1013d05b6535887682bb0ae4231414582da060209ec5391699040e1428124816b22f405a87f4819b033445240e3928a083c4ae40cf8a8e062c2b540bb8eca02ec3cf40cd869a227a05dc34d0f2d02d61a688b0804f131c31840118026009c28d820700320a6c07181b5016a09bc0b78011045e0a240bc817b027a12ea05ac2070032009c13781b515be146c2a18b3302ce0332041c3850c01009e01380128023150c19e8010804f081c00c80270582049c0da8322804f081c00c80cf006e018414d826f016a04a402081af028a0e140b88427084a072c1f78a2512e224344878a49126610d4081861f131204640c980bb08de256c0ae8473066a009c04189ef08160e341c8414584de12ac09e856b065e0b441ae819f026904f60ec81db1656061c0a28162819f081c00c80cf016b06d414d80b3016a064c0de86f5045a07842b540cf840e006401b806107de062401b812900820a6c066828b0a52109425581cd0c5227c409e80cf024a0d6419441cd895609bc1b88aa903be0b520dec1b50d3906be0bc817d0cc104f621289f10c5204940678354819b0a240fd80cc82430a24159410d871e1084209833f0399010603681b8806f0fb40da816702e20dfa00cc0190082205c0868037105904360d7806107de10d431183df0c3e182403083ef084e20dc53587c50bae028c58a823301aa20c4410812101d6140c087825f089e04f408681bc835f01145a881af0f8a144c26d8837127e09820d0c03710b5015e27f8204803308ac00c80410f02015c21280a30bae011403083ef084e218c20d885d09c606840318335097a0db41b78589076908d61a687828457006402087d51606218c20d8a6b0992109c536885f09b62d42114c2e9062d06e60d3861b0ad506be5a88537037106861058607088503f615180fc822f02941bf40fd831e10a40568afb05f6172c1ff85bb08850066020826f003203f40d08233022e0204214893f078e0b2c21886250b3204f414d82290f32004c2718063035e028c2eb84bd037908a60f481b700e2023c0c3822b042e273c1ed84e8834303f400c81f107de08a411a822903e20a6c0d0825502c22c942c58592846b0fbc11a8081034108a63cf82410ec90686056826f08da01c41b88189870a281207ec26f00c2048c114801f09462d441f6853703e206d42128081048a08dc07a812702620bac2fe81a1068213a41b6836f042e0e141928188803309bc45b80130836006421380fd044a187c3118117027a028c2eb860907be22c406a81af037a094c086c3ef046a0204075860f021a147c03885070ad50066030812315be006212ac789110a032c3f14253910208cc112422980c2048c25187e30f1222040658884844b22dc53587f2803322dc3f98019116107fe2dd85b30a6507a60568731088500661fa8018839b0b6c16c82828373245c12981a308b22c4a069c2250a76034a0d7c13d053208a422780d50a06048208bc51b01c606e2020c269083607a40ff8773022e1d7c091825501fa1dd431085110081045e20d8a4b022e06bc33684a3039907fe20d82a11582292c2f385bb01fa0ab4091876883d309a4148801304ea09dc091842704aa0fbc52d861512d6188431284bd04be29a4325830b0a0607fc40a853903d2164a0ffc041027a113c1af81ff043509de13a826901221f0414d829700c2095413b87c2852f128c56f87c305ea1f2a13ac26901220eac1508ac115a6179c09185bb086a0fd43ec806115be201a134c2690f0e207c1d5887284d3004c134877f04ea048c11983ef0f22099453280eb0bc6175c1ef864684eb0a8432f82ab0bce16ec13a8a5b00c109d656f8473055a1ed2134c269053609d44b58265105609de592817f0b2612e40b084e884eb0fbc1fa806115be)) (q (ReplayFast.packedGroup 6 0x12f427384e502b609b409e81b3050a050407e815708aa07740c1415782b6069425e820904da04f429c88fd04022a3c216816301e60c8c00982eb028e0b7400c8664820b177c2c785e7053e07d4123852d0912055c2da82af04f213dc06b83988197135c1048a28817f099413381da811305140bd819f002a072a041c267057a145c0d740578112099c0b8403f844a065a002c02b028900060f2802b028a069406580b10002029400281bb00c204a407980ef03ca05ec02b8593029e0c8c17584e709ca067c07082db03ae2a5404140058002029409480cb016207940158145034a072c0bd8057002a067c067800f008200fc002807702e2024e25582cf065d001600080a5025207940d28057005605140e5817b002a067c06580b1019e003c01f80410992098c0738093088e136c277864907be042c08880d5152a0012049c91d123e0e14255835c807f1ae42d689f11529006613680188003079405e8001007e05c425580bf012605dc0608071005605140bd858509b615ac2c98b51034e072c1978015059e067a000c22b09b602f42b5851f09ba13842cb8a690b2a163c2e980cb03ca00ac0a28293030a05ec2c98b51099215940e580610ac20ffc1fd826301d600041bb824914fe0412115c0bd0b0a05ea065c1e5017a032c0bd42298966288a113c28104e6168c0e9414d826a05340ac422583d6077c00a8180809f013c1084223816a131c0f041fd83fa0b8428b400d8bc2178c53483df021e03542eb81e1161202d2004c1bb001a002210fc20909ae28220b2c2910b0d00160028164843b00141d1420b800a1772104c005075d081e0028b2c840b00143ab4203800a1a020ffc0050f1d07b6002877c83d7001442841e9800a238a0f2c0050f39078e002871e83c300143d541df800a20a20edc00510ad0766002888a839b001444341cb800a220a0e1c005113506f600288ce836f00143db41af800a236a0d0c0051129067e00288ba832f00144244191800a23d20c5c005117d061600286f682f700144614177800a22b20b8c005114505be00287de82db0014435415d800a1e120acc00510e905160028860826b001443e4123800a1dba08fc0050fd503f6002881281ef001440140e5800a1fe2069c005101903360028890817b001445a40bb800a1eca05ac0050f7d02ce00288408163001441a40af800a21c204ec00511a9026e00288ca81230014462408d800a1e92044c00510cd01ce002883880cb00143fe4033800a1f7c40980331019018e00288ef0b7a21c202bc0050ff207b446140458476087c189808c804700143c280230f7d00f6146815c80570014015402380661eda00cc15b0956061c0f5807d046216940114013816605c2008c26d08aa09ec3214005802200f400c8005008a2c0c009805700c214dc5a881b7001e018c20d80910fb21f6c21483f5159e25ac14f825f03c61f4a031c01916a214dc01e800500c6026a007cb5109ca245c1a0800e80c7097c13281e310b1015e0228005007a004c00c842514b618ac2f48b0316ba1884534861f084e0f1c155827d04fe015c20d815914d612f43e987d9033e022409e80bd0fb608040694057807a00140228b03002600642128a5b0c5617a4155827f04fa109c5ae861f078e1f844398859011204f40b682010406105c06940458032048c009805701ca047c327403d800a218c00c803d10ba0d343ea86e90c4a192c02b80e4807b00140d04019800a006200fc53716a2245c19f89db16250016039801f007a01140098267044e001413885e70b761ba40488806808b00f4039801f0026099c022800580ca01841c7891706820012022c41b0006018a01ec01f007a004c133809b061e011204dc30f00c214dc5a884db0136004c212896b04e20fd41fc85df0bca234447485d30b32192c21482e3021a13bc1ff84bd06f60dd405282e7025205c458985c70261026e4b583f510960eac4744089819e14e42c983b909b6058c16c80cd097a11ac27786510bd21a5c2ac403d803e004c13382710bce16ec01e8a5b008b018429b8917008a2d4201ec03d003d015e067805680e7048c032c073003d018e113876a807b11cc3da826705c5007e032853716a2007c01e8917008b166c1a08b1301620c5201ec065008a02ec00f893f016a02241138b5109b614dc1e388b70ff603641fa8429055a0a4c03186210c4a188c2e785990c960f7c166810d09e222140fa8263007a05ec3b3821501ce06ac111868b12a5022602280b50176089c05a893f16a2136c45b883707ea10a415680ad01fa187c07b85d3013901960328061084e081c0098089019e026c02b8225015e0a5453586e90c2a189425e85a1019a0b0c16782290fdd033606781a902320dac54a8411070a0d9a057c061084e081c03280130112033c04d8057044a1fec1f784350c4a168405782c3059e08a406640af80ca01840098089019e026c1f784350c4a1664057862307be192c0d484bd09de136c2c9888506ca098c17c40af811e061445281191529015e2eb805b0baa03740b3832300ae2b24125854e81370224030842700261e7c05d82950c2a12f4564408980c2109c00980650846022411280bb015e29ac20d86e90f8a06bc30f86250fde174c2cc864b0135022603084270026019421185d70146035404480af08360a5421986150c42) (q (ReplayFast.packedGroup 6 0x8a201ac30105e500961f8803c803f0c2400f4023851a0652004c24f0241001600280090a6e0e3c1f081a3001a2d4435e871d09b6116405f80230aa629e413885e50c9613bc25e82090bd6108c109811b049a2b840804023801a002400286bd017e14dc1c783e103462d4422c8495004604fc0a181d70aa20e0c25b8a27130628ac51283ad08fe072450d4023871e0f8424a81a30046075c1db896480472d8422c4009800a001c5a884db001a14dc0048129037603d407880bf04e2177c2f085e50bc617142e98a690b32192c1ef806309e213bc24f845b008e00d42a98023004a00fc05681d10096160418685f2804b12f40128049053a2ac2024c4bd041200cc385814d0356038a012c38507061094009812502620a1403e82d307aa0314024402389b6001c05f82710bca192c2f08a6900c613c4277845b097a127c2ef85d301ce04745058ac3004a00e4011838507060cbc1b782e7092a0cfc02584e9015a02ac0548ac90066053426484c3040a04140e1403581e206ec00380350236282c56180390086052c0d68385065e156403784fb1671011e0868099041100d603180e7000e00d414e820900660d1c0a684c9032203643b38961128602540854035800e06ec092840f084a0e0c104896d013e02b41e8803e80132d44002800d0a6e049c023805104be02fc1e081c104b2002401a810280a3049c052800516a2136c006853704e2177c2f085d314d2018c1f282e700970df42028378808f14dc24b4027817e099c0428141160615cc0b64005801a001404481830192000400485d701c900160028537071e009c5a880c9092a259427440458702032a010c02107960f244cf4037932e00841e68a02805301dc01e4027871e2c4c2094023808a0ccc01e401f931e2c3c08a400f865a0c0c01e400d8056001e0f2800d000e0a6c4e581b7164a0b040bf80b500d6107400780df01b616dc07d81230d2a07b200ec2a10af5003e003800d04d614e414d8b2503f6174423b851501d215aa006c1e5003a0adc00686170bd2003c05a401d816a001c56f81b7083a0794148808b03fe06141328b5109b602ec00e8123003e07b42fd8ae90b0e07842ef84bd036a086c2e2818d0332045c0e9401f96a202d40f28291000e00dc025400d83fe001c0c280b503ca00341488265036e0aa42ef85e10ba629a400f8b090b7207841ff83fb07fa27e401e8057017500361f580b5083a07fc0f2801d024607fc0f28265016a0a440758185001a0aa200fc0b5000e13241118b150245003e10681fe800f001c00785e114d2008a007c1e502ba099c146800f15d207b2007c00f03ca0574133828d03ce02140ff4007801e07940ae80b5004e07b402885e114d2001c2eb801e800f07940ae800f004e07b402885e307be178453485cf0bbe02d4003801f8a2e0782003c1ed016a007c15b80290a5e14e40034029803e0adc14e811901aa07b405a85d5084607940ae8267051a15ac29a8449000e00a40f98289042a08442818137037e071c4ec89cf0f4609b42d68186805315ac15f828b0b5e057c12e400781aa163c0f282a10ab60a740d2815d04ce0a3410181ff01fe07d427680eb0516084428582430216063409c815300520c7400385a8804f003c14e80b50baa108c0f2815d051a13e406780bb008e15ac01380dd02ce012c191836108f62b22025c4db016a15cc0f04027853a175c09281e1011e009a023c0cf053a13e4211852f0a720d8407f89730825003e05a8047024607940ae82670096140c28681b709e6000c2ef83ff07f60ff420f85d30c120784009800f01760adc02b803d09562a5416782a701c2046403f81a9080601ec036835c80af0fc4174863a809713240f2815d04ce19145734047824607b40f2815d04ce025c05a403d82e2023402581cd053e027400b8091043a00ac05c81bd051a2d742f183df0bca192c02b806500e6003c03080eb0aaa14b428f856b008e136c01e810b0a4e13c2032c08d0096073414f809d002e024410e802b051a2d742f2864b0bc2173c2ad81f500ae025c032829d0bae028c06a809b042202b4271807909de04dc0c6860a8097069c046802b00ae087413885df0bc217942e98a690c96027428b8539012202840ea804a814302740468539043a00ac02b82710bc229a428b8091014602840328097002201ca025c08d01360e142c986bd09b60184277842b097a03b42c484e7066a062c0394047811a0874015805704e217845348517012216fc06a85d700ca13245738503041e0e140d8804b011e011c30041a7843a06f405c809c831711e404d40e98972086206bc0e903ee035c1c68344830b0a7c0f2406980d2186a013c41f004e0b8458440bd817a02b40584139842204e4085413f871e14dc2cd855907c20d9418c85f081a3129409f81868193000407281e502f6001414e805b005605140c280c901a2175c092841302ee023c19a81fc830b000407283d108060004072817b03ca016c015814507a20a5409382510ad6061407a80f303de04820c2c4db02f601342b98176806301ec03e807f046200c2002c1e5000a1094015818382ee05ec0a28295030500160f2818b000a05ec0a78423033d060e0bd853715e215ca0b1c16f0c6605b20abc16f099204d20a0c141005604d20a0c17b04ce09c42f2864b0b26136c278849f09de) (ReplayFast.packedGroup 5 0x2acc20a40158006001435c802b018e2bfc50589f101ce01240308013005200ec2d383df0b32178c13880c9017a0302009c4ab01260422008c0030385003e07e816f002a034a006c00303b1002e0ef80038006002c064800d010a001c4e580cf0a72164c13687a309b6009c022400d8016164c2b484e709ca04f40d9828504020042005c0030d7a010402f800b025203cc07785390b2609b429a80e9001e0a742ea834f058a013402984d30706085c02381c702f20032007c5930a7214d402f826d01d2002c0f88245001e0e0c10f400f825203bc07980030d7a010417581890bfa0e1401880928017003c14e8127001602dc02f85390b2609b412d85350c5a019c32e81690035003e00186bd008201840f88539024e0082006c3310442003a001c007001a000c064808502b613641368539000a164c09e84450282018426d8285040215cc0088209035e15740b6401184da190c07984a9084a004400982eb028e049400c862f058d000e001829d001a0014030859304da14e426d801d003e099c0ac813503022b0420e82910ae60a842ef857b02da1714019401f801a0014030801d0b26136c29c826d00060a7413885df0bc21714534801f02b204d40c08b09083a0a840b6857b006705d42eb80a3097a0ec411c401f801a0014030801d04e2178c1ef85df0b8a164c26d853904da000c00f819103d60fac06c810f01ce054200fc5e114d2177c2e2826d053a2c240a781af032e175c05182a1047205d4021803900ae2b1c178401d833e05140a7817a800700340f8800104da00741338271120e24142f08a690066007c0f9805903d6000c0cb4059854216aa00fc00d0002001c00e826704e21784534803303e209b42f2864b0b26136c29c825904ae01644a589f5024e052c277816b0356007a00ec159026a055c0c0841d0039016604388f880030004072405784da05840684037806e1534010403793e6015c4ca4021804200da02bc3cb13ed0156146829502f5000e20e8002807700940148110805b132414f8a5f0bca192c242828f0bc229a42b085bf02ca10041ff85df0ab600ec04b818f0d5600b42ec846703f204ec2d482a509be12d2020c041033a06e2028c3930829012605f81cb04c60512023c1c5033609b40998148806b00340ed401f847e2704193831f137a007c4dc810712f200d41e483cb008e272457b898c806b270411f832713860c944dd831f137a120456c823f064e270c18f89bd090218d4571803500b201544c6812712c5011e4e083c7079627c44c6401f847e0c9c4e1832513760c7c4de8173136a270422f801f0c3100f6234803d14420f4c516403d8796)))) (q (q (ReplayFast.packedGroup 4 0x1403085e307be00ec2f2864b0bbe03e40e182050aaa147c29085230ad6136c27784f1098a014200bc02b002a09c42f08a690026005c2eb816d161204d200bc02b002e09c40018035053e177c2e2816f0302006405680ae80330a1c0574017800a0184001803501d600ac13885e114d2002400b802b000a01841388003006a03ac004816f0bc60f7c01d85e114d2004c0a680cf1529005e0b181348013004c00285d703de016c1c18999024e002200ac0030091004e06a802b000a018400180490026051401a8271053e03ac2f183df0032042c0878071041604d400b8041012605b2009c0030026072c00a81a10172070a00ac00500c2005409480130006072c06a802b009209c42f183df0032006c038801d0bca192c2f085cf0bbe174c2e2828d014a0be4066820703be138c1438437009613bc11381d10902116c027401d80060fac0d080dd01c2059c0e182070082005c049800c803700ac0018049039600540aa4019805200940894013802a04a4052802b0006012406a800500c203ac00c80130052248401d40138236000c000804900c2022406e80e1008200dc009805d02fa0c1c01e401983ea03ac0948271053e08f42f085e50bc6147c29185cf0c960f7c2b5803b0216136c034807500420d8c27881a5051a008c10884670256) (ReplayFast.packedGroup 3 0xac00a82710bc60f7c00d803b001a005c2f080130006020400585d7003207c4255803f005e2a5200cc1f50006081c040828d0bae07c4255802f152a003c04b818f025e0642005c00b0022025c00c401b801a005c01580150026001403080eb0016004404b80030033175c08f400d8056005413885e114d20014030801901d600345848010803300ac00a82710bc20014030801701ae29a40098019001a078c059829f0aaa14b428f85210ad607a426d8083005a108c07b829d024a023c13885e50c96166427784f1091e030c25f845b014e01d40964019800600ac00a82710bc229a4584801703d609c42f08a691612)) (q (ReplayFast.packedGroup 2 0x29a432583df002e002c001800d001e033c00c8a950012004428b81d8803309c42f183df005200ec35485808013033c13885e307be17943258013000a018407585550076002428f8a9504122be2006c0b9001a0042007c003005600140308191034203ac2aa80090a3e2bf4007400d81d6073a005c00500c2) (q (ReplayFast.packedGroup 1 0x72c075802b019202c415181450002004c02a817b0016175c0bb400b8a2e15cc33184db0b1e064c2b54009802600ac0028061002a09c42f085e50bc6) (ReplayFast.packedGroup 0 0xe001403080090006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18656 : (runProg 6 (evenMask 217) (s18656,get4 s18656 0) p18656).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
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
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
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
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4673 := (m.poolC true [42, 47] [16] 0 0 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6185 := (m.poolC false [9, 23] [12] 0 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [12] 0 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6601 := (m.poolC false [39, 43] [12] 0 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h24 h40 h56 h64 h72 h76 h80 h84 h96 h103 h108 h124 h127 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u60 := (R u124 Z3052 124)
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have u126 := (R u128 (R u127 (R u124 Z3291 124) 127) 128)
  have u112 := (R u128 (R u127 (R u124 Z3296 124) 127) 128)
  have u79 := (R (R (R u80 (R (R Z828 u72 72) u76 76) 80) u96 96) u112 112)
  have u78 := (R (R (R u80 (R (R Z829 u72 72) u76 76) 80) u96 96) u112 112)
  have u95 := (R u127 (R u93 (R u79 Z1595 79) 93) 127)
  have u111 := (R u127 (R u109 (R u79 Z2424 79) 109) 127)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have u14 := (R u78 Z671 78)
  have u15 := (R u79 Z724 79)
  have good : Claims4 f s18656 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z5475,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u93 Z1292 93),(R (R Z7653 u24 24) u108 108),(R u93 Z1292 93),(R u93 Z1292 93)⟩,(R u45 Z2301 45),Z3675⟩,⟨⟨Z194,(R (R Z5655 u96 96) u103 103),Z194,Z194⟩,(R u29 Z1477 29),(R u49 Z2578 49),(R (R Z4029 u72 72) u112 112)⟩,⟨⟨(R u12 Z575 12),(R Z6353 u24 24),(R u12 Z575 12),(R u12 Z575 12)⟩,Z1818,(R Z2942 u125 125),(R (R Z4546 u96 96) u126 126)⟩,⟨⟨(R u84 Z1036 84),(R Z7235 u24 24),(R u84 Z1036 84),(R u84 Z1036 84)⟩,(R (R (R Z2077 u103 103) u112 112) u120 120),Z3337,(R (R Z4827 u72 72) u96 96)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5521 u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1349,(R Z7698 u108 108),Z1349,Z1349⟩,(R u109 Z2360 109),Z3759⟩,⟨⟨(R u78 Z291 78),(R Z5710 u96 96),(R u78 Z291 78),(R u78 Z291 78)⟩,(R u29 Z1555 29),(R (R Z2652 u20 20) u60 60),Z4371⟩,⟨⟨(R u80 (R u78 Z712 78) 80),Z6837,(R u80 (R u78 Z712 78) 80),(R u80 (R u78 Z712 78) 80)⟩,Z1854,Z3015,(R Z4602 u112 112)⟩,⟨⟨(R u93 Z1088 93),Z7344,(R u93 Z1088 93),(R u93 Z1088 93)⟩,Z2151,Z3408,(R Z4859 u72 72)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5554 u112 112),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1380,(R Z7748 u108 108),Z1380,Z1380⟩,(R u113 Z2508 113),Z3806⟩,⟨⟨(R (R (R Z378 u16 16) u24 24) u40 40),(R (R Z5741 u96 96) u126 126),(R (R (R Z378 u16 16) u24 24) u40 40),(R (R (R Z378 u16 16) u24 24) u40 40)⟩,(R u113 (R u65 Z1705 65) 113),(R u56 Z2737 56),(R Z4450 u112 112)⟩,⟨⟨(R u84 Z922 84),(R Z6905 u24 24),(R u84 Z922 84),(R u84 Z922 84)⟩,(R u109 Z1906 109),(R u127 Z3038 127),(R Z4655 u112 112)⟩,⟨⟨Z1143,(R (R Z7505 u24 24) u108 108),Z1143,Z1143⟩,(R Z2186 u108 108),Z3531,Z5418⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5603 u96 96) u112 112),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1414,Z7844,Z1414,Z1414⟩,(R u49 Z2526 49),Z3868⟩,⟨⟨(R u78 Z503 78),(R Z5805 u126 126),(R u78 Z503 78),(R u78 Z503 78)⟩,Z1761,(R u56 Z2793 56),(R Z4506 u126 126)⟩,⟨⟨(R u84 Z971 84),Z7042,(R u84 Z971 84),(R u84 Z971 84)⟩,Z1966,(R Z3180 u64 64),(R Z4800 u72 72)⟩,⟨⟨Z1190,(R Z7567 u24 24),Z1190,Z1190⟩,(R (R Z2236 u108 108) u111 111),Z3615,(R Z5441 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5482 u103 103),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1316,(R (R Z7662 u24 24) u40 40),Z1316,Z1316⟩,(R u45 Z2310 45),Z3684⟩,⟨⟨(R u65 Z227 65),Z5674,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u93 Z1493 93),(R u49 Z2590 49),Z4319⟩,⟨⟨(R u12 Z585 12),(R Z6541 u108 108),(R u12 Z585 12),(R u12 Z585 12)⟩,Z1826,Z2956,Z4567⟩,⟨⟨(R u84 Z1040 84),(R (R Z7265 u40 40) u108 108),(R u84 Z1040 84),(R u84 Z1040 84)⟩,Z2083,Z3352,(R (R Z4838 u72 72) u96 96)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5527 u112 112),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1354,(R Z7707 u40 40),Z1354,Z1354⟩,(R u45 Z2384 45),Z3763⟩,⟨⟨Z304,(R Z5718 u96 96),Z304,Z304⟩,(R (R Z1629 u16 16) u64 64),(R u124 (R u84 Z2669 84) 124),(R Z4404 u112 112)⟩,⟨⟨(R (R (R u79 (R Z776 u77 77) 79) u95 95) u111 111),Z6842,(R (R (R u79 (R Z776 u77 77) 79) u95 95) u111 111),(R (R (R u79 (R Z776 u77 77) 79) u95 95) u111 111)⟩,(R Z1865 u108 108),(R (R Z3022 u60 60) u63 63),(R Z4615 u126 126)⟩,⟨⟨Z1105,Z7353,Z1105,Z1105⟩,Z2159,Z3488,(R Z4870 u72 72)⟩⟩,⟨⟨⟨Z87,(R Z5567 u112 112),Z87,Z87⟩,⟨Z1384,(R (R Z7769 u40 40) u108 108),Z1384,Z1384⟩,(R u113 Z2512 113),Z3828⟩,⟨⟨(R u65 Z440 65),(R Z5762 u103 103),(R u65 Z440 65),(R u65 Z440 65)⟩,Z1730,(R u56 Z2749 56),(R Z4463 u126 126)⟩,⟨⟨Z926,(R Z6951 u40 40),Z926,Z926⟩,Z1943,(R u124 Z3082 124),(R Z4673 u112 112)⟩,⟨⟨Z1147,(R Z7510 u24 24),Z1147,Z1147⟩,Z2197,Z3540,(R Z5423 u103 103)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5619,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u84 Z1441 84),(R u49 Z2532 49),Z3876⟩,⟨⟨(R u12 Z516 12),(R (R Z5821 u103 103) u126 126),(R u12 Z516 12),(R u12 Z516 12)⟩,Z1770,(R (R Z2836 u103 103) u120 120),(R (R Z4522 u96 96) u103 103)⟩,⟨⟨(R u84 Z1016 84),(R (R Z7110 u24 24) u40 40),(R u84 Z1016 84),(R u84 Z1016 84)⟩,Z1972,(R u128 (R u127 Z3242 127) 128),(R (R Z4805 u72 72) u103 103)⟩,⟨⟨(R Z1198 u95 95),Z7588,(R Z1198 u95 95),(R Z1198 u95 95)⟩,Z2244,Z3619,Z5448⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5497 u126 126),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1328,(R (R Z7668 u24 24) u108 108),Z1328,Z1328⟩,(R u109 Z2322 109),Z3710⟩,⟨⟨Z259,(R (R Z5682 u103 103) u112 112),Z259,Z259⟩,(R u29 Z1504 29),(R u113 Z2604 113),(R Z4338 u103 103)⟩,⟨⟨(R (R u12 Z590 12) u16 16),(R Z6798 u40 40),(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,Z1833,(R Z2970 u60 60),(R Z4572 u112 112)⟩,⟨⟨(R u29 Z1050 29),(R Z7313 u108 108),(R u29 Z1050 29),(R u29 Z1050 29)⟩,(R u109 Z2115 109),Z3380,(R (R Z4847 u72 72) u126 126)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5535 u96 96),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1358,(R Z7733 u40 40),Z1358,Z1358⟩,(R (R Z2458 u16 16) u64 64),Z3773⟩,⟨⟨(R Z326 u15 15),(R (R Z5725 u96 96) u103 103),(R Z326 u15 15),(R Z326 u15 15)⟩,Z1659,(R u113 Z2708 113),Z4431⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z6851,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,(R Z1869 u108 108),(R u124 Z3028 124),(R Z4628 u103 103)⟩,⟨⟨(R Z1118 u24 24),(R Z7380 u108 108),(R Z1118 u24 24),(R Z1118 u24 24)⟩,Z2172,Z3496,(R (R Z4877 u72 72) u103 103)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5579 u112 112) u126 126),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1402,Z7789,Z1402,Z1402⟩,(R u113 Z2516 113),Z3832⟩,⟨⟨(R u65 Z452 65),(R Z5772 u126 126),(R u65 Z452 65),(R u65 Z452 65)⟩,Z1750,Z2779,Z4479⟩,⟨⟨Z936,(R Z6979 u24 24),Z936,Z936⟩,Z1951,(R u128 (R u124 Z3089 124) 128),(R Z4686 u126 126)⟩,⟨⟨(R Z1171 u24 24),(R Z7531 u40 40),(R Z1171 u24 24),(R Z1171 u24 24)⟩,Z2206,Z3566,(R Z5429 u126 126)⟩⟩,⟨⟨⟨Z141,(R (R Z5627 u103 103) u112 112),Z141,Z141⟩,(R u29 Z1468 29),(R u113 Z2554 113),Z3881⟩,⟨⟨(R u79 Z551 79),(R Z5838 u112 112),(R u79 Z551 79),(R u79 Z551 79)⟩,Z1788,(R (R u56 (R (R Z2865 u24 24) u40 40) 56) u64 64),(R Z4530 u96 96)⟩,⟨⟨(R u84 Z1021 84),(R (R Z7145 u40 40) u108 108),(R u84 Z1021 84),(R u84 Z1021 84)⟩,Z1976,Z3319,(R (R Z4811 u72 72) u126 126)⟩,⟨⟨(R (R (R Z1251 u72 72) u96 96) u120 120),Z7625,(R (R (R Z1251 u72 72) u96 96) u120 120),(R (R (R Z1251 u72 72) u96 96) u120 120)⟩,(R u12 Z2251 12),Z3641,(R Z5455 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5512,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1336,Z7688,Z1336,Z1336⟩,(R u45 Z2331 45),Z3733⟩,⟨⟨(R u78 Z281 78),(R Z5696 u126 126),(R u78 Z281 78),(R u78 Z281 78)⟩,(R u93 Z1531 93),(R u113 Z2615 113),(R Z4350 u112 112)⟩,⟨⟨(R u80 (R u78 Z708 78) 80),(R Z6824 u24 24),(R u80 (R u78 Z708 78) 80),(R u80 (R u78 Z708 78) 80)⟩,Z1847,(R u124 Z2987 124),(R Z4591 u103 103)⟩,⟨⟨(R u93 Z1076 93),(R (R Z7335 u24 24) u40 40),(R u93 Z1076 93),(R u93 Z1076 93)⟩,Z2133,Z3395,(R (R Z4852 u72 72) u96 96)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5546 u112 112),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1369,Z7738,Z1369,Z1369⟩,(R u49 Z2496 49),Z3797⟩,⟨⟨Z354,(R Z5732 u96 96),Z354,Z354⟩,(R u49 (R u1 Z1679 1) 49),(R u113 Z2720 113),Z4442⟩,⟨⟨(R Z906 u20 20),(R Z6864 u108 108),(R Z906 u20 20),(R Z906 u20 20)⟩,(R u45 Z1879 45),(R u127 (R u124 Z3032 124) 127),(R (R Z4643 u103 103) u126 126)⟩,⟨⟨Z1125,(R Z7501 u24 24),Z1125,Z1125⟩,Z2182,Z3505,(R (R Z4887 u72 72) u126 126)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z5596 u126 126),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1409 u95 95),(R (R Z7801 u40 40) u108 108),(R Z1409 u95 95),(R Z1409 u95 95)⟩,Z2522,Z3855⟩,⟨⟨(R u12 Z475 12),(R (R Z5794 u103 103) u126 126),(R u12 Z475 12),(R u12 Z475 12)⟩,Z1755,(R (R Z2786 u120 120) u126 126),Z4490⟩,⟨⟨(R Z960 u20 20),Z6992,(R Z960 u20 20),(R Z960 u20 20)⟩,Z1957,(R u124 (R Z3102 u108 108) 124),(R (R Z4702 u112 112) u126 126)⟩,⟨⟨Z1178,(R Z7542 u40 40),Z1178,Z1178⟩,Z2212,Z3589,(R Z5435 u103 103)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z5638 u112 112),(R Z164 u20 20),(R Z164 u20 20)⟩,(R u29 Z1473 29),(R u113 Z2558 113),(R (R Z4005 u72 72) u96 96)⟩,⟨⟨(R Z562 u76 76),(R Z6001 u108 108),(R Z562 u76 76),(R Z562 u76 76)⟩,Z1801,(R u113 Z2927 113),(R (R Z4534 u96 96) u112 112)⟩,⟨⟨(R u84 Z1027 84),(R Z7203 u24 24),(R u84 Z1027 84),(R u84 Z1027 84)⟩,(R Z2000 u40 40),Z3328,(R (R Z4818 u72 72) u103 103)⟩,⟨⟨(R u29 Z1267 29),(R Z7638 u24 24),(R u29 Z1267 29),(R u29 Z1267 29)⟩,(R u12 Z2260 12),Z3649,(R (R Z5459 u96 96) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z5476 u112 112),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u93 Z1293 93),(R Z7658 u24 24),(R u93 Z1293 93),(R u93 Z1293 93)⟩,(R u45 Z2302 45),Z3677⟩,⟨⟨(R u1 Z195 1),(R (R Z5658 u96 96) u112 112),(R u1 Z195 1),(R u1 Z195 1)⟩,(R u29 Z1483 29),(R u49 Z2579 49),(R (R Z4030 u72 72) u112 112)⟩,⟨⟨(R u12 Z579 12),(R Z6355 u24 24),(R u12 Z579 12),(R u12 Z579 12)⟩,Z1820,Z2946,(R (R Z4547 u96 96) u126 126)⟩,⟨⟨(R u84 Z1037 84),(R Z7240 u40 40),(R u84 Z1037 84),(R u84 Z1037 84)⟩,(R (R (R (R Z2080 u72 72) u103 103) u112 112) u120 120),Z3339,(R (R Z4830 u72 72) u103 103)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5522,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1350,Z7703,Z1350,Z1350⟩,(R u109 (R u78 Z2362 78) 109),Z3760⟩,⟨⟨(R u78 Z293 78),(R (R Z5712 u96 96) u112 112),(R u78 Z293 78),(R u78 Z293 78)⟩,(R u29 Z1564 29),(R u124 Z2662 124),(R Z4379 u96 96)⟩,⟨⟨(R u80 (R u78 Z713 78) 80),Z6839,(R u80 (R u78 Z713 78) 80),(R u80 (R u78 Z713 78) 80)⟩,Z1856,Z3019,(R Z4603 u112 112)⟩,⟨⟨Z1091,(R Z7346 u108 108),Z1091,Z1091⟩,Z2156,Z3410,(R Z4861 u72 72)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5557 u126 126),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1381,(R Z7751 u108 108),Z1381,Z1381⟩,(R u113 Z2509 113),Z3823⟩,⟨⟨(R (R (R Z379 u16 16) u24 24) u40 40),(R (R (R Z5745 u96 96) u112 112) u126 126),(R (R (R Z379 u16 16) u24 24) u40 40),(R (R (R Z379 u16 16) u24 24) u40 40)⟩,Z1712,(R u56 Z2738 56),(R Z4451 u112 112)⟩,⟨⟨(R u84 Z923 84),Z6906,(R u84 Z923 84),(R u84 Z923 84)⟩,(R u109 Z1917 109),(R u127 Z3042 127),(R Z4656 u112 112)⟩,⟨⟨Z1144,(R Z7506 u24 24),Z1144,Z1144⟩,Z2187,Z3534,Z5419⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5606 u96 96) u126 126),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u12 Z1416 12),Z7846,(R u12 Z1416 12),(R u12 Z1416 12)⟩,(R u49 Z2528 49),Z3873⟩,⟨⟨(R u78 Z504 78),(R (R Z5809 u112 112) u126 126),(R u78 Z504 78),(R u78 Z504 78)⟩,Z1762,(R u56 Z2797 56),(R Z4507 u126 126)⟩,⟨⟨Z979,(R Z7083 u24 24),Z979,Z979⟩,Z1967,(R Z3181 u64 64),(R Z4801 u72 72)⟩,⟨⟨Z1193,(R (R Z7570 u24 24) u40 40),Z1193,Z1193⟩,(R (R Z2238 u108 108) u111 111),Z3616,(R Z5443 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5486 u103 103) u126 126),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1321,(R (R Z7663 u24 24) u40 40),Z1321,Z1321⟩,(R u45 Z2312 45),Z3686⟩,⟨⟨(R u65 Z233 65),(R Z5675 u112 112),(R u65 Z233 65),(R u65 Z233 65)⟩,(R (R (R u93 (R Z1499 u77 77) 93) u95 95) u125 125),(R u49 Z2591 49),Z4322⟩,⟨⟨(R (R u12 Z586 12) u16 16),(R Z6543 u108 108),(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,Z1827,Z2964,Z4568⟩,⟨⟨(R u84 Z1041 84),Z7285,(R u84 Z1041 84),(R u84 Z1041 84)⟩,(R u45 Z2084 45),Z3357,(R Z4840 u72 72)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5530 u126 126),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1355,(R Z7710 u40 40),Z1355,Z1355⟩,(R u45 Z2393 45),Z3764⟩,⟨⟨Z307,(R Z5719 u96 96),Z307,Z307⟩,(R (R (R Z1630 u16 16) u24 24) u64 64),(R u124 (R u84 Z2674 84) 124),Z4422⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z6848 u40 40),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,(R Z1866 u108 108),(R Z3023 u60 60),(R Z4623 u103 103)⟩,⟨⟨Z1114,(R Z7355 u108 108),Z1114,Z1114⟩,Z2161,Z3489,(R (R Z4871 u72 72) u112 112)⟩⟩,⟨⟨⟨Z88,(R Z5570 u126 126),Z88,Z88⟩,⟨Z1385,(R Z7776 u108 108),Z1385,Z1385⟩,(R u113 Z2513 113),Z3829⟩,⟨⟨(R u65 Z441 65),(R (R Z5763 u103 103) u112 112),(R u65 Z441 65),(R u65 Z441 65)⟩,Z1735,(R u56 Z2750 56),(R Z4470 u96 96)⟩,⟨⟨Z927,(R Z6971 u24 24),Z927,Z927⟩,(R Z1945 u40 40),(R u128 (R u124 Z3083 124) 128),(R Z4674 u112 112)⟩,⟨⟨Z1148,(R Z7514 u40 40),Z1148,Z1148⟩,Z2198,Z3542,Z5424⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5620 u112 112),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u124 Z1443 124),(R u113 Z2549 113),Z3877⟩,⟨⟨(R u12 Z522 12),(R (R Z5823 u103 103) u112 112),(R u12 Z522 12),(R u12 Z522 12)⟩,Z1771,(R u56 Z2841 56),(R (R Z4523 u96 96) u103 103)⟩,⟨⟨(R u84 Z1018 84),(R Z7113 u24 24),(R u84 Z1018 84),(R u84 Z1018 84)⟩,Z1973,(R u127 (R (R (R Z3263 u95 95) u111 111) u125 125) 127),(R Z4806 u72 72)⟩,⟨⟨(R Z1199 u95 95),(R Z7590 u108 108),(R Z1199 u95 95),(R Z1199 u95 95)⟩,(R u12 Z2246 12),Z3620,(R Z5449 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5501 u112 112) u126 126),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1329,(R (R Z7671 u24 24) u108 108),Z1329,Z1329⟩,(R (R (R u109 (R Z2328 u77 77) 109) u111 111) u125 125),Z3716⟩,⟨⟨Z263,(R (R Z5685 u103 103) u126 126),Z263,Z263⟩,(R u29 Z1505 29),(R u113 Z2612 113),(R Z4339 u103 103)⟩,⟨⟨(R (R u12 Z591 12) u16 16),Z6807,(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,Z1834,(R u124 Z2975 124),(R Z4582 u126 126)⟩,⟨⟨(R u29 Z1056 29),(R Z7320 u24 24),(R u29 Z1056 29),(R u29 Z1056 29)⟩,(R u109 Z2116 109),Z3384,(R (R Z4849 u72 72) u96 96)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5536 u96 96),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1359,(R Z7734 u108 108),Z1359,Z1359⟩,(R (R (R Z2459 u16 16) u40 40) u64 64),Z3774⟩,⟨⟨(R u79 Z340 79),(R (R Z5726 u96 96) u103 103),(R u79 Z340 79),(R u79 Z340 79)⟩,(R u49 (R u1 Z1669 1) 49),(R u113 Z2713 113),Z4435⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z6856 u40 40) u108 108),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,(R Z1870 u108 108),(R u124 Z3029 124),(R (R Z4631 u103 103) u112 112)⟩,⟨⟨(R Z1119 u24 24),Z7390,(R Z1119 u24 24),(R Z1119 u24 24)⟩,Z2179,Z3498,(R (R (R Z4878 u72 72) u103 103) u112 112)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z5587 u96 96),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1406,(R (R Z7797 u40 40) u108 108),Z1406,Z1406⟩,(R u113 Z2517 113),Z3847⟩,⟨⟨(R Z455 u77 77),(R Z5777 u126 126),(R Z455 u77 77),(R Z455 u77 77)⟩,Z1751,(R (R Z2781 u120 120) u126 126),(R Z4483 u103 103)⟩,⟨⟨Z953,(R Z6980 u24 24),Z953,Z953⟩,Z1953,(R u128 (R u124 Z3091 124) 128),(R Z4687 u126 126)⟩,⟨⟨(R Z1172 u24 24),(R (R Z7539 u40 40) u108 108),(R Z1172 u24 24),(R Z1172 u24 24)⟩,Z2209,Z3570,Z5431⟩⟩,⟨⟨⟨(R u12 Z146 12),(R (R Z5630 u103 103) u126 126),(R u12 Z146 12),(R u12 Z146 12)⟩,(R u29 Z1469 29),(R u113 Z2555 113),Z3950⟩,⟨⟨(R u79 Z555 79),(R Z5841 u126 126),(R u79 Z555 79),(R u79 Z555 79)⟩,Z1789,(R (R u56 (R (R Z2866 u24 24) u40 40) 56) u64 64),(R Z4531 u96 96)⟩,⟨⟨(R u84 Z1023 84),Z7165,(R u84 Z1023 84),(R u84 Z1023 84)⟩,Z1996,Z3320,(R Z4813 u72 72)⟩,⟨⟨Z1254,(R Z7634 u24 24),Z1254,Z1254⟩,Z2253,Z3642,(R (R Z5456 u96 96) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5515,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1341,(R Z7689 u40 40),Z1341,Z1341⟩,(R u45 Z2332 45),Z3735⟩,⟨⟨(R u78 Z282 78),(R (R Z5700 u112 112) u126 126),(R u78 Z282 78),(R u78 Z282 78)⟩,(R u93 (R u78 Z1532 78) 93),(R u113 Z2616 113),(R Z4351 u112 112)⟩,⟨⟨(R u80 (R u78 Z709 78) 80),Z6830,(R u80 (R u78 Z709 78) 80),(R u80 (R u78 Z709 78) 80)⟩,Z1848,(R u124 Z2988 124),Z4599⟩,⟨⟨(R u93 Z1077 93),(R (R Z7336 u24 24) u108 108),(R u93 Z1077 93),(R u93 Z1077 93)⟩,Z2136,Z3397,(R (R Z4853 u72 72) u96 96)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5551 u103 103),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1370,Z7739,Z1370,Z1370⟩,(R u49 Z2505 49),Z3799⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R (R Z5733 u96 96) u112 112),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,(R u113 (R u65 Z1695 65) 113),(R Z2731 u125 125),Z4443⟩,⟨⟨(R Z907 u20 20),(R Z6866 u108 108),(R Z907 u20 20),(R Z907 u20 20)⟩,(R u45 Z1880 45),(R u124 Z3034 124),Z4651⟩,⟨⟨Z1137,(R Z7502 u24 24),Z1137,Z1137⟩,(R Z2183 u108 108),Z3506,(R (R Z4889 u72 72) u112 112)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z5599 u96 96),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1411 u95 95),(R Z7810 u40 40),(R Z1411 u95 95),(R Z1411 u95 95)⟩,(R u49 Z2523 49),Z3857⟩,⟨⟨(R u78 Z491 78),(R Z5797 u112 112),(R u78 Z491 78),(R u78 Z491 78)⟩,Z1756,Z2787,(R Z4494 u112 112)⟩,⟨⟨(R u84 Z967 84),(R (R Z7009 u40 40) u108 108),(R u84 Z967 84),(R u84 Z967 84)⟩,Z1961,(R u45 (R u29 Z3115 29) 45),(R (R Z4703 u112 112) u126 126)⟩,⟨⟨Z1181,(R Z7543 u40 40),Z1181,Z1181⟩,Z2215,Z3591,Z5436⟩⟩,⟨⟨⟨(R u84 Z177 84),(R Z5641 u126 126),(R u84 Z177 84),(R u84 Z177 84)⟩,(R u29 Z1474 29),Z2574,(R (R Z4007 u72 72) u96 96)⟩,⟨⟨(R u12 Z568 12),(R Z6003 u108 108),(R u12 Z568 12),(R u12 Z568 12)⟩,(R Z1813 u103 103),(R u113 Z2928 113),(R (R Z4535 u96 96) u112 112)⟩,⟨⟨(R u84 Z1028 84),(R Z7207 u40 40),(R u84 Z1028 84),(R u84 Z1028 84)⟩,(R Z2001 u40 40),Z3331,(R Z4820 u72 72)⟩,⟨⟨(R u93 Z1281 93),(R Z7641 u24 24),(R u93 Z1281 93),(R u93 Z1281 93)⟩,(R u45 Z2297 45),Z3651,(R (R Z5462 u96 96) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R Z5479 u126 126),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1304,(R (R (R Z7660 u24 24) u40 40) u108 108),Z1304,Z1304⟩,(R u45 Z2303 45),Z3679⟩,⟨⟨(R u65 Z221 65),(R (R Z5661 u96 96) u126 126),(R u65 Z221 65),(R u65 Z221 65)⟩,(R u93 Z1485 93),(R u49 Z2588 49),(R (R Z4031 u72 72) u112 112)⟩,⟨⟨(R u12 Z580 12),(R Z6449 u24 24),(R u12 Z580 12),(R u12 Z580 12)⟩,Z1821,Z2952,Z4556⟩,⟨⟨(R u84 Z1038 84),(R Z7250 u108 108),(R u84 Z1038 84),(R u84 Z1038 84)⟩,(R (R (R (R Z2081 u72 72) u103 103) u112 112) u120 120),Z3341,(R (R Z4833 u72 72) u112 112)⟩⟩,⟨⟨⟨Z35,Z5523,Z35,Z35⟩,⟨Z1352,(R (R Z7705 u40 40) u108 108),Z1352,Z1352⟩,(R u109 (R u78 Z2364 78) 109),Z3761⟩,⟨⟨Z300,(R (R Z5715 u96 96) u126 126),Z300,Z300⟩,(R (R Z1627 u16 16) u24 24),(R u124 (R u84 Z2663 84) 124),(R Z4391 u103 103)⟩,⟨⟨(R u78 (R Z722 u77 77) 78),(R Z6840 u40 40),(R u78 (R Z722 u77 77) 78),(R u78 (R Z722 u77 77) 78)⟩,Z1857,(R (R Z3020 u60 60) u63 63),(R Z4604 u112 112)⟩,⟨⟨Z1095,Z7348,Z1095,Z1095⟩,Z2157,Z3434,(R (R Z4863 u72 72) u112 112)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5560 u103 103),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1382,(R Z7752 u108 108),Z1382,Z1382⟩,(R u113 Z2510 113),Z3826⟩,⟨⟨Z429,(R Z5756 u112 112),Z429,Z429⟩,Z1723,(R u56 Z2746 56),(R Z4452 u112 112)⟩,⟨⟨(R u84 Z924 84),(R Z6909 u40 40),(R u84 Z924 84),(R u84 Z924 84)⟩,(R Z1920 u103 103),(R u127 Z3044 127),(R Z4666 u126 126)⟩,⟨⟨Z1145,(R Z7507 u24 24),Z1145,Z1145⟩,(R Z2188 u108 108),Z3536,(R Z5420 u96 96)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z5609 u103 103),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u12 Z1419 12),(R u49 Z2530 49),Z3874⟩,⟨⟨(R Z509 u76 76),(R Z5817 u103 103),(R Z509 u76 76),(R Z509 u76 76)⟩,Z1763,(R u127 Z2828 127),(R Z4515 u96 96)⟩,⟨⟨Z980,(R Z7087 u40 40),Z980,Z980⟩,Z1968,(R Z3182 u64 64),(R (R Z4802 u72 72) u96 96)⟩,⟨⟨(R Z1195 u95 95),(R Z7573 u24 24),(R Z1195 u95 95),(R Z1195 u95 95)⟩,(R (R Z2240 u108 108) u111 111),Z3617,Z5445⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5489 u112 112),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1322,(R (R Z7664 u24 24) u40 40),Z1322,Z1322⟩,(R u109 Z2314 109),Z3688⟩,⟨⟨(R Z244 u77 77),(R Z5678 u126 126),(R Z244 u77 77),(R Z244 u77 77)⟩,(R u29 Z1501 29),(R u113 Z2602 113),(R Z4326 u96 96)⟩,⟨⟨(R (R u12 Z587 12) u16 16),(R (R Z6601 u40 40) u108 108),(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,Z1828,Z2965,(R Z4570 u112 112)⟩,⟨⟨Z1042,(R Z7308 u24 24),Z1042,Z1042⟩,(R u45 Z2096 45),Z3359,(R (R Z4841 u72 72) u103 103)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5533 u96 96),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1356,(R Z7716 u108 108),Z1356,Z1356⟩,(R (R Z2456 u40 40) u64 64),Z3765⟩,⟨⟨Z310,(R (R Z5720 u96 96) u112 112),Z310,Z310⟩,(R (R (R Z1631 u16 16) u24 24) u64 64),(R u49 Z2687 49),(R Z4426 u96 96)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z6849 u108 108),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,Z1867,(R (R Z3024 u60 60) u63 63),(R Z4624 u103 103)⟩,⟨⟨(R Z1116 u24 24),(R Z7363 u108 108),(R Z1116 u24 24),(R Z1116 u24 24)⟩,Z2170,Z3493,(R (R Z4874 u72 72) u126 126)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z5572 u112 112),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1396,(R Z7779 u108 108),Z1396,Z1396⟩,(R u113 Z2514 113),Z3830⟩,⟨⟨(R u65 Z446 65),(R (R Z5766 u103 103) u126 126),(R u65 Z446 65),(R u65 Z446 65)⟩,Z1736,Z2754,(R Z4471 u96 96)⟩,⟨⟨Z929,(R (R Z6974 u24 24) u40 40),Z929,Z929⟩,(R Z1946 u40 40),(R u128 (R u124 Z3085 124) 128),(R Z4675 u112 112)⟩,⟨⟨Z1167,Z7522,Z1167,Z1167⟩,Z2199,Z3543,Z5425⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z5623 u126 126),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u124 (R u84 Z1448 84) 124),(R u113 Z2551 113),Z3878⟩,⟨⟨Z528,(R (R Z5826 u103 103) u126 126),Z528,Z528⟩,Z1782,(R (R u56 (R Z2862 u24 24) 56) u64 64),(R Z4526 u96 96)⟩,⟨⟨(R u84 Z1019 84),(R Z7120 u40 40),(R u84 Z1019 84),(R u84 Z1019 84)⟩,Z1974,Z3317,(R Z4807 u72 72)⟩,⟨⟨(R Z1200 u95 95),(R Z7598 u108 108),(R Z1200 u95 95),(R Z1200 u95 95)⟩,Z2247,Z3633,(R Z5452 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5509,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1330,(R Z7679 u24 24),Z1330,Z1330⟩,Z2329,Z3719⟩,⟨⟨(R Z269 u14 14),(R Z5688 u112 112),(R Z269 u14 14),(R Z269 u14 14)⟩,(R u29 Z1507 29),(R u113 Z2613 113),Z4342⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R Z6818 u24 24),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,Z1838,(R u124 Z2976 124),(R Z4583 u126 126)⟩,⟨⟨(R u29 Z1057 29),(R Z7332 u24 24),(R u29 Z1057 29),(R u29 Z1057 29)⟩,(R u109 Z2121 109),Z3392,(R (R Z4850 u72 72) u96 96)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5537 u96 96) u112 112),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1360,Z7735,Z1360,Z1360⟩,(R (R (R Z2460 u16 16) u40 40) u64 64),Z3793⟩,⟨⟨(R u79 Z343 79),(R (R (R Z5727 u96 96) u103 103) u112 112),(R u79 Z343 79),(R u79 Z343 79)⟩,(R u49 (R u1 Z1675 1) 49),(R u113 Z2714 113),(R Z4438 u103 103)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z6857 u40 40),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,Z1871,(R u127 (R u124 Z3030 124) 127),(R (R Z4632 u103 103) u112 112)⟩,⟨⟨(R Z1121 u24 24),(R Z7489 u24 24),(R Z1121 u24 24),(R Z1121 u24 24)⟩,Z2180,Z3500,(R (R (R Z4881 u72 72) u103 103) u126 126)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z5589,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1407 u95 95),(R (R Z7798 u40 40) u108 108),(R Z1407 u95 95),(R Z1407 u95 95)⟩,(R u113 Z2519 113),Z3848⟩,⟨⟨Z459,(R (R Z5781 u112 112) u126 126),Z459,Z459⟩,Z1753,(R (R Z2782 u120 120) u126 126),Z4486⟩,⟨⟨Z954,(R Z6984 u40 40),Z954,Z954⟩,Z1954,(R u124 Z3093 124),(R Z4688 u126 126)⟩,⟨⟨(R Z1173 u24 24),(R Z7540 u40 40),(R Z1173 u24 24),(R Z1173 u24 24)⟩,Z2210,Z3572,(R Z5432 u96 96)⟩⟩,⟨⟨⟨(R u12 Z152 12),(R Z5633 u112 112),(R u12 Z152 12),(R u12 Z152 12)⟩,(R u29 Z1470 29),(R u113 Z2556 113),(R Z3999 u72 72)⟩,⟨⟨(R u79 Z556 79),(R (R Z5845 u112 112) u126 126),(R u79 Z556 79),(R u79 Z556 79)⟩,Z1799,(R u49 Z2895 49),(R Z4532 u96 96)⟩,⟨⟨(R u84 Z1025 84),(R Z7176 u24 24),(R u84 Z1025 84),(R u84 Z1025 84)⟩,(R Z1998 u40 40),Z3325,(R Z4814 u72 72)⟩,⟨⟨(R u29 Z1255 29),(R (R Z7635 u24 24) u40 40),(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R u12 Z2255 12),Z3644,(R Z5457 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5516 u112 112),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1343,(R Z7690 u108 108),Z1343,Z1343⟩,(R u45 Z2335 45),Z3756⟩,⟨⟨Z283,(R Z5708 u96 96),Z283,Z283⟩,(R u93 (R u78 Z1534 78) 93),(R u113 Z2617 113),(R Z4352 u112 112)⟩,⟨⟨(R u80 (R u78 Z710 78) 80),(R Z6831 u40 40),(R u80 (R u78 Z710 78) 80),(R u80 (R u78 Z710 78) 80)⟩,Z1850,(R Z2997 u126 126),Z4600⟩,⟨⟨(R u93 Z1082 93),(R Z7340 u24 24),(R u93 Z1082 93),(R u93 Z1082 93)⟩,Z2144,Z3399,(R (R (R Z4854 u72 72) u96 96) u112 112)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5552,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1374,(R (R Z7741 u40 40) u108 108),Z1374,Z1374⟩,(R u113 Z2506 113),Z3800⟩,⟨⟨(R (R Z375 u16 16) u40 40),(R (R Z5736 u96 96) u126 126),(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,(R u113 (R u65 Z1701 65) 113),Z2734,Z4446⟩,⟨⟨(R u84 Z920 84),(R Z6867 u108 108),(R u84 Z920 84),(R u84 Z920 84)⟩,(R u45 Z1886 45),(R u124 Z3035 124),Z4652⟩,⟨⟨Z1140,(R Z7503 u24 24),Z1140,Z1140⟩,(R Z2184 u108 108),Z3527,(R (R Z4892 u72 72) u126 126)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5600 u96 96) u103 103),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1412 u95 95),(R Z7825 u108 108),(R Z1412 u95 95),(R Z1412 u95 95)⟩,(R u49 Z2524 49),Z3861⟩,⟨⟨(R u78 Z492 78),(R Z5800 u126 126),(R u78 Z492 78),(R u78 Z492 78)⟩,Z1757,(R u56 Z2790 56),(R Z4495 u112 112)⟩,⟨⟨(R u84 Z968 84),(R Z7013 u40 40),(R u84 Z968 84),(R u84 Z968 84)⟩,Z1962,(R u45 (R u29 Z3125 29) 45),(R (R Z4704 u112 112) u126 126)⟩,⟨⟨Z1184,(R Z7544 u40 40),Z1184,Z1184⟩,Z2230,Z3613,Z5437⟩⟩,⟨⟨⟨(R u84 Z183 84),(R (R Z5645 u112 112) u126 126),(R u84 Z183 84),(R u84 Z183 84)⟩,(R u29 Z1475 29),(R u49 Z2576 49),(R (R Z4019 u72 72) u103 103)⟩,⟨⟨(R u12 Z573 12),(R Z6185 u24 24),(R u12 Z573 12),(R u12 Z573 12)⟩,(R Z1814 u103 103),(R u113 Z2934 113),(R (R Z4536 u96 96) u112 112)⟩,⟨⟨(R u84 Z1032 84),(R (R Z7230 u24 24) u40 40),(R u84 Z1032 84),(R u84 Z1032 84)⟩,(R Z2002 u40 40),Z3333,(R (R Z4821 u72 72) u112 112)⟩,⟨⟨(R u93 Z1286 93),(R (R Z7644 u24 24) u40 40),(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R u45 Z2298 45),Z3656,(R Z5468 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z5481 u103 103),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1307,(R (R Z7661 u24 24) u40 40),Z1307,Z1307⟩,(R u45 Z2305 45),Z3680⟩,⟨⟨(R u65 Z226 65),(R Z5667 u112 112),(R u65 Z226 65),(R u65 Z226 65)⟩,(R u93 Z1486 93),(R u49 Z2589 49),(R (R Z4032 u72 72) u112 112)⟩,⟨⟨(R u12 Z581 12),(R Z6451 u24 24),(R u12 Z581 12),(R u12 Z581 12)⟩,Z1822,Z2953,(R Z4559 u103 103)⟩,⟨⟨(R u84 Z1039 84),(R Z7258 u108 108),(R u84 Z1039 84),(R u84 Z1039 84)⟩,(R (R (R Z2082 u72 72) u112 112) u120 120),Z3351,(R (R Z4836 u72 72) u126 126)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5526,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1353,(R Z7706 u40 40),Z1353,Z1353⟩,(R u45 Z2383 45),Z3762⟩,⟨⟨Z303,(R (R Z5717 u96 96) u103 103),Z303,Z303⟩,(R (R Z1628 u24 24) u64 64),(R u124 Z2668 124),(R Z4403 u112 112)⟩,⟨⟨(R u80 (R u79 Z755 79) 80),(R Z6841 u108 108),(R u80 (R u79 Z755 79) 80),(R u80 (R u79 Z755 79) 80)⟩,Z1863,(R (R Z3021 u60 60) u63 63),(R Z4614 u126 126)⟩,⟨⟨Z1102,Z7351,Z1102,Z1102⟩,Z2158,Z3436,(R (R Z4866 u72 72) u126 126)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5564 u103 103) u126 126),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1383,Z7761,Z1383,Z1383⟩,(R u113 Z2511 113),Z3827⟩,⟨⟨(R u65 Z434 65),(R Z5761 u103 103),(R u65 Z434 65),(R u65 Z434 65)⟩,Z1729,(R u56 Z2748 56),(R Z4462 u126 126)⟩,⟨⟨(R u84 Z925 84),(R Z6947 u24 24),(R u84 Z925 84),(R u84 Z925 84)⟩,Z1924,(R u128 (R u124 Z3079 124) 128),(R Z4667 u126 126)⟩,⟨⟨Z1146,(R Z7509 u24 24),Z1146,Z1146⟩,Z2189,Z3538,Z5422⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5612 u112 112),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u12 Z1425 12),(R u49 Z2531 49),Z3875⟩,⟨⟨Z512,(R (R Z5818 u103 103) u112 112),Z512,Z512⟩,Z1765,(R u127 Z2831 127),(R Z4519 u96 96)⟩,⟨⟨Z988,(R Z7107 u24 24),Z988,Z988⟩,Z1971,Z3183,(R Z4804 u72 72)⟩,⟨⟨(R Z1196 u95 95),(R Z7576 u24 24),(R Z1196 u95 95),(R Z1196 u95 95)⟩,Z2243,Z3618,(R Z5446 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5494 u112 112),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1327,(R (R Z7665 u24 24) u40 40),Z1327,Z1327⟩,(R u109 Z2315 109),Z3708⟩,⟨⟨Z247,(R Z5681 u103 103),Z247,Z247⟩,(R u29 Z1502 29),(R u113 Z2603 113),(R Z4327 u96 96)⟩,⟨⟨(R (R u12 Z588 12) u16 16),(R (R Z6603 u40 40) u108 108),(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,Z1832,Z2966,(R Z4571 u112 112)⟩,⟨⟨(R u29 Z1044 29),(R Z7312 u40 40),(R u29 Z1044 29),(R u29 Z1044 29)⟩,(R u109 Z2110 109),Z3373,(R (R Z4844 u72 72) u112 112)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5534 u96 96) u103 103),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1357,Z7725,Z1357,Z1357⟩,(R (R Z2457 u16 16) u40 40),Z3767⟩,⟨⟨Z319,(R (R Z5723 u96 96) u126 126),Z319,Z319⟩,(R (R (R Z1632 u16 16) u24 24) u64 64),Z2705,(R Z4427 u96 96)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z6850,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,(R Z1868 u108 108),(R u127 (R u124 Z3026 124) 127),(R Z4627 u103 103)⟩,⟨⟨(R Z1117 u24 24),(R (R Z7370 u40 40) u108 108),(R Z1117 u24 24),(R Z1117 u24 24)⟩,Z2171,Z3495,(R (R Z4876 u72 72) u103 103)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5575 u126 126),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1400,(R Z7780 u108 108),Z1400,Z1400⟩,(R u113 Z2515 113),Z3831⟩,⟨⟨(R u65 Z447 65),(R Z5769 u112 112),(R u65 Z447 65),(R u65 Z447 65)⟩,Z1749,Z2770,Z4475⟩,⟨⟨Z934,(R Z6977 u24 24),Z934,Z934⟩,(R Z1948 u40 40),(R u124 Z3087 124),(R Z4676 u112 112)⟩,⟨⟨(R Z1170 u24 24),(R Z7523 u40 40),(R Z1170 u24 24),(R Z1170 u24 24)⟩,Z2204,Z3564,(R Z5426 u112 112)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5626 u103 103),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u124 (R u84 Z1454 84) 124),(R u113 Z2553 113),Z3879⟩,⟨⟨(R u79 Z550 79),(R (R (R Z5830 u103 103) u112 112) u126 126),(R u79 Z550 79),(R u79 Z550 79)⟩,Z1783,(R (R u56 (R (R Z2864 u24 24) u40 40) 56) u64 64),(R Z4527 u96 96)⟩,⟨⟨(R u84 Z1020 84),Z7128,(R u84 Z1020 84),(R u84 Z1020 84)⟩,Z1975,Z3318,(R (R Z4808 u72 72) u112 112)⟩,⟨⟨(R u84 Z1228 84),(R (R Z7605 u40 40) u108 108),(R u84 Z1228 84),(R u84 Z1228 84)⟩,(R u12 Z2249 12),Z3639,(R Z5454 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5510 u96 96),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1335,(R Z7680 u24 24),Z1335,Z1335⟩,(R u45 Z2330 45),Z3724⟩,⟨⟨(R Z272 u14 14),(R Z5693 u112 112),(R Z272 u14 14),(R Z272 u14 14)⟩,(R u29 Z1509 29),(R u113 Z2614 113),Z4346⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R (R Z6821 u24 24) u40 40),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,(R Z1840 u40 40),(R u124 Z2986 124),(R Z4584 u126 126)⟩,⟨⟨(R u93 Z1070 93),(R Z7334 u24 24),(R u93 Z1070 93),(R u93 Z1070 93)⟩,(R u109 Z2122 109),Z3393,(R (R (R Z4851 u72 72) u96 96) u103 103)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5540 u96 96) u126 126),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1368,Z7736,Z1368,Z1368⟩,(R (R (R Z2461 u16 16) u40 40) u64 64),Z3794⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R (R Z5730 u96 96) u103 103) u126 126),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,(R u49 (R u1 Z1678 1) 49),(R u113 Z2719 113),(R Z4439 u103 103)⟩,⟨⟨Z883,(R Z6863 u108 108),Z883,Z883⟩,(R u45 Z1873 45),(R u127 (R u124 Z3031 124) 127),(R (R Z4642 u103 103) u126 126)⟩,⟨⟨Z1124,(R Z7493 u40 40),Z1124,Z1124⟩,Z2181,Z3503,(R (R Z4884 u72 72) u112 112)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z5593 u112 112),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1408 u95 95),(R (R Z7799 u40 40) u108 108),(R Z1408 u95 95),(R Z1408 u95 95)⟩,(R u113 Z2521 113),Z3852⟩,⟨⟨(R u12 Z462 12),(R Z5790 u103 103),(R u12 Z462 12),(R u12 Z462 12)⟩,Z1754,(R (R Z2784 u120 120) u126 126),Z4487⟩,⟨⟨(R Z959 u20 20),Z6987,(R Z959 u20 20),(R Z959 u20 20)⟩,Z1956,(R u128 (R u124 Z3096 124) 128),(R (R Z4701 u112 112) u126 126)⟩,⟨⟨Z1177,(R Z7541 u40 40),Z1177,Z1177⟩,Z2211,Z3575,Z5434⟩⟩,⟨⟨⟨(R u12 Z159 12),(R Z5636 u126 126),(R u12 Z159 12),(R u12 Z159 12)⟩,(R u29 Z1471 29),(R u113 Z2557 113),(R Z4003 u72 72)⟩,⟨⟨(R u79 Z557 79),(R (R Z5855 u112 112) u126 126),(R u79 Z557 79),(R u79 Z557 79)⟩,Z1800,(R u49 Z2907 49),(R (R Z4533 u96 96) u112 112)⟩,⟨⟨(R u84 Z1026 84),(R Z7181 u108 108),(R u84 Z1026 84),(R u84 Z1026 84)⟩,(R Z1999 u40 40),Z3326,(R (R Z4815 u72 72) u96 96)⟩,⟨⟨(R u29 Z1260 29),(R (R Z7636 u24 24) u108 108),(R u29 Z1260 29),(R u29 Z1260 29)⟩,(R u12 Z2257 12),Z3647,(R Z5458 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5519 u126 126),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1345,(R Z7697 u40 40),Z1345,Z1345⟩,(R u45 Z2337 45),Z3758⟩,⟨⟨(R u78 Z290 78),(R (R Z5709 u96 96) u103 103),(R u78 Z290 78),(R u78 Z290 78)⟩,(R u29 Z1554 29),Z2628,(R Z4362 u126 126)⟩,⟨⟨(R u80 (R u78 Z711 78) 80),Z6834,(R u80 (R u78 Z711 78) 80),(R u80 (R u78 Z711 78) 80)⟩,Z1851,Z2999,(R Z4601 u112 112)⟩,⟨⟨(R u93 Z1083 93),(R Z7341 u24 24),(R u93 Z1083 93),(R u93 Z1083 93)⟩,Z2150,Z3403,(R (R (R Z4857 u72 72) u96 96) u126 126)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5553,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1375,(R Z7742 u40 40),Z1375,Z1375⟩,(R u113 Z2507 113),Z3801⟩,⟨⟨(R (R (R Z377 u16 16) u24 24) u40 40),(R (R Z5738 u96 96) u112 112),(R (R (R Z377 u16 16) u24 24) u40 40),(R (R (R Z377 u16 16) u24 24) u40 40)⟩,(R u113 (R u65 Z1704 65) 113),(R u56 Z2736 56),Z4447⟩,⟨⟨(R u84 Z921 84),Z6876,(R u84 Z921 84),(R u84 Z921 84)⟩,(R u109 Z1905 109),(R u127 Z3037 127),(R Z4654 u112 112)⟩,⟨⟨Z1142,(R (R Z7504 u24 24) u40 40),Z1142,Z1142⟩,(R Z2185 u108 108),Z3528,(R (R (R Z4896 u72 72) u112 112) u126 126)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5602 u96 96),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1413,Z7835,Z1413,Z1413⟩,(R u49 Z2525 49),Z3866⟩,⟨⟨(R u78 Z502 78),(R Z5802 u112 112),(R u78 Z502 78),(R u78 Z502 78)⟩,Z1760,(R u56 Z2791 56),(R Z4496 u112 112)⟩,⟨⟨(R u84 Z970 84),Z7029,(R u84 Z970 84),(R u84 Z970 84)⟩,Z1964,(R Z3179 u64 64),(R Z4799 u72 72)⟩,⟨⟨Z1187,Z7559,Z1187,Z1187⟩,Z2235,Z3614,(R Z5438 u112 112)⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),(R Z5654 u96 96),(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,(R u29 Z1476 29),(R u49 Z2577 49),(R Z4027 u72 72)⟩,⟨⟨(R u12 Z574 12),(R Z6187 u24 24),(R u12 Z574 12),(R u12 Z574 12)⟩,(R Z1817 u103 103),(R u113 Z2939 113),(R (R Z4545 u96 96) u126 126)⟩,⟨⟨(R u84 Z1034 84),(R Z7233 u24 24),(R u84 Z1034 84),(R u84 Z1034 84)⟩,Z2003,Z3335,(R (R Z4824 u72 72) u126 126)⟩,⟨⟨(R u93 Z1287 93),(R (R Z7652 u24 24) u40 40),(R u93 Z1287 93),(R u93 Z1287 93)⟩,(R u45 Z2299 45),Z3672,(R Z5473 u103 103)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18656 ok18656)
