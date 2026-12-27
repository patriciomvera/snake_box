import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1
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
private def s19302 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 7379472340983537303592) (lf 90119) (lf 90119)) (node (lf 131403384938639) (lf 1044942876092203076) (lf 131403384938639) (lf 131403384938639)) (lf 6376054815) (lf 3506487)) (node (node (lf 11476770955) (lf 1008901980485746734) (lf 11476770955) (lf 11476770955)) (node (lf 1116998273120780456) (lf 101164465389580) (lf 1116998273120780456) (lf 1116998273120780456)) (lf 1908841) (lf 3375485)) (node (node (lf 118209782145159) (lf 1080987068756918336) (lf 118209782145159) (lf 118209782145159)) (node (lf 1581241) (lf 101166076002340) (lf 1581241) (lf 1581241)) (lf 68727597867109) (lf 918829992434565166)) (node (node (lf 8486285992611741450374) (lf 1071941932861472780) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1654926) (lf 127557845188656) (lf 1654926) (lf 1654926)) (lf 2040033) (lf 16107724884))) (node (node (node (lf 1089541) (lf 1080987067146305576) (lf 1089541) (lf 1089541)) (node (lf 12148170899) (lf 129756868862060) (lf 12148170899) (lf 12148170899)) (lf 1892581) (lf 3211591)) (node (node (lf 1215997189164187654) (lf 9150449850652492824628) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 1466539) (lf 738668408912248846) (lf 1466539) (lf 1466539)) (lf 8855486620552901755048) (lf 107212987596830)) (node (node (lf 156136825651220) (lf 1135039060915486792) (lf 156136825651220) (lf 156136825651220)) (node (lf 112713432342661) (lf 972885282657959972) (lf 112713432342661) (lf 112713432342661)) (lf 66528440148023) (lf 1008913530995081268)) (node (node (lf 92919941079177) (lf 1071941933398343700) (lf 92919941079177) (lf 92919941079177)) (node (lf 12544308438262509879364) (lf 1044942872669454404) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 3293443) (lf 136355549307000))) (node (node (node (lf 13221601413) (lf 7527172396562072010796) (lf 13221601413) (lf 13221601413)) (node (lf 9002857884217955877012) (lf 101164196954120) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 7852597349) (lf 3375457)) (node (node (lf 1543675923) (lf 8265006136212335362102) (lf 1543675923) (lf 1543675923)) (node (lf 16980123837) (lf 738671708118220820) (lf 16980123837) (lf 16980123837)) (lf 139104396091565) (lf 900812289282998307)) (node (node (lf 417827) (lf 1080987070233313366) (lf 417827) (lf 417827)) (node (lf 57729259986953) (lf 1071975469576732708) (lf 57729259986953) (lf 57729259986953)) (lf 206716307144808) (lf 1008911880586788928)) (node (node (lf 15772000427) (lf 1062939682415673380) (lf 15772000427) (lf 15772000427)) (lf 136904298930391) (lf 3326223) (lf 9297942726354516951070))) (node (node (node (lf 9597689991) (lf 810743596075876398) (lf 9597689991) (lf 9597689991)) (node (lf 135801968320663) (lf 1071931485487415304) (lf 135801968320663) (lf 135801968320663)) (lf 16443547813) (lf 3309933)) (node (node (lf 1237015) (lf 1080973874617188416) (lf 1237015) (lf 1237015)) (node (lf 12819292335) (lf 738672806958759958) (lf 12819292335) (lf 12819292335)) (lf 1958119) (lf 918841537910636588)) (node (node (lf 8412490009117514285188) (lf 1044920334828765192) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1679437) (lf 118758396526630) (lf 1679437) (lf 1679437)) (lf 1024123) (lf 112155823800355)) (node (node (lf 1062952877763674252) (lf 10402447408) (lf 1062952877763674252) (lf 1062952877763674252)) (lf 1663131) (lf 3227941) (lf 1080973872335487006)))) (node (node (node (node (lf 1204357) (lf 7084360464600666636328) (lf 1204357) (lf 1204357)) (node (lf 1071961176664260750) (lf 10402529350) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 193520556818512) (lf 3375425)) (node (node (lf 5167489035) (lf 9298122879135705120814) (lf 5167489035) (lf 5167489035)) (node (lf 499755) (lf 882782497476739084) (lf 499755) (lf 499755)) (lf 13282128667113555558440) (lf 3506557)) (node (node (lf 963870385950048390) (lf 1135039060378615872) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 614467) (lf 118758262046756) (lf 614467) (lf 614467)) (lf 68727329169461) (lf 131953073610798)) (node (node (lf 26940786663461) (lf 85221681184782) (lf 26940786663461) (lf 26940786663461)) (node (lf 53331750395977) (lf 1099005860212703280) (lf 53331750395977) (lf 53331750395977)) (lf 16980582641) (lf 131955757965398))) (node (node (node (lf 4630585349) (lf 783720898799976492) (lf 4630585349) (lf 4630585349)) (node (lf 11363716799950764785684) (lf 1099005862830047336) (lf 11363716799950764785684) (lf 11363716799950764785684)) (lf 1925351) (lf 3342663)) (node (node (lf 11745353871) (lf 918833285667848244) (lf 11745353871) (lf 11745353871)) (node (lf 1548349) (lf 8707601871202370748430) (lf 1548349) (lf 1548349)) (lf 7449976939) (lf 131952335372318)) (node (node (lf 1288081172555022350) (lf 1135019264605585484) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 1026930679425286276) (lf 90165322760228) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 136905775538391) (lf 864791194952532022)) (node (node (lf 128104447402121) (lf 882790749182656534) (lf 128104447402121) (lf 128104447402121)) (node (lf 12544308438262509764628) (lf 1044953873959944260) (lf 12544308438262509764628) (lf 12544308438262509764628)) (lf 3514795) (lf 138554572824700))) (node (node (node (lf 7231862348606289805445) (lf 918828887621337132) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11437260579116744491030) (lf 101164197134344) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 7315693605) (lf 3514795)) (node (node (lf 1220629) (lf 918834385179476022) (lf 1220629) (lf 1220629)) (node (lf 1135012671898681516) (lf 118757188304916) (lf 1135012671898681516) (lf 1135012671898681516)) (lf 9298240007368016167116) (lf 92369916166184)) (node (node (lf 1466531) (lf 1135039062526099552) (lf 1466531) (lf 1466531)) (node (lf 57729796874249) (lf 9076843009546522525732) (lf 57729796874249) (lf 57729796874249)) (lf 16712130745) (lf 131954483134528)) (node (node (lf 24741897609229) (lf 101166211096614) (lf 24741897609229) (lf 24741897609229)) (lf 136354476007638) (lf 3490073) (lf 1080962877219045406))) (node (node (node (lf 11208351879) (lf 7527091332868290822190) (lf 11208351879) (lf 11208351879)) (node (lf 9076653869361651826838) (lf 6051171644292049518604) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 7047274567) (lf 3342703)) (node (node (lf 2080563207) (lf 7896125303430559924288) (lf 2080563207) (lf 2080563207)) (node (lf 1564847) (lf 828753600967917590) (lf 1564847) (lf 1564847)) (lf 16175194349) (lf 963877534184423468)) (node (node (lf 30239724216359) (lf 698139315498287116) (lf 30239724216359) (lf 30239724216359)) (node (lf 59928820162629) (lf 107764488110128) (lf 59928820162629) (lf 59928820162629)) (lf 14020088513050138345532) (lf 1008918479804039244)) (node (node (lf 26941189349391) (lf 129752774836272) (lf 26941189349391) (lf 26941189349391)) (lf 8389402717) (lf 3211559) (lf 1080976071358775326)))) (node (node (node (node (lf 1335431) (lf 8265006128515753967656) (lf 1335431) (lf 1335431)) (node (lf 35737416622121) (lf 130852286480454) (lf 35737416622121) (lf 35737416622121)) (lf 1843417) (lf 3522881)) (node (node (lf 11610988683) (lf 7084369478396991160372) (lf 11610988683) (lf 11610988683)) (node (lf 11585104751533025017898) (lf 118756651696140) (lf 11585104751533025017898) (lf 11585104751533025017898)) (lf 132506789404841) (lf 756694358199435294)) (node (node (lf 18790662152) (lf 1008916274136907848) (lf 18790662152) (lf 18790662152)) (node (lf 1728707) (lf 1107975676205858852) (lf 1728707) (lf 1728707)) (lf 139104664576181) (lf 864790095440904244)) (node (node (lf 57727649128487) (lf 85222083657748) (lf 57727649128487) (lf 57727649128487)) (node (lf 5839167571) (lf 127555697705030) (lf 5839167571) (lf 5839167571)) (lf 16980385985) (lf 131956429054048))) (node (node (node (lf 4630683653) (lf 810742496564248620) (lf 4630683653) (lf 4630683653)) (node (lf 134702859493557) (lf 738665108900970504) (lf 134702859493557) (lf 134702859493557)) (lf 1925315) (lf 3277139)) (node (node (lf 11745222795) (lf 131953475616820) (lf 11745222795) (lf 11745222795)) (node (lf 8389140541) (lf 118756785651726) (lf 8389140541) (lf 8389140541)) (lf 1071986469458493610) (lf 1134993975837745182)) (node (node (lf 12819095703) (lf 1080987069562224716) (lf 12819095703) (lf 12819095703)) (node (lf 98531217821732469624815622) (lf 1107975676206039076) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 16577880247) (lf 1135007169977540662)) (node (node (lf 828755251310133384) (lf 747687708499165220) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 12618104422856248672278) (lf 127557845188678) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3227913) (lf 7527046288075924013086))) (node (node (node (lf 2617319431) (lf 9150503889449974857772) (lf 2617319431) (lf 2617319431)) (node (lf 11437512784544503480342) (lf 882780299124572168) (lf 11437512784544503480342) (lf 11437512784544503480342)) (lf 15906709733) (lf 3309923)) (node (node (lf 434197) (lf 1008906378532257846) (lf 434197) (lf 434197)) (node (lf 4362592287) (lf 8707745989688981749780) (lf 4362592287) (lf 4362592287)) (lf 1648378493627318318) (lf 1134999476013858856)) (node (node (lf 88255274414894044026257412) (lf 738675560167014408) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 128107668906121) (lf 1062940778772693030) (lf 128107668906121) (lf 128107668906121)) (lf 16712114361) (lf 918844280247222307)) (node (node (lf 33538124849165) (lf 118758397141030) (lf 33538124849165) (lf 33538124849165)) (lf 778333) (lf 3440925) (lf 7527091324072197799966))) (node (node (node (lf 4899282953) (lf 9150404811357684154414) (lf 4899282953) (lf 4899282953)) (node (lf 136901614297269) (lf 738667307924226060) (lf 136901614297269) (lf 136901614297269)) (lf 7986798663) (lf 3162487)) (node (node (lf 5838921751) (lf 9298077853035035983936) (lf 5838921751) (lf 5838921751)) (node (lf 175926223028284) (lf 828753601907441700) (lf 175926223028284) (lf 175926223028284)) (lf 7986913395) (lf 1116987276527599660)) (node (node (lf 88858040197222780681601030) (lf 85221546786828) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 130305886822541) (lf 129754720993328) (lf 130305886822541) (lf 130305886822541)) (lf 1139544861982818492) (lf 1135019267223158860)) (node (node (lf 61026184060943) (lf 107764488822852) (lf 61026184060943) (lf 61026184060943)) (lf 8389369933) (lf 3506473) (lf 131951999221790)))) (node (node (node (node (lf 1597579) (lf 7896107275837910876200) (lf 1597579) (lf 1597579)) (node (lf 1369129474381414440) (lf 127553751547984) (lf 1369129474381414440) (lf 1369129474381414440)) (lf 843843) (lf 3227973)) (node (node (lf 1171471) (lf 864790090139303988) (lf 1171471) (lf 1171471)) (node (lf 1548443) (lf 6125057700878335901710) (lf 1548443) (lf 1548443)) (lf 136905372803241) (lf 900827138461597726)) (node (node (lf 1269899) (lf 9150548940839411433544) (lf 1269899) (lf 1269899)) (node (lf 97926090784102505085681668) (lf 118759605174308) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 9298276040563618513076) (lf 98966985932852)) (node (node (lf 57727112224777) (lf 85222083919892) (lf 57727112224777) (lf 57727112224777)) (node (lf 16309215443) (lf 1044942872669372484) (lf 16309215443) (lf 16309215443)) (lf 3187075) (lf 1117015865977405536))) (node (node (node (lf 11074084997) (lf 1080963977670213676) (lf 11074084997) (lf 11074084997)) (node (lf 6936804533563976614036) (lf 747672308155727880) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 1597603) (lf 3359063)) (node (node (lf 1171593) (lf 1117024661063794740) (lf 1171593) (lf 1171593)) (node (lf 8389107757) (lf 6125057704176870785044) (lf 8389107757) (lf 8389107757)) (lf 68726792233005) (lf 878296496611885096)) (node (node (lf 1843393) (lf 131955757334612) (lf 1843393) (lf 1843393)) (node (lf 57729259987013) (lf 1071946878650286116) (lf 57729259987013) (lf 57729259987013)) (lf 2039929) (lf 105564055699520)) (node (node (lf 1044936279962452104) (lf 90170355925028) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 118761685926038) (lf 127557845188688) (lf 118761685926038) (lf 118761685926038)) (lf 3244301) (lf 783713202218582046))) (node (node (node (lf 4764852231) (lf 1080987067414741036) (lf 4764852231) (lf 4764852231)) (node (lf 135802102669479) (lf 74772159971336) (lf 135802102669479) (lf 135802102669479)) (lf 16443613413) (lf 3309929)) (node (node (lf 98966046916740) (lf 1135039059707527222) (lf 98966046916740) (lf 98966046916740)) (node (lf 12953575607) (lf 6125057705276382412822) (lf 12953575607) (lf 12953575607)) (lf 16175194287) (lf 864785697394393132)) (node (node (lf 125905424130181) (lf 882790748243132424) (lf 125905424130181) (lf 125905424130181)) (node (lf 127557845983368) (lf 1044936279760633894) (lf 127557845983368) (lf 127557845983368)) (lf 16712016089) (lf 963880284506996808)) (node (node (lf 130303739076749) (lf 1098969578946330662) (lf 130303739076749) (lf 130303739076749)) (lf 1810635) (lf 3408159) (lf 7379562407478526738462))) (node (node (node (lf 13490266249) (lf 8265042160611307880494) (lf 13490266249) (lf 13490266249)) (node (lf 136902151184553) (lf 738667310071709708) (lf 136902151184553) (lf 136902151184553)) (lf 16577798375) (lf 3449251)) (node (node (lf 118209782145171) (lf 1135012667535818816) (lf 118209782145171) (lf 118209782145171)) (node (lf 12953575609) (lf 972868789983297572) (lf 12953575609) (lf 12953575609)) (lf 1108019665060905138) (lf 819750800632234030)) (node (node (lf 100617059377319) (lf 85221547048972) (lf 100617059377319) (lf 100617059377319)) (node (lf 1062970472097464460) (lf 5369282608) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 2072817) (lf 123151745450051)) (node (node (lf 91277957943849737030778894) (lf 130854233006190) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (lf 16980353229) (lf 3244337) (lf 1080987066475216926))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 7527046293573482151976) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 855780147877691534) (lf 1062957274601717828) (lf 855780147877691534) (lf 855780147877691534)) (lf 1843297) (lf 3391803)) (node (node (lf 7453250302387237781643) (lf 131953072963630) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1116998273120764072) (lf 118756651433996) (lf 1116998273120764072) (lf 1116998273120764072)) (lf 66527500509225) (lf 3391869)) (node (node (lf 819742003734659206) (lf 9150593972437638709312) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1597507) (lf 882795691481890852) (lf 1597507) (lf 1597507)) (lf 68727597867093) (lf 918841538044854318)) (node (node (lf 8486322021408760414342) (lf 1098963530625744908) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 15973564558) (lf 129756868476976) (lf 15973564558) (lf 15973564558)) (lf 2040001) (lf 136350381572180))) (node (node (node (lf 872488965) (lf 1135039058768003112) (lf 872488965) (lf 872488965)) (node (lf 16308936883) (lf 130856380489838) (lf 16308936883) (lf 16308936883)) (lf 1990885) (lf 3227975)) (node (node (lf 1215997190170861574) (lf 9298023803242437673012) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 1466523) (lf 738668409583337486) (lf 1466523) (lf 1466523)) (lf 9150634525732254580904) (lf 963877533244899358)) (node (node (lf 156136825651212) (lf 963882476215369804) (lf 156136825651212) (lf 156136825651212)) (node (lf 1026932878649893058) (lf 8560172045895129923620) (lf 1026932878649893058) (lf 1026932878649893058)) (lf 13798705064518622167094) (lf 1116991674574110772)) (node (node (lf 128104447402149) (lf 738675561106538518) (lf 128104447402149) (lf 128104447402149)) (node (lf 12544200348022960848916) (lf 1062957271447371844) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 3326211) (lf 136355549569144))) (node (node (node (lf 11074183301) (lf 900814489111822380) (lf 11074183301) (lf 11074183301)) (node (lf 9002857885867424645268) (lf 74771488702472) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 7047258181) (lf 3408225)) (node (node (lf 5570207763) (lf 1080969475899523126) (lf 5570207763) (lf 5570207763)) (node (lf 12685058221) (lf 972867689397911572) (lf 12685058221) (lf 12685058221)) (lf 132507057627309) (lf 900827139132686376)) (node (node (lf 1351843) (lf 1117024663345496150) (lf 1351843) (lf 1351843)) (node (lf 57729796874309) (lf 1098997067341004836) (lf 57729796874309) (lf 57729796874309)) (lf 16712130805) (lf 1008911876090257472)) (node (node (lf 15772016811) (lf 1071946881670430756) (lf 15772016811) (lf 15772016811)) (lf 136903762043081) (lf 3375385) (lf 7084360459103108497438))) (node (node (node (lf 10134560903) (lf 8264952088618760306734) (lf 10134560903) (lf 10134560903)) (node (lf 9076653869361651925158) (lf 118756383260680) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 1892455) (lf 3244399)) (node (node (lf 2080563219) (lf 9150485886046581620800) (lf 2080563219) (lf 2080563219)) (node (lf 12819292319) (lf 738672807629848598) (lf 12819292319) (lf 12819292319)) (lf 16040911023) (lf 94568939421740)) (node (node (lf 8412526037914533249156) (lf 1062934733338279944) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 59928551710789) (lf 1044953871946678310) (lf 59928551710789) (lf 59928551710789)) (lf 1007723) (lf 112161125466188)) (node (node (lf 8707709974640019669132) (lf 10402529328) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 120960373571738) (lf 3309861) (lf 9150485867354883948574)))) (node (node (node (node (lf 1335429) (lf 7527082322370501181480) (lf 1335429) (lf 1335429)) (node (lf 1071961176664227982) (lf 14496784454) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 193520556802128) (lf 3408193)) (node (node (lf 5167489029) (lf 1080987067548958766) (lf 5167489029) (lf 5167489029)) (node (lf 1007677) (lf 882782498147827724) (lf 1007677) (lf 1007677)) (lf 108807751456828358694338600) (lf 3539325)) (node (node (lf 963870386419851398) (lf 9298276011418640646208) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 680003) (lf 1044925280483147812) (lf 680003) (lf 680003)) (lf 112434528969722038816768052) (lf 1116988376039227438)) (node (node (lf 22542605918217) (lf 1071941932995690510) (lf 22542605918217) (lf 22542605918217)) (node (lf 184723389907016) (lf 107764488208452) (lf 184723389907016) (lf 184723389907016)) (lf 16980582593) (lf 1117010368419266646))) (node (node (node (lf 1409392645) (lf 9150368781461153497132) (lf 1409392645) (lf 1409392645)) (node (lf 134702591025331) (lf 1108013062084804712) (lf 134702591025331) (lf 134702591025331)) (lf 1892547) (lf 3178833)) (node (node (lf 1302671) (lf 7896125296833490157620) (lf 1302671) (lf 1302671)) (node (lf 4362575925) (lf 9002749776382260445198) (lf 4362575925) (lf 4362575925)) (lf 109412288176133265261412394) (lf 131954482855966)) (node (node (lf 1288081174635470870) (lf 8265105227498765598796) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 1026932878448541828) (lf 118758262226980) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 16712130775) (lf 100066497560630)) (node (node (lf 128105521160357) (lf 85222218055702) (lf 128105521160357) (lf 128105521160357)) (node (lf 1761367) (lf 1062968272469459012) (lf 1761367) (lf 1761367)) (lf 3547567) (lf 1135043456478969976))) (node (node (node (lf 1105927) (lf 7896125292435443646508) (lf 1105927) (lf 1105927)) (node (lf 11437512784544503578662) (lf 118759604944904) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 7852564549) (lf 3539297)) (node (node (lf 172051) (lf 7896125297933001785398) (lf 172051) (lf 172051)) (node (lf 1564735) (lf 1044916484390125588) (lf 1564735) (lf 1564735)) (lf 9298240007368016167084) (lf 1008898686447255592)) (node (node (lf 1351717) (lf 10402881584) (lf 1351717) (lf 1351717)) (node (lf 128107668906181) (lf 101166210220070) (lf 128107668906181) (lf 128107668906181)) (lf 136905775456441) (lf 1116998271643877440)) (node (node (lf 26941055082509) (lf 882796796832153638) (lf 26941055082509) (lf 26941055082509)) (lf 136354006221000) (lf 3522841) (lf 9150395795362336374814))) (node (node (node (lf 11208417415) (lf 819750795330633774) (lf 11208417415) (lf 11208417415)) (node (lf 9076653868811560468630) (lf 7231790286609372577804) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 7047274535) (lf 3482023)) (node (node (lf 3691241495) (lf 8265060184905422045248) (lf 3691241495) (lf 3691241495)) (node (lf 1564831) (lf 101165136478230) (lf 1564831) (lf 1564831)) (lf 16175194345) (lf 1008900885470511148)) (node (node (lf 56627600613383) (lf 698140415009931276) (lf 56627600613383) (lf 56627600613383)) (node (lf 44535388872717) (lf 12348686384) (lf 44535388872717) (lf 44535388872717)) (lf 114852565098911132447113276) (lf 131955086876748)) (node (node (lf 26941189316623) (lf 130852286480432) (lf 26941189316623) (lf 26941189316623)) (lf 794717) (lf 3227943) (lf 9150503881753393463326)))) (node (node (node (node (lf 1597575) (lf 1080969474959999016) (lf 1597575) (lf 1597575)) (node (lf 35737416605737) (lf 134150821412934) (lf 35737416605737) (lf 35737416605737)) (lf 843877) (lf 3547567)) (node (node (lf 11610988677) (lf 7527091336166825705524) (lf 11610988677) (lf 11610988677)) (node (lf 1564861) (lf 1062968268711362572) (lf 1564861) (lf 1564861)) (lf 136904835915977) (lf 774708756708950046)) (node (node (lf 18790645768) (lf 131954817794120) (lf 18790645768) (lf 18790645768)) (node (lf 1613893) (lf 882806693040783396) (lf 1613893) (lf 1613893)) (lf 136905641205941) (lf 900827139937992756)) (node (node (lf 57727112241161) (lf 101165472841748) (lf 57727112241161) (lf 57727112241161)) (node (lf 7718232147) (lf 14497022032) (lf 7718232147) (lf 7718232147)) (lf 16712081633) (lf 131956428505155))) (node (node (node (lf 4630814725) (lf 1080962878158569516) (lf 4630814725) (lf 4630814725)) (node (lf 101716973625493) (lf 828752500516749320) (lf 101716973625493) (lf 101716973625493)) (lf 1925283) (lf 3391829)) (node (node (lf 96217938911367) (lf 1080981570393391156) (lf 96217938911367) (lf 96217938911367)) (node (lf 499765) (lf 118759604994062) (lf 499765) (lf 499765)) (lf 1941613) (lf 1134996726899245086)) (node (node (lf 855771350710796430) (lf 9298167931624653324364) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12027736550504384708614) (lf 118758262308900) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 16577781943) (lf 900825489529700416)) (node (node (lf 1044936279962468516) (lf 90170355744804) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 12618104422856248573974) (lf 1062977062656868422) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 3260681) (lf 1080958479172468766))) (node (node (node (lf 4764803079) (lf 9298077842039919706156) (lf 4764803079) (lf 4764803079)) (node (lf 101717107957927) (lf 972885280778911752) (lf 101717107957927) (lf 101717107957927)) (lf 16443580645) (lf 3178857)) (node (node (lf 696341) (lf 131953609834550) (lf 696341) (lf 696341)) (node (lf 4228309039) (lf 118757188567060) (lf 4228309039) (lf 4228309039)) (lf 1648378493627318318) (lf 783720904101576748)) (node (node (lf 99517413531813) (lf 747682759421771784) (lf 99517413531813) (lf 99517413531813)) (node (lf 127557845983428) (lf 1098969576328527910) (lf 127557845983428) (lf 127557845983428)) (lf 136905641238745) (lf 918844288233209928)) (node (node (lf 59926403915789) (lf 1044926383417786406) (lf 59926403915789) (lf 59926403915789)) (lf 761939) (lf 3490077) (lf 819741999237611550))) (node (node (node (lf 9740205152082650513412) (lf 9297978763947629002798) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 136902151184567) (lf 828752500785184780) (lf 136902151184567) (lf 136902151184567)) (lf 7986798631) (lf 3252619)) (node (node (lf 47832447049751) (lf 1008911876090396736) (lf 47832447049751) (lf 47832447049751)) (node (lf 1441187619047702576) (lf 7231871364596804927524) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 7852679251) (lf 1116999921515298860)) (node (node (lf 88859811084653856798556166) (lf 101165472776204) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1062970472097464516) (lf 130854232637488) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 2023663) (lf 117658683621460)) (node (node (lf 61026049777679) (lf 12349300806) (lf 61026049777679) (lf 61026049777679)) (lf 761933) (lf 3359023) (lf 1116979577060229150)))) (node (node (node (node (lf 1335443) (lf 1080973873006575656) (lf 1335443) (lf 1335443)) (node (lf 1466419) (lf 129752774836304) (lf 1466419) (lf 1466419)) (lf 843811) (lf 3293509)) (node (node (lf 25840603750411) (lf 7896071253637961613364) (lf 25840603750411) (lf 25840603750411)) (node (lf 1564851) (lf 738668407435853838) (lf 1564851) (lf 1564851)) (lf 132506789159081) (lf 918841536971112478)) (node (node (lf 4093812749) (lf 1080987069293789256) (lf 4093812749) (lf 4093812749)) (node (lf 97926681079912863791333380) (lf 1044936279626416164) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 1117027414004498612) (lf 107214463991860)) (node (node (lf 57727649128457) (lf 118757658886164) (lf 57727649128457) (lf 57727649128457)) (node (lf 14430134419) (lf 1062957271447289924) (lf 14430134419) (lf 14430134419)) (lf 3195139) (lf 1135030262339436640))) (node (node (node (lf 13221568645) (lf 7527136367765052981292) (lf 13221568645) (lf 13221568645)) (node (lf 9002857885867424759972) (lf 828753600028393480) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 8929278100447367282850) (lf 3359067)) (node (node (lf 1155209) (lf 1135039059573309492) (lf 1155209) (lf 1155209)) (node (lf 1024061) (lf 738671705970737172) (lf 1024061) (lf 1024061)) (lf 13429720636300764741676) (lf 783718705078321192)) (node (node (lf 15033958558) (lf 131956428505172) (lf 15033958558) (lf 15033958558)) (node (lf 40136939708425) (lf 1098968476817162276) (lf 40136939708425) (lf 40136939708425)) (lf 66528440393833) (lf 105558753960000)) (node (node (lf 3154485291) (lf 90170356006948) (lf 3154485291) (lf 3154485291)) (node (lf 135254427492502) (lf 129756868477008) (lf 135254427492502) (lf 135254427492502)) (lf 3162383) (lf 8264925058224903012382))) (node (node (node (lf 2617434119) (lf 1117024660526923820) (lf 2617434119) (lf 2617434119)) (node (lf 135802102669463) (lf 118756383178760) (lf 135802102669463) (lf 135802102669463)) (lf 15906676933) (lf 3342697)) (node (node (lf 10000416900) (lf 9298276005921082507318) (lf 10000416900) (lf 10000416900)) (node (lf 12953575599) (lf 738672805482364950) (lf 12953575599) (lf 12953575599)) (lf 16175194287) (lf 900814494413422636)) (node (node (lf 99517413499013) (lf 85221278531592) (lf 99517413499013) (lf 99517413499013)) (node (lf 1679563) (lf 882796791127900198) (lf 1679563) (lf 1679563)) (lf 16712016057) (lf 1008916280780783688)) (node (node (lf 846771849111306380) (lf 1107976778201088038) (lf 846771849111306380) (lf 846771849111306380)) (lf 1810587) (lf 3440927) (lf 7527136360068471586846))) (node (node (node (lf 900812293645844612) (lf 1080973873409228846) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 864792845495992488) (lf 972867688861040652) (lf 864792845495992488) (lf 864792845495992488)) (lf 15638257831) (lf 3539321)) (node (node (lf 100615985488007) (lf 1080981571198697536) (lf 100615985488007) (lf 100615985488007)) (node (lf 1581247) (lf 8560036937906308562980) (lf 1581247) (lf 1581247)) (lf 2007157) (lf 864786796906020910)) (node (node (lf 127005875314855) (lf 118757658820620) (lf 127005875314855) (lf 127005875314855)) (node (lf 8707854107422429315212) (lf 127550328717360) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 2072801) (lf 123158389325908)) (node (node (lf 96218744414351) (lf 107762541969476) (lf 96218744414351) (lf 96218744414351)) (lf 138553499295948) (lf 3309873) (lf 1117024659587399710))))) (node (node (node (node (node (lf 1106053) (lf 1080958479843557416) (lf 1106053) (lf 1106053)) (node (lf 1071961176664260774) (lf 1071964473856475204) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 193520556818524) (lf 3473723)) (node (node (lf 1155085) (lf 1135002771931168814) (lf 1155085) (lf 1155085)) (node (lf 516157) (lf 1044912086343614476) (lf 516157) (lf 516157)) (lf 13282196222757368004680) (lf 3416479)) (node (node (lf 963857191810515078) (lf 9298167925027583557696) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 565315) (lf 90164651491364) (lf 565315) (lf 565315)) (lf 68727597867061) (lf 963865988708352046)) (node (node (lf 8486322024707295297670) (lf 1107970729880502284) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1949838) (lf 130856380121136) (lf 1949838) (lf 1949838)) (lf 1974497) (lf 138549404860500))) (node (node (node (lf 1409359877) (lf 7084333445201925619756) (lf 1409359877) (lf 1409359877)) (node (lf 1482805) (lf 1062977065811017832) (lf 1482805) (lf 1482805)) (lf 1876163) (lf 3260743)) (node (node (lf 1171595) (lf 7527172400960118521908) (lf 1171595) (lf 1171595)) (node (lf 1400987) (lf 972867688995258382) (lf 1400987) (lf 1400987)) (lf 9150666052579047833768) (lf 1008893184392585246)) (node (node (lf 1302559) (lf 1008918473160163404) (lf 1302559) (lf 1302559)) (node (lf 918844288368394372) (lf 8781532974780047196196) (lf 918844288368394372) (lf 918844288368394372)) (lf 113038991888536552793096246) (lf 1135006073083625524)) (node (node (lf 101716168335497) (lf 747682760361295894) (lf 101716168335497) (lf 101716168335497)) (node (lf 12544308438262509879316) (lf 1071964470836330564) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 3350935) (lf 138554572562556))) (node (node (node (lf 13221666949) (lf 7896107278036934131756) (lf 13221666949) (lf 13221666949)) (node (lf 1499191) (lf 74772159791112) (lf 1499191) (lf 1499191)) (lf 7047258149) (lf 3440993)) (node (node (lf 10134659219) (lf 900819986669961270) (lf 10134659219) (lf 10134659219)) (node (lf 16980091061) (lf 8560027921910960783380) (lf 16980091061) (lf 16980091061)) (lf 139104127590573) (lf 918826693899681832)) (node (node (lf 1368227) (lf 1135039061855010902) (lf 1368227) (lf 1368227)) (node (lf 44535120437257) (lf 1108004266595762212) (lf 44535120437257) (lf 44535120437257)) (lf 136905775554745) (lf 131954281570368)) (node (node (lf 8633859947400709554314) (lf 1107975678689460260) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 136904298930377) (lf 3408153) (lf 7527082316872943042590))) (node (node (node (lf 11208302727) (lf 1080962878292787246) (lf 11208302727) (lf 11208302727)) (node (lf 9076653869361651925142) (lf 1044909887320621064) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 7449944167) (lf 3285391)) (node (node (lf 3691175955) (lf 9298059838636526469184) (lf 3691175955) (lf 3691175955)) (node (lf 1564855) (lf 972867689532129302) (lf 1564855) (lf 1564855)) (lf 1958063) (lf 107213927120940)) (node (node (lf 8412526040113556504708) (lf 1071941932593037320) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 42336231399437) (lf 1071975469710950438) (lf 42336231399437) (lf 42336231399437)) (lf 2072701) (lf 112163272949836)) (node (node (lf 1062952877763625100) (lf 14496784432) (lf 1062952877763625100) (lf 1062952877763625100)) (lf 6510321749) (lf 3326245) (lf 918821191039942686)))) (node (node (node (node (lf 1597573) (lf 810740297540993064) (lf 1597573) (lf 1597573)) (node (lf 26941189365801) (lf 127553751547974) (lf 26941189365801) (lf 26941189365801)) (lf 15101305049) (lf 3440961)) (node (node (lf 5167751181) (lf 1135039059170656302) (lf 5167751181) (lf 5167751181)) (node (lf 516147) (lf 972885281047347212) (lf 516147) (lf 516147)) (lf 13282196222757367775272) (lf 3383707)) (node (node (lf 1543675913) (lf 918844280784126024) (lf 1543675913) (lf 1543675913)) (node (lf 1614019) (lf 1062939679261065252) (lf 1614019) (lf 1614019)) (lf 112434676543674628493180980) (lf 1135002774548742190)) (node (node (lf 57727112241189) (lf 738675560972320788) (lf 57727112241189) (lf 57727112241189)) (node (lf 184724396580936) (lf 118760410644548) (lf 184724396580936) (lf 184724396580936)) (lf 16980517089) (lf 1135024764781297750))) (node (node (node (lf 2483134469) (lf 9297942734051098345516) (lf 2483134469) (lf 2483134469)) (node (lf 99517816152213) (lf 1099008061853302892) (lf 99517816152213) (lf 99517816152213)) (lf 1892515) (lf 3211601)) (node (node (lf 1433743) (lf 1080976072835170356) (lf 1433743) (lf 1433743)) (node (lf 4362575917) (lf 9076536752677232869390) (lf 4362575917) (lf 4362575917)) (lf 16040960235) (lf 1116979577060089886)) (node (node (lf 1288081174635470862) (lf 1080981572004003916) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 12027664485213765386246) (lf 1044925280483328036) (lf 12027664485213765386246) (lf 12027664485213765386246)) (lf 16712130743) (lf 1116992774085738550)) (node (node (lf 128104447385737) (lf 1044920335768289302) (lf 128104447385737) (lf 128104447385737)) (node (lf 65427317907527) (lf 14496170054) (lf 65427317907527) (lf 65427317907527)) (lf 3178761) (lf 7379454321087469649950))) (node (node (node (lf 1006706695) (lf 8265060173910305767468) (lf 1006706695) (lf 1006706695)) (node (lf 11437512784544503578646) (lf 1044936277747367944) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 7852564517) (lf 3162467)) (node (node (lf 5704425491) (lf 1080976072969388086) (lf 5704425491) (lf 5704425491)) (node (lf 4362592311) (lf 1098959680723877908) (lf 4362592311) (lf 4362592311)) (lf 8855504637150434525356) (lf 1008913530189774888)) (node (node (lf 88255274378863047984037892) (lf 698134917183275016) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 119310502109321) (lf 118758396264486) (lf 119310502109321) (lf 119310502109321)) (lf 136905775325369) (lf 1135012670153392192)) (node (node (lf 59926672416805) (lf 91269867552806) (lf 59926672416805) (lf 59926672416805)) (lf 1117015867454570696) (lf 3375389) (lf 9297969747952281223198))) (node (node (node (lf 1122313) (lf 8264961095818015064110) (lf 1122313) (lf 1122313)) (node (lf 106115288719541) (lf 6051207673089068548108) (lf 106115288719541) (lf 106115288719541)) (lf 7449927751) (lf 3178869)) (node (node (lf 5838725143) (lf 1080976073640476736) (lf 5838725143) (lf 5838725143)) (node (lf 1581121) (lf 118759605059606) (lf 1581121) (lf 1581121)) (lf 16175177961) (lf 1008913530458210348)) (node (node (lf 30239724199943) (lf 738675560435449868) (lf 30239724199943) (lf 30239724199943)) (node (lf 59928820162573) (lf 14497022000) (lf 59928820162573) (lf 59928820162573)) (lf 16980549869) (lf 131955087138892)) (node (node (lf 61026184060967) (lf 134150821412912) (lf 61026184060967) (lf 61026184060967)) (lf 8389369941) (lf 3309863) (lf 9298077834343338311710)))) (node (node (node (node (lf 1204363) (lf 9150449844055423057960) (lf 1204363) (lf 1204363)) (node (lf 1369121227842879528) (lf 135250333057094) (lf 1369121227842879528) (lf 1369121227842879528)) (lf 876645) (lf 3178821)) (node (node (lf 13758734477) (lf 8264961099116549947444) (lf 13758734477) (lf 13758734477)) (node (lf 1548467) (lf 6051198666989325418510) (lf 1548467) (lf 1548467)) (lf 136904835899593) (lf 810737553727979550)) (node (node (lf 1302683) (lf 1117002666804412488) (lf 1302683) (lf 1302683)) (node (lf 46734412161093) (lf 101166076182564) (lf 46734412161093) (lf 46734412161093)) (lf 139104664461493) (lf 918833290969448500)) (node (node (lf 26940786647049) (lf 882790749048438804) (lf 26940786647049) (lf 26940786647049)) (node (lf 5839151123) (lf 107757508804676) (lf 5839151123) (lf 5839151123)) (lf 1135043461647171776) (lf 131956429316192))) (node (node (node (lf 9463472261) (lf 9297969755648862617644) (lf 9463472261) (lf 9463472261)) (node (lf 134702591025317) (lf 738665110377365512) (lf 134702591025317) (lf 134702591025317)) (lf 1990851) (lf 3424597)) (node (node (lf 11745353871) (lf 1080987067951611956) (lf 11745353871) (lf 11745353871)) (node (lf 8389107765) (lf 1044913185855422478) (lf 8389107765) (lf 8389107765)) (lf 68726792478797) (lf 1134993975838007326)) (node (node (lf 1581215) (lf 1117024662674407500) (lf 1581215) (lf 1581215)) (node (lf 1646665) (lf 1044925280483409956) (lf 1646665) (lf 1646665)) (lf 16577650871) (lf 900827140743299136)) (node (node (lf 1044928033423917192) (lf 101166076878884) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 135804250415255) (lf 1071984262045827142) (lf 135804250415255) (lf 135804250415255)) (lf 3293449) (lf 6641611579735509680158))) (node (node (node (lf 1543626759) (lf 131952938745900) (lf 1543626759) (lf 1543626759)) (node (lf 105015777091751) (lf 8560172030501967134728) (lf 105015777091751) (lf 105015777091751)) (lf 15638241477) (lf 3211625)) (node (node (lf 5704687637) (lf 1080981570527608886) (lf 5704687637) (lf 5704687637)) (node (lf 4228309023) (lf 1098959680724140052) (lf 4228309023) (lf 4228309023)) (lf 132507192090799) (lf 810742501865848876)) (node (node (lf 95119098552453) (lf 85221278351368) (lf 95119098552453) (lf 95119098552453)) (node (lf 118760746287240) (lf 101166210482214) (lf 118760746287240) (lf 118760746287240)) (lf 136905641238713) (lf 109964249694280)) (node (node (lf 130303739125925) (lf 1062940781927301158) (lf 130303739125925) (lf 130303739125925)) (lf 778323) (lf 3522845) (lf 1080963976730689566))) (node (node (node (lf 11342520453) (lf 7527136368864564609070) (lf 11342520453) (lf 11342520453)) (node (lf 106115288703145) (lf 7231862344203410636812) (lf 106115288703145) (lf 106115288703145)) (lf 6912794663) (lf 3277175)) (node (node (lf 100615985488019) (lf 131954280923200) (lf 100615985488019) (lf 100615985488019)) (node (lf 175926223028272) (lf 747687702794911780) (lf 175926223028272) (lf 175926223028272)) (lf 16577896691) (lf 1135001675037114412)) (node (node (lf 88859811120682653817520134) (lf 882790748511567884) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 990904631520952460) (lf 107756837699632) (lf 990904631520952460) (lf 990904631520952460)) (lf 16510730430) (lf 117660831105108)) (node (node (lf 91277957943850287122169894) (lf 127555698122856) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 1024093) (lf 3457327) (lf 1134993975838146590)))) (node (node (node (node (lf 1597587) (lf 1008898681950863400) (lf 1597587) (lf 1597587)) (node (lf 3691421747) (lf 134150821412944) (lf 3691421747) (lf 3691421747)) (lf 876579) (lf 3342661)) (node (node (lf 9961448981879698046982) (lf 8265006135112823734324) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 1564843) (lf 828752500919402510) (lf 1564843) (lf 1564843)) (lf 9150666052579048063176) (lf 89620801552414)) (node (node (lf 156134677839884) (lf 9150593976835685220424) (lf 156134677839884) (lf 156134677839884)) (node (lf 97926681115941660810297348) (lf 882795691616272420) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 2023543) (lf 963869287243235380)) (node (node (lf 10920940888539839889416) (lf 1044920335634071572) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 64327135158293) (lf 1071964470836248644) (lf 64327135158293) (lf 64327135158293)) (lf 3219847) (lf 1135030259721961539))) (node (node (node (lf 10000375941) (lf 864785692092792876) (lf 10000375941) (lf 10000375941)) (node (lf 9002857885867424759956) (lf 7231871349203642138632) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 1876069) (lf 3391835)) (node (node (lf 9530605704) (lf 7379562420672666271798) (lf 9530605704) (lf 9530605704)) (node (lf 12953559221) (lf 7231862348601457147924) (lf 12953559221) (lf 12953559221)) (lf 139104127639725) (lf 810740302842593320)) (node (node (lf 303139) (lf 136355548954708) (lf 303139) (lf 303139)) (node (lf 57729796874311) (lf 1107975676206120996) (lf 57729796874311) (lf 57729796874311)) (lf 206716307161204) (lf 107215269298240)) (node (node (lf 11745468587) (lf 1044925283906158628) (lf 11745468587) (lf 11745468587)) (lf 135254360342678) (lf 3211535) (lf 1080959578684112926))) (node (node (node (lf 4764917767) (lf 7084360467899201519662) (lf 4764917767) (lf 4764917767)) (node (lf 100617327796375) (lf 1044909887320539144) (lf 100617327796375) (lf 100617327796375)) (lf 15906676901) (lf 3506539)) (node (node (lf 12080816274) (lf 900825484228100160) (lf 12080816274) (lf 12080816274)) (node (lf 12953575583) (lf 828752501456273430) (lf 12953575583) (lf 12953575583)) (lf 1958123) (lf 900827139401121836)) (node (node (lf 125906229502117) (lf 85221278613512) (lf 125906229502117) (lf 125906229502117)) (node (lf 1925323) (lf 882796791798988838) (lf 1925323) (lf 1925323)) (lf 16711884985) (lf 131954818703432)) (node (node (lf 1062952877763674276) (lf 12349300784) (lf 1062952877763674276) (lf 1062952877763674276)) (lf 1728715) (lf 3178789) (lf 7896071241543333707806))) (node (node (node (lf 1006739467) (lf 8265060175009817395246) (lf 1006739467) (lf 1006739467)) (node (lf 1116998273120780468) (lf 8560027917512914272268) (lf 1116998273120780468) (lf 1116998273120780468)) (lf 16040911015) (lf 3187075)) (node (node (lf 118208171532423) (lf 9150548936441364922432) (lf 118208171532423) (lf 118208171532423)) (node (lf 12953559225) (lf 8707610890496253411364) (lf 12953559225) (lf 12953559225)) (lf 68727597867123) (lf 900815593925050414)) (node (node (lf 6715398561535624495238) (lf 1044920335097200652) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1062970472097415308) (lf 14496170032) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 2072769) (lf 16107462740)) (node (node (lf 131403384971431) (lf 107762542051396) (lf 131403384971431) (lf 131403384971431)) (lf 6510338135) (lf 3424565) (lf 1135039058096914462))))) (node (node (node (node (node (lf 1138821) (lf 7084333443002902364200) (lf 1138821) (lf 1138821)) (node (lf 1071952929991475342) (lf 1107993270875504708) (lf 1071952929991475342) (lf 1071952929991475342)) (lf 1585320401457348688) (lf 3350935)) (node (node (lf 3020005387) (lf 1080981569990737966) (lf 3020005387) (lf 3020005387)) (node (lf 499763) (lf 1107962482066325516) (lf 499763) (lf 499763)) (lf 13282196222757368004648) (lf 3441021)) (node (node (lf 963870386419851410) (lf 1117024661869101120) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 581699) (lf 90165322580004) (lf 581699) (lf 581699)) (lf 66528305913909) (lf 1008901984982138926)) (node (node (lf 1384489) (lf 747682759824424974) (lf 1384489) (lf 1384489)) (node (lf 15973564558) (lf 1062977062656868400) (lf 15973564558) (lf 15973564558)) (lf 1974465) (lf 1008923977362178134))) (node (node (node (lf 2483101701) (lf 7527055302971760164908) (lf 2483101701) (lf 2483101701)) (node (lf 64324987297813) (lf 1071984265065775208) (lf 64324987297813) (lf 64324987297813)) (lf 1876131) (lf 3293511)) (node (node (lf 1171591) (lf 1080973873811882036) (lf 1171591) (lf 1171591)) (node (lf 855787295240175770) (lf 8560027918612425900046) (lf 855787295240175770) (lf 855787295240175770)) (lf 9150666052578913616040) (lf 1008913529518686238)) (node (node (lf 1288063580368977934) (lf 131955086229580) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 8412634141899923931268) (lf 9076680879959936892964) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 16712130803) (lf 1135006070465912884)) (node (node (lf 128105521160359) (lf 85222217875478) (lf 128105521160359) (lf 128105521160359)) (node (lf 12544308434414017740820) (lf 1098986069003206724) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3449251) (lf 138554572243011))) (node (node (node (lf 13221798021) (lf 1080973873275011116) (lf 13221798021) (lf 13221798021)) (node (lf 65424633159703) (lf 1044909887320358920) (lf 65424633159703) (lf 65424633159703)) (lf 7315693637) (lf 3490145)) (node (node (lf 14161191059) (lf 8265042165009354391606) (lf 14161191059) (lf 14161191059)) (node (lf 16980091053) (lf 747678905225494548) (lf 16980091053) (lf 16980091053)) (lf 139104127393965) (lf 918841537642201128)) (node (node (lf 1400995) (lf 1117024664016584800) (lf 1400995) (lf 1400995)) (node (lf 57729259970569) (lf 8707908128071660404772) (lf 57729259970569) (lf 57729259970569)) (lf 16712130793) (lf 131954280783936)) (node (node (lf 1417261) (lf 91269867372582) (lf 1417261) (lf 1417261)) (lf 123159866687688) (lf 3424537) (lf 810734799982854174))) (node (node (node (lf 10134610055) (lf 9297969756748374245422) (lf 10134610055) (lf 10134610055)) (node (lf 9076626847213796245654) (lf 1044953869933412360) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 7986815079) (lf 3309935)) (node (node (lf 5838659603) (lf 918839882737614912) (lf 5838659603) (lf 5838659603)) (node (lf 12819226783) (lf 8560027923010472411158) (lf 12819226783) (lf 12819226783)) (lf 132507192107241) (lf 963864889196724268)) (node (node (lf 1368103) (lf 1098963530357309448) (lf 1368103) (lf 1368103)) (node (lf 59928551710733) (lf 8707908129171172032550) (lf 59928551710733) (lf 59928551710733)) (lf 14020088513050675216444) (lf 1008918477656555596)) (node (node (lf 1433647) (lf 127553751547952) (lf 1433647) (lf 1433647)) (lf 6510321741) (lf 3162407) (lf 7896125284738862252062)))) (node (node (node (node (lf 1204359) (lf 7379517376979811090472) (lf 1204359) (lf 1204359)) (node (lf 35737416622125) (lf 129752774836294) (lf 35737416622125) (lf 35737416622125)) (lf 1843421) (lf 3506497)) (node (node (lf 9887797121270128132100) (lf 9298276001523035996206) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1007679) (lf 1044912086343794700) (lf 1007679) (lf 1007679)) (lf 13282196222757233557544) (lf 109964249595939)) (node (node (lf 18790662164) (lf 963880277192114248) (lf 18790662164) (lf 18790662164)) (node (lf 1663171) (lf 1098968476816900132) (lf 1663171) (lf 1663171)) (lf 139104933028083) (lf 819754099167117364)) (node (node (lf 26940786663433) (lf 747682760227078164) (lf 26940786663433) (lf 26940786663433)) (node (lf 1728595) (lf 14497022022) (lf 1728595) (lf 1728595)) (lf 16980517057) (lf 1135024762163740739))) (node (node (node (lf 4630618117) (lf 7527082324569524437036) (lf 4630618117) (lf 4630618117)) (node (lf 103916265447573) (lf 7231754255613330292744) (lf 103916265447573) (lf 103916265447573)) (lf 1990891) (lf 3244369)) (node (node (lf 96217938911371) (lf 1008905279020630068) (lf 96217938911371) (lf 96217938911371)) (node (lf 532541) (lf 101164599607310) (lf 532541) (lf 532541)) (lf 16040943787) (lf 1116999920575774750)) (node (node (lf 10671546511) (lf 9298122895628379537484) (lf 10671546511) (lf 10671546511)) (node (lf 12027736542807803314182) (lf 1098968476817080356) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 136905775308983) (lf 1135007172595253302)) (node (node (lf 128105521160329) (lf 1071941933532561430) (lf 128105521160329) (lf 128105521160329)) (node (lf 65426780905495) (lf 127550328799302) (lf 65426780905495) (lf 65426780905495)) (lf 3211529) (lf 1080956280149180446))) (node (node (node (lf 1543577607) (lf 1080976072298299436) (lf 1543577607) (lf 1543577607)) (node (lf 11437512780695877238806) (lf 882780298453483528) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 6778560549) (lf 3260771)) (node (node (lf 172037) (lf 9298077847537477845046) (lf 172037) (lf 172037)) (node (lf 4362592303) (lf 118759605043220) (lf 4362592303) (lf 4362592303)) (lf 1957999) (lf 131952670957608)) (node (node (lf 88255274414891845003001860) (lf 698136016694919176) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 128106595131529) (lf 1044926379994775590) (lf 128106595131529) (lf 128106595131529)) (lf 16712114409) (lf 1135012667535679552)) (node (node (lf 59926672416781) (lf 91269867634726) (lf 59926672416781) (lf 59926672416781)) (lf 136354476007624) (lf 3391773) (lf 7379517371482252951582))) (node (node (node (lf 2751537159) (lf 1080963977804431406) (lf 2751537159) (lf 2751537159)) (node (lf 101717107974313) (lf 6125057699778824273932) (lf 101717107974313) (lf 101717107974313)) (lf 7449927719) (lf 3277173)) (node (node (lf 3691175943) (lf 9150503900445091135552) (lf 3691175943) (lf 3691175943)) (node (lf 1441187619047702576) (lf 747687701318516772) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 132507124990184) (lf 131952939393068)) (node (node (lf 56628540203047) (lf 747682759690207244) (lf 56628540203047) (lf 56628540203047)) (node (lf 59928551661581) (lf 127555697705008) (lf 59928551661581) (lf 59928551661581)) (lf 16980549821) (lf 1117004870861127756)) (node (node (lf 34637904994319) (lf 135250333057072) (lf 34637904994319) (lf 34637904994319)) (lf 761941) (lf 3326247) (lf 1008893184392724510)))) (node (node (node (node (lf 1335435) (lf 7527172394363048755240) (lf 1335435) (lf 1335435)) (node (lf 1369129474381430824) (lf 14496784464) (lf 1369129474381430824) (lf 1369129474381430824)) (lf 827427) (lf 3195205)) (node (node (lf 918828891447050372) (lf 7527136372163099492404) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1548459) (lf 6051207674188580175886) (lf 1548459) (lf 1548459)) (lf 136905372803273) (lf 864780749256523806)) (node (node (lf 1269907) (lf 1080981571735568456) (lf 1269907) (lf 1269907)) (node (lf 55531042086981) (lf 101166076264484) (lf 55531042086981) (lf 55531042086981)) (lf 1135043461982863588) (lf 918841538447507508)) (node (node (lf 57727649128485) (lf 85222083837972) (lf 57727649128485) (lf 57727649128485)) (node (lf 102158438002440724053245970) (lf 118760409710660) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 3162371) (lf 1117015860944044099))) (node (node (node (lf 10000343173) (lf 7527091331768779194412) (lf 10000343173) (lf 10000343173)) (node (lf 134702591025301) (lf 738665111048454152) (lf 134702591025301) (lf 134702591025301)) (lf 1990819) (lf 3539285)) (node (node (lf 1171597) (lf 9298167918430513791028) (lf 1171597) (lf 1171597)) (node (lf 499757) (lf 118756785913870) (lf 499757) (lf 499757)) (lf 68726792429645) (lf 774711505823563816)) (node (node (lf 1843359) (lf 1135039061183922252) (lf 1843359) (lf 1843359)) (node (lf 44535120453701) (lf 1062939679261327396) (lf 44535120453701) (lf 44535120453701)) (lf 9150697582724241866934) (lf 918839888039215168)) (node (node (lf 1044936279962468488) (lf 882795697320525860) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 135254427492562) (lf 1108013059601662022) (lf 135254427492562) (lf 135254427492562)) (lf 3326217) (lf 7527055295275178770462))) (node (node (node (lf 2617368583) (lf 1080981569856520236) (lf 2617368583) (lf 2617368583)) (node (lf 101717107859607) (lf 8707745983091911983112) (lf 101717107859607) (lf 101717107859607)) (lf 15638241445) (lf 3228009)) (node (node (lf 5704687637) (lf 1080987068085829686) (lf 5704687637) (lf 5704687637)) (node (lf 4228243487) (lf 1098997066267262996) (lf 4228243487) (lf 4228243487)) (lf 1974511) (lf 819749701120606252)) (node (node (lf 99517145063557) (lf 101165472743432) (lf 99517145063557) (lf 99517145063557)) (node (lf 127556839309448) (lf 118759605190694) (lf 127556839309448) (lf 127556839309448)) (lf 136905641107641) (lf 963880277192015907)) (node (node (lf 130304812884133) (lf 1071947981182058534) (lf 130304812884133) (lf 130304812884133)) (lf 12765696389844770111562) (lf 3359007) (lf 9297978755151535980574))) (node (node (node (lf 13490004101) (lf 8265006131814288850990) (lf 13490004101) (lf 13490004101)) (node (lf 136901614280873) (lf 738667309400621068) (lf 136901614280873) (lf 136901614280873)) (lf 16040927463) (lf 3424633)) (node (node (lf 118208171532435) (lf 1116998268757901376) (lf 118208171532435) (lf 118208171532435)) (node (lf 175926223011888) (lf 747687703466000420) (lf 175926223011888) (lf 175926223011888)) (lf 16577880243) (lf 810743601377476654)) (node (node (lf 88859811120685952352403462) (lf 85221546967052) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1062962225558880396) (lf 107757508788272) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 2072825) (lf 123156241842260)) (node (node (lf 91277957943850287122169870) (lf 129754721378412) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 15101305037) (lf 3178801) (lf 1080981568916996126)))) (node (node (node (node (lf 7158066364012550996100) (lf 1080981569588084776) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12282405043) (lf 127557845606504) (lf 12282405043) (lf 12282405043)) (lf 106994141370981130044981282) (lf 3162439)) (node (node (lf 1215988393071165446) (lf 1080969475765305396) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 1564827) (lf 7231862345302922264590) (lf 1564827) (lf 1564827)) (lf 9150666052579048063144) (lf 86867056287774)) (node (node (lf 156136825323532) (lf 9298167929425630068808) (lf 156136825323532) (lf 156136825323532)) (node (lf 97926681115943859833552900) (lf 882795692287361060) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 66528440377399) (lf 1008905283517022260)) (node (node (lf 101716168335525) (lf 1062934734143586324) (lf 101716168335525) (lf 101716168335525)) (node (lf 64327135043605) (lf 118760409792580) (lf 64327135043605) (lf 64327135043605)) (lf 3260675) (lf 1135030264486920288))) (node (node (node (lf 11074117765) (lf 1080969475228434476) (lf 11074117765) (lf 11074117765)) (node (lf 9002839869819446395028) (lf 972868788104249352) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 7315726437) (lf 3318163)) (node (node (lf 1204243) (lf 7527136373262611120182) (lf 1204243) (lf 1204243)) (node (lf 12953559213) (lf 738671707447132180) (lf 12953559213) (lf 12953559213)) (lf 132507057823917) (lf 864783498371137576)) (node (node (lf 319523) (lf 138554572243028) (lf 319523) (lf 319523)) (node (lf 44535120453641) (lf 1044953871812460580) (lf 44535120453641) (lf 44535120453641)) (lf 206716307161192) (lf 963875884313002048)) (node (node (lf 11611234443) (lf 1044925281758674980) (lf 11611234443) (lf 11611234443)) (lf 123709622509769) (lf 3244303) (lf 9150368773764572102686))) (node (node (node (lf 4765048839) (lf 7527082325669036064814) (lf 4765048839) (lf 4765048839)) (node (lf 105015642742935) (lf 1062924286098456584) (lf 105015642742935) (lf 105015642742935)) (lf 16443547845) (lf 3244397)) (node (node (lf 12080816260) (lf 8265042170506912530496) (lf 12080816260) (lf 12080816260)) (node (lf 1581247) (lf 7231862349700968775702) (lf 1581247) (lf 1581247)) (lf 16040943791) (lf 918828892922937388)) (node (node (lf 8412526040113757855906) (lf 118757658787848) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1663115) (lf 1044926379994955814) (lf 1663115) (lf 1663115)) (lf 136904835801273) (lf 1117002671837872200)) (node (node (lf 1062944631225090188) (lf 107762541953072) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 1728667) (lf 3195173) (lf 8265042151815214858270))) (node (node (node (lf 9597722763) (lf 1080976072432517166) (lf 9597722763) (lf 9597722763)) (node (lf 1116994424628740264) (lf 9076536751577721241612) (lf 1116994424628740264) (lf 1116994424628740264)) (lf 16577781927) (lf 3219847)) (node (node (lf 118209782210711) (lf 9298122889031309770816) (lf 118209782210711) (lf 118209782210711)) (node (lf 1581245) (lf 9076545771971115532324) (lf 1581245) (lf 1581245)) (lf 66528306159701) (lf 900827139535339566)) (node (node (lf 8486322024707362447522) (lf 1062934733606715404) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1949898) (lf 127550328799280) (lf 1949898) (lf 1949898)) (lf 2040049) (lf 16106815555)) (node (node (lf 131404458746023) (lf 118760410406980) (lf 131404458746023) (lf 131404458746023)) (lf 6510338079) (lf 3359031) (lf 9298275992726942973982))))))
set_option maxRecDepth 524288 in
private def p19302 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x5459a8b29162e003c2ad8b3300ca2bdc0308aa3160e07ac0258475027e06bc1a8818502ee185e12285e786020a022dacc2d163d003e59a80151652003c57b8475146e16d458380671546012c0c786170bce19f42d68c8f00e5185e09f818f18ed16d651b8ae3166631ec0078b2915ee012c30b807308ea0c1c2db85b50c0e18fc31485ed066203c46414c7d88aa114c63e8b1e801f28dc0358ae3000a003c08680db158132ae22884ad09ce1332654c4131871329e09f80bb017229e4551807d03d6015c0bb8c69989a028200acb351912005262dc2bf03b500565948015146e2cd458b8ca718d22b8c6408af7035e01ec0d7847500be04fc64680b9048a2c1c55181eb18b531a66348ca786a22cca634c05d035e0c1c03d800b004200ec01b8035163e2b0453c80c101722c1c5518ca715ee11ec0c184a318a2096421e8b3b167a0e7c6348c54991b32341214ca788ea017c09f830700fa07ac62785a30b42166c303863f0cfe18a42f685bd066205dc079809c86530c34194418588ea017c18381850bdd329605084d58ce2188a0e1c49f0876070c26a8208994702e455145f78bee179a650c4eb1671327e1ee83b6992b0c340208c94993b0ed412d810699370d6c1c14c99895212ea64bc307048e31546418c6398c6189a64ac371064d31f61cf8b3a981f11b461c4015966a00546448c7d192a303a62dc17718b617ba64acc7d030e10f423d849f0946325458f844709da2cda64ac34b1665324e209867898fb2ca4599841318f90616303862906620eac1e54015966a06146448015192611ec6074c9388a2061c6434c79828a060a00acb29166e061c58b8015181f2bdc30bc18f160d095611b851a802b014c183814508f6303c0c1818115c6096412a8b3d18aa188433f861716660c1c63d810d1582005458f831b88aa31e200ac9bb06360d841b78a79007a037c06d8bcf002a025a648c2590305061659a818515ee2ca46458c8f98f62cca646c1350501061659a81851913156c58b4185966a11ec0c2845119122c5a63cc30d18f1322e23a86789913069c643c4ed093d321622a8328830b2cdc5948b33030a2cd263cc04518f1320e09f847502e9320623d8c0e830b31ec0c28b3d18eb11c433c418598ea2bdc0298c7b00e616dc3038669030a096458b4c7d98f619e20c2c47b028a06140f38c7d08da31fe2b98b3898fb15cc59c84d18952134263ac05318f631d40394c7b804200a458f830d08aa31e61a5832898ef07ac0b94c758b6e181c3148c3a8a4b13c42924c7388220f22638cb3318df10441e74c6d8a720ed4635c411079931a618e8c6797e61882632c005001e036a631c63f0bd93186622861498bf30e4611865298bb07b40b94c5b8c0e18a461c432d860e0cb262cc45f185919ae186866a847f091c11f4c57804e008c53c4c5588e20ebc19842698c7e16d2133c267053609a2629c4530aa6128a628c4530aaa128a627c05500fa000a11fc13f047d31362f586718ce616fa121c009000a040a11fc46b00b605d2085c243052a08fa083c10b001e041a291c467088213c424286530cfa19c42914c1785a20ffc60b4c4b86b60e0247cc5050a0e23e2245c4690915312617182e70309311e06281048cb7181c32d4c458cfa187c61c414d827a00b40e9814c988713d428d4c4188fe061261fc2db17ed30f60a381bf003d19e60298678987711d461cc307065d19be332866e986f051423e843a986b18442d64c33834a11f403281808bbf01cc2ef867f0b5d17e633985f8986312240b986110ca517de33e85f6985f308c3154679860e0cbc039861f0cfa16b231ac6790c6930b6186834d00760ca2615c307027e179c30f81750a420cc2614c34b09390bbe16782ee984f190c2024677855e0bc22d3c5a70ced3096182831a984719f430f4c2187b60f841ba4c1f827a053260ec30508860d0c18d4c1b8b72178260cc0c501b5305e60b840489730b54075812a85730ae425c8568982f0bcc60ac6470c92183a06ec0dd0012037a2cec0030b3a166a2e3c6790b8d304e1748574982311541914c0f828a095c0d38182981b11140a64c0b843e098a604c0c50211301e1868143008e007a4c5c98b07c530162f28654980718fc30d45e58cfe177a2d2c5a50bc9020e08c808297f30fdc1ad83748baf2fe42eb4c01830a11f423f857497ff11fc0c14bfd828a06125fdc0b504112fe6346864097ef06f410445b98ce616e25facbf50af6161449b4bf5926215e4499465f8ce6197a5f9c67f0c2d18e6346863897e3173c3214bef8c3618fc2f145fd8bfa19e42e84bed8c2e19fc32a4beb8a0a0ad42b34be98bfa19e434344a7837a0812252c4a50842129a5f3c2f70d112f9604284b317c12f7e1598bde97c7051c0a482a697c306f40f04bc58ac22f125efc56107ea14142b34bdd978e0bc25edc60b0b9f1a142e74bd9978e0bba5ebc15317ab0b0c0ed4bd3861e0c441f14bd187220ec25e7c21f179b06f416182a697970fd40904bc98192043a5e3c6830c152f161fa85668cd7117c194464d8bba184633e85e68b5716ac30845998b32193420f45f58cd617d22f9c68d0be51a0e3428682978718245e0c68d0bad174e04281e08b530b0c0ee42f78b52174a17ac2f7050a0bd25dfc3eb055e0482205c3ff05a204aa204c40b07a210225dec35d06fd) (ReplayFast.packedGroup 6 0x107a1ebc63b07ad168e31e83d6872f18c41cb42918c0a0a422cfc6030521000e2cf80028b2f165c00145a18b42000a2cdc5a30005134602c8c0e890f017c6414483828a30ca0a6c4490299107602f8c3a86570c3460841c5828e07120c0c145030105fe0a2817e82cb050c0b241638286058a0afc14302bd05860a1816082fb05140be4325861a0c92193c30d065504ce08a813286470aec5e2427f861a0c9a129c30d064508ae0358616842f01ac64040c780b2017c54c400f818e2ca40078059194507ee00f842b030107960c2861483bf089406e418383be0a5c0f240318322196a007c0c7001e2ca4129803103060cd419c8b33163e316459d853b09a1060e5998b0704a616d40078b2908d2085c59e818315ee0644615867d0ca612220c1c03104a62c5c063800f0a762cec0318539137605140d28257050209fc0be818305f20bf4115847d03f5085e2da8b17001e2ca423480c7166a2bdc0c8865b18fd00c6129800f165211a418380c715c6085c56080c1162e2ccc018833909062c7c62c8b3b0a762cf459a8af7027e02e405d8aa314f200ac62785a1160e18fc2f6866280632c1c571821715822ccc2da8b170182094c29c800f165211a418380c71376121c57b861b166a06943108627167a19fc31f853b0b36199c59d830118b20a0c58f8231006207fc59c80b901762a8c53c8c4f03e210742694217960e094c29c8217066a31c210bcae3042e2bdc24385b51665121e594800f032211a418385c10c0e17bc64180f10662189c31f86590cd1085e1298b170a72031c0d28b35042e2cf2129cb33162e1574129432f88b63252129c253001e2c1c0c88b29065e0cd42da8469060e0f2c1d584870ca619f430f8332865f2c1c2da8253001e2ca4234830703220cba59bc2e1179d094e0078b29018e2bdc0328b37066a0ce458f803b00f6069458b41ff834a01940a28c3308fa07f40ff8252966f2bdc0078b2908d22c5c30d86270c7e1964599800f0b6a121230dc0c7166a2cf40d28065028a003c5948469060e0cc462a83ab15c6095c0c1817d08fa186c59c4b3580ca06942dd4669801e11a43344a378c0e17ba334c1910911094e0c18253054d16d6063800f087a110c2da4663827e05cc0f68c7e8cc30d6c1bc465b827e07b46184633895a2ef20fdc2a703f60e1230dc1e7020e04940548aa3181e188c33880a28c2f05141308bfe8bf7079c0838125014509660a2825908fe05fa2fbc35b06fd037e11780de8b7705142dd45458aba31aa245c6850c6509562a28254818f031c583431d860a0c720bac13f02e90cbe197848a8bd301ac0a2826118811706314800f0b7f11a461c445f827e317210bc00f0a762cec11b83010505031e5998a37001e066c5948341018e2c5c2a68557167a2cec22f85be818f28dc5948053001e0d042348307018e066c10b8af7162e31cc1d583310c4e18fc2f68617190516fe220853b0915117e029800f068211a462f432f8ca619f430f832e84ab13d422f8254842f2ca451b8053001e0d042348307018e066c0a28b1718e60eac19886270c7e17ec2df8ae300d6095c140817d05da079c10b45bf801e2ca42348307146e0d040298c7307560cc4313863f0cb22c5c0a280c7033612040868ac118de0d5c0228c6501be08dc59d8441091614ec59e85bb88fe3242063c00f090206e42ae800f090206e40638ae3036a28dc594830708d20d040298c6f06ae16fc1d583310c3e19f42d685bb1582011460c45bf84ae041c09b83c88b77014c00783410336009403944d198da2cf2063ca37021a2b0402780e1001e12040dc81b516520c1c234834118de0d5c0228c7307560efc198861f0cfa16b426880db018e0ef2268c045028a003c0cd89bb08fe01cc62b8c6501be09d409d80b7189204ca25dc5b70cb61222252c65b0b6d00562728c12801f2cd4644801500962ca41838b350b7628dc031806500c22b8c57b8aa3027e11d4007847708f22ce459e81f3075e091c25d400f960e16ec51b8b17166a003c59481af066a128c2288b37094a00540308aa300ca2bdc0318ae3009632840f58475027e0c1c26886630cd219cc30386230bd61704199817701e6028a2ddc015000a004c594800f066a2cd419d8c85163d005659a8c89002912ee63d81768637112c1cf850a802b2ca458b80151665061633e85ba825f19cc3314015860e003c19a8b35160e00540d78c7700f62b04010803b006a2c7c53c812f08c611ec23b847915ee2ce459e81ed030a2b8c6468245194d061609f830700ba030412381770bd219fc2cd8c4f194504be0078335166a1294251843d08a22cdc0e7836f030a186c31f8661097612a46504015946e2cd4007833b163e0c6c56085f708f62bdc583818f021a2b8c2318053027e11dc59c81ed02e617ac33985bf08aa0cd4194804114f20054092812f154601f404e4015801e0cd45838a3706762c7c59a84550bee11ec57b847716720c6c560818f021a2b8c194800908c6014c09f81ed02e617bc3038629002917de51b8c7d166a003c19a833b163e115425181a7030e014c1948041017a002457b8475060e04bc1218105048a0eac63d8c82842b17dc10a4c7d966a003c19d8b1f06362b040868ae298f717bc3038629066531de01b807a830b115458f843d18fa00c418f4015860e04141d58332801f)) (q (ReplayFast.packedGroup 6 0x188c2ce85c1005e17bc579409b891e01640078307001207a402d813f08ea107431086230c52170451b84d5017619d407580e302ee07ac04d8a710b3a00bc58185ef8cd2193a292c44b0639135620e86230ce2016456d81eb014201f425fc0bb14d9123e02d8af5160a07ac0048ae100aa003c0f480bb14ee01f455c822b81420614315838a8283061c0d7814115e201643248b00828306bc58a40f3817629da02dc1e9001203cc54b8a99154e016c2358a9b0322050440c87ad01e204dc0ba8aa5079a184429c822a828303cc54c81e9154e2a6c007819108d601d4550841d0c46308c2e08653071619fc244836115522a7a079c1e90012003c07980bb14fe015440786730cfa050457d8a6f15de11a403e8c390c4619c42e0809f01420e2c076820d06c2196c1b68917108a00ec57e84bf04fd05061838055027e18f420e86750c42189431480eb01c603b42f78a3702ee07ac04d8b0b14e216742478021160619ac58781410a720f2c5844141923215242928b1081e707a4004800f14fe01540d9818700ea02ec26a80f3065a188c61185c10ca6050457d8a6f08d2123c579838b09120d8455441418b3e03ac33a40f380aa0ebc0a080f315f62bfc234854d18721a161e6862308061a12079c59f01e619d226acb2d15ea2c1453b846b09a9203e4078ac10f5b206407687ac901f2064078880e95830b8c099424783d605ca0f4c2470832003c0f4803b18960c9255cc36106d62c74327c03b08aa09fa31fc4db0709135603e84d48c7b11ac23a8b2c89ab07ac3284247801e13541238aa489ab18fc01d806500f606a43274247801e18fc0048b190c9e2b9422a81af00aa02ec5848a7b00fa2b041238af9168a11d40f583af01421354199424788aa2b0402a8af503d62ae459882470c792b0623c854b09452ae623184730946152c5984aa9887a09fa53fcad900ae2b845738adb0322192253cc4eb093919f658d8af103222c022dfc4131849123e017846903de319c198448d805e07bc2348c60878f29b45738ae115be11a402c802f18c207ba115c6530237123c209848c818f26e41f14009801e018c0638009004200ec01a811b0cfa041409285bf078e08ac5348a9f06d605c410b8a9c82e32a6420e81710c4508ae02c867514f208ac23d818103ce028c2de867117e6188c61c841308e22c9c53f8aa386d6309253cc05914de2bcc32d807d013e26fe2de867117e6188c4ddcca918490f1e063800900c6041409b83c7165519f608d80c70076003c20c863e8237003c063803b006a07a4010811b154e29a454f836b03de079630c81718b820e2a08dc5bf00c6031c0048109048a0414092800f007600d40f4803700420e1462581710456095c23e818103ce2c5402c811b014611a43388623187105c60b8867300b219d45378af315f601f40f781e5013d19d602c841d0c4619c404f80a300fa07ac5384673965a2bd40c88b0482e305c440b859f0cb729bc1b58af28b7f01d4063459b97da19fa1d6cb1306d629ca0f4c1e9165a0d0c58e40c780c601ec0638187035206bc5788a9d16022c5423a81eb00ae05cc2f58671014201f405d8a72818f018c007807b0176061c1d680c7034a2a7458d8b1508d2016432b8c390a72188c2e0838d08060f3458c40c7830e05c42cd85bf018e100c29c83cd0281166e577859b0b3e196c1228c08818f031c32b8aa6818f031c324865715f5166e063830715362bbc538813f083a167c03e802b0c5209142cd80bf021119a61b0838a875b018c03d81870176003c33e86750ce605c419e80c715f60eb453e45bf8b7e2a8454c8669083916fe1c6862b0c22308c2df8b2d083a2bea2dfc68d15ea031c2df468d80ae07ac23581728d0b17041c6467f8886122233ec1a516360cf458a4675954e0cf45504673960a0cf45854669985e0e32333c05703d605cc62680a28b3f10746318486883310442ac83cc875b07ac03e84750ca105c65508a7700fa2bd458281eb00ae106405080c50ce204242f5824502e107be1b58c1c83d30cf419b8b228283031c5528b090c922be208dc30701c22c2c55389bf169229f4562805908e201f40158c390c4618a433880a1013e07a40f78125020a02fc2cd81410eae0eb409585d90236167a32bc469091a194c32b8c230b8230e41c5805906c229a41b5836d153e2aa4332c45b04fd198e015859c8cbb0f741c04419960a2a8457a8abf14ee04fc0f58057005601f405085bd0ce217ac0b88173048a106408480bf0b39196e0638abb152a2ae4324c41d08ea07ac3244651814231340b9464f96560cf459f46498c5228dc0b9464788fa060231fcb2b066e2c8231ecc6902ed18ee12281068c630f641c0462f87d61012018c46b0061148e29d85228c4f0514600461f80be325a30dc30718a9185e09e8c0c8573158415c461388aa30a22b5c5610ad5054609e8150829f04f40a74319860a0c6218fc305063d05de09f817682e304fc0b84331860e0cc20b9c13f02e5181e2b08bea8acf15842b34333860e0cca2b4c5610ad1175630985d48b97184c2e546058c92191a2e4c6490b91166e303859a8b6f181c2db45a18c7e1682301c63f0c4d168e34285a28b3f1a142cf43d78d1a0f5a2ffc68d0bfd0e5e33283968bdf199433a45c18ce618ba2cbc67d0b2d12ae32e84aa883f194420f45b58c9e) (ReplayFast.packedGroup 6 0x19ce1f585b08ce303dc07e801e86e70c3418783728a3f144428a843a89ff147c27f853c8cd72fc42024669825a175e2eb84048cc72e84532833b175d196e19b83451491195e1c883a484171394103c20b053a081a23fc52b002905fe23f817e8c9f0fa430345c580d205f22d0c0c90b890ae61f882b88b3f14242cf441f8b42107a324c68b09a9191e15a85090acd189604986248c7b06f405684e505d2082231dc15304711896048801e8c47116c194462197b2159a2cfc2b50b3e159a2fdc47d02fd17d60c58b4e8be3175431b45ef8b5619ea2f3c2bb07ea12cc2b445c982a608ea2e2c4fb0479092e0b4824a8b7b01a400f45b181a204822cfcbe90451166e120854585420772292c3ed0a06159a26ac50306450936078824c89a7173c2e244d183b6070426444bf88ae057a25dc44f025d05ce23a8172895f177c097429180d2026a0fbc0270bbe12120bac46b00a202840ba821d05a607dc2fa8290891f0e7c292406580d201921e3c043078d077e0ef814e891b01ac12b8c78890b1114097448389b60602232c4690682009c222841881c7111423280e3025d117e011804d00e5106625d8072882f0d8461240bf834602fa20ac46f08bd0f66039838b0b8216c21e3c1ab08ae0e36119816286fb114c2a7849c86ef113c612434d889e2a8a17ec46d004619e2100c21f04c907fe2368678838b180c61c41a5846603620a0c33d091104be01681cb183d046e1618be081cf115c0b040e38bca195424440df88ee29e205fc47b08ae31e40c08163166e0582050c46b032605ca04ec37707b20df204dc20108fa2ff2032c2010c8d01662cd809e806b0b8c1324009806a00245524055824a04ea004c03500120d3454f8351154e003c19a80bb014629a201ac055006a06a403280bb08f606040f38009069e0d4419a800f013601645908a7b00fa0dac017809c813700d40718008806b01540048335006a01640738b350176026c5a48a7d08e201f461c86230ce202840f384830709026e007803500b2002419a84691872308c3298623025e1704338862101ce015403281a50176071417e834d078e0e342018141013602fc242409b88d202ec20a84170886046c4db809b164a07fc01b80de85fb016419a84691872188c33880bb161229ec03e81e901422d040f3848281cf003c0048335006a039c1a682fd164601641d680bb14f90eb6017836b064d0cb620285a30c850c9e1c5862d0c562fcc61189ba85fb01642348c390c4617041c580bb075908c622d822b86e20c9a073c0e7167d07a602c84d103e23292073c0350012016402a8065066a11a461c86230ce20e1423e8079017606040f380a100fa29ca01ac009066a003c01a80e70176028c53b41c584ae17ec0be417787c20e0208dc1f109a503ce11882fd0505020625780810389039e59680e386a22caa051c09f06d6079202ac0a31532003c004805515422a6c19a80e7154e0d3c54f841d0c4617041c5836b01c5039e19a8191083a167c61182450ca6046c54e85390bcd038e05d8a688147002419a800f01e601640518af906a20d3457d8af308d2110c61c862318461704329838d090a100c05fc5390791028e079805900120cd420e8629146e11d405f81eb02ee188c33880a301d603cc02c8009066a10743148a3708ea02fc0f586230ce2028403e81e9097d02fe0798009066a02fc56d80e7069e2c0c05d841d0c4204fc02c83070cea29c403e802f01c61672073c009066a03cc20e8629146e188c338847500b2039c0f580a302ee07a40758a7e81cf2c040738b08817f1074310813f00b20c1c03180bb0cea29c4092807d188e041455d80bf0cc507a60f480a281e72bd40078009065a0d3c58e8b05066a03cc0f5805704550cb65828335165a19cc31e868d0c22194c33f8034845701f41b5822a83df100c09d41e9824a18ec0bb419d88ee1144273849e81372fcc02c8307157a29d4060807d013616720c2c369183900d601a8b2a82e30b9415340e78aba31ca04dc09f00562af202dc45b064d015603c8008806b0d3458e4009801e00240f4805b00ca015454b8aa100ba026c03d8021007600d401b8a9f14d22a541b580e7154e11ec0b88c53153a2aac59a844b073e2ab418f8c670c35039e02e848c8137069454e4055801e00240f4805b00ca026c0d4807b004200ec01a847b0302079c073803700aa10640b8c47b03522c8458c8b3518a22b0c5a28b43075e0e7c487405580aa2c7453b8abf162a01f455c8c5101422cbc2de839f08962fcc18f40e795c22b7c536805900fa0dac04ec9bf0141026e02d806503d20024007809b00aa039c03d8021007600d401b809d02e215145908b3f08d230e43108bf3013e29ea0b8cb1b14e61234589414196162c0c2468a70813b01545968b1d14ee2afc182809f06d601f406086150c3206142cb85b90eae1b0404780ed013a083458240e7801e00240f4805b013601540c381a5162a01d405d8b19163611a432b8c390a721a1204fc02f03dd026e032809b00f600ec01a83c68137069456e405b8136016c55081e9001e02ec534817106c20dac3278a9e8137016c24081e9001201b40078141091e0c1c02c809b15b2203c05d8a6f00fa06742f885c909aa027c2de86710c4630e4196841b01ce1674015811289ab01f402c830701c603b43ab832d0c42))) (q (q (ReplayFast.packedGroup 6 0x307c21e83e107b60de4129443f8076258c02389c1032a008421f85af0bca1214512834b144110fe19a818580e6014c507414181ce0a6415281e104fe10fc0a0855307b600ec01b83e106f606140e7861306de2124069899a8c2700ec4ff4553828210fc4af448380fa023a0a0c299054a0784073827f087e06140e7802107c20f6c241837912ba0db4427855314d225640a0884112b60cf42758960828311241a5896112b6065c2348141180a05322a9c1cf06da111c30983350aa5184e420833712b5120e0c283e107b600ec1bd848314d200ec01b8995039e206403a8803032e01dc3098a0089070f6c1f0803b06f600dc01c81cf06de1ec44c6884f00ea200c0c4898f08fa120a3d8c0d31091184e01c80370f6211dc3098c528f630a6415182410d81184e01b803905320a8c0d782390d810616010894d007600e401b8975038a25b40c2897d08ee184c4bd835118a606bc4b9461392d225b44ba8299054629b20c2c1970c2e178c601818512f1154e0f28c24887f154c4bb855304fe039c01087b1087e25f423b88270c260cfc4bc46138042014c03985af17e61794426896d0892184a426c021022e04646038975088e2064612482792fa039c005800d05320a940f0829f030e063c0ca896f12da29c44b9818118f2115c0af842f04e2070a3d8c021087e25f44bc833f0f62061c0c7806512dd1ec602980730cf216bc20984750bca25bc03281a30c27071460f896c887f014c21f819b068211a420c45538c26154c1b68a088aa7184c1f083db06f2154c0738299054a078450481cf00da209c42087b106ad209e1a48a0c8f630114424875781a6265a309c3e107b60de42a981cf00da09fc0738299054a078408a86130f6202f404c8757067e213c42083590822212442683ef07fe19a416b84d9104d1d5e029806d022e046450c819b08ca0d040078841180e0d5a309c05306da206450c8047033611940074553839e09fc073802105320a940f083e107b60a8c3ab814b027a11240ca812f0bba154c1bc8613060e014c257833b067e27f450e804504822664113882f0112201606585968c27154c23b84eb07b60a642b88195089204bc2f18c03039e008415281e11426282c2ac83e107b6184c1bd89fb06de0c7c428850310a5154e0ca8449025e17842dc81cf004220140478001095e0cd422989170aa6037a48bca0b067e285a402c195089200841b68819100a0cd42578053141120161b0832a8eaf09fc0e780e705320a940f083e1022e0f6c08c8757100a301c021815703560dec48b882f01a2264a48bc36f13e120160e78299054a078448b83e107b60de4275884e8eaf28dc0e7806d04fe0a6415281e10eae203c27588048eaf073c0738299054a07841f0811707b60464603804308ae0dec3ab868514e6063c4e5898f13b20dbc53ac39f109129ce40c88028eaf073c4e489f1031e1d5a51bca73034628da539c27f00ca01b405e4a6f85460f7c2dd8a6e94e30a8c1ef896d12fa25cc22b847b0b7610ec537c68509f129b64c18241073e089c4184a6994d2011c01d895094d3256401c89b694cb095c1214a49822e045408689b51346095c0814a37834e26d24dfc3ff0cd12466022898c922f0db400747ad92d204344b5475786de200a360c0d1105d19fe02984a580e6129433f427f87c20dfa0e2c1c50d8225fa0e2c1cb039e27020acc15903e207ac4eb415987c20f6c1ef898703da262a073c299054a07841f083db01ce27a44b8815906f226cc0e986df06da278a0acc97113d20a6415281e107c2045c1ed81190286301c0ac801f06f6277c0c3836f088e00bc4f081c50ea6309403c861d12aa16dc3d641c586720cec4f381ad12a9056608b8119122d039e0e28299054a07843ab83e107b60de40ac818704fe25bc0c4819112da039c4be427f822e04640e786df10320db460389cf0312003a0acc117023205640e786df10320db41868c07139e282400f800f08ea017c213814d04fe177419a8c4482b3045c08c891912da073436f8819061a007c21b8427085a10cc35b86ef04fe01e40ac491992ee25e408b81190286301c00f897510320cdc363876d0ea601e424d8356922f05840a18425003d211616882f08dbf045c08c86df0dc2007a40cc81906da0da44ba481992f20dbc4fe480f901e06240ca8952901f26c40c78950838b0a6415281e10eae045c08c89d5038a007c0a189c10312203c5018a0f08ea25fc0a189c103961adc0168427103209fc19a867900f2258a40cc3e107b60de2407c299054a07840a189c112fe072c1f083db06260dec40786de838b0a6415281e10eae25fc1f083db061a0dec50181c5103227020e2c9d5141e11d41868a03005e10940b08187038a28940d68963067619e20e2c18713aa283c02f8475061a280c19c8443038a11d432c814114351d5e1f0811707b604640a2801f061a10941bd875712fe280c507802f108a27040b081870342068c4b18a25068e243e2348678908b0c34501881983961b84407c36b14351eb602980728eaf0f6c1f0830d06f61d5c1ed83e1061a0dec0e686e10f5a25d41b489788f5b0c343d64757884a0c343ab81cf0dc21eb61b7836d13f91d5e4b68161033e25ca360c1cd12d91a3607681288d0b08d40af408d811a048a0acc49b036a050c00f8159087519d60a381450405) (ReplayFast.packedGroup 6 0xf8408b83db0232077c4de8143180e0dd41ab88410ea6007c021815b133a034445241df80a60cfc01181de83d3014c19f8023022e04641b58a01180e26f40efc1950387324c25740e3868a070c07141d1828a069c22882a307be12b40ce843b0aaa152c27c41c980e630d420a41c58a1e151c27c41c397de0d320c2ca651359027e4b789d7139a027c4c34157804600a44ba4141832a26d2047cc1b011d039e013802312d9038e0ca84ba80bb0cd402e833b141a282c06ec4770281017619a8a0108ee12742ac89fe80b3016408b811900ba301c04dc09b068e0d244fe409b92ba0d0c4ac405d80b200b408a805d129a25440e58197090a17844af85f904320bb4208813a80bb0d241a08a0880b300b402e819b01ba00b402e8059005a0174073819b09020f841ed83df018e07dc0718051009a013c50889cd131226ac032809b04ae06e2051c9fb014626da02cc023033612041f0811707b60464603837506ae01640a8c90f13f501660118059141211a433f40598286045c08c836b00b21d4c40b8469003e055c02188a501a2265a074c10d1351037608b811912ee03742348053180e25d401484a481cf008c0e140dd92da25dc051c05308c9017602e8959129a028c4ae403180be00c204fc07d03d101764a6802d00020a9408b82990232301c0ed89510396065c0718965095a13a422d830d022e046426688470dde0126190801e808f13a4265403980a60cc201bc4ad186d00b606e89e712e20454016803713c211a40238955007600e44ef89b3067206344ee89c713c62cd404f8a6513de18544d38c2300ba0ebc19840478332064c4d989dd138e010c4c8811514ca054201bc0dd13ce00b401b804712aa0d244f140478076277c1a189e2806f03744f3802d008e00844b88049007600e401b89df136626444f1809f0c3a1694068814e809303744f3802d008e039c01089e512aa03a4039804913b9011e221844513be011c4d940498b5e17945f98021030a27bc2a681c513be01240218991091e27b427a82350a35012601089b303be01220e2c021008e01144d98991029e08941138c4313d90616134865908ce12220bac15b03b503a602989e081cf00b401080dd13ce25c400082a5053210f4210845b08ba11644ef81db01d205d402489e712aa0d1c4d980e70bc6077a073cc0301cd05d64f689b313be0a641518037132209041cf822700ea2032074c9b3027a277c18289ed00420a641518115030e06640c689dd12aa271c01b8b35091a264412089ef134e0e7c11384f10a76030441887c70636021c07485970cd9057e0c3819913ba0e344d9402d93ca03744f3894b12e2045c08c815f003e050c0a284271366271c016844508d606340c281c50912195432986590bca18441348c1f029e07440e48c2d12aa278417e845f02e9071621383350651067e2088301027506164f1897113be0d0c02c415f93c603744f38971061a277c04f86190b820dac1a1838a81bb25c41f0811707b6046406e8185003e0c344ef89e113c60dd41b583370ea627941a8815f12a906164f28299054a050c0ed843301ba000422883e107b606141ba84ed099906161a5832881cf0d344f140dd81ce255406e89df12e2278c1a289e102bf014c1d640e781ba27941a889df006e26444b889e318420dac4f0833701a6243206ec00108a2011c01d80451366255406e89e50696039c27681418ab21272073c99112aa0454231847b138e2784028810d134e039c1d58243048a121c2f686030665039e08b8115020903760c3818b13ba271c23d89e50696157c251400181ce050406e89df008e00ec4d9895513ca00040c381990316279c4ee89c708aa0d2c2af847b09450006073814113d225c406e89df13ca011c4d981d300762554010814d0bc2178c2dc826902be279c4f1836d0692023c000807282bf0d2c1f083db06f20caa0a8c10d134d03760a0897113d2039c14c82a503c20f841ed8313088e0dbc1bd80dd03a626cc4f28043132200e44aa802102a2061461286150c22067c0af846113da0e7c06888a8833f010c4c8803912aa04540c3810d134e2774121819f048a271c24389e0830b0d1c4f384bf035627720a8c03912aa054419d89e082a3055c0218991007225541828021184a18540a88751102e01bc043880482a3010c4c8803912aa045c08a810d134e2774121810504da0efc09d40dd87b60f84189837b028225c44f4836f01ce0a6415281e101ba010c4ee8151132208d43604151932229d44f640dd87b60f84189837b028225c44f4836f088e039c14c82a503c2054402489dd01ba08dc424857113da214c28188510aba27920a8c9b3004200dc4c880d102a2178c60180d3063d05060a08299054a0784073843f140606144b18039006e267c0e283db07c20dec4bf8a1b06d61ec20c2c14105320a940f080e7087e280c4bf80210016003430989c1008606145128a0f068e070e0cd890e830b280c30989c10386154c0c241c388ae0f84152829f030e063c0af89d513ee11ec0c08a6f18f210ec13884b100ca070a0c2ca030c26270422b899f030a16bc2d68bf31846123c5168a0f083a27540d1868513ed184e0ca84bb0bc6300c2a9834d1435154e1a28a1a887f25fc0108047007607144e08963032a10fc2a98021141e014c039833f1435154e0ca85af0bca)) (q (ReplayFast.packedGroup 6 0x2844cb89b901aa053a024c11900910286053890e80930084014802713be26cc1b881d9012d00c60108678800b029c000817700d20014071803112de273417e89d68063029c000817700d20014071804900ce02840ab8023004a25c44bb815f130225a4018844112e609544c140a188d6000402580a700e616b430880a102c607b433c89e082c7288c0cf89f88093000402589e712fa274c513802303910016000817700d2038c00289e7141a25f44e9802301d1001607180010096001405381630bda09a4024807282c7029c0bb80e30002019c034816308d219e4011857302bd058e05381770002019c03489cd135608fc2b98a1482bf25f44b5896f130a0d0430f4049804601244b9414185460f7c2b684f881c7038c1a0833f1431038e50683491411029e0d38187014e057c0b181d10002038c034814082c7058c4f381991365058e0cd8195137905060af83e102820e1a0afc0a7005a061c06e895512c207440cb89508283029c0c380e308fa0504246815f033606544d689bd08ba0744000800502c608cc086899c82bf029c0c389a713ce06644d9845d03a20004002815f021a26420a0c9f503362772053c18702820744053409f813e271a0e8c03f03a10506016818703d211ec0a081f712ad050601681e9030e08544d9814108f607de22881f6842b11ec2288187032a27740fbc55b190d07a640789c71366062c4aa41df8a6a09aa0e8c45d03b205820e2c0db0481070e05d8000834f27dc510819f822a067a0d2c44f0066177c60f41a383e611bc328419d87ea0aec2b4414b97860bc2053c3e10702029c00040e381c6271c0cd89d281c7063c0c989e681bb000404380a7129d03360f682150829021e04c80bc80bb0d941eb40598a560eda024c117004a039c0d289688073136c1024001800200b61f080b90701000601c895d1412014c071802d12f2016406683e106fe0e0400080e9139e019404381870386003a000c03912ba00b402c80cd00020cd40218916807300040168059019a11441f082a5022e0a6408c803906c20124071837f0702139c65581db180e017404380dd06d627ec4e580e9831e322a06ec97712de11d406e40e3822e04640738c0702ad037633c818f032a25bc4b68973078e085c3d6404980720d840168059019a00041f082a5022e0a6408c894d06d6256460381db03bd00e6000802d00b2033422883e1022e0f6c08c8039129a256c0248951180e0dd44ac802f066e09fc25684e709920e042b689670896309430a8c23083a254c043c1a300c9012601c83e106fe0a64152814b03b600b40008059019a114425684e708ee32ac2658c21038a01241a5895e80931274250855b0361010e2288048807300040168059019a114401c8335067e245c0218a110093139c06e404387c2133c1bf4039805a045c08c803912ee014c021819512da301c0ab832712e9010e02981170232010c4b68c0702ae25d4022c0730b5e2fcc6498c248087014c01383d8807300b402c80cd00020f84152829907b6008c01c814b032a038c0ed804306ea27ec65582fd1409010e043802d0072065414c82a50296076c02180e90dbe01143d88049132d03a61868299054a052c0ed802d000201640668451022e0464074801f028a10cc36d849b099601240ca8023139a01442b684af089a284a074c299054a052c0ed802d008a0c8442187570093065401180530385010e08b81190d6e200c35c88010092308201cc087005a0164066800107c20a9408b829907b60f7c08c803903b6031c0218187101e05040a282170b76268c1de89c5075e1ba44258a49003e2464610404380a6008c22882fd00e6270c2d684ad09ce32ac61182188073021c0168059019a0f8408b83db0232301c1ba8039008606ac4f940438232045c0a180e910061b1c00f804302b6265c068880a81d3063c0e889cc8073008c0168059019a000402980390c5216dc0398187031e0f841bf8381033a01942ad89c8807300b402c80cd00a6046408b8c07004607a401c80e9083a30e42df89ca81d30f1c0298119022e301c10b83ad01d2265201cc3c7034e014c08c8117180e18742db8073031e00e410b85bb03ee26a430d8a068073045c08a898f021a26944e88c9d020a276c1d58471007107de029832683d3014c08c8117180e008c4f881e90c5a0e2a0f4cbf31375069e0d181ab083a2722043c02d0002016406681cb010e16b461181e907c20f6c1ef80c7136a014c0fb81a7042e16ec4d1861b138908662658c21038a07de20e89b0838b0c3423b811705460f7c08c8145186e007c19081c5093907a60e383e1022e0f6c08c8c0706ea077e655837e810f00b402c80cd010e014c028804f139a26ac10b89f2810f00b40e5802300b20334039818f010e27344dc81d193e6085c1e389ab021a265a043c02d031e072c02c80cd0002045c08c8307071618ac6118c3908c611b4043830d180e26c44e181d11369021e01681cb038e0164066800107c20f6c1ba8cab140a021c065c9c313f20f1c4d040878046021c06980cb063218543b08596819b0f8408b83db023204544be896114322834011833f060e014c0f481df039626f40a18c0706ea0d5c50087510ea6021c00f8043133a03342d78073031e04344e9818513e903365f9859d019a0c620efc97d12c2286450681e9067e) (q (ReplayFast.packedGroup 6 0x58a226c143028a06ca114c0d704511116076810e86330b9418c43f185420fc21e3c3c70ba110fe21f843c888712cc04e443f8baa1a2c5ef443d87ea058a217c2b307de035c090442987ea035c2cf44238c160952210c2bb07ea173c341804917ca15a220fc5cf024108a62fe8228883b1a2417b816286970fd415d834b0091106e01f803d0471105e0e8825b00850d6e1ad84e50705105622b84530215104e21784290a6d0fc62b983f087f32dc458081d315010fc60fe82628393137c0e443df81f603d400f43dd80d6080a1ecc209040611f463c424d8a420932179c2ad05e50f1e2e3810e875f1d9c3b4801e834b087c0d2416d82de05b420f42658a5a09921d6cbc706450c8610f8320872f0fbc1cb414186d205021cbc0d307510e36069832a869717541a5433188ee0cc21c5cbdb05e10dc626e837086f7134c089437987de0dea0ccc199161617d4523419986f2064c0cc8aee870f0fbc157837b81a604821bcca31031a28e21bbc0d30cad0dc6270851e86c3066c0c78b5886a30aec5e5434d86722962119c2bb0465011615d83f500890d2e345856a866713ac1c2433188f215d2197c68306450cae15d8bcb0baa1922062c68905ee031a031c0c500c60422194c0c904810c9e1738bcc864303fc132430785ca14d4183431d8bf60c720bfc3f106da15a20bec17f02fa01ac1dd431d8b8a0e1212ac2cd05e108ce5e58323019208ca110c2eb04a9031611080c504710c6e1588566863314d42ba430789ae15d214dc4c100b509fe0a9818284ab09fc12a81d0809f0a6c150804e846b052411a423789ca08da17ec1c1054d0a8e259805a853f0574289810a853b0fd42b44117822e08845e640b387ea0aec14e8120815f02cc057429d97ce0c8a0c0c06b03010a565e1812682970b440a5809a852312b40ee422d85860a8411681da84ff17a43138069008509a61e183ba84ab0a44313806b02650946078810e849f0a8414b823a815f02bc00f4247844613e211fc6eb0dda10ea11ec7910f2a10ea11bc2e9016a2fda11ac221003d08ce27d8240837314cc0dc423187ba0dfa10bc2cf042d08ae5ed82f48437172c33d421982a606d210bc2cd10d9085611182a6840b108c2108536833f067c12041ff8cbe17820fbc30f06fd07b6035862683c7056c0c141d185d615d20e4c4e3087506e6298843a836f02fc0c141a78b560bc20d2c2e3054d068e161815300b609020cfc2a103c5061610d823c806b087c01a417382a606e202bc05703450596200868c82c70acc2d8415f85861722079c55101e5056602b824682af0c2c1cb41518ac612aa046c2b70119012615d8048829f0fdc330414180660dda074c3ed0c8d02361f9808c81cf0fcc1788bdb0119038e1f580dd856610145f8867281970aec1fa85cf0d0604842d08322818f0fb406982bb0241013e110804e818302ac1c240a788fe1652051c3fd0c5d028607f8ac0813f0a7414981dc81371004076812a80ff0d6c1fc84c706f1016e150829502a60772027c205041201fc2de404d858609dc0a985450b91012e158852480930fd4091404582461754345856880870bac099404184a20a34127402d89ca1bfa014ca0b13fe0cdc50b4027812a1322002c02d000a010406e4023817606c2010c033089e307a002c1a7000a008448b8335008609fa010c041014e009c0108001141200a402580110026069c002845112ee008c03985ad0c2205dc03489cd082a284425684e708ee1324022843a80530d84000804b0042029c4bb802307b1008600280210046009402080e712d20f1c4b940218082069c00284510002004c0088021095a11dc21d8029008b15cc0a040298002069c0028029004205dc0348451095a139c01384c901d230841a589d08043014c05380730b5a18442d78001060e009c00283e107b60f7c010804500d619e4209841b08da26044c589af095e01f42ce80c1019500a60008005034e00a413f4045813e05640b94021800201a40748020805300440098451095a139c23b843b093a0a8c1ef852706fa13e2013c0a7034e27840138045009227ac2b980288093069c02289e1004e029c0ff4045804601244b8404187c200c605b8380805331d44f74027867e278a010c1ff13ad001603681a7000a008419a832f0136008400281a7066a0cbc5008345143100860538021008a274c506802708ea00c2013c021008a274c0288005004e2804014806d014e069c0208073137a16bc22e81d103b205945f981b7046608d44ce848f145101160108005004e280401480a7034e04645068053009a26f40ec803f012e0d84022404d80a6009c5008041007a267422780530052029c0d3811500e616bc2d689f517e61794611848f029e28a450f822508b2155c28d84f51456186c0c24041804e28042278029014e046403981a50b5e071c5f98417012d009e0d3845b008208aa010c005014e069c02680210052009c012804f06e2028c4ca845d03b2059411989f0809f046404b81d900b626da026c04d01422822026c04f014e031c2d7807300a6013405b8988818f029c0d383e107b60f7c08c8bf30bca05440718c1d06c2025c0e381d90c2e028406341518462069a071c0a702a1013e01f803d0082029c08a80e30b5e01cc0298051009e27344d58a6513e5038e05380a30bca2fcc0538443063a) (ReplayFast.packedGroup 6 0x1dec00e800d01b6034c569400381860f143bd80d301860f143bd81fb00060fd42b0830d06560d443cc85cd0baa0f0c3458787033a0e4420084b307ae15641b183570a761da21e2c41100c2103c50b8bd287830af41cac21f04da032a061c06108120e54061830d08850e560fd83950c860e7e2e7868300920dbc0ce439580c210221b9c35507820d4a061c061081207ec32180c30ec907ee0fd806100060aec1fa830d06e60f145cf437380c20c344fe81fb06e6000c1fa8565072a101c32185cf0d0601240ce8085096602741cf439586220ffc1fe84970d460f0c02c41fb80c20dcc0fd839500920ee62e7864308110e56042806106e60e540308373061a27f42b2839f87f62f4a1cac30d0aca02742fb84e90b2a0c045c54373861a27f41cf41fb80c21e642b28425086a0c343bd85170a062e9a030c00305760fd4030847b03f60f141ca83cb07720dca1e5c3f5057601840fd83c508721dea1e2c3c3078a1e1c1e5877a872b067c0fd8061072a10e43bd8775096a04e439e44b58bb2136c09b86a0892f0c3c2b44401861e10042b486a6887301840fd839505760fd41c6878b07970e441bc80d3073b174431a83a2872b0efc1e541fb80c20fd4187839d033e190c202839507fe0f0c0fd838d092d0e7603083f5073a190c25a8395078610e21cec30d0b9e1a0c1ce447b87ea0c340b5847b06e61dec25a86430b9e1a0c024819d010a12cc04e8764896b0c3c20283ff092f15a4350437386e61d9223dc16b0006018415d83f5086210ac2128435061a030c32183b908720f0c1ca876906f21754345819d0966027411e849701760d5a21cc3b907ea0c3c1c68799080a0ffc2b486ae872b0e5420243b980c20f141b9838d0edd01861dc8585061a0d4c1dc849700c20f2e3cc838d0ef50f0603c849e87730184186835507720f041b9c3f706e50f0600e800d01b615942188425061a13243b6878102d6034c56880bb06da29aa1dcc4310856109421a823c873f103c5e94061861a01841b386430b9e1a0c0cf839d8092067404284b3013a031c3b24061861a0d541ce8439003a0034187801900c20e021cec311072a0edc186835306aa10ac21280790a8e127a1cac3fd07fe0c3c2b486a286cf0fd420241fb861e055c3d1419f857602ce2e7868302fe0122001c0b30eb6000c2b584088007000c15d830d0b9e1a0c024819d010a05fc259809d0ea5000e059875b00060c3c18885d90c86028c3ac83b90702038404c80ab08f61a620b5c36b06d201120abc4d706fd030e2e7868306a20e7c19140b38eaa0aec09c81370e6a1a64168838b018d01be27d80c90165000e3ae8003075601bc2c983ca80df000c1d5855f0ea6166c1fa85610eb6101432185cf0d060d44024808d06460674064802b010a0d9c04486dd09660dbc25b84b50b460e441ca839309f61a3c181801d002600341868019079a058c29c87130a16067c08d866d0d8607ec03d859900de165a001c55f0ea6166c34783f50ac20c0c00e8013001a0c3400c875907821d6c20286430b9e1a0c1a88049011a0c8c0ce80c9005602141b380890dba13ec259836f096e12d42d1839d09e6030c0ab85b50006058c389819f02361b0c0fd807b00df01bc0b58a3c8b370c3c2cf875907821d6c1ff859a8b3f0c3c200859b8d3215a6055838087830f043aa838d0ebd157e2b4855e8ad7190c2e7835101a61d522b4c37307ee1d6c1ff86990ac702ac625455f87ea0c341b983f70eb6110c202437586f21d521b9c30f061a0dcc1ba84b30aaf0214022431f873e0c7a2aac0bb1522003c0e58b7c819b073c066455385762f740ce405180a2063c06641598ab6127a010c47503120564326802088ef11dc23e81b48a9b034c1e383788a97034c1a8854597e2028a241c159090616e42f5453b8176027216ac0eb05aa04aa0cfc2c302a6067a221c6430b9e1a0c024819d010a110a0d3c1a70c95013e11181c9009d11be178846f0c1d14c615582f0854b0ff42024299856619ca0f0c2a5000a12cc14c81e08a532d340c98b808a4f13a41c244f1855e13c2289c0b7070912fe25f84048a1f02ac64d4489816e19820f5c1eb09122d3227cc2b7024507ee0a281fa89e30e2c09144e396ee291419d8b7889bf2f9c15c44db85a2026a269c0cb00920a842e9419b85a219da0c8c19b14ce064451f44bf982a0bd2256c143097d069608a81a481cf0adc073448f895a123a265c2af024512fe0a381dc897712cc002419b831e066c5b144b181c20ee2257c2c50a3e15c2256c361095a064451d44ad86c22932255c2d70255106e0a184aa812f106c04b412987fe175c094449b89ae126c1c244ab828a06c2252cbad17720d0453144a18586166a24dc0ab0806161c09d412b87fe175c0954171843e05c2247cb4b1482064c5b7448d8036002c06d431b87d20c6a0f8c3e907ce23c20f5c1f103d62d92244c1f31709121e0b48b54890b0ac4310404b80960ac45ee447f85ae26fa23dc3ff0251092e169824a80c3135c03081f7003d11c61ff82d10cd111be302840888c302345ed82f2853b0aec2e7868300920a7404284608453141c114446b856215a2234c52907320eda233c22b02c5119616382a684530acc114842e88c714b42ba44618966060a22fc43b037213842ba40b585ce02d433a4457885e2f9c07444538716))))) (q (q (q (ReplayFast.packedGroup 6 0xf403481d9021606f410a8459016e082401b8202800716a40ae803f000501a659b82db179a06f415e8bd703b6056c03481cb01620f62034c2bd037a076c16d811b08ba08545f181b7187e01a403e403d837a0af416d803d045a0784153403d85b600f408b80da861f0b3c1078460861b0b3c186886e85df083c177430d815204d402188c301c20abc2a688d283af13941c2409b8cae075c04d4127837a080c5f0812703b50c0e155829787ea114a06bc2af07160de2023c3ef01ae011a0ebc6350bb507560ea81d7054d099623c84f702d508f632e83b6846b0f9420241ff8092067404284b3029d07de27a85430a6d013e1ae84dd0705000e001804e839b000c25741cb800608d20e4c00307bd06e6001845e836f000c0e441af80060dc2057c003015d06b600181b8806f000c01b41ab800619c20d4c0030a3d06860018624832f000c61e416b800610ea00fc003003d055e01d8324829b1a2417b8298827b034c08f412f85420a5c11c41278006117401b40cd819a049c54883691519049e1b6836f173d03365dd8a9306d62eaa062c2af04a902fe15882f0813b0b9c5fd4003800607da016c2d90059023e1368c0a80fb0b6c253404d856e0de2016c26d0401003e33e800f032e06245ac401395e22c040c78a32801f2d2c0c68b6e80070134001400d87720a62001c00d0006003c3d4400380060c3c1c0809907d6125c2be86ab08e21d22006c00d061e0e0400980b7081a00045e94019856e073c091400d892e01f42158425061a0dcc00c8003001a1a641ff809d0c82023c16b802c813b003400c8003080a0f943aa408f97820064001830f07fe04b404c838080fb006400184970b0607ba038c2ed0275015e1bc80d306f50146076812a809b0c3c0ab4003800615e43ca4047885e17c41d240338226171c30682f0805f2f1c422402b843e0b9413240218a06121200ec2b104a9006600e801909d607da00ec581003210ac212830d093a127c03c835480330c341a9800d003204e439a4019861e0e041578099001a0c4409b869905a200642e68bc109b6049c2588758803300341ba400380061e7a006c30d0032003400e8021035e2e3419b8b9280330c345cb800d003a2eb41a18018801b007419a8013001a01ea014c0bb030500860108b9f06722ee2010c33d066e2ea200ec30d003a294c52d833714c50076186801d067e0d145cb401d861a2e7c19d8bac8007000c007830f061a0c44208840f00520f8a007c071030e000c19a856508561094026800f068a05ac19b8343003a008452e8559093a037c2768a611486297c223802b146a00cc0e68c1f03fe3262015c34506860cdc52e81ab0cb500861a18337030e10c421280bb0172014401081ad03422ad45478b5f00fa015c0178bb50056071c0e78047176500ae24184730ae62eda010c337068600ac0108051878a2dea015c3c51659008605c80bb06860cdc0c38033089e00840d78ab5151e01f40e5808f025d00861e28b90803b0134001800f06860cdc1a2807114b600665d881af171d003e0268071000600ac00c8bad06760ce45318bb9035a06a40078b6116fa02e42aa8021156d0066001830d003202ec00e8663010a01242ea868b057615643cc85250ef500761a3834c8033000c00e8013001a0c3400c877b062a0ebc04e84b3018a0672015c18700060c3420486430b9e1a0c1cf835100920c8c0ce802b010a112c259809d063e18742d2814d001e10f438b81530dc2073c5bc84e3067206b45bf404d861a01445ca8b9f00060cd42158425009a02ec05b8a5106822e842ac8332809b0c3402889fd172a2e7c038818700060cd4218842b084a0c0c009800d086a2a2c0268a5100a60d045d08559093a037c2768ba516ee2e8c23684a9019a073c5ae80bf001e060c09e8449029a08fc37985dd0812166432184fd065d013605c81b70a4e06dc186805116ee2e7c54580711746073c11e84090c86173c341832309f60c345458b771746073c0388003066a0aec14c8379079e1b94026871a847b0cac2bf843f0f3106de02884310856109421a81b70b9e190c11e41b7857606da195c4310856109421a823f04fe1c8211ec40904790146001830d065601445cc83490796293a0dbc3790f010146195830d00062e5c1e28a4f084a0cd42158559093a13b406f8b9d00a202dc1eb4051861a2e6c5ba89fb00260034544809d06da073c02886e1036e2d6a1ebc32b061a10940018335172e1564215833386661272195c003067a0cfc186832b14aa0f2e05c830f07010cae001807106560cfc19a83f5085610942ac849d01be13b41e28513061a295c00e8013001a006404e8a2f06da0ebc05e8497015a026434d847f0e050f1621283350856156424e836381720cca195c33d067e0c345298ba9035e2e32038c003066a004c006807b000601c419a842b084a0c341958a6314a2296419c836286570cd42158425078a0cdc1a18a5b065629721e2c335085610941868a53149e0cf41958a5480e3000c19a842b084a0c341e580710c8610241a2833f06922e5c1958b9880e3000c18685cf0d060f14024819d010a12cc04e80710d8d0f2e00180710d990f16001833508561094186819f073e2e541a08b9f06c7198c195c559094507ee10f82c30c75030e26f808c80c3190c2e780c68007018406183c50006) (ReplayFast.packedGroup 6 0x140a3814908ca04c40a6c02705520b0c0ff814d059e0a5c3d2414d823a1c34383814d033904c6259814702861304261811d002e04c43868707008a0674042868903b60bdc1618324826313040a382af059e0844098821b0da2065417880850c162f5c2e78325853207fa098c2cf0966154a00bc147023a002c008801b002e1dc438083af008a067410880850d121b1417b8bd70261072e25982dd0396021419280450e990c962608744839712cc16e81470286076c16382c30e9a072c388432388ae1ce218fc63d05b90c461ff840485bb070c36c80330d6e084437780390da5052e157814a804f10cc21381470286076c01384ac85b71dac0cac3f309e10566216842702b106260a28143002606240ca8a3a836f06dc0e142ab898212b2085c115021508ee2e78121855e0fcc090421b823a1e6a0ffc02f0e21077e0a48143058608e2017c11d055e08ec0ec802f0e3e1c9438c83eb06361a2434586050b560a9411a82550e3a0ffc38781df0d2900be11d811d005e07fc3cd402f83b20abc1f5821b005e08a41468452805f0fac157878517be00bc0f586890d3a0b34302872b054a077c3b9423b855e08ec1f582db0f0a1c9421785cf0c86028c3c682ab08a50b6e16d871900fa2efc2a585cf0e3a182c321801d046a1c3c1ff80b10d290b6e22b83eb00fa2efc01f85cf05a20b34321869d0e56028c0588772847704743cd871f03ff115c3bb411d8b0204742c2823a823b07fc08e82ab85a20b3435981df0e5d098e06b877c84771e841c6877c84371eac39184570f0507fe09b8585055e1e240a586a882df0bb402a402f87d20ac401786068207153c2a8844c807b00f4146842880d31a4c04386f4806700cc08181c300d205bc3a582db04de1cb43c182cd01ad07ae1d682f080d300cc21384370a7201a428b412d8a4214f2082c115020901a60e180690af604ea034c115006615bc0824033806604b40348137016a1bac383820f05ea182c2e783870eed04b609681eb058a05240a1848d048107ae0b78103038609f403481eb006602d410d83eb03fe08b605580a083ff0a940ff421b8c86192c2e785ab05e20b3c14c86f683bf0b8c0a2814901fe077a0ffc71d0dce1c141078466825b05bc0e1809a823b035c3c2409b8806126c2ca4033838600cc09d85850d51021e1ff8366806701a40e1813b0066002c00d81490286036c12082a9058a211430585cf0d060e1c37182d101ce0e1c3b181ff0f0900ce03e806903d60b44019806d108a182c2e7860917820b4408e808502420f44043812c80d305bc08181c30016006c3a586d904361a5c0f78741056e08b4137871101b2034439c806904520fbc02b85070ba20a3456b809b0c6a1cfc1cb8ad5077e0d14399422d856e1a5c39480eb0a9a1ce210dc74b028a05240a181370e82086c13782e30e220a6406885d10b8e169c089810f00da03840da826b0902147429f421b8e96045413e8105058a1d340f9c38d0e7105be0b78581038604ea0f5c2ab055a1b520b7c577020609dc08a81c305920412098c2990e2904161758be280fb034c03e403985d205140a380388207106c0e18103020a01e43994105845a040c082841b089a10b42138145028601e405d80b9093a04c437e820f16960fe455781f309ce2dca098c14509b2081a082c41b00f21b6a081c22d083601b42268481038610b42138145028e0cd424e80b902061b6437881050a3a0abc11d82cb059e080c369410586221a4c08281110b862f0420585850dd504160a280e101d6099c36b4103883602e405d806d089a05140a3814905ba038408282ad020604dc098820302de098c08885c70c1a0bd410782550df105be070842d084e0cd424e8481028a050c28e816f041e086c5848a831562074c0f584e71705086e1da83cc82df1c2c29f821b0221040e008814500360524081410585ba106c008844d030e051400d814902de040e08281030a6a0b94131416f866a02e42168427093a05140a38143024a04dc098874104061bec188816f01fe0f342aa838918961cda0b7c0b9085a051421b85370e520ed45b68b57156605bc333431189d6074216ec41b0172113419a8043085a109c24e8585027508ee17885ef0a7d08b620d844d038605140a3849905ba08b405c823a85bb1134160c55916d908ee10182e70b0204ea116c7090dde083c3a241c385f6070a0f4c23b00de08e20e1c147029208b416082a707b6001425985910ae2162c2c782dd0622070c0088001010a04540a2814303d206d434886c90d961adc1ff83ef080a2fc427c4311885a109c24f837d04ea01e420d42dd845a051c0a482c1054e0f6c00284b30b1615c416dc427086e146a116c22d05fe070e0a380110292070c153422d828e052417f82a7060200440008085028605140f48115083604e434886d100921b2c1ff83f50cd507660ec87ab0e4a141c3c241d983b21c642818722841305140a18b4716ce06245c3418b9482062c5a541d98a0a14243c141cb87ea10740ce41b7828e052415f84ad09760a9a0aac4c7058e12b2085c2dd05822f8a074c29d084502c60a2814905c603fc297826a807b00f4074407d81a21c62034c42f0e7100fe1598452807b1a2c2d58530806f05540d8403189b215d2001c00307c200c40f0400385b606f415e8be3179a01a400182db057a)) (q (ReplayFast.packedGroup 6 0x4162b684ee82070bac29a832081e715d426b859481b70c2c18483ff06590366322840881ab04d435a40b981c202d605580428073035401c4045860a0c2c1f68044815f02bc09c873b015e0c1418580d307de0e8c31b85d5018e15ec3a740398a0e00e2058c3f3007d02be2c2807d0efd011e283804680fb0c1418583ef01a60e741c3407b850e0932034c3f5060a0c2c069839d018d011628183a10c6a1a1c26a4039874e0f4c1d4401f803e04ca019c3b9018d00be0548206800b00140e64029800a0722013c0050245008e00281ae803f0014057401b800a06b200bc0050355004e00281a8802300140d0400f800a05aa005c005003d00260ea8160800b003c0198005030e00240ac855b09d6002c09d80ab0315002e004800f000a061c0ac858d0066156c00840098012002c2c6800f00661604008c11d0e9a07cc3a5400b800a003c01980090016004c0088143028a066405d800117c60b2c13187448017003c00281870066160414182c5023a1d12004c011000a002c0a18013028a066400b800f0066006c00480bb000204ec1718be3004609c406c807d005d008e0078033000a061c10d85948013003c0198023004e004c2a880450b12005c1388005028605140cc800b003602e40ff80d9027600bc05882270011009e0028143002605140cc800f0066061c14180b90176009c01482f50db100a60078005030e00cc1418143002605140cc80bb004e10cc2138437085a08fc036860d0c1e171c302811101c200a4162804300d100a60078005030e00cc1418017028e069409d4027828e050c5ea4023800a050c00981450332003c0198023017204ec0028143002605140cc8011001e061c01982830176002c03d8335002e09140a381a5014203cc0048045031615cc27480db03a62a142918a868047162400b800f04e2071c0028143002605140cc8033002202ec000802305c6077a011c00f006604ea009c00f0066008c01c8012802f00140c3800f00660a0401385890b26005c01480230e521d343a080b507d20b5434b4017801e00cc00281870502009c2c985490ab615740a280110036050c0cc80b902060a4c09d80170265040e0028143001e061c01982810016154413d801b0292071206dc005028a050c1048b0d031a2d42013c00f000a061c01982810ab605140a18013033200440028187001e00cc14085490aba006c2c0813b0172010c00bc23d0211004e0078033004d003e00281450286003c00984eb002e040c013c0290e89005e0a280050286003c00984eb01b6070c2c582bf004d004e0098017020705140028143001e0b0406d4013828a001410380b90025036e0a280050286003c0c3842d084e127c01c80db002f005c01181c70385036e0028187002605140a1800f085a109c251834f066a127c2768b0116e22dac0a08b68804700a40114045800a05140a18b0f16a606345c4403385f206da017c005028a050c55d8ac7031a2b2a014c0050426005a011c0050df6083400b4005808a00cc01182bf095a12cc002811e8047036c09d80230016006c0818595005e00a4082822f01b1040e08a80450066051c0a482eb08c900be06d813b004604c40228033084e10dc08282c30a3201f40ec8acc805301140198145028606cc0d884ed0051008e0a180450046002c00d81470066042c5eb80d903b60b1c0ff8131020601f40178acd0e9a142439c410b808a05140a180bb0362156c0da4023808a05140a1824904f2008a06dc0450066042c16384ad082215b40a181310016006c0a480db048201f4564410b8272109c21b81dd0b021464098811d0e9a1c44085800b003603640688acc83bb052402280330586050c246824109f6051c2d481dd04ea2f5c04284b3023a0d2c3a641dd808a051c0198bd7028a050c0114131808a00cc0e3801682171d2c2828710808b042c35f8045023a1b2c24d86ce808b042c35f8045016a04dc35d86cb059e0fac01f86bd058a0412085c14303860afc0a381dd0966011408586d10aae0922022c13104ba1afc0e180450d9d09763488131055e09742bd86cb07d6305a12ec017041e1aec01c86ce826304c435f811d027504c63688147028604c40e14249828e050c62d81c284370b1414141e585a2035a0efc2c917c5062e20b828083130b0c0b84013828a050c00981890315072e12f825d054d05061b481e5028106e62a28298821b2b3c0868a4a82db0b941f8413d87de04f20aac115064d05360a4826480630ba4018408f85b2023a015c271005504fe09f816c82470b940dc40eb834e1012022c2c70555005e16e814702920c7c00b82bf095a12cc002804505f61192022c14702860afc0ed8085095a12cc0a680eb008a1c32075c2bf095a12cc0a3814303b6021402280ea823f051c0a482df054d03ae0a38143057e076c04280950ee20fcc0e58123023e0a1414380c903be09d413686d101d61804302815481d71cbc0b4824901d604d4359414d829a1c94159814702860afc0ed8085012a1dc41f981230397173c321815582aa04e43cd4155826a0c44359414d828e050c098c2bf03b6021425684b30089005e16e81470286005c25685a9058e07fc01783230e99005e18f82dd028e050c25981cb02620a4c16581db010a005c0a6815505b5005e0a3814303b6021425984c10986065400b41318966) (ReplayFast.packedGroup 6 0x2e00280ad0c7d00160058005035a21fa002c3eb000a04d4005802d012215f43f64091805a002c00281350b061fac1c687e4805b001400581ad07fe160c49a840505aa12ac32188cd01c21a0c2be8535005a24da045c299115900b6016864f1159022607187c4808b058c42f400b801602940028045035a223409a80b30f7901160028583035a002c05283e7000a04d4022811f0ff9011609a80b30ff600ce1c687f0801b223c15c882a8017003400581ad02a20012006c0050b06003400581ad022602940028135081219142d385c70c86122c2e786410bfe17cc302833507ce00cc3eb81b30d621fd416980d3027a0de4045808905120a1c022809101dd00ce01987f0801b001409a800b035a0294204800d0c86173c18c8535026a0af4136802d0232040407c819f01c9003600687c881030a64432400b836a06b4005807787ce05f2005c1b507ce06b408980050632070c070810101f204a404c817707020d7c0058077017a0bfc008808102e206620e1c535005a06620dac3e7023d06b62c3800482a304d43de4113800a160c089411985be054204bc119012e00020cfc153002209fc0d681a0833300344324151811e09b4100814989c20602089c403079e00141808b9281cb02343d9404581de043c27f838f0cba03941d1809906de0d9418b81f902a20112077c10f0226038407780e5077a052428e85af049601ca08fc2d7023d05f616a886e814b15f40024091899e08c2002c0050806008e060813a80131174004400f838605f2003c2af03d500160118005001e001c3f483ff00b1003e002802301560284007804f859e0b34434400f81ae249a003c2cf05a21eda002c0050afe003c0038389009e008a007c00f000b100c002813a80eb0b3c16887bc800b03042018595000e0e240118005009f21ec16780d7122500161f38023015602840028017859a0c32002c0ab055e010c07082f10c1a171c08780c9000a035c01f88b0800b02ac021838106be005c03b838509c2013c3188075038a0014048835680cf0fa415880ea80b30fac08e4023804607c4033805911e21f6c052819880b3019c0038059004607c41c488e50fb2067c0ccc3ff184d019e03380c111d902962e780c711cd019e0038059071203044704059880606d409d400f878611a4295805904d2327c11e839b06fe019c26e800f0332029400541b583a60f0c0da41d3880604ec01180c1036f2424483838d11e902ce04382bb0166190a0dac0ab0369008e01181ee823f04ac4df80e1013206da011c57905d615dc05581b50266028407083b511ea047c011854d056e20fa0d3c3150071063615881a681b30b0c14e81d3027d001e00381ee8107058c3e1400781b2020c003818c83a7054c140418d8156074c06080a1031a0b3443741d3814221cc16680d711090636158846e8107020c06c412381ae24fa06cc0d9000e15fc09140d9800e100c0608594800f036400380ab0086038405082af08de15340c640d9800e020e16782af08dd001e00388750812190c2e78083011a2092041c00d01b22172003c0070812190c04185cf10760134473409188b61332041c0070c8619142e785c70156010c070810f011a034c41e400785d615dc04880ab0086028404181ed01b209f400384090c86173c14c8891090e202206cc0ab0086038403a8bc90b8e036203ac09105d602ac041815b03a5001e03a800683a70b1c0ed8183054215b412041cd84220bd208ec2af01d502461758093012202dc08e41c9855a0bba0e3c415093d071626e8cab000904fe341813e8387096412b83ba827f179c09f41c181c205020a7c459048103de0e08290811f14d40474083826603dc08e835f010500de111814e800f001c121811d044200da0dbc3850cba15cc1de41b5870a0e042b98c9e8367236c16a87fe835f1fcc30387f4835b11640d441ab833a1ff20d4c4d1030506860a9824f17ad047e44f890711ea047c46141238812190c2e788f5018e2422030c0610469008e1c28631009e138401180050246053a0ccc35300760d620cbc3d504690636166886a831700ec3324187820203e4005417f80ca05aa0b9c1731142242c28488f682e723e44518503113105ae10f826a81fb140c1d2408381fa005c0cb8082801f124c24a800e803f0b9c00f416184560e1a0acc5070a81053e26284bd001d04fe2e784d2808b011409f4149808a16720a3c14f0c462fe20a2c173043209bc1104109822e2cdc0844143853222ca057c1250c8602ba092c5cf018e24e2085c21f019502be11a893880fb0b0c0a9821f03d101c6141826680d30fd42e6868100320672022c045093601c403e8069015e165206dc2cd007d01f6038807d0af21d1a03ec07d0af21dfa034c57f0efe15fc2bb80690f4d03562e686410d0201240bf840680e304d42be80d500e21a7c1c6810a81ab0354038c04507d60ffc09280db080a158414786410c8604ac5e085cf01c201c43a780ed02c612e43c787270e62050629a802c824b049405781318afa04ea038c125015e01c2022c0af008a1e74098857d0e8504c6057807d0ef1048e1cc8246823f08741144045808a047c060c4d70181011605780450e861a9416881230f2e012c3bc4123815e15fc3c94045815e01142c18796808b02bc0228778823f02bc3c9411d802e04ca085c5830d59))) (q (q (ReplayFast.packedGroup 6 0x249a022c57d0af223b2016c7e707fe038c455401587d60004001801500ba0a9403a8045093624dc321808111da190c341819d0b9e012432585ab005a213a040c21f00520b0c094404587d60004001805d054a190c2e78163115a0fac0008003002a017415286430b9e058c44b82af00ea0ff407582cf005e011203ac01503dd018e3f684db11e1017624d892c802b04d41f580010006005402e821f04da0af415286430b9e000c06587ed00a20a141bc892880bb0fac0008003002a0a9432185cf0b0e022a00ac92f002a00de09a87e6802b0ffc00a403181ae248a016c1cf05e900560308922801b03441e34003806215dc0018031005a000400683fd0146190c2e7808d070e020c031808f10510036157800d0af202ac021805d10ae02342e885cf0b8e169c3058255110e005428e80e11286235429f803704c2096c08882f509020d8440f405d861e215a006c579001900c6018802d0006000402e80a30c86173c04683870afe215202ec57f021500c600182ed013500be01884d9015200bc1308042805b000c000802d01220f9c1fe84050c82190c24585cf0af201d411b80a500ba0202052c3fd022501d61f382af01d618f403a40918c7a15e444382cf01ae24e203bc2c700ed01ee166807b04a9017602e8883010f0bac08a809080ef087c17e8118805b000c1f38001093600b44a283fd080a19043218bc10b9e122c26d8077014a02cc04382370ff9021e1fe83e7010d02ce1f383fd080a192c2d581cd0586101432185cf1046132c5df827702a60214064829f0351021e02e888481070f9c089407787ce101432185cf016500b6001849b07ce020c1fe84050c82190c3258bc10d0616ac26d831b003a13ec04382c3014a00b405a823700ee21ba05ac4210f790296176813a810f0f9c1fe84050c86192c2d586411782136c24585cf023e08dc04082cf0a62017445840838002000c24d863d110e020c092860a81070b3c05f4077822a06241388029049d018e17681ee805b1014167818c801b03943fb400380060004006811d07ce0ff420286430b9e02341f383fd080a190c24585cf0c82017441e400d826a000c031857d0b0e160c1f383fd080a19045e0802d02ca02640eb83e702020ff420286430d06173c006808700ed00b63fe80a5005901de046882c80c7000c2be80010b0e042a01bc0ad02f2082a001c003010601dc00081ef093600dc05a82eb022a018c0de80a90211018e16182210172054c13b8062817308841f388fb07fa101432285c70172204c088806d01ee123c2ac8b6d031e2d5a07bc06d0aba156c0c88528806f07bc1758115000200dc048c1bd0152042402140378002126c0f782eb05860f9c110809b11f60ff420286450b8e02440a980b90222043c03680c9028a0cc409e80f7002600dc250413d85d60cc40e881f7082608140a6824081230f9c1fe84050c8a169c2e386410bfe0a0446180f10122201c40a82d304a204b412680c909f60612048c111021e01b40648090806f00dc120413b88061652031c063036102462478331038d01de09a863d0afa02441f383fd080a190c341858700ee1f5407880010c8a171c180813b02a60b0c08780c904720a8c0d5413b820e1ebc0888aeb031e0c745744091826a00042c3857d01221fda059c299117501de1f3810100ed02461ff80908007100c041821f0166000c0aa813a816702cc000811d07ce0ff420286430916173c320849b00ba23d208cc21f05ca09bc08c41298d06173c119402982a60b0c0d281bf05ca087c08a82fd02ba056c00d802903a205fc021411d893623ea08cc15f002614cc0bd8c0a8167020c059826d0afa161c09a811907ce0ff420286430916173c32082c3027e01743fa411987ce0ff42028643020209b4161813f111902ce041826d000215f42c38135023202cc1ff87f68233000432182c3027e2512041c63d0105037605b804281070004041811901060f9c1fe84050c82190c09a848b0b9e037444c805d87220de409e80d300b903761f383fd01b9046609a889b023215fc47d411991fa10fc47f857911f5020e1f38119023a0ff420286450b8e190c2e7808302021114068885c823b0f9c1fe84050c86173c08e8587023f058c3e4411d87ce0144142810107ce0ff420286430b9e058c1bc88608233046405983ff0fba161c3fb411987ce190c2e781190b0e050a08cc1631135044e167811c80bb0e8c145805c82130f74084409191aa12e45e080911289042e4a280c310ad040616b805081f309b409f40698c1201a417940ef859a0b443e8400583e20012072c2af07d60ffc16880ea800b0b5445f4001800a023c000400b87d60b52000c1ef026a160c2c3800b0fd2002c002858707d60b541ff88cd07d6101432180e3115a0fac2be800304da0af42e780e50632050427c816d02020214000817081cb1a0c42988510c9e042c417400b80160014047c0a903ad002e0f7800b0b0e023c04bc57d0ff9023e2c3800b000a0394047857d07ce0b5446c408f8afa0ffc1f380d5080a190c2e7808d106a0c640a0808f057a087c136806b03fa025c0e540e58c7a001206ac3ff01c502ce1f384048017160c005409185760f9c06a400b800a002c048863d014b030c3d98087887e030c1f3808705aa190c41983c11071024631e802d8186216a001c26d0005) (ReplayFast.packedGroup 6 0x15c00f800300820004002801d007e010c2bf87ca8087001400e803f008a1f3402182cf00961f1a01fc3ff00860b3c0338043008a001401f4043808a0004028800500861f0c451889b07d20004002804305aa0c1c44840458af200060238000807f03943e64001800a000400f87c901ca001400e801f0086000c00087c305ae01340028043007d001602982eb07d60114002405383de010e02180478082000a021c57d0002011c2c185871176010c45c40478b06011c09a8457056a0fa414c85d50d16034402981ae808f160c09a82990baa1a2c06a83eb008e06ba028c57f00b606e400f83fd00ba0fa420286430d0615e402b805f00a20a142b3858702e5017e2c387c280b706e400f83fd00ba0fa420286411782015c26d805a80bb15e40dc801f00ae1f3402b80e50b0e228a02dc0610f8d00c6018859480330fb400c405987de0dda024c09300910006112800080430fb40104047808e1ffa029c3ff00a61012023c42f0b9e190c0cb804680af000c11280410001014e20f8642809f0d2419f8bb0809306f416181748003014c00f801d0002160c0248587057a025c1f482a50c860e541d584030792041c2a587d301e20c04576404987d60402000c0530b0e007c02980010fee15f41ff80af12890006024801d00020fac16b804d937e0264625404980a6160c029801f0b0e15f4019c7fb00661ff200ec01d003e1ed41ff804d0092219a026c57d003a007c3da80e510b9007600e858300a500760298587003e014c00e83eb0f7e0ffc15e82d5080a15f44388643072a223a00ec04f0afa0ffc15e801d05aa1014321804d00ae03e41c6886a80af0ffc00e84050c86173c16a888510e60de4142805102560704444404d87fe007420286430b9e0b5415e886f043e09b40658885009a20b2027c57d009e1f0200ec3e90039014e00f81ee809f0e343dc404980c22182021c38d116100fe1f288988073133c287402981ae22c2012c2eb01420c64081853501fe05ac1378064803f158c001401d87ca2212009c01d0092007416380250262045400981bd013a02a41738215024e080c08b8093002201ac00f4013826204d42bb8012804f024c0f140138af2004c0988039004e0a041108b4b00a6010c0b4881102c22072013c13105d60454012801d058e087c01482fd007e009c120403f8192004c01c890105ea00fc305823b10f900fe16782f501ae182c11d8924804f144428a802680270074012815302620454163803f09820a6c13f809f05fa013c0098491017611dc082404f898209fc0498153013e068c60c80b7026500fe00e8131004a013c021805305d6054c08a82c7007e09fc02d809305fa015c1208013066202ec0a240579832037201fc56d007d014e43b8881042e035a01fc01d004a054c16382d300a623cc49280c5032a182c04285cf007d014e06b89008087230410b8042809f045417180768087035c468403f97ae04841508328807324044458211104100962be80250c7a0072012c579120215e40128217007100962bc8024807324c405888b4804b15dc01288eb113a240c15983f302c6174431a85a711e6069c01c815900ae237c189848100da0d5a012c9470086009411687bb009e1fba012c053007e0092029c8af10c6013e16780d6807f0fcc01f828d059e08a4440404385a2010c16881e5016222ba024c09500fd00762bc801c804b2494012892a808b03840558132803b00742be8900803b011400e80411261011642c888b0392182c2e7804d1275010e06b8924808302b41ad401d82de0bb442c87f9055a0074054804301c2153449d403785a2039a018c2e508c500b61728c0b040205242ba40258722011a00ec88b061e240200cc39101f900560a98bd7034201bc097400d87e6132a005c1a90542053a003c505000d00160068162800700142bb8015003a006400285650016089400180f107fa028c32086450c9617fc31c85c70b4e16ac06288ef0a4204b45e88251076614fc1d880410222033c029819308820d041c980730a1a19bc2d94015803a006400a8003117e0abc05186430b9e0de4464401d806200662be8005806e0fac016802500060a9432585ab000a006406288f080330a9432585ab000600742bf88ec800b000c00a802d006e0fac15286411782192c2d580050c861a0c2e783fd119e22fc235800b002a000c000805900320bd2002c005008a018c205801d0fa100de0168031802a000c00088cb11d20b34018402d8b0600960018001006e017402480f107d60a9432585ab0c8a169c2e386410c7217fc1fe810f02220094016812d00f6148447883b30a7e0104280805e805b00b44774049800600541f580370002002c02e8049054a190c34185cf07fa233c45f846b00b212fc00cc04f0032021c41b4049854a19045e083fd00c6001415880ef01d500de09a83eb0002000c00a8037054a19142d385c70c861a0c2e786410c7217fc1fe804500920b543f687eb05760d442b38521019e140402083b30a7e044402fc47500be0d040c984188093161c466403791960b5401b400b802a000c000800b026a01d41fe81b9009101d646583eb1156036c47440499126225c016c2cd00b1002e00a8001000600b41fe808901c6002c449404581e203b43e84005800a1f6a00ac003000200542bc805d0146190c2e78045070e)) (q (ReplayFast.packedGroup 5 0x5c008800700c61634470401d8022001c031859311c1004609c8010800f00ac014801d003e001c017887b12420b3c0108912800f00bc014802b003e007443d8921059e083c10882b1108e001c40d401d8b0a0072015c581003900a62bd801c800f001c014815301d200aa017c01d005e16140208050805f00c401b802e806b173c305819a806300742c2808f0fc1001e4908007114d00be00e85850c7a211a014c26f00f90076037801d0002010c014857f000500a603382d10096007a00ec029007e00bc00e82cf0afe007c0008031008500a601582cd005100c6025806e803f007c018813911c500c6018891503ca1f8a018c137003d00ae01588bd00e604dc3e782d101ae2312015c13900e5005e47188dd071a239200ac57f0b02000a008c5870007013c001806b00aa005c032400380ba01841588003008e03c42a6804c800700f4001805b00c9000e027806100ba045401580450006014c59b80570186010403f40038a5a013c0f382e30002000c01a8c0b0022060423e80308023000c1718c0b02ce00d407d80f5009e0184167805d0022015c0618069041e06ec03f85f3007207d2008c0110029016e02a804f8002013a01ec001007a013e0278583008900f602e8013007a0182001c00300c209cc022802b8002013a001c00100ba00ac12d800304e200f4009400385da000a015c02b0026017401ec03d009900ae00082ed00561652027c07b071a0132012c4a5009e01c452d4017804a00040558135010e005c02f805b189602c403b405f802e04d404380ab01420094181805e802f04d404380ab0142030400b405f80ea0b3402f4025800204d40608025010e029c04080d70099021e060806080170b0c0058182804f0b0c013815b0017002c0ed408384de07ea02fc0d700bd01c619e8a6680370b9400d816b00e1016649c805912790146028807f027223b203fc92700a201fc2c0893480ff020c3f482d1009601fa041c13700a101660a5801980b204dc3f8838701a6174431a857b00321ff202cc001009a0abc03d85250a061a1c31a805880bb000403d402981ae01ba009c0130f9204dc02e40138026227c1688028802704e402e40018002004a040c001042d01fe0008bf480f700044a44077800224ca03ac001112901ce00088c680df0004488406d800223ca035c0011281019e00087de80cb00043fc40638002237a030c0011201017e00088ae80bb000445a405b800222da02bc00110b1014e000888a80a30004498404d800224ea023c00111ad011600089468087000448f403f8002246a00fc001123900760008878800b242400085851209000e17280f28003) (q (ReplayFast.packedGroup 4 0x4c00e8387011a007c3048bc109b62154006808502420324000800b02ba078401382af003200240038003008a087c16180110a6a0b940c4802d05fa06fc00781870035006600b800300f2020c13780bd10ae0264022810d0031007e0cd8016803b00d400bc043002a000400e4005803e00440008005002e12cc0ce868905ee031c01b401f8002005c2598043002a007416885530245007601f8032800f004401f801d03ca001a00cc84505a20a5200bcc4b00821222003c7f700321fea001c03d002e001c01d81570176000a00bc007002e11541298007002e17dc00a8030800f001c01080bb0072014400f80cc804300841b18006803f007c22884ed0c660004264401f807a00840c58022800f00940038a53003e296a003c0250056001c5cb402180422e7c5cb8029175100860178bad00422ee2017c01f005e2ec2001c147000501161df800280871614001404187ee000a01fc137000500f6208800280732fe400140238006104400b40038046000a01bc06d0b0a23d2011c587004500965cf8a63004a2eb2004c21f058607840de804902360b8400481da8063115406f4007868a001a017c343000d00ae19f800680530cf400340258676001a010c339000d007e19b8006803b016447a40018af6000200bc359004a001e0038011003a) (ReplayFast.packedGroup 1 0x2180030022005400081b680070054002801705a201440588013003a0e1c046801f0c1621540008011000603640914003800a005c16880510162))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19302 : (runProg 6 (evenMask 217) (s19302,get4 s19302 0) p19302).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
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
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  intro h12 h14 h28 h44 h56 h64 h72 h76 h80 h88 h99 h103 h104 h106 h127 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u103 Z2422 103) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s19302 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z5317,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1193,Z6546,Z1193,Z1193⟩,(R u45 Z2395 45),Z3578⟩,⟨⟨(R u65 Z226 65),(R Z5567 u106 106),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1464 u76 76),(R (R Z6971 u28 28) u88 88),(R Z1464 u76 76),(R Z1464 u76 76)⟩,Z2628,Z3873⟩,⟨⟨Z558,(R Z5743 u56 56),Z558,Z558⟩,⟨(R u128 (R u80 Z1651 80) 128),(R (R Z7501 u28 28) u88 88),(R u128 (R u80 Z1651 80) 128),(R u128 (R u80 Z1651 80) 128)⟩,Z2957,Z4386⟩,⟨⟨Z985,Z6086,Z985,Z985⟩,⟨(R (R (R u103 (R Z2025 u99 99) 103) u104 104) u111 111),(R (R Z7667 u44 44) u88 88),(R (R (R u103 (R Z2025 u99 99) 103) u104 104) u111 111),(R (R (R u103 (R Z2025 u99 99) 103) u104 104) u111 111)⟩,(R u128 (R u127 Z3296 127) 128),(R (R Z4660 u56 56) u106 106)⟩⟩,⟨⟨⟨Z35,(R Z5408 u56 56),Z35,Z35⟩,⟨(R u93 Z1286 93),(R Z6634 u44 44),(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R u113 Z2506 113),Z3644⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z5605,(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨(R u93 Z1493 93),(R Z7086 u99 99),(R u93 Z1493 93),(R u93 Z1493 93)⟩,Z2677,(R Z4228 u106 106)⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),(R Z5784 u56 56),(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨Z1751,(R Z7524 u44 44),Z1751,Z1751⟩,Z3009,Z4452⟩,⟨⟨Z1018,Z6218,Z1018,Z1018⟩,⟨(R Z2157 u44 44),(R Z7742 u104 104),(R Z2157 u44 44),(R Z2157 u44 44)⟩,Z3325,(R Z4710 u56 56)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5464,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1358,(R (R Z6818 u28 28) u88 88),Z1358,Z1358⟩,(R u49 Z2524 49),Z3758⟩,⟨⟨(R u1 Z408 1),Z5658,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1530 93),(R Z7207 u104 104),(R u93 Z1530 93),(R u93 Z1530 93)⟩,Z2775,Z4273⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5853 u56 56),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1828,(R Z7548 u44 44),Z1828,Z1828⟩,(R (R (R Z3078 u28 28) u44 44) u64 64),Z4534⟩,⟨⟨(R u93 Z1077 93),Z6382,(R u93 Z1077 93),(R u93 Z1077 93)⟩,Z2274,Z3390,Z5233⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5514 u106 106),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1406,(R Z6852 u99 99),Z1406,Z1406⟩,(R u113 Z2557 113),Z3816⟩,⟨⟨Z512,(R Z5713 u56 56),Z512,Z512⟩,⟨(R u93 Z1590 93),(R Z7311 u99 99),(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u127 (R u103 Z2830 103) 127),Z4336⟩,⟨⟨Z932,Z6006,Z932,Z932⟩,⟨Z1924,(R (R Z7605 u44 44) u104 104),Z1924,Z1924⟩,(R u45 (R u29 Z3115 29) 45),(R Z4593 u106 106)⟩,⟨⟨(R Z1145 u88 88),(R (R Z6458 u88 88) u99 99),(R Z1145 u88 88),(R Z1145 u88 88)⟩,(R u109 Z2326 109),Z3491,(R Z5273 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5341,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1198 u88 88),(R (R Z6570 u99 99) u104 104),(R Z1198 u88 88),(R Z1198 u88 88)⟩,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3614⟩,⟨⟨(R u14 Z256 14),Z5575,(R u14 Z256 14),(R u14 Z256 14)⟩,⟨(R u29 Z1470 29),(R Z6992 u99 99),(R u29 Z1470 29),(R u29 Z1470 29)⟩,(R Z2651 u56 56),Z3878⟩,⟨⟨(R Z562 u76 76),(R Z5748 u56 56),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z7505 u44 44) u88 88),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,Z2965,(R Z4406 u56 56)⟩,⟨⟨Z990,(R Z6134 u99 99),Z990,Z990⟩,⟨Z2041,(R Z7675 u88 88),Z2041,Z2041⟩,(R u128 Z3301 128),(R Z4678 u56 56)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5424 u106 106),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1330 u28 28),Z6662,(R Z1330 u28 28),(R Z1330 u28 28)⟩,(R u113 Z2511 113),Z3651⟩,⟨⟨(R u72 Z334 72),(R Z5618 u106 106),(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1500,Z7090,Z1500,Z1500⟩,(R u49 Z2682 49),(R Z4238 u56 56)⟩,⟨⟨(R (R Z746 u13 13) u16 16),(R Z5800 u106 106),(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R Z1762 u106 106),(R (R Z7531 u99 99) u104 104),(R Z1762 u106 106),(R Z1762 u106 106)⟩,Z3028,Z4470⟩,⟨⟨Z1025,Z6254,Z1025,Z1025⟩,⟨(R Z2162 u44 44),(R Z7748 u44 44),(R Z2162 u44 44),(R Z2162 u44 44)⟩,Z3337,(R Z4716 u56 56)⟩⟩,⟨⟨⟨Z87,(R Z5474 u106 106),Z87,Z87⟩,⟨(R Z1381 u28 28),(R (R Z6830 u28 28) u99 99),(R Z1381 u28 28),(R Z1381 u28 28)⟩,(R u49 Z2529 49),Z3763⟩,⟨⟨Z459,(R Z5673 u106 106),Z459,Z459⟩,⟨(R Z1552 u78 78),(R (R Z7231 u44 44) u88 88),(R Z1552 u78 78),(R Z1552 u78 78)⟩,Z2781,(R Z4286 u106 106)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5864 u56 56),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1837,Z7555,Z1837,Z1837⟩,(R u128 Z3085 128),(R Z4540 u56 56)⟩,⟨⟨Z1101,(R Z6406 u28 28),Z1101,Z1101⟩,(R (R Z2291 u76 76) u106 106),Z3437,(R Z5243 u56 56)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5523,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1411,Z6887,Z1411,Z1411⟩,(R u49 Z2578 49),Z3825⟩,⟨⟨(R u12 Z517 12),Z5719,(R u12 Z517 12),(R u12 Z517 12)⟩,⟨(R u127 (R u93 Z1594 93) 127),(R Z7321 u28 28),(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,(R u128 Z2868 128),Z4348⟩,⟨⟨Z941,Z6034,Z941,Z941⟩,⟨Z1936,(R (R Z7633 u28 28) u88 88),Z1936,Z1936⟩,(R Z3182 u64 64),Z4604⟩,⟨⟨Z1151,(R Z6474 u88 88),Z1151,Z1151⟩,(R u45 Z2332 45),Z3500,(R Z5281 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5368,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1206,(R Z6586 u99 99),Z1206,Z1206⟩,(R u128 (R u80 Z2480 80) 128),Z3619⟩,⟨⟨(R u72 Z276 72),Z5587,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R u29 (R Z1483 u13 13) 29),(R (R Z7009 u44 44) u104 104),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,Z2661,Z4190⟩,⟨⟨(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),(R Z5769 u106 106),(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z7510 u88 88),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z2979,Z4426⟩,⟨⟨Z996,(R Z6186 u88 88),Z996,Z996⟩,⟨(R u45 Z2084 45),(R (R Z7699 u28 28) u99 99),(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u128 Z3306 128),(R Z4694 u56 56)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5436 u106 106),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1346,(R Z6794 u88 88),Z1346,Z1346⟩,(R u113 Z2516 113),Z3703⟩,⟨⟨(R u103 Z342 103),(R (R Z5634 u56 56) u106 106),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u29 Z1504 29),(R (R Z7111 u44 44) u88 88),(R u29 Z1504 29),(R u29 Z1504 29)⟩,(R Z2731 u125 125),Z4245⟩,⟨⟨(R u80 Z756 80),(R Z5807 u56 56),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨Z1789,(R Z7537 u99 99),Z1789,Z1789⟩,(R u127 Z3038 127),Z4507⟩,⟨⟨(R Z1036 u88 88),Z6350,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R Z2212 u44 44),(R (R Z7776 u44 44) u99 99),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3353,Z5213⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5478,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1385 u28 28),(R Z6840 u104 104),(R Z1385 u28 28),(R Z1385 u28 28)⟩,(R u113 Z2549 113),Z3773⟩,⟨⟨(R u14 (R u12 Z471 12) 14),(R Z5688 u106 106),(R u14 (R u12 Z471 12) 14),(R u14 (R u12 Z471 12) 14)⟩,⟨(R u29 Z1556 29),Z7252,(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R (R Z2809 u56 56) u63 63),Z4306⟩,⟨⟨Z908,Z5974,Z908,Z908⟩,⟨Z1864,(R Z7573 u88 88),Z1864,Z1864⟩,(R u128 Z3091 128),Z4553⟩,⟨⟨Z1112,(R Z6422 u44 44),Z1112,Z1112⟩,(R u45 Z2297 45),Z3454,Z5249⟩⟩,⟨⟨⟨(R u12 Z161 12),Z5529,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1443,(R Z6947 u88 88),Z1443,Z1443⟩,(R u49 Z2589 49),Z3850⟩,⟨⟨(R u12 Z522 12),Z5723,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),(R Z7490 u28 28),(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,(R u49 Z2895 49),Z4358⟩,⟨⟨Z957,(R Z6054 u88 88),Z957,Z957⟩,⟨Z1969,(R (R Z7638 u28 28) u88 88),Z1969,Z1969⟩,(R Z3209 u125 125),Z4614⟩,⟨⟨Z1158,(R Z6494 u28 28),Z1158,Z1158⟩,(R u45 Z2337 45),Z3514,(R (R Z5294 u56 56) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5376,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1227 u8 8) u56 56),(R Z6606 u104 104),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,(R u49 Z2497 49),Z3635⟩,⟨⟨Z300,(R Z5601 u106 106),Z300,Z300⟩,⟨(R u93 Z1487 93),Z7082,(R u93 Z1487 93),(R u93 Z1487 93)⟩,Z2672,Z4216⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5776,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1734,(R (R Z7515 u28 28) u44 44),Z1734,Z1734⟩,Z2994,(R Z4442 u106 106)⟩,⟨⟨Z1005,(R Z6202 u104 104),Z1005,Z1005⟩,⟨(R u109 Z2121 109),(R Z7735 u99 99),(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z3318,Z4700⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5450 u56 56),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1354,(R Z6806 u88 88),Z1354,Z1354⟩,(R u113 Z2520 113),Z3716⟩,⟨⟨(R u80 (R u72 Z384 72) 80),(R Z5647 u56 56),(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨(R u29 Z1509 29),Z7202,(R u29 Z1509 29),(R u29 Z1509 29)⟩,Z2754,Z4256⟩,⟨⟨(R u80 (R u72 Z823 72) 80),(R (R Z5839 u56 56) u106 106),(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨Z1821,(R Z7542 u104 104),Z1821,Z1821⟩,Z3052,(R Z4526 u106 106)⟩,⟨⟨(R Z1041 u88 88),(R Z6366 u99 99),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R (R Z2237 u99 99) u111 111),(R (R Z7797 u44 44) u104 104),(R (R Z2237 u99 99) u111 111),(R (R Z2237 u99 99) u111 111)⟩,Z3375,(R Z5228 u106 106)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z5499 u56 56),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1395,(R (R Z6848 u99 99) u104 104),Z1395,Z1395⟩,(R u113 Z2553 113),Z3799⟩,⟨⟨(R (R Z506 u76 76) u78 78),(R Z5703 u56 56),(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R u93 Z1580 93),Z7307,(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u127 Z2822 127),Z4326⟩,⟨⟨Z925,Z5990,Z925,Z925⟩,⟨(R (R Z1869 u99 99) u104 104),(R Z7582 u28 28),(R (R Z1869 u99 99) u104 104),(R (R Z1869 u99 99) u104 104)⟩,(R u128 Z3095 128),Z4568⟩,⟨⟨Z1140,Z6438,Z1140,Z1140⟩,(R u109 Z2315 109),Z3462,Z5258⟩⟩,⟨⟨⟨(R u72 Z186 72),Z5546,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨Z1457,(R Z6951 u104 104),Z1457,Z1457⟩,(R u113 Z2603 113),Z3861⟩,⟨⟨Z554,(R Z5736 u106 106),Z554,Z554⟩,⟨(R u128 Z1639 128),(R Z7494 u44 44),(R u128 Z1639 128),(R u128 Z1639 128)⟩,(R Z2942 u125 125),Z4374⟩,⟨⟨Z967,(R Z6070 u104 104),Z967,Z967⟩,⟨(R Z1974 u104 104),(R (R (R Z7652 u88 88) u99 99) u104 104),(R Z1974 u104 104),(R Z1974 u104 104)⟩,(R u128 (R u127 Z3292 127) 128),(R Z4655 u106 106)⟩,⟨⟨Z1174,(R Z6518 u28 28),Z1174,Z1174⟩,(R u109 Z2363 109),Z3547,(R Z5303 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z5318,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1195 u88 88),Z6550,(R Z1195 u88 88),(R Z1195 u88 88)⟩,Z2435,Z3591⟩,⟨⟨Z244,(R (R Z5568 u56 56) u106 106),Z244,Z244⟩,⟨(R Z1465 u76 76),(R (R Z6975 u44 44) u88 88),(R Z1465 u76 76),(R Z1465 u76 76)⟩,Z2648,Z3874⟩,⟨⟨(R Z559 u76 76),Z5744,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1659,(R Z7502 u88 88),Z1659,Z1659⟩,Z2958,Z4388⟩,⟨⟨Z986,Z6090,Z986,Z986⟩,⟨(R (R (R u103 Z2027 103) u104 104) u111 111),(R (R Z7668 u44 44) u88 88),(R (R (R u103 Z2027 103) u104 104) u111 111),(R (R (R u103 Z2027 103) u104 104) u111 111)⟩,(R u128 (R u127 Z3297 127) 128),(R Z4662 u106 106)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5413 u56 56),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u93 Z1287 93),(R Z6638 u44 44),(R u93 Z1287 93),(R u93 Z1287 93)⟩,(R u113 Z2508 113),Z3645⟩,⟨⟨(R (R Z325 u8 8) u39 39),Z5606,(R (R Z325 u8 8) u39 39),(R (R Z325 u8 8) u39 39)⟩,⟨(R u93 Z1494 93),(R Z7087 u104 104),(R u93 Z1494 93),(R u93 Z1494 93)⟩,Z2678,Z4232⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),(R Z5796 u106 106),(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R Z1759 u106 106),Z7525,(R Z1759 u106 106),(R Z1759 u106 106)⟩,(R Z3021 u63 63),Z4458⟩,⟨⟨Z1019,Z6238,Z1019,Z1019⟩,⟨(R Z2158 u44 44),(R Z7743 u104 104),(R Z2158 u44 44),(R Z2158 u44 44)⟩,Z3327,(R Z4712 u56 56)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5466 u106 106),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1359,(R (R Z6820 u88 88) u99 99),Z1359,Z1359⟩,(R u49 Z2525 49),Z3759⟩,⟨⟨(R u1 Z415 1),(R Z5659 u56 56),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u93 Z1531 93),(R Z7208 u44 44),(R u93 Z1531 93),(R u93 Z1531 93)⟩,Z2776,Z4276⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5857 u56 56),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1830,(R Z7549 u44 44),Z1830,Z1830⟩,(R u128 Z3079 128),Z4535⟩,⟨⟨(R u93 Z1083 93),Z6386,(R u93 Z1083 93),(R u93 Z1083 93)⟩,Z2276,Z3432,Z5236⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5516,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1408,(R (R Z6856 u44 44) u104 104),Z1408,Z1408⟩,Z2575,Z3821⟩,⟨⟨(R u12 Z513 12),Z5714,(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R u93 Z1591 93),(R Z7312 u104 104),(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u127 Z2831 127),(R Z4342 u106 106)⟩,⟨⟨Z933,Z6010,Z933,Z933⟩,⟨Z1930,(R Z7612 u44 44),Z1930,Z1930⟩,(R u45 (R u29 Z3125 29) 45),(R Z4594 u106 106)⟩,⟨⟨Z1146,(R (R Z6462 u88 88) u104 104),Z1146,Z1146⟩,(R (R (R u109 Z2328 109) u111 111) u125 125),Z3495,Z5274⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5343,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1199 u88 88),(R (R Z6574 u44 44) u99 99),(R Z1199 u88 88),(R Z1199 u88 88)⟩,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3615⟩,⟨⟨(R u14 Z265 14),(R Z5577 u56 56),(R u14 Z265 14),(R u14 Z265 14)⟩,⟨(R u29 Z1472 29),(R Z6993 u104 104),(R u29 Z1472 29),(R u29 Z1472 29)⟩,Z2652,Z3879⟩,⟨⟨(R Z563 u76 76),Z5750,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z7506 u88 88),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,Z2970,Z4410⟩,⟨⟨Z992,Z6154,Z992,Z992⟩,⟨(R (R (R Z2053 u8 8) u39 39) u56 56),(R (R Z7689 u28 28) u104 104),(R (R (R Z2053 u8 8) u39 39) u56 56),(R (R (R Z2053 u8 8) u39 39) u56 56)⟩,(R u128 Z3303 128),Z4684⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5428,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1337,Z6666,Z1337,Z1337⟩,(R u113 Z2513 113),Z3689⟩,⟨⟨(R u103 (R u72 Z335 72) 103),Z5619,(R u103 (R u72 Z335 72) 103),(R u103 (R u72 Z335 72) 103)⟩,⟨(R u29 Z1501 29),Z7092,(R u29 Z1501 29),(R u29 Z1501 29)⟩,Z2705,(R Z4240 u56 56)⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z5802,(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R Z1763 u106 106),(R (R Z7532 u44 44) u99 99),(R Z1763 u106 106),(R Z1763 u106 106)⟩,(R u127 Z3031 127),(R Z4486 u106 106)⟩,⟨⟨Z1030,(R Z6258 u99 99),Z1030,Z1030⟩,⟨Z2189,(R Z7749 u44 44),Z2189,Z2189⟩,Z3339,Z4722⟩⟩,⟨⟨⟨Z88,Z5475,Z88,Z88⟩,⟨(R Z1382 u28 28),(R (R Z6832 u28 28) u44 44),(R Z1382 u28 28),(R Z1382 u28 28)⟩,(R u49 Z2530 49),Z3764⟩,⟨⟨(R u14 (R u12 Z460 12) 14),Z5674,(R u14 (R u12 Z460 12) 14),(R u14 (R u12 Z460 12) 14)⟩,⟨Z1553,(R Z7232 u88 88),Z1553,Z1553⟩,Z2782,Z4294⟩,⟨⟨Z883,(R Z5907 u88 88),Z883,Z883⟩,⟨Z1858,(R (R Z7567 u28 28) u88 88),Z1858,Z1858⟩,Z3087,Z4542⟩,⟨⟨Z1107,Z6410,Z1107,Z1107⟩,(R (R Z2292 u76 76) u106 106),Z3439,Z5244⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5525 u106 106),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1412,Z6907,Z1412,Z1412⟩,(R u49 Z2579 49),Z3830⟩,⟨⟨(R u12 Z518 12),Z5720,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u127 (R u93 Z1595 93) 127),(R (R Z7332 u28 28) u88 88),(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,(R u128 Z2871 128),Z4350⟩,⟨⟨Z946,Z6038,Z946,Z946⟩,⟨Z1937,(R (R (R Z7635 u28 28) u88 88) u104 104),Z1937,Z1937⟩,Z3183,(R Z4606 u56 56)⟩,⟨⟨Z1154,(R Z6478 u88 88),Z1154,Z1154⟩,(R u45 (R u14 Z2333 14) 45),Z3501,Z5282⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5369 u56 56),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1212,(R Z6590 u99 99),Z1212,Z1212⟩,(R u49 Z2490 49),Z3620⟩,⟨⟨(R u72 Z285 72),Z5589,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R u93 Z1484 93),(R Z7017 u44 44),(R u93 Z1484 93),(R u93 Z1484 93)⟩,Z2662,Z4194⟩,⟨⟨(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),(R (R Z5770 u56 56) u106 106),(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44)⟩,⟨Z1712,(R Z7512 u28 28),Z1712,Z1712⟩,Z2987,Z4432⟩,⟨⟨Z999,(R Z6190 u28 28),Z999,Z999⟩,⟨(R u45 Z2095 45),(R (R (R Z7705 u28 28) u44 44) u104 104),(R u45 Z2095 45),(R u45 Z2095 45)⟩,(R u128 Z3307 128),(R Z4695 u56 56)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5439 u56 56),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1347,(R Z6795 u28 28),Z1347,Z1347⟩,(R u113 Z2517 113),Z3708⟩,⟨⟨Z343,(R Z5639 u56 56),Z343,Z343⟩,⟨(R u29 (R u14 Z1506 14) 29),(R (R Z7121 u28 28) u44 44),(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,Z2734,Z4246⟩,⟨⟨(R Z776 u111 111),Z5809,(R Z776 u111 111),(R Z776 u111 111)⟩,⟨(R Z1791 u39 39),(R (R Z7539 u44 44) u104 104),(R Z1791 u39 39),(R Z1791 u39 39)⟩,(R u127 Z3043 127),Z4514⟩,⟨⟨(R Z1037 u88 88),(R Z6354 u88 88),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R Z2214 u44 44),(R Z7782 u99 99),(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3355,(R Z5218 u56 56)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5479,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1388,(R Z6841 u44 44),Z1388,Z1388⟩,(R u113 Z2550 113),Z3793⟩,⟨⟨(R u14 (R u12 Z472 12) 14),(R (R Z5689 u56 56) u106 106),(R u14 (R u12 Z472 12) 14),(R u14 (R u12 Z472 12) 14)⟩,⟨(R u29 Z1564 29),(R (R Z7265 u44 44) u104 104),(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R (R Z2810 u39 39) u56 56),Z4314⟩,⟨⟨Z920,Z5978,Z920,Z920⟩,⟨(R (R Z1865 u99 99) u104 104),(R Z7575 u88 88),(R (R Z1865 u99 99) u104 104),(R (R Z1865 u99 99) u104 104)⟩,Z3092,Z4556⟩,⟨⟨Z1114,Z6426,Z1114,Z1114⟩,(R u45 Z2298 45),Z3456,(R Z5251 u106 106)⟩⟩,⟨⟨⟨(R Z164 u8 8),Z5530,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1446,(R Z6948 u28 28),Z1446,Z1446⟩,(R u49 Z2590 49),Z3854⟩,⟨⟨Z531,(R Z5733 u106 106),Z531,Z531⟩,⟨(R (R Z1630 u16 16) u64 64),Z7491,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,(R u49 Z2901 49),Z4360⟩,⟨⟨Z959,(R Z6058 u28 28),Z959,Z959⟩,⟨(R Z1971 u104 104),(R (R Z7639 u28 28) u88 88),(R Z1971 u104 104),(R Z1971 u104 104)⟩,(R u128 (R u127 Z3242 127) 128),(R Z4650 u106 106)⟩,⟨⟨Z1167,(R (R Z6498 u28 28) u99 99),Z1167,Z1167⟩,(R u45 (R u14 Z2338 14) 45),Z3536,(R Z5295 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5378 u56 56),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1254,(R Z6610 u104 104),Z1254,Z1254⟩,(R u49 Z2498 49),Z3639⟩,⟨⟨Z314,Z5602,Z314,Z314⟩,⟨(R u93 Z1489 93),(R Z7083 u88 88),(R u93 Z1489 93),(R u93 Z1489 93)⟩,Z2673,Z4220⟩,⟨⟨(R u14 Z688 14),(R Z5779 u56 56),(R u14 Z688 14),(R u14 Z688 14)⟩,⟨Z1735,(R Z7516 u28 28),Z1735,Z1735⟩,(R Z2996 u106 106),(R Z4444 u106 106)⟩,⟨⟨Z1008,(R Z6206 u44 44),Z1008,Z1008⟩,⟨(R u109 Z2122 109),(R Z7736 u99 99),(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3319,Z4702⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5455,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1355,(R Z6807 u28 28),Z1355,Z1355⟩,(R u113 Z2521 113),Z3733⟩,⟨⟨(R u80 (R u72 Z390 72) 80),(R Z5648 u56 56),(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨(R u29 (R u14 Z1510 14) 29),(R Z7203 u88 88),(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,(R Z2757 u56 56),Z4258⟩,⟨⟨(R u80 (R (R Z826 u76 76) u78 78) 80),(R (R Z5843 u56 56) u106 106),(R u80 (R (R Z826 u76 76) u78 78) 80),(R u80 (R (R Z826 u76 76) u78 78) 80)⟩,⟨Z1822,(R Z7543 u104 104),Z1822,Z1822⟩,Z3054,(R Z4527 u106 106)⟩,⟨⟨(R u29 Z1044 29),(R Z6370 u104 104),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R (R Z2240 u99 99) u111 111),(R (R Z7798 u44 44) u104 104),(R (R Z2240 u99 99) u111 111),(R (R Z2240 u99 99) u111 111)⟩,Z3382,Z5230⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z5503 u56 56),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1396,(R (R Z6849 u44 44) u99 99),Z1396,Z1396⟩,(R u113 Z2554 113),Z3800⟩,⟨⟨(R (R (R Z507 u76 76) u78 78) u106 106),Z5705,(R (R (R Z507 u76 76) u78 78) u106 106),(R (R (R Z507 u76 76) u78 78) u106 106)⟩,⟨(R u93 Z1581 93),(R Z7308 u88 88),(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u103 Z2823 103),Z4330⟩,⟨⟨Z926,(R Z5994 u99 99),Z926,Z926⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z7588 u99 99),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,(R u128 Z3096 128),Z4572⟩,⟨⟨(R Z1142 u88 88),Z6442,(R Z1142 u88 88),(R Z1142 u88 88)⟩,(R u109 Z2317 109),Z3463,Z5259⟩⟩,⟨⟨⟨(R Z191 u76 76),(R Z5547 u56 56),(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R Z1460 u76 76),(R Z6952 u44 44),(R Z1460 u76 76),(R Z1460 u76 76)⟩,(R u113 Z2605 113),Z3864⟩,⟨⟨Z555,(R Z5739 u56 56),Z555,Z555⟩,⟨(R u128 (R u80 Z1642 80) 128),Z7495,(R u128 (R u80 Z1642 80) 128),(R u128 (R u80 Z1642 80) 128)⟩,Z2946,Z4378⟩,⟨⟨Z971,(R Z6074 u44 44),Z971,Z971⟩,⟨Z1975,(R (R Z7654 u88 88) u99 99),Z1975,Z1975⟩,(R u128 (R u127 Z3293 127) 128),(R Z4656 u106 106)⟩,⟨⟨Z1186,(R Z6534 u99 99),Z1186,Z1186⟩,(R (R Z2381 u78 78) u106 106),Z3550,(R Z5307 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z5323 u56 56),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1196 u88 88),Z6554,(R Z1196 u88 88),(R Z1196 u88 88)⟩,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3594⟩,⟨⟨Z247,(R Z5570 u106 106),Z247,Z247⟩,⟨(R u29 Z1468 29),(R Z6976 u88 88),(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R Z2649 u56 56),Z3875⟩,⟨⟨(R Z560 u76 76),Z5745,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z7503 u88 88) u99 99),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z2959,Z4398⟩,⟨⟨Z988,Z6094,Z988,Z988⟩,⟨(R (R (R u103 (R Z2028 u99 99) 103) u104 104) u111 111),(R (R Z7669 u44 44) u88 88),(R (R (R u103 (R Z2028 u99 99) 103) u104 104) u111 111),(R (R (R u103 (R Z2028 u99 99) 103) u104 104) u111 111)⟩,(R u128 (R u127 Z3298 127) 128),(R Z4666 u106 106)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5420,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1307,Z6654,Z1307,Z1307⟩,(R u113 Z2509 113),Z3647⟩,⟨⟨(R u103 (R u72 Z330 72) 103),Z5608,(R u103 (R u72 Z330 72) 103),(R u103 (R u72 Z330 72) 103)⟩,⟨(R u93 Z1496 93),(R Z7088 u44 44),(R u93 Z1496 93),(R u93 Z1496 93)⟩,Z2679,Z4235⟩,⟨⟨Z724,(R Z5797 u106 106),Z724,Z724⟩,⟨(R Z1760 u106 106),Z7527,(R Z1760 u106 106),(R Z1760 u106 106)⟩,Z3023,Z4462⟩,⟨⟨Z1023,Z6242,Z1023,Z1023⟩,⟨(R Z2159 u44 44),(R Z7744 u104 104),(R Z2159 u44 44),(R Z2159 u44 44)⟩,Z3328,(R Z4714 u56 56)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5467,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1360,(R (R Z6821 u88 88) u104 104),Z1360,Z1360⟩,(R u49 Z2526 49),Z3760⟩,⟨⟨(R u65 Z434 65),(R Z5665 u106 106),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1533 93),Z7209,(R u93 Z1533 93),(R u93 Z1533 93)⟩,Z2778,Z4278⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5858 u56 56),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1831,(R Z7550 u44 44),Z1831,Z1831⟩,Z3082,(R Z4538 u56 56)⟩,⟨⟨Z1091,Z6394,Z1091,Z1091⟩,Z2285,Z3433,Z5238⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5517 u56 56),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1409,(R Z6857 u104 104),Z1409,Z1409⟩,(R u49 Z2576 49),Z3823⟩,⟨⟨(R u12 Z515 12),Z5715,(R u12 Z515 12),(R u12 Z515 12)⟩,⟨(R u127 (R u93 Z1592 93) 127),(R Z7313 u44 44),(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,(R u127 (R u103 Z2833 103) 127),(R Z4344 u106 106)⟩,⟨⟨Z934,Z6014,Z934,Z934⟩,⟨Z1931,(R Z7614 u44 44),Z1931,Z1931⟩,Z3158,(R Z4596 u106 106)⟩,⟨⟨(R Z1147 u88 88),(R (R Z6466 u44 44) u88 88),(R Z1147 u88 88),(R Z1147 u88 88)⟩,(R u45 Z2330 45),Z3496,(R Z5278 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5345 u106 106),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1202,(R Z6578 u99 99),Z1202,Z1202⟩,(R u80 Z2474 80),Z3616⟩,⟨⟨(R u14 Z267 14),(R Z5582 u56 56),(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R u29 Z1473 29),(R Z6994 u44 44),(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R Z2653 u56 56),Z3881⟩,⟨⟨(R u12 Z567 12),(R Z5754 u106 106),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z7507 u88 88),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,Z2971,Z4414⟩,⟨⟨Z993,Z6178,Z993,Z993⟩,⟨(R (R (R Z2055 u8 8) u39 39) u56 56),(R (R Z7690 u28 28) u44 44),(R (R (R Z2055 u8 8) u39 39) u56 56),(R (R (R Z2055 u8 8) u39 39) u56 56)⟩,(R u128 Z3304 128),Z4686⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5429,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1341,Z6678,Z1341,Z1341⟩,(R u113 Z2514 113),Z3690⟩,⟨⟨(R u103 (R u72 Z336 72) 103),(R Z5621 u56 56),(R u103 (R u72 Z336 72) 103),(R u103 (R u72 Z336 72) 103)⟩,⟨(R u29 Z1502 29),Z7093,(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u113 Z2708 113),Z4243⟩,⟨⟨(R (R Z748 u13 13) u16 16),(R Z5803 u56 56),(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R Z1787 u39 39),(R Z7533 u99 99),(R Z1787 u39 39),(R Z1787 u39 39)⟩,(R u127 Z3032 127),Z4502⟩,⟨⟨Z1031,Z6270,Z1031,Z1031⟩,⟨Z2206,(R (R (R Z7769 u44 44) u99 99) u104 104),Z2206,Z2206⟩,Z3351,Z5198⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5476,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1383 u28 28),(R Z6833 u28 28),(R Z1383 u28 28),(R Z1383 u28 28)⟩,(R u49 Z2531 49),Z3765⟩,⟨⟨(R u14 Z466 14),(R Z5676 u56 56),(R u14 Z466 14),(R u14 Z466 14)⟩,⟨(R u29 Z1554 29),(R Z7235 u88 88),(R u29 Z1554 29),(R u29 Z1554 29)⟩,Z2783,Z4296⟩,⟨⟨Z906,Z5954,Z906,Z906⟩,⟨Z1859,(R (R Z7571 u44 44) u88 88),Z1859,Z1859⟩,Z3088,Z4546⟩,⟨⟨Z1108,(R Z6414 u99 99),Z1108,Z1108⟩,(R Z2293 u76 76),Z3451,Z5245⟩⟩,⟨⟨⟨Z141,Z5527,Z141,Z141⟩,⟨Z1440,Z6918,Z1440,Z1440⟩,(R u49 Z2587 49),Z3842⟩,⟨⟨(R u12 Z519 12),(R Z5721 u56 56),(R u12 Z519 12),(R u12 Z519 12)⟩,⟨Z1606,(R (R Z7346 u28 28) u44 44),Z1606,Z1606⟩,(R u128 Z2877 128),Z4352⟩,⟨⟨Z953,Z6046,Z953,Z953⟩,⟨Z1940,(R (R (R Z7636 u28 28) u44 44) u88 88),Z1940,Z1940⟩,(R u128 Z3195 128),(R Z4608 u56 56)⟩,⟨⟨Z1155,(R Z6482 u88 88),Z1155,Z1155⟩,(R u45 Z2335 45),Z3505,Z5283⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5370,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1224 u8 8) u56 56),(R Z6594 u99 99),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,(R u49 Z2491 49),Z3632⟩,⟨⟨(R u72 Z289 72),Z5593,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R u93 Z1485 93),Z7039,(R u93 Z1485 93),(R u93 Z1485 93)⟩,Z2668,Z4202⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z5771 u106 106),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1723,(R (R Z7513 u28 28) u99 99),Z1723,Z1723⟩,Z2990,Z4434⟩,⟨⟨Z1001,Z6194,Z1001,Z1001⟩,⟨(R u45 Z2096 45),(R (R Z7733 u99 99) u104 104),(R u45 Z2096 45),(R u45 Z2096 45)⟩,(R u128 Z3316 128),(R Z4696 u56 56)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5441,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1348,(R Z6797 u99 99),Z1348,Z1348⟩,(R u113 Z2518 113),Z3710⟩,⟨⟨(R u103 Z346 103),(R Z5643 u56 56),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u29 Z1507 29),(R Z7139 u99 99),(R u29 Z1507 29),(R u29 Z1507 29)⟩,Z2742,Z4247⟩,⟨⟨(R u80 (R u72 Z811 72) 80),(R Z5811 u56 56),(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨Z1818,(R Z7540 u104 104),Z1818,Z1818⟩,(R u127 Z3044 127),Z4516⟩,⟨⟨(R Z1038 u88 88),(R Z6358 u28 28),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z2225,(R Z7783 u99 99),Z2225,Z2225⟩,Z3357,Z5222⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z5490 u56 56) u106 106),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1391,Z6842,Z1391,Z1391⟩,(R u113 Z2551 113),Z3794⟩,⟨⟨(R u12 Z475 12),(R Z5694 u56 56),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u29 Z1565 29),(R Z7269 u104 104),(R u29 Z1565 29),(R u29 Z1565 29)⟩,Z2817,Z4318⟩,⟨⟨Z921,(R Z5982 u88 88),Z921,Z921⟩,⟨(R (R Z1866 u99 99) u104 104),(R (R Z7580 u28 28) u104 104),(R (R Z1866 u99 99) u104 104),(R (R Z1866 u99 99) u104 104)⟩,Z3093,(R Z4564 u106 106)⟩,⟨⟨Z1128,Z6430,Z1128,Z1128⟩,(R u45 Z2302 45),Z3458,(R Z5254 u56 56)⟩⟩,⟨⟨⟨(R u72 Z179 72),Z5533,(R u72 Z179 72),(R u72 Z179 72)⟩,⟨Z1450,Z6949,Z1450,Z1450⟩,(R u49 Z2591 49),Z3855⟩,⟨⟨Z550,(R (R Z5734 u56 56) u106 106),Z550,Z550⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),(R Z7492 u99 99),(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,(R u113 Z2921 113),Z4362⟩,⟨⟨Z960,Z6062,Z960,Z960⟩,⟨(R Z1972 u104 104),(R (R Z7643 u88 88) u99 99),(R Z1972 u104 104),(R Z1972 u104 104)⟩,(R u127 (R (R Z3263 u111 111) u125 125) 127),(R Z4652 u106 106)⟩,⟨⟨Z1170,(R Z6510 u28 28),Z1170,Z1170⟩,(R u45 (R u14 Z2339 14) 45),Z3540,(R Z5296 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5398 u106 106),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u29 Z1255 29),(R Z6618 u104 104),(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R u49 Z2501 49),Z3641⟩,⟨⟨(R Z321 u8 8),Z5603,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u93 Z1490 93),(R Z7084 u28 28),(R u93 Z1490 93),(R u93 Z1490 93)⟩,Z2675,(R Z4226 u106 106)⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z5780,(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨Z1736,(R Z7522 u99 99),Z1736,Z1736⟩,Z2999,Z4446⟩,⟨⟨(R Z1013 u28 28),Z6210,(R Z1013 u28 28),(R Z1013 u28 28)⟩,⟨Z2146,(R Z7737 u99 99),Z2146,Z2146⟩,Z3320,Z4703⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5457 u106 106),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1356,Z6808,Z1356,Z1356⟩,Z2522,Z3735⟩,⟨⟨(R (R (R u72 Z402 72) u88 88) u104 104),Z5653,(R (R (R u72 Z402 72) u88 88) u104 104),(R (R (R u72 Z402 72) u88 88) u104 104)⟩,⟨(R u93 Z1527 93),Z7205,(R u93 Z1527 93),(R u93 Z1527 93)⟩,Z2769,Z4262⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5847 u56 56) u106 106),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1824,(R Z7544 u104 104),Z1824,Z1824⟩,(R (R (R Z3075 u28 28) u44 44) u64 64),(R Z4528 u106 106)⟩,⟨⟨(R u93 Z1070 93),Z6378,(R u93 Z1070 93),(R u93 Z1070 93)⟩,(R (R Z2241 u99 99) u111 111),Z3384,(R Z5231 u56 56)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z5510,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1400,(R Z6850 u99 99),Z1400,Z1400⟩,(R u113 Z2555 113),Z3808⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u106 106),(R Z5710 u106 106),(R (R (R Z508 u76 76) u78 78) u106 106),(R (R (R Z508 u76 76) u78 78) u106 106)⟩,⟨(R u93 Z1582 93),(R Z7309 u28 28),(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u127 (R u103 Z2827 103) 127),Z4332⟩,⟨⟨Z927,(R Z5998 u104 104),Z927,Z927⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z7589 u104 104),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,(R u128 Z3097 128),(R Z4576 u56 56)⟩,⟨⟨(R Z1143 u88 88),(R (R Z6450 u28 28) u88 88),(R Z1143 u88 88),(R Z1143 u88 88)⟩,(R u109 Z2322 109),Z3488,Z5262⟩⟩,⟨⟨⟨(R u1 Z195 1),Z5554,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1462 u76 76),Z6953,(R Z1462 u76 76),(R Z1462 u76 76)⟩,(R u113 Z2614 113),Z3866⟩,⟨⟨Z556,Z5740,Z556,Z556⟩,⟨(R u128 Z1645 128),Z7496,(R u128 Z1645 128),(R u128 Z1645 128)⟩,Z2947,Z4382⟩,⟨⟨Z983,Z6078,Z983,Z983⟩,⟨(R Z1976 u104 104),(R (R (R Z7660 u44 44) u88 88) u104 104),(R Z1976 u104 104),(R Z1976 u104 104)⟩,(R u128 (R u127 Z3294 127) 128),(R (R Z4658 u56 56) u106 106)⟩,⟨⟨Z1187,(R Z6538 u104 104),Z1187,Z1187⟩,(R u45 Z2383 45),Z3566,(R Z5308 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z5329,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1197 u88 88),Z6562,(R Z1197 u88 88),(R Z1197 u88 88)⟩,(R (R Z2459 u16 16) u64 64),Z3613⟩,⟨⟨(R u14 Z255 14),(R Z5573 u56 56),(R u14 Z255 14),(R u14 Z255 14)⟩,⟨(R u29 Z1469 29),(R Z6980 u88 88),(R u29 Z1469 29),(R u29 Z1469 29)⟩,(R Z2650 u56 56),Z3876⟩,⟨⟨(R Z561 u76 76),(R Z5747 u56 56),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z7504 u88 88) u104 104),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z2962,Z4402⟩,⟨⟨Z989,Z6118,Z989,Z989⟩,⟨(R (R u103 (R Z2029 u99 99) 103) u111 111),(R Z7673 u88 88),(R (R u103 (R Z2029 u99 99) 103) u111 111),(R (R u103 (R Z2029 u99 99) 103) u111 111)⟩,(R u128 (R u127 Z3299 127) 128),Z4676⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5422,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1327,Z6658,Z1327,Z1327⟩,(R u113 Z2510 113),Z3649⟩,⟨⟨(R u103 (R u72 Z333 72) 103),(R Z5613 u56 56),(R u103 (R u72 Z333 72) 103),(R u103 (R u72 Z333 72) 103)⟩,⟨(R (R u93 Z1499 93) u125 125),Z7089,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,Z2680,Z4236⟩,⟨⟨(R (R Z745 u13 13) u16 16),(R (R Z5798 u56 56) u106 106),(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨Z1761,Z7529,Z1761,Z1761⟩,(R u127 Z3026 127),Z4463⟩,⟨⟨Z1024,(R Z6246 u88 88),Z1024,Z1024⟩,⟨(R Z2160 u44 44),(R Z7745 u104 104),(R Z2160 u44 44),(R Z2160 u44 44)⟩,Z3333,(R Z4715 u56 56)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5469 u56 56),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1380,(R Z6823 u88 88),Z1380,Z1380⟩,(R u49 Z2528 49),Z3762⟩,⟨⟨(R u65 Z441 65),Z5667,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1535 93),(R Z7215 u88 88),(R u93 Z1535 93),(R u93 Z1535 93)⟩,Z2780,Z4280⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5863 u56 56),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1834,Z7552,Z1834,Z1834⟩,(R u128 Z3083 128),(R Z4539 u56 56)⟩,⟨⟨Z1095,(R Z6402 u88 88),Z1095,Z1095⟩,(R (R Z2290 u76 76) u106 106),Z3434,(R Z5240 u106 106)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5519,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1410,(R Z6863 u44 44),Z1410,Z1410⟩,(R u49 Z2577 49),Z3824⟩,⟨⟨(R u12 Z516 12),(R Z5718 u106 106),(R u12 Z516 12),(R u12 Z516 12)⟩,⟨(R u93 Z1593 93),Z7314,(R u93 Z1593 93),(R u93 Z1593 93)⟩,Z2867,Z4346⟩,⟨⟨Z936,Z6018,Z936,Z936⟩,⟨Z1934,Z7618,Z1934,Z1934⟩,(R Z3181 u64 64),Z4602⟩,⟨⟨Z1148,(R Z6470 u88 88),Z1148,Z1148⟩,(R u45 Z2331 45),Z3498,Z5279⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5353,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1203,(R Z6582 u99 99),Z1203,Z1203⟩,(R u128 (R u80 Z2477 80) 128),Z3618⟩,⟨⟨(R Z270 u8 8),Z5584,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u29 Z1476 29),(R Z7003 u99 99),(R u29 Z1476 29),(R u29 Z1476 29)⟩,(R Z2654 u56 56),Z3934⟩,⟨⟨(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),(R Z5768 u106 106),(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z7509 u88 88),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,Z2973,Z4422⟩,⟨⟨Z995,Z6182,Z995,Z995⟩,⟨Z2083,(R (R (R Z7698 u28 28) u44 44) u99 99),Z2083,Z2083⟩,(R u128 Z3305 128),Z4687⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5434,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1345,Z6721,Z1345,Z1345⟩,(R u113 Z2515 113),Z3691⟩,⟨⟨Z340,(R Z5633 u106 106),Z340,Z340⟩,⟨(R u29 (R u14 Z1503 14) 29),(R (R Z7107 u28 28) u88 88),(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,(R u113 Z2720 113),Z4244⟩,⟨⟨(R u80 Z755 80),Z5805,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R Z1788 u39 39),(R Z7536 u99 99),(R Z1788 u39 39),(R Z1788 u39 39)⟩,Z3035,Z4506⟩,⟨⟨Z1035,Z6278,Z1035,Z1035⟩,⟨Z2209,(R (R Z7770 u99 99) u104 104),Z2209,Z2209⟩,Z3352,(R Z5204 u56 56)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z5477 u56 56),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1384 u28 28),(R Z6839 u99 99),(R Z1384 u28 28),(R Z1384 u28 28)⟩,(R u49 Z2532 49),Z3771⟩,⟨⟨(R u14 (R u12 Z470 12) 14),Z5678,(R u14 (R u12 Z470 12) 14),(R u14 (R u12 Z470 12) 14)⟩,⟨(R u29 Z1555 29),(R (R Z7241 u28 28) u44 44),(R u29 Z1555 29),(R u29 Z1555 29)⟩,Z2787,(R Z4298 u56 56)⟩,⟨⟨Z907,Z5958,Z907,Z907⟩,⟨Z1860,(R Z7572 u88 88),Z1860,Z1860⟩,(R u128 Z3089 128),Z4547⟩,⟨⟨Z1111,(R Z6418 u104 104),Z1111,Z1111⟩,(R (R Z2294 u76 76) u106 106),Z3452,Z5248⟩⟩,⟨⟨⟨(R u12 Z149 12),(R Z5528 u56 56),(R u12 Z149 12),(R u12 Z149 12)⟩,⟨Z1441,Z6946,Z1441,Z1441⟩,(R u49 Z2588 49),Z3847⟩,⟨⟨(R u12 Z520 12),Z5722,(R u12 Z520 12),(R u12 Z520 12)⟩,⟨(R (R Z1628 u28 28) u64 64),(R Z7489 u88 88),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,(R (R Z2889 u88 88) u104 104),(R Z4354 u56 56)⟩,⟨⟨Z954,Z6050,Z954,Z954⟩,⟨Z1943,(R (R Z7637 u28 28) u88 88),Z1943,Z1943⟩,(R u128 Z3197 128),Z4612⟩,⟨⟨Z1156,(R Z6486 u88 88),Z1156,Z1156⟩,(R u45 (R u14 Z2336 14) 45),Z3506,(R Z5293 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5373,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1226 u8 8) u56 56),(R (R Z6602 u44 44) u104 104),(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,(R u49 Z2494 49),Z3633⟩,⟨⟨(R Z298 u78 78),Z5599,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u93 Z1486 93),Z7054,(R u93 Z1486 93),(R u93 Z1486 93)⟩,Z2671,Z4210⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z5775 u56 56),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1729,(R (R Z7514 u28 28) u104 104),Z1729,Z1729⟩,(R Z2993 u106 106),Z4436⟩,⟨⟨Z1002,(R Z6198 u99 99),Z1002,Z1002⟩,⟨Z2107,(R (R Z7734 u44 44) u99 99),Z2107,Z2107⟩,Z3317,Z4699⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5445,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1349,(R Z6798 u104 104),Z1349,Z1349⟩,(R u113 Z2519 113),Z3715⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z5645,(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨(R u29 (R u14 Z1508 14) 29),(R (R Z7145 u44 44) u104 104),(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,Z2751,Z4254⟩,⟨⟨(R u80 (R u72 Z812 72) 80),(R Z5812 u56 56),(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨Z1819,(R Z7541 u104 104),Z1819,Z1819⟩,Z3049,Z4518⟩,⟨⟨(R Z1040 u88 88),Z6362,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R (R Z2236 u99 99) u111 111),(R Z7785 u99 99),(R (R Z2236 u99 99) u111 111),(R (R Z2236 u99 99) u111 111)⟩,Z3359,Z5226⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z5495 u56 56),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1394,Z6843,Z1394,Z1394⟩,(R u113 Z2552 113),Z3795⟩,⟨⟨(R u14 Z478 14),(R Z5698 u56 56),(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R u29 Z1567 29),(R Z7275 u44 44),(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u127 (R u103 Z2821 103) 127),Z4322⟩,⟨⟨Z923,(R Z5986 u28 28),Z923,Z923⟩,⟨(R (R Z1867 u99 99) u104 104),(R (R Z7581 u28 28) u44 44),(R (R Z1867 u99 99) u104 104),(R (R Z1867 u99 99) u104 104)⟩,Z3094,Z4565⟩,⟨⟨Z1139,Z6434,Z1139,Z1139⟩,(R u45 (R Z2312 u13 13) 45),Z3460,Z5256⟩⟩,⟨⟨⟨(R u72 Z180 72),Z5537,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨Z1454,(R Z6950 u99 99),Z1454,Z1454⟩,(R u113 Z2602 113),Z3860⟩,⟨⟨Z551,(R Z5735 u106 106),Z551,Z551⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),(R Z7493 u104 104),(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,(R u113 Z2934 113),Z4370⟩,⟨⟨Z962,(R Z6066 u99 99),Z962,Z962⟩,⟨(R Z1973 u104 104),(R (R Z7644 u88 88) u104 104),(R Z1973 u104 104),(R Z1973 u104 104)⟩,(R u128 (R u127 Z3291 127) 128),(R Z4654 u106 106)⟩,⟨⟨Z1172,(R Z6514 u28 28),Z1172,Z1172⟩,(R u109 Z2357 109),Z3545,(R Z5299 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z5404 u56 56),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u93 Z1281 93),(R Z6630 u44 44),(R u93 Z1281 93),(R u93 Z1281 93)⟩,(R u49 Z2505 49),Z3642⟩,⟨⟨(R (R Z322 u8 8) u39 39),(R Z5604 u56 56),(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,⟨(R u93 Z1491 93),Z7085,(R u93 Z1491 93),(R u93 Z1491 93)⟩,Z2676,(R Z4227 u106 106)⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z5781,(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨Z1737,(R Z7523 u104 104),Z1737,Z1737⟩,Z3003,Z4450⟩,⟨⟨Z1017,Z6214,Z1017,Z1017⟩,⟨Z2156,(R (R Z7741 u44 44) u104 104),Z2156,Z2156⟩,Z3323,Z4704⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5460 u56 56),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1357,(R Z6811 u44 44),Z1357,Z1357⟩,(R u49 Z2523 49),Z3756⟩,⟨⟨Z406,Z5654,Z406,Z406⟩,⟨(R u93 Z1528 93),(R Z7206 u99 99),(R u93 Z1528 93),(R u93 Z1528 93)⟩,Z2773,Z4270⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5848 u56 56) u106 106),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1825,(R Z7546 u44 44),Z1825,Z1825⟩,(R (R (R Z3077 u28 28) u44 44) u64 64),Z4530⟩,⟨⟨(R u93 Z1076 93),Z6379,(R u93 Z1076 93),(R u93 Z1076 93)⟩,Z2273,Z3385,Z5232⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5512,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1403,(R Z6851 u99 99),Z1403,Z1403⟩,(R u113 Z2556 113),Z3813⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u106 106),Z5712,(R (R (R Z511 u76 76) u78 78) u106 106),(R (R (R Z511 u76 76) u78 78) u106 106)⟩,⟨(R u127 (R u93 Z1583 93) 127),Z7310,(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,(R u103 Z2829 103),Z4334⟩,⟨⟨Z931,(R Z6002 u44 44),Z931,Z931⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z7599 u99 99),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,Z3098,Z4580⟩,⟨⟨(R Z1144 u88 88),(R Z6454 u88 88),(R Z1144 u88 88),(R Z1144 u88 88)⟩,(R u109 Z2324 109),Z3489,Z5272⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z5555 u56 56),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1463 u76 76),Z6957,(R Z1463 u76 76),(R Z1463 u76 76)⟩,(R u113 Z2616 113),Z3868⟩,⟨⟨Z557,Z5741,Z557,Z557⟩,⟨(R u128 (R u80 Z1648 80) 128),Z7499,(R u128 (R u80 Z1648 80) 128),(R u128 (R u80 Z1648 80) 128)⟩,Z2949,Z4384⟩,⟨⟨Z984,Z6082,Z984,Z984⟩,⟨(R (R (R u103 (R Z2024 u99 99) 103) u104 104) u111 111),(R (R Z7661 u88 88) u104 104),(R (R (R u103 (R Z2024 u99 99) 103) u104 104) u111 111),(R (R (R u103 (R Z2024 u99 99) 103) u104 104) u111 111)⟩,(R u128 (R u127 Z3295 127) 128),(R (R Z4659 u56 56) u106 106)⟩,⟨⟨Z1192,(R Z6542 u44 44),Z1192,Z1192⟩,(R u45 Z2386 45),Z3572,Z5310⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19302 ok19302)
