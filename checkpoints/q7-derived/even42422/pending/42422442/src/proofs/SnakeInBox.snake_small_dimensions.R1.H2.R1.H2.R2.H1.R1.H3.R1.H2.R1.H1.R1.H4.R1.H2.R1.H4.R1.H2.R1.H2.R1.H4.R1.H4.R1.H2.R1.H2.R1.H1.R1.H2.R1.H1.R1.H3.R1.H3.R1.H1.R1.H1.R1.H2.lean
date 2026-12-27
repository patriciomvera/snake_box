import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s30237 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244397) (lf 130857453863016) (lf 57349)) (node (lf 57727112224777) (lf 105564793733166) (lf 57727112224777) (lf 57727112224777)) (node (lf 1035945575395639430) (lf 963882476215369804) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040960235) (lf 1153003977508569102) (lf 16040960235) (lf 16040960235))) (node (node (lf 9740205152082650513412) (lf 1597518) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1071961176664260774) (lf 7084306412609045069848) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 61028331806735) (lf 1130531059751780372) (lf 61028331806735) (lf 61028331806735)) (node (lf 64329148440629) (lf 9076626829067826954262) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 12147925125) (lf 107213926875180) (lf 12147925125) (lf 12147925125)) (node (lf 3825655861) (lf 8265006123018195828766) (lf 3825655861) (lf 3825655861)) (node (lf 1827037) (lf 138005219033136) (lf 1827037) (lf 1827037)) (node (lf 3260675) (lf 7231952429390097743908) (lf 3260675) (lf 3260675))) (node (node (lf 35736342749209) (lf 13086916686) (lf 35736342749209) (lf 35736342749209)) (node (lf 4362592287) (lf 7896107278036934131756) (lf 4362592287) (lf 4362592287)) (node (lf 1990891) (lf 738665108095631368) (lf 1990891) (lf 1990891)) (node (lf 3522875) (lf 2097200) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1335443) (lf 3187075) (lf 1335443) (lf 1335443)) (node (lf 1044936279962468516) (lf 138550545711156) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 128107132035271) (lf 1130517864806744072) (lf 128107132035271) (lf 128107132035271)) (node (lf 15906726093) (lf 1153012773601722382) (lf 15906726093) (lf 15906726093))) (node (node (lf 1006739467) (lf 810737553325326360) (lf 1006739467) (lf 1006739467)) (node (lf 12148170899) (lf 864774695634255896) (lf 12148170899) (lf 12148170899)) (node (lf 123709085556937) (lf 137999715434528) (lf 123709085556937) (lf 123709085556937)) (node (lf 974951) (lf 1044925280483049504) (lf 974951) (lf 974951))) (node (node (lf 118207768879239) (lf 107214061289518) (lf 118207768879239) (lf 118207768879239)) (node (lf 3825541145) (lf 7084324435803647606824) (lf 3825541145) (lf 3825541145)) (node (lf 8389369941) (lf 1130534361507938372) (lf 8389369941) (lf 8389369941)) (node (lf 3195157) (lf 17181212708) (lf 3195157) (lf 3195157))) (node (node (lf 29140078338053) (lf 98966247473176) (lf 29140078338053) (lf 29140078338053)) (node (lf 35737953509409) (lf 8265042160611307880494) (lf 35737953509409) (lf 35737953509409)) (node (lf 6778560549) (lf 8560036922513145774088) (lf 6778560549) (lf 6778560549)) (node (lf 3342663) (lf 1153035866164822072) (lf 3342663) (lf 3342663)))) (node (node (node (lf 13221568645) (lf 107213658325027) (lf 13221568645) (lf 13221568645)) (node (lf 59926403964965) (lf 112163608428616) (lf 59926403964965) (lf 59926403964965)) (node (lf 1053954476615417994) (lf 1130512367516958732) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 7449960495) (lf 129751902421006) (lf 7449960495) (lf 7449960495))) (node (node (lf 918828891447050372) (lf 864780749256523806) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 93091568025198314593222676) (lf 1134990677303263256) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 12544308434414017740820) (lf 1130504672546062372) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1693418338862825528) (lf 1071957873766367264) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 31338296188937) (lf 13086867510) (lf 31338296188937) (lf 31338296188937)) (node (lf 417835) (lf 864783491727278120) (lf 417835) (lf 417835)) (node (lf 778319) (lf 1130537660848177232) (lf 778319) (lf 778319)) (node (lf 3162407) (lf 8560226090190170095654) (lf 3162407) (lf 3162407))) (node (node (lf 8412526037914533249156) (lf 109961766567966) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1614019) (lf 918833285667848244) (lf 1614019) (lf 1614019)) (node (lf 7047274567) (lf 1153022668803866632) (lf 7047274567) (lf 7047274567)) (node (lf 3375445) (lf 1153035866970128452) (lf 3375445) (lf 3375445)))) (node (node (node (lf 4765048839) (lf 12080144436) (lf 4765048839) (lf 4765048839)) (node (lf 1062952877763674252) (lf 15033172052) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 112713566560397) (lf 1130512367651176462) (lf 112713566560397) (lf 112713566560397)) (node (lf 17248886993) (lf 828744798566613014) (lf 17248886993) (lf 17248886993))) (node (node (lf 5570224147) (lf 810740302842593320) (lf 5570224147) (lf 5570224147)) (node (lf 9002857885867424645268) (lf 7527055295275178770462) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 999917328870719638) (lf 1130531060959739942) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 9445872513899808129212) (lf 2097184) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 12617678988) (lf 1135012667535679552) (lf 12617678988) (lf 12617678988)) (node (lf 4094074925) (lf 918826688598081576) (lf 4094074925) (lf 4094074925)) (node (lf 140752589668572) (lf 1130534364192292972) (lf 140752589668572) (lf 140752589668572)) (node (lf 3277107) (lf 1044936275599491120) (lf 3277107) (lf 3277107))) (node (node (lf 1384489) (lf 117659019165736) (lf 1384489) (lf 1384489)) (node (lf 918844288368394372) (lf 1008923970718318646) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 16577781927) (lf 127552476479496) (lf 16577781927) (lf 16577781927)) (node (lf 3490145) (lf 130855172161606) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1106053) (lf 3244399) (lf 135255768875116) (lf 1106053)) (node (lf 57728185999369) (lf 11677630510) (lf 57728185999369) (lf 57728185999369)) (node (lf 40136939708425) (lf 1135030259721961556) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040943787) (lf 882783596853854222) (lf 16040943787) (lf 16040943787))) (node (node (lf 92919001325703) (lf 14362001475) (lf 92919001325703) (lf 92919001325703)) (node (lf 8781505959233624260750) (lf 7379472332187444281368) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 100949364644900102929465414) (lf 1130538756333289492) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7852433461) (lf 9076734915458884042774) (lf 7852433461) (lf 7852433461))) (node (node (lf 17044108140551) (lf 900814488306475052) (lf 17044108140551) (lf 17044108140551)) (node (lf 31339772715033) (lf 918821190637289502) (lf 31339772715033) (lf 31339772715033)) (node (lf 1827027) (lf 16845832248) (lf 1827027) (lf 1827027)) (node (lf 3449251) (lf 9002839860469435924516) (lf 3449251) (lf 3449251))) (node (node (lf 1297071879269629976) (lf 138551552344142) (lf 1297071879269629976) (lf 1297071879269629976)) (node (lf 516151) (lf 1008900880974118956) (lf 516151) (lf 516151)) (node (lf 1990819) (lf 9127067656) (lf 1990819) (lf 1990819)) (node (lf 3440961) (lf 1108019656671526960) (lf 3440961) (lf 3440961)))) (node (node (node (lf 872488965) (lf 3416479) (lf 872488965) (lf 872488965)) (node (lf 1044936279962452104) (lf 639030) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 114912455598217) (lf 1130534357481406472) (lf 114912455598217) (lf 114912455598217)) (node (lf 16980484325) (lf 9529851918) (lf 16980484325) (lf 16980484325))) (node (node (lf 11476787339) (lf 878307490654584856) (lf 11476787339) (lf 11476787339)) (node (lf 1482805) (lf 963853888912801816) (lf 1482805) (lf 1482805)) (node (lf 123159329734856) (lf 138002668584992) (lf 123159329734856) (lf 123159329734856)) (node (lf 7986667575) (lf 1071947978161569824) (lf 7986667575) (lf 7986667575))) (node (node (lf 7895918115861830975622) (lf 107214463746100) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 106115288604825) (lf 783718697763455016) (lf 106115288604825) (lf 106115288604825)) (node (lf 1843421) (lf 1130517868967493702) (lf 1843421) (lf 1843421)) (node (lf 3490073) (lf 828753594659766310) (lf 3490073) (lf 3490073))) (node (node (lf 88255274378863047984037892) (lf 112160387203096) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 11806208975238511067168) (lf 864790088797044788) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 15638241477) (lf 891787497708060680) (lf 15638241477) (lf 15638241477)) (node (lf 3440973) (lf 135252279214136) (lf 3440973) (lf 3440973)))) (node (node (node (lf 11074183301) (lf 10940039198) (lf 11074183301) (lf 11074183301)) (node (lf 59926403915789) (lf 123158724870216) (lf 59926403915789) (lf 59926403915789)) (node (lf 59928551710789) (lf 1130533258238197772) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040943791) (lf 8781713106670514438158) (lf 16040943791) (lf 16040943791))) (node (node (lf 43433863667727) (lf 89620801503262) (lf 43433863667727) (lf 43433863667727)) (node (lf 134702322573461) (lf 7084306415907579953182) (lf 134702322573461) (lf 134702322573461)) (node (lf 65426780905495) (lf 1130531060825522212) (lf 65426780905495) (lf 65426780905495)) (node (lf 2072827) (lf 936857579513495584) (lf 2072827) (lf 2072827))) (node (node (lf 84122774184073) (lf 117658683621430) (lf 84122774184073) (lf 84122774184073)) (node (lf 1548459) (lf 1008898681950617640) (lf 1548459) (lf 1548459)) (node (lf 15101321375) (lf 16846258284) (lf 15101321375) (lf 15101321375)) (node (lf 3309863) (lf 127554489745446) (lf 3309863) (lf 3309863))) (node (node (lf 88859811120685952419553314) (lf 117658348077086) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1613893) (lf 105558753935414) (lf 1613893) (lf 1613893)) (node (lf 7449927719) (lf 8560172030501967134728) (lf 7449927719) (lf 7449927719)) (node (lf 3359063) (lf 134153572876356) (lf 3359063) (lf 3359063)))) (node (node (node (lf 13355786375) (lf 12885426211) (lf 13355786375) (lf 13355786375)) (node (lf 26941189316623) (lf 138553498501216) (lf 26941189316623) (lf 26941189316623)) (node (lf 130306155323533) (lf 1130534357884059662) (lf 130306155323533) (lf 130306155323533)) (node (lf 140753462165712) (lf 6789140491931134230550) (lf 140753462165712) (lf 140753462165712))) (node (node (lf 12013723795) (lf 900827139132686376) (lf 12013723795) (lf 12013723795)) (node (lf 65424767508503) (lf 7527082316872943042590) (lf 65424767508503) (lf 65424767508503)) (node (lf 9076798001593970114710) (lf 1130538757541249062) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 210014640652350) (lf 747687701318516772) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 120958896734348) (lf 109962102161480) (lf 120958896734348) (lf 120958896734348)) (node (lf 12953559213) (lf 7379481350381815316524) (lf 12953559213) (lf 12953559213)) (node (lf 843877) (lf 1130538762373087342) (lf 843877) (lf 843877)) (node (lf 3473717) (lf 1107986671322202160) (lf 3473717) (lf 3473717))) (node (node (lf 57727112241189) (lf 98967589650476) (lf 57727112241189) (lf 57727112241189)) (node (lf 1630279) (lf 7896125303430559924288) (lf 1630279) (lf 1630279)) (node (lf 7047028777) (lf 17180983304) (lf 7047028777) (lf 7047028777)) (node (lf 3195235) (lf 8707908146763358076998) (lf 3195235) (lf 3195235))))) (node (node (node (node (lf 1597573) (lf 3482023) (lf 135256305746036) (lf 1597573)) (node (lf 101716168335497) (lf 12080037940) (lf 101716168335497) (lf 101716168335497)) (node (lf 57729796874309) (lf 1130484879457419272) (lf 57729796874309) (lf 57729796874309)) (node (lf 68726792478765) (lf 1071934784021987342) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 110511187370117) (lf 15033983072) (lf 110511187370117) (lf 110511187370117)) (node (lf 35737416605737) (lf 783709901670432792) (lf 35737416605737) (lf 35737416605737)) (node (lf 44535523156041) (lf 1130504671606538262) (lf 44535523156041) (lf 44535523156041)) (node (lf 138554908754148) (lf 134150485868566) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 30238650327047) (lf 1135001675037114412) (lf 30238650327047) (lf 30238650327047)) (node (lf 35737953542169) (lf 963857187447881758) (lf 35737953542169) (lf 35737953542169)) (node (lf 2056403) (lf 1130537659237564472) (lf 2056403) (lf 2056403)) (node (lf 3178761) (lf 108862657576996) (lf 3178761) (lf 3178761))) (node (node (lf 352291) (lf 138546787287107) (lf 352291) (lf 352291)) (node (lf 12953575599) (lf 95662746550318) (lf 12953575599) (lf 12953575599)) (node (lf 7852597349) (lf 6789140484234552836104) (lf 7852597349) (lf 7852597349)) (node (lf 3178821) (lf 9002893914660080746552) (lf 3178821) (lf 3178821)))) (node (node (node (lf 2483134469) (lf 3539325) (lf 2483134469) (lf 2483134469)) (node (lf 11611234443) (lf 16912449590) (lf 11611234443) (lf 11611234443)) (node (lf 936859236700815496) (lf 1130481581190922252) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16980484269) (lf 140747018207246) (lf 16980484269) (lf 16980484269))) (node (node (lf 42334217674757) (lf 1135014318682636312) (lf 42334217674757) (lf 42334217674757)) (node (lf 64325255864357) (lf 7896071238244798824472) (lf 64325255864357) (lf 64325255864357)) (node (lf 5704933395) (lf 138004547862560) (lf 5704933395) (lf 5704933395)) (node (lf 16577872086) (lf 393248) (lf 16577872086) (lf 16577872086))) (node (node (lf 1253401) (lf 107214463991860) (lf 1253401) (lf 1253401)) (node (lf 101716906541208) (lf 7895990182247599030312) (lf 101716906541208) (lf 101716906541208)) (node (lf 1826911) (lf 1130534361642156102) (lf 1826911) (lf 1826911)) (node (lf 3490079) (lf 1044926379994775590) (lf 3490079) (lf 3490079))) (node (node (lf 125905692598437) (lf 123155503644696) (lf 125905692598437) (lf 125905692598437)) (node (lf 1153027620231151800) (lf 7527136372163099492404) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15906676901) (lf 1071931485487235080) (lf 15906676901) (lf 15906676901)) (node (lf 3408207) (lf 1153055657374416952) (lf 3408207) (lf 3408207)))) (node (node (node (lf 1006706695) (lf 13087604776) (lf 1006706695) (lf 1006706695)) (node (lf 90673421238057828838834188) (lf 117661435084876) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 59928551661581) (lf 140754333827084) (lf 59928551661581) (lf 59928551661581)) (node (lf 17248936173) (lf 9932374036) (lf 17248936173) (lf 17248936173))) (node (node (lf 96217938911367) (lf 107212987596830) (lf 96217938911367) (lf 96217938911367)) (node (lf 134702591025317) (lf 774706000950558750) (lf 134702591025317) (lf 134702591025317)) (node (lf 12618104422856248573974) (lf 1130538757407031332) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 1711436585663037532) (lf 1044949469739221024) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 828746454143238280) (lf 138551552344118) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 2056383) (lf 9298023796645367906344) (lf 2056383) (lf 2056383)) (node (lf 1585320401457348640) (lf 16846340214) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3457325) (lf 1153049059096592422) (lf 3457325) (lf 3457325))) (node (node (lf 127005338443943) (lf 95668786282536) (lf 127005338443943) (lf 127005338443943)) (node (lf 46734412128261) (lf 963880277192015926) (lf 46734412128261) (lf 46734412128261)) (node (lf 16040927463) (lf 108860778528776) (lf 16040927463) (lf 16040927463)) (node (lf 3359067) (lf 9003074065242245660740) (lf 3359067) (lf 3359067)))) (node (node (node (lf 11208417415) (lf 13423108168) (lf 11208417415) (lf 11208417415)) (node (lf 61026049777679) (lf 711652307632373784) (lf 61026049777679) (lf 61026049777679)) (node (lf 8707800064226900869260) (lf 1130493676355878932) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16443662547) (lf 9076536757075279380502) (lf 16443662547) (lf 16443662547))) (node (node (lf 46732801155093) (lf 92369916166184) (lf 46732801155093) (lf 46732801155093)) (node (lf 93696104730989123407855654) (lf 918821190502891550) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 761883) (lf 138001997414448) (lf 761883) (lf 761883)) (node (lf 17249050849) (lf 9076545771971115532324) (lf 17249050849) (lf 17249050849))) (node (node (lf 86441664369572614550798358) (lf 112155823800387) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1548469) (lf 918828887084285996) (lf 1548469) (lf 1548469)) (node (lf 1925349) (lf 140754334679156) (lf 1925349) (lf 1925349)) (node (lf 3408183) (lf 1044943972181000240) (lf 3408183) (lf 3408183))) (node (node (lf 31338833174537) (lf 112161729380396) (lf 31338833174537) (lf 31338833174537)) (node (lf 98531217821732469624815622) (lf 1135012667535818816) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 128108608430249) (lf 108861046964236) (lf 128108608430249) (lf 128108608430249)) (node (lf 3424613) (lf 134154378182736) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 1597575) (lf 3424633) (lf 9076897093423981297774) (lf 1597575)) (node (lf 128105521160357) (lf 12080234548) (lf 128105521160357) (lf 128105521160357)) (node (lf 12101532530700077006856) (lf 137997836484616) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 68726792233005) (lf 90169483231246) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 900812293645844612) (lf 734173610880778264) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1369129474381414440) (lf 810731499434704920) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 1513254010252525640) (lf 1130531059885998102) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 1135041812513980596) (lf 1153056754604359702) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 87421443301523) (lf 900815593925050414) (lf 87421443301523) (lf 87421443301523)) (node (lf 3825639449) (lf 9298122870339612098590) (lf 3825639449) (lf 3825639449)) (node (lf 6510321749) (lf 1130517868833275972) (lf 6510321749) (lf 6510321749)) (node (lf 3195149) (lf 129753378816036) (lf 3195149) (lf 3195149))) (node (node (lf 1400995) (lf 86871619387416) (lf 1400995) (lf 1400995)) (node (lf 1581121) (lf 7527172397661583638574) (lf 1581121) (lf 1581121)) (node (lf 7315693637) (lf 8781388844198808289288) (lf 7315693637) (lf 7315693637)) (node (lf 3342661) (lf 1153030368606601272) (lf 3342661) (lf 3342661)))) (node (node (node (lf 4630814725) (lf 3441023) (lf 4630814725) (lf 4630814725)) (node (lf 8633859947400709554314) (lf 12885590080) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1044949476249731208) (lf 1130494775330652172) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 139104127393965) (lf 108861181181966) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 13758472331) (lf 810737553727979550) (lf 13758472331) (lf 13758472331)) (node (lf 93091568025198314593337380) (lf 918817892102406168) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 64327135043605) (lf 17180131355) (lf 64327135043605) (lf 64327135043605)) (node (lf 7986913385) (lf 17180262432) (lf 7986913385) (lf 7986913385))) (node (node (lf 31337759301641) (lf 1135014320561684532) (lf 31337759301641) (lf 31337759301641)) (node (lf 499763) (lf 7527082322370501181480) (lf 499763) (lf 499763)) (node (lf 6510338079) (lf 16846028880) (lf 6510338079) (lf 6510338079)) (node (lf 3195173) (lf 8560118003799113007142) (lf 3195173) (lf 3195173))) (node (node (lf 125906229502117) (lf 95668115193886) (lf 125906229502117) (lf 125906229502117)) (node (lf 565315) (lf 9298023803242437673012) (lf 565315) (lf 565315)) (node (lf 9003074085041038983332) (lf 101164197019656) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3211601) (lf 8707755023276515573828) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1543626759) (lf 11677319203) (lf 1543626759) (lf 1543626759)) (node (lf 130303739076749) (lf 14362001486) (lf 130303739076749) (lf 130303739076749)) (node (lf 100344827939107644646129676) (lf 1130494775464869902) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 17248936145) (lf 108861583835156) (lf 17248936145) (lf 17248936145))) (node (node (lf 95668115988618) (lf 1134993975838007326) (lf 95668115988618) (lf 95668115988618)) (node (lf 9002857885867424759972) (lf 774706002561171486) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 135804653068487) (lf 1130511269750145062) (lf 135804653068487) (lf 135804653068487)) (node (lf 14020088509751603462204) (lf 15838576672) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 101165338624136) (lf 105558753960000) (lf 101165338624136) (lf 101165338624136)) (node (lf 1126004373065187498) (lf 7896107275837910876200) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 141302345490641) (lf 1130534363923857512) (lf 141302345490641) (lf 141302345490641)) (node (lf 3211569) (lf 882806686598234160) (lf 3211569) (lf 3211569))) (node (node (lf 1035923583082487970) (lf 109962437656616) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 97926681115943859833552900) (lf 963882476215304246) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16577847527) (lf 8560226073697495678984) (lf 16577847527) (lf 16577847527)) (node (lf 3318163) (lf 8707800060372300988486) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1122313) (lf 13691805772) (lf 1122313) (lf 1122313)) (node (lf 91277957943849737030778894) (lf 711652309645639704) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 44535523139655) (lf 1130511268542185492) (lf 44535523139655) (lf 44535523139655)) (node (lf 16309182643) (lf 1107967979624464406) (lf 16309182643) (lf 16309182643))) (node (node (lf 99516071190675) (lf 1135014319756378152) (lf 99516071190675) (lf 99516071190675)) (node (lf 1515577) (lf 7527136360068471586846) (lf 1515577) (lf 1515577)) (node (lf 680011) (lf 138004547862576) (lf 680011) (lf 680011)) (node (lf 141304157438144) (lf 11006246948) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 122056462221454) (lf 1008918473160097859) (lf 122056462221454) (lf 122056462221454)) (node (lf 2072765) (lf 8265006130714777223212) (lf 2072765) (lf 2072765)) (node (lf 1925351) (lf 639585916024897544) (lf 1925351) (lf 1925351)) (node (lf 3359035) (lf 140751447654448) (lf 3359035) (lf 3359035))) (node (node (lf 26940786647049) (lf 123156845821996) (lf 26940786647049) (lf 26940786647049)) (node (lf 1035945575462789314) (lf 1135017065582280776) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 15638012073) (lf 1153055654421626892) (lf 15638012073) (lf 15638012073)) (node (lf 3309929) (lf 9003056057440805912656) (lf 3309929) (lf 3309929)))))) (node (node (node (node (node (lf 90117) (lf 3309933) (lf 134155988795496) (lf 90117)) (node (lf 31339370061833) (lf 109962840309806) (lf 31339370061833) (lf 31339370061833)) (node (lf 1646665) (lf 1008918473160163404) (lf 1646665) (lf 1646665)) (node (lf 15906726091) (lf 747675606019473422) (lf 15906726091) (lf 15906726091))) (node (node (lf 79791760605869319544422404) (lf 1335380) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1071952929991475342) (lf 6420241640352802766872) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 61028197556295) (lf 1130533258775068692) (lf 61028197556295) (lf 61028197556295)) (node (lf 8389566565) (lf 108861718052886) (lf 8389566565) (lf 8389566565))) (node (node (lf 810731505810817156) (lf 864785697394393132) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 35737953558569) (lf 9298023791147809767454) (lf 35737953558569) (lf 35737953558569)) (node (lf 1810643) (lf 17181925424) (lf 1810643) (lf 1810643)) (node (lf 3293443) (lf 7305739405685070168100) (lf 3293443) (lf 3293443))) (node (node (lf 53328528793625) (lf 117660831105102) (lf 53328528793625) (lf 53328528793625)) (node (lf 532543) (lf 8265042159511796252716) (lf 532543) (lf 532543)) (node (lf 1925315) (lf 74770012176392) (lf 1925315) (lf 1925315)) (node (lf 3350935) (lf 140753058463792) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1597587) (lf 3219847) (lf 1597587) (lf 1597587)) (node (lf 1044928033423917192) (lf 12885426230) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 114912455614601) (lf 16845438984) (lf 114912455614601) (lf 114912455614601)) (node (lf 15906726061) (lf 828740400520232974) (lf 15906726061) (lf 15906726061))) (node (node (lf 9597722763) (lf 878300893584719896) (lf 9597722763) (lf 9597722763)) (node (lf 16308936883) (lf 900803493190090776) (lf 16308936883) (lf 16308936883)) (node (lf 14027432137) (lf 137999849668640) (lf 14027432137) (lf 14027432137)) (node (lf 974935) (lf 1098968476816801824) (lf 974935) (lf 974935))) (node (node (lf 118208171532435) (lf 1008901984982138926) (lf 118208171532435) (lf 118208171532435)) (node (lf 106115288703145) (lf 7379472340983537303592) (lf 106115288703145) (lf 106115288703145)) (node (lf 8389369933) (lf 1130537660042870852) (lf 8389369933) (lf 8389369933)) (node (lf 3211543) (lf 1153049058962374692) (lf 3211543) (lf 3211543))) (node (node (lf 55528894341157) (lf 10200989720) (lf 55528894341157) (lf 55528894341157)) (node (lf 11806208975238779568176) (lf 9298059828740921819182) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 107598678076773038304034852) (lf 9076545756577952743432) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3408201) (lf 127555697705016) (lf 3408201) (lf 3408201)))) (node (node (node (lf 10000375941) (lf 10939990040) (lf 10000375941) (lf 10000375941)) (node (lf 26941055082509) (lf 13422411848) (lf 26941055082509) (lf 26941055082509)) (node (lf 1679437) (lf 1130517865075179532) (lf 1679437) (lf 1679437)) (node (lf 7449927759) (lf 134149948997646) (lf 7449927759) (lf 7449927759))) (node (node (lf 1171471) (lf 878307491057238046) (lf 1171471) (lf 1171471)) (node (lf 101716973740197) (lf 9298122867041077215256) (lf 101716973740197) (lf 101716973740197)) (node (lf 12544308438262509764628) (lf 1130511269615927332) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 206716105818168) (lf 1098979471933243424) (lf 206716105818168) (lf 206716105818168))) (node (node (lf 10330428900450345598996) (lf 10939433014) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 11584834534455200006170) (lf 900812289283113000) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 6375989279) (lf 1130538760359821392) (lf 6375989279) (lf 6375989279)) (node (lf 3211559) (lf 8707800042780114944038) (lf 3211559) (lf 3211559))) (node (node (lf 8412526040113556504708) (lf 112160789856286) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1630403) (lf 1008905279020630068) (lf 1630403) (lf 1630403)) (node (lf 7047274535) (lf 7305793433487435923464) (lf 7047274535) (lf 7047274535)) (node (lf 3391829) (lf 127556503011396) (lf 3391829) (lf 3391829)))) (node (node (node (lf 9597689991) (lf 13087703092) (lf 9597689991) (lf 9597689991)) (node (lf 8707709974640019669132) (lf 16912449620) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130305886871693) (lf 1130517865209397262) (lf 130305886871693) (lf 130305886871693)) (node (lf 140753462198504) (lf 10066591766) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 10134659219) (lf 92369915920424) (lf 10134659219) (lf 10134659219)) (node (lf 31339772796951) (lf 783713201815928862) (lf 31339772796951) (lf 31339772796951)) (node (lf 1108007568553951382) (lf 1130533259983028262) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 9335178535360133824700) (lf 1099008059235991584) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 14765162636) (lf 1135014321366990912) (lf 14765162636) (lf 14765162636)) (node (lf 8389107765) (lf 9298077839840896450600) (lf 8389107765) (lf 8389107765)) (node (lf 1153045214564942032) (lf 1130537662727225452) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3375413) (lf 1062950674377408560) (lf 3375413) (lf 3375413))) (node (node (lf 26940786663461) (lf 123156577386536) (lf 26940786663461) (lf 26940786663461)) (node (lf 8412634141899923931268) (lf 1135030259721961526) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15503777959) (lf 129751499767816) (lf 15503777959) (lf 15503777959)) (node (lf 3514795) (lf 134153707094086) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1138821) (lf 3285391) (lf 17181802604) (lf 1138821)) (node (lf 101716168335525) (lf 117659421818926) (lf 101716168335525) (lf 101716168335525)) (node (lf 57729796874311) (lf 138005084799003) (lf 57729796874311) (lf 57729796874311)) (node (lf 9224444023324234301610) (lf 891790796242812942) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 110511187370119) (lf 14362894422) (lf 110511187370119) (lf 110511187370119)) (node (lf 26941189365801) (lf 7527046284777389129752) (lf 26941189365801) (lf 26941189365801)) (node (lf 100949364644900102929465358) (lf 1130493676490096662) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 68727329169461) (lf 127553416003606) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 30238650343447) (lf 918828892922937388) (lf 30238650343447) (lf 30238650343447)) (node (lf 3825655849) (lf 918821191039942686) (lf 3825655849) (lf 3825655849)) (node (lf 1827019) (lf 1130531062167699512) (lf 1827019) (lf 1827019)) (node (lf 3482023) (lf 7305793448880598712356) (lf 3482023) (lf 3482023))) (node (node (lf 1297089471455674392) (lf 117653516222531) (lf 1297089471455674392) (lf 1297089471455674392)) (node (lf 4228243487) (lf 7379508373079091216430) (lf 4228243487) (lf 4228243487)) (node (lf 8929278100447367282850) (lf 1044909887320227848) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3506497) (lf 140753863868464) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1409359877) (lf 3441021) (lf 1409359877) (lf 1409359877)) (node (lf 1400875) (lf 688182) (lf 1400875) (lf 1400875)) (node (lf 128106595131529) (lf 1130537656016338952) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906676941) (lf 1044913185855242254) (lf 15906676941) (lf 15906676941))) (node (node (lf 13624270987) (lf 107212584943640) (lf 13624270987) (lf 13624270987)) (node (lf 31339638579237) (lf 1134990677303017496) (lf 31339638579237) (lf 31339638579237)) (node (lf 1728595) (lf 262171) (lf 1728595) (lf 1728595)) (node (lf 7986667575) (lf 140748628738080) (lf 7986667575) (lf 7986667575))) (node (node (lf 963857191877664914) (lf 864790095440904244) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 864792845361676440) (lf 7084333443002902364200) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 16980353229) (lf 16845946950) (lf 16980353229) (lf 16980353229)) (node (lf 3359007) (lf 891803990382477350) (lf 3359007) (lf 3359007))) (node (node (lf 88255274414891845003001860) (lf 10201186328) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 11806208974138999439392) (lf 900818886352879668) (lf 11806208974138999439392) (lf 11806208974138999439392)) (node (lf 15638241445) (lf 936823494652854280) (lf 15638241445) (lf 15638241445)) (node (lf 3457357) (lf 17181376568) (lf 3457357) (lf 3457357)))) (node (node (node (lf 13221666949) (lf 10603749406) (lf 13221666949) (lf 13221666949)) (node (lf 90671650296583557193433100) (lf 138551887888456) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 59928820162629) (lf 1130534357749841932) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040911023) (lf 1153052356020912142) (lf 16040911023) (lf 16040911023))) (node (node (lf 9961593105863866925062) (lf 107212987547678) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 103916265447589) (lf 9297915704756752678942) (lf 103916265447589) (lf 103916265447589)) (node (lf 12618104422856248672326) (lf 1130533259848810532) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 2056435) (lf 13288128544) (lf 2056435) (lf 2056435))) (node (node (lf 101715094462613) (lf 117660831105078) (lf 101715094462613) (lf 101715094462613)) (node (lf 2056381) (lf 7527136365566029725736) (lf 2056381) (lf 2056381)) (node (lf 14967038111) (lf 16846274670) (lf 14967038111) (lf 14967038111)) (node (lf 3326247) (lf 129753513033766) (lf 3326247) (lf 3326247))) (node (node (lf 88859811084653856798556166) (lf 123155906297886) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 46734412161093) (lf 1008911876090232886) (lf 46734412161093) (lf 46734412161093)) (node (lf 7986798663) (lf 8707745983091911983112) (lf 7986798663) (lf 7986798663)) (node (lf 3408215) (lf 135253084520516) (lf 3408215) (lf 3408215)))) (node (node (node (lf 10134610055) (lf 12886237248) (lf 10134610055) (lf 10134610055)) (node (lf 61026184060967) (lf 6346391613663047041048) (lf 61026184060967) (lf 61026184060967)) (node (lf 130305886822541) (lf 1130537656418992142) (lf 130305886822541) (lf 130305886822541)) (node (lf 140753327947984) (lf 7305649325995941199894) (lf 140753327947984) (lf 140753327947984))) (node (node (lf 945853788350218387) (lf 918841537642201128) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 30239992635415) (lf 810734799982854174) (lf 30239992635415) (lf 30239992635415)) (node (lf 778333) (lf 140754334040102) (lf 778333) (lf 778333)) (node (lf 210014640521278) (lf 6789149506826970382372) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 1302559) (lf 109964249645128) (lf 1302559) (lf 1302559)) (node (lf 1581245) (lf 8264952087519248678956) (lf 1581245) (lf 1581245)) (node (lf 876647) (lf 140754334629998) (lf 876647) (lf 876647)) (node (lf 3506485) (lf 140749836845104) (lf 3506485) (lf 3506485))) (node (node (lf 31339370061863) (lf 11543167020) (lf 31339370061863) (lf 31339370061863)) (node (lf 47834058006599) (lf 9298077853035035983936) (lf 47834058006599) (lf 47834058006599)) (node (lf 13282128667113555558440) (lf 8707908112678497615880) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3260771) (lf 127557308317776) (lf 3260771) (lf 3260771))))) (node (node (node (node (lf 1138823) (lf 3252619) (lf 17181868148) (lf 1138823)) (node (lf 128105521160359) (lf 105565196386356) (lf 128105521160359) (lf 128105521160359)) (node (lf 44535120437257) (lf 137997836353544) (lf 44535120437257) (lf 44535120437257)) (node (lf 59930564993069) (lf 140747018076174) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 110512261243017) (lf 16912769148) (lf 110512261243017) (lf 110512261243017)) (node (lf 11215908654132681343016) (lf 7527055291976643887128) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 53331750412365) (lf 1130511268676403222) (lf 53331750412365) (lf 53331750412365)) (node (lf 1135041812513980596) (lf 135249997512726) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 47830836371463) (lf 810743601377476654) (lf 47830836371463) (lf 47830836371463)) (node (lf 4362543157) (lf 1134993975838097438) (lf 4362543157) (lf 4362543157)) (node (lf 2056395) (lf 1130538758749208632) (lf 2056395) (lf 2056395)) (node (lf 3211529) (lf 8560181053094384680996) (lf 3211529) (lf 3211529))) (node (node (lf 417827) (lf 138551552344148) (lf 417827) (lf 417827)) (node (lf 12953575583) (lf 95663149203502) (lf 12953575583) (lf 12953575583)) (node (lf 7047258181) (lf 7305649318299359805448) (lf 7047258181) (lf 7047258181)) (node (lf 3195205) (lf 1153029269094957112) (lf 3195205) (lf 3195205)))) (node (node (node (lf 4630618117) (lf 3359103) (lf 4630618117) (lf 4630618117)) (node (lf 15772000427) (lf 109964048269376) (lf 15772000427) (lf 15772000427)) (node (lf 8560226109437932765320) (lf 1130484879725854732) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15906480301) (lf 9002839848374808018958) (lf 15906480301) (lf 15906480301))) (node (node (lf 9887797121270128132100) (lf 756694358199435294) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 64325255864341) (lf 9298023787849274884120) (lf 64325255864341) (lf 64325255864341)) (node (lf 102158438002440724053245970) (lf 138004682096672) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 135805928259798) (lf 130849266073632) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 18143619768341) (lf 963877534721294388) (lf 18143619768341) (lf 18143619768341)) (node (lf 105565532782744) (lf 810740295527727144) (lf 105565532782744) (lf 105565532782744)) (node (lf 6510338135) (lf 1130537660177088582) (lf 6510338135) (lf 6510338135)) (node (lf 3522847) (lf 1107976775717486630) (lf 3522847) (lf 3522847))) (node (node (lf 125906229469349) (lf 138548666662936) (lf 125906229469349) (lf 125906229469349)) (node (lf 140750441922748) (lf 864790089736650804) (lf 140750441922748) (lf 140750441922748)) (node (lf 16443547845) (lf 140746615554056) (lf 16443547845) (lf 16443547845)) (node (lf 3457359) (lf 7674737355146901635140) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1543577607) (lf 11544059948) (lf 1543577607) (lf 1543577607)) (node (lf 90673421238059478307602444) (lf 123158993305676) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 100344827939109294114947140) (lf 1130485979371716622) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040960209) (lf 828743699055116308) (lf 16040960209) (lf 16040960209))) (node (node (lf 783713206178758790) (lf 963857187447791646) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 134702591025301) (lf 7084324430306089467934) (lf 134702591025301) (lf 134702591025301)) (node (lf 135804116164807) (lf 140754334023716) (lf 135804116164807) (lf 135804116164807)) (node (lf 1711436585663037500) (lf 1062963868517138464) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 84122707067016) (lf 918839888039215168) (lf 84122707067016) (lf 84122707067016)) (node (lf 1466539) (lf 7527172394363048755240) (lf 1466539) (lf 1466539)) (node (lf 12986944728738600452128) (lf 2097179) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3457327) (lf 1153052357631524902) (lf 3457327) (lf 3457327))) (node (node (lf 127004935774343) (lf 98967321215016) (lf 127004935774343) (lf 127004935774343)) (node (lf 55531042021381) (lf 1008916274136809526) (lf 55531042021381) (lf 55531042021381)) (node (lf 16577798375) (lf 8560181037701221892104) (lf 16577798375) (lf 16577798375)) (node (lf 3391835) (lf 1153051260133146692) (lf 3391835) (lf 3391835)))) (node (node (node (lf 13355901063) (lf 13423370312) (lf 13355901063) (lf 13355901063)) (node (lf 91276186993368266130636814) (lf 7084261376612771282968) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 8707854109071898132620) (lf 1130494775867523092) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16443662515) (lf 747680004737122326) (lf 16443662515) (lf 16443662515))) (node (node (lf 46732801122309) (lf 107213658685480) (lf 46732801122309) (lf 46732801122309)) (node (lf 93696104730989123407855638) (lf 86866653528094) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 778323) (lf 138002668585008) (lf 778323) (lf 778323)) (node (lf 17249050817) (lf 1153012775078117412) (lf 17249050817) (lf 17249050817))) (node (node (lf 86441664369572614550798350) (lf 112163272949836) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 16980091061) (lf 94563637575724) (lf 16980091061) (lf 16980091061)) (node (lf 1990885) (lf 140753998102555) (lf 1990885) (lf 1990885)) (node (lf 3424567) (lf 13959299120) (lf 3424567) (lf 3424567))) (node (node (lf 57728185999399) (lf 11543363628) (lf 57728185999399) (lf 57728185999399)) (node (lf 118210990497927) (lf 918844280381472840) (lf 118210990497927) (lf 118210990497927)) (node (lf 15638241481) (lf 114358605185036) (lf 15638241481) (lf 15638241481)) (node (lf 3178857) (lf 135253889826896) (lf 3178857) (lf 3178857))))) (node (node (node (node (lf 1204363) (lf 3449251) (lf 1153056760912593012) (lf 1204363)) (node (lf 128104447385737) (lf 12080283700) (lf 128104447385737) (lf 128104447385737)) (node (lf 114912455614661) (lf 1130504670667014152) (lf 114912455614661) (lf 114912455614661)) (node (lf 13429788191944845590604) (lf 8781388847497343172622) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 7379454317793297612932) (lf 756694357796782104) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1466419) (lf 7084360455804573614104) (lf 1466419) (lf 1466419)) (node (lf 1513262256791076940) (lf 1130533258909286422) (lf 1513262256791076940) (lf 1513262256791076940)) (node (lf 138554908639412) (lf 747687700647411744) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 118207768879251) (lf 900827139535339566) (lf 118207768879251) (lf 118207768879251)) (node (lf 35737953443865) (lf 9298167906335885885470) (lf 35737953443865) (lf 35737953443865)) (node (lf 6510321741) (lf 16845930564) (lf 6510321741) (lf 6510321741)) (node (lf 3244301) (lf 130852890460196) (lf 3244301) (lf 3244301))) (node (node (lf 1466531) (lf 92369177608216) (lf 1466531) (lf 1466531)) (node (lf 35738356228145) (lf 900815588220796974) (lf 35738356228145) (lf 35738356228145)) (node (lf 7315693605) (lf 747672308155727880) (lf 7315693605) (lf 7315693605)) (node (lf 3162439) (lf 114361557975096) (lf 3162439) (lf 3162439)))) (node (node (node (lf 9463472261) (lf 3473791) (lf 9463472261) (lf 9463472261)) (node (lf 1417261) (lf 117660629778496) (lf 1417261) (lf 1417261)) (node (lf 5302231115) (lf 137998104920076) (lf 5302231115) (lf 5302231115)) (node (lf 9298226494919463764140) (lf 114358739402766) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 11610988677) (lf 89620801306654) (lf 11610988677) (lf 11610988677)) (node (lf 93091568025198314593337364) (lf 918817892505059352) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12544308438262509879364) (lf 17181925408) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 7986913337) (lf 891813885987192864) (lf 7986913337) (lf 7986913337))) (node (node (lf 18143619751945) (lf 105564055535670) (lf 18143619751945) (lf 18143619751945)) (node (lf 499739) (lf 810740297540993064) (lf 499739) (lf 499739)) (node (lf 6376054863) (lf 1130531063778312272) (lf 6376054863) (lf 6376054863)) (node (lf 3227941) (lf 1153022670817132582) (lf 3227941) (lf 3227941))) (node (node (lf 6641602578041397330052) (lf 98966650126366) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 581699) (lf 900818887158333492) (lf 581699) (lf 581699)) (node (lf 1892455) (lf 8560117987306438590472) (lf 1892455) (lf 1892455)) (node (lf 3244369) (lf 114362363281476) (lf 3244369) (lf 3244369)))) (node (node (node (lf 2617368583) (lf 11678277678) (lf 2617368583) (lf 2617368583)) (node (lf 846771849111306380) (lf 15033172046) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 114912724082885) (lf 137998239137806) (lf 114912724082885) (lf 114912724082885)) (node (lf 17248919785) (lf 129752305074196) (lf 17248919785) (lf 17248919785))) (node (node (lf 95668115988614) (lf 774711505823563816) (lf 95668115988614) (lf 95668115988614)) (node (lf 9002857885867424759956) (lf 9297933719155262193694) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 122609976533143) (lf 1130512369261789222) (lf 122609976533143) (lf 122609976533143)) (node (lf 9445872513900345131228) (lf 15972810784) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 253979) (lf 963875884313002048) (lf 253979) (lf 253979)) (node (lf 4362575925) (lf 8265042157312772997160) (lf 4362575925) (lf 4362575925)) (node (lf 141302345474257) (lf 1130537662458789992) (lf 141302345474257) (lf 141302345474257)) (node (lf 3244337) (lf 891813885987192880) (lf 3244337) (lf 3244337))) (node (node (lf 8486285992611741450374) (lf 112161460944936) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 125907840344261) (lf 1135019264605519926) (lf 125907840344261) (lf 125907840344261)) (node (lf 16040911047) (lf 8707800026287440527368) (lf 16040911047) (lf 16040911047)) (node (lf 3375457) (lf 1153035867104346182) (lf 3375457) (lf 3375457)))) (node (node (node (lf 40134926082057) (lf 639011) (lf 40134926082057) (lf 40134926082057)) (node (lf 131403384971407) (lf 7895918115857467949080) (lf 131403384971407) (lf 131403384971407)) (node (lf 52232238784583) (lf 1130512368053829652) (lf 52232238784583) (lf 52232238784583)) (node (lf 9224480056519836713138) (lf 101165136543766) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12147925139) (lf 783720904101576748) (lf 12147925139) (lf 12147925139)) (node (lf 35737953558581) (lf 864777995108745246) (lf 35737953558581) (lf 35737953558581)) (node (lf 679963) (lf 138004682096688) (lf 679963) (lf 679963)) (node (lf 3187075) (lf 1044925280483147812) (lf 3187075) (lf 3187075))) (node (node (lf 122058542669974) (lf 1135019267223158860) (lf 122058542669974) (lf 122058542669974)) (node (lf 1564735) (lf 7527172396562072010796) (lf 1564735) (lf 1564735)) (node (lf 1990887) (lf 666607514862911496) (lf 1990887) (lf 1990887)) (node (lf 3391803) (lf 15570108464) (lf 3391803) (lf 3391803))) (node (node (lf 57727649128485) (lf 138550008840236) (lf 57727649128485) (lf 57727649128485)) (node (lf 963880284776317062) (lf 1008916274136907848) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1049465172316979368) (lf 82472901722126) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3342697) (lf 1153049061915164752) (lf 3342697) (lf 3342697)))))) (node (node (node (node (node (lf 90119) (lf 3342701) (lf 135255500439656) (lf 90119)) (node (lf 57728186064937) (lf 112161863598126) (lf 57728186064937) (lf 57728186064937)) (node (lf 44535120453701) (lf 1135019264605585484) (lf 44535120453701) (lf 44535120453701)) (node (lf 15906726059) (lf 78068547059726) (lf 15906726059) (lf 15906726059))) (node (node (lf 9740205152083657170950) (lf 688195) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 1071961176664260750) (lf 774702702415675416) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 61028197556239) (lf 1130534358286712852) (lf 61028197556239) (lf 61028197556239)) (node (lf 8389566549) (lf 9076689879462610255894) (lf 8389566549) (lf 8389566549))) (node (node (lf 1237015) (lf 878307491996762156) (lf 1237015) (lf 1237015)) (node (lf 35737953558553) (lf 7527172388865490616350) (lf 35737953558553) (lf 35737953558553)) (node (lf 1810635) (lf 1130511270958104632) (lf 1810635) (lf 1810635)) (node (lf 3350935) (lf 101166076067876) (lf 3350935) (lf 3350935))) (node (node (lf 53330676293663) (lf 138549404860494) (lf 53330676293663) (lf 53330676293663)) (node (lf 4228309039) (lf 9298059827641410191404) (lf 4228309039) (lf 4228309039)) (node (lf 1925283) (lf 828737101985218568) (lf 1925283) (lf 1925283)) (node (lf 3375425) (lf 1108016358136594480) (lf 3375425) (lf 3375425)))) (node (node (node (lf 7158066364012550996100) (lf 3375485) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8560118005452542083208) (lf 13422362678) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 128106595147913) (lf 1130531058946473992) (lf 128106595147913) (lf 128106595147913)) (node (lf 139104127639757) (lf 891790796242944014) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 11476770955) (lf 89620398653464) (lf 11476770955) (lf 11476770955)) (node (lf 16308920467) (lf 918817891968008216) (lf 16308920467) (lf 16308920467)) (node (lf 15101206733) (lf 138001863180320) (lf 15101206733) (lf 15101206733)) (node (lf 974903) (lf 91262686642208) (lf 974903) (lf 974903))) (node (node (lf 118208171532423) (lf 1135002774548742190) (lf 118208171532423) (lf 118208171532423)) (node (lf 106115288703129) (lf 774711500119310376) (lf 106115288703129) (lf 106115288703129)) (node (lf 15101305037) (lf 1130538759554515012) (lf 15101305037) (lf 15101305037)) (node (lf 3277079) (lf 9076897052742051069988) (lf 3277079) (lf 3277079))) (node (node (lf 55528357404677) (lf 105563317338136) (lf 55528357404677) (lf 55528357404677)) (node (lf 11806208975238779568160) (lf 9298077843139431333934) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 15906709733) (lf 1153012773199069192) (lf 15906709733) (lf 15906709733)) (node (lf 3375437) (lf 130854232637496) (lf 3375437) (lf 3375437)))) (node (node (node (lf 11074117765) (lf 10201096216) (lf 11074117765) (lf 11074117765)) (node (lf 59926672416805) (lf 13422461000) (lf 59926672416805) (lf 59926672416805)) (node (lf 44535388921925) (lf 16845471756) (lf 44535388921925) (lf 44535388921925)) (node (lf 7449731119) (lf 135249460641806) (lf 7449731119) (lf 7449731119))) (node (node (lf 43432789794827) (lf 918823944785068062) (lf 43432789794827) (lf 43432789794827)) (node (lf 101716973740181) (lf 6420223629252828135454) (lf 101716973740181) (lf 101716973740181)) (node (lf 1761367) (lf 1130512369127571492) (lf 1761367) (lf 1761367)) (node (lf 206716105719864) (lf 13153894432) (lf 206716105719864) (lf 206716105719864))) (node (node (lf 10330428896601853558792) (lf 5637693494) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1564861) (lf 918826688061030440) (lf 1564861) (lf 1564861)) (node (lf 778271) (lf 140754334384208) (lf 778271) (lf 778271)) (node (lf 3227943) (lf 9002947947960004640806) (lf 3227943) (lf 3227943))) (node (node (lf 1368103) (lf 10603839518) (lf 1368103) (lf 1368103)) (node (lf 1663171) (lf 9298167918430513791028) (lf 1663171) (lf 1663171)) (node (lf 7986864231) (lf 7674728314962298044424) (lf 7986864231) (lf 7986864231)) (node (lf 3424597) (lf 129755526299716) (lf 3424597) (lf 3424597)))) (node (node (node (lf 10134560903) (lf 1335350) (lf 10134560903) (lf 10134560903)) (node (lf 1062952877763625100) (lf 123159664394326) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 130306155323589) (lf 1130531059349127182) (lf 130306155323589) (lf 130306155323589)) (node (lf 130857723298000) (lf 6125057705276382412822) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 12013707411) (lf 107213658439720) (lf 12013707411) (lf 12013707411)) (node (lf 31339772698647) (lf 8264925058224903012382) (lf 31339772698647) (lf 31339772698647)) (node (lf 1108003719927611542) (lf 1130534359494672422) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 7986864191) (lf 140753863868448) (lf 7986864191) (lf 7986864191))) (node (node (lf 14765490324) (lf 918844286085726280) (lf 14765490324) (lf 14765490324)) (node (lf 8389107757) (lf 1008898681950863400) (lf 8389107757) (lf 8389107757)) (node (lf 140752589668560) (lf 140754334613612) (lf 140752589668560) (lf 140752589668560)) (node (lf 3391797) (lf 1071957873766367280) (lf 3391797) (lf 3391797))) (node (node (lf 31338833174565) (lf 138549740404776) (lf 31338833174565) (lf 31338833174565)) (node (lf 1026930679425286276) (lf 918839882334961728) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 9076870068535266164902) (lf 134149546344456) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3539297) (lf 135253218738246) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 1204357) (lf 3309935) (lf 135255903092846) (lf 1204357)) (node (lf 92919941079177) (lf 123156980039726) (lf 92919941079177) (lf 92919941079177)) (node (lf 44535120453641) (lf 1130480481410842632) (lf 44535120453641) (lf 44535120453641)) (node (lf 1941613) (lf 936826793187606542) (lf 1941613) (lf 1941613))) (node (node (lf 110512261111943) (lf 15033720928) (lf 110512261111943) (lf 110512261111943)) (node (lf 35737416622125) (lf 7895981166252251250712) (lf 35737416622125) (lf 35737416622125)) (node (lf 100949364644899552838074382) (lf 1130494776001740822) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 139104664576181) (lf 129752439291926) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 47830836387863) (lf 107213927071788) (lf 47830836387863) (lf 47830836387863)) (node (lf 3825655833) (lf 7896125284738862252062) (lf 3825655833) (lf 3825655833)) (node (lf 2056415) (lf 1130533261190987832) (lf 2056415) (lf 2056415)) (node (lf 3547567) (lf 107763145932836) (lf 3547567) (lf 3547567))) (node (node (lf 303139) (lf 123151745450051) (lf 303139) (lf 303139)) (node (lf 516143) (lf 900815587817996334) (lf 516143) (lf 516143)) (node (lf 1876069) (lf 1071931485487104008) (lf 1876069) (lf 1876069)) (node (lf 3522881) (lf 140753998102576) (lf 3522881) (lf 3522881)))) (node (node (node (lf 2483101701) (lf 3473789) (lf 2483101701) (lf 2483101701)) (node (lf 3154485291) (lf 14362001462) (lf 3154485291) (lf 3154485291)) (node (lf 128107132035209) (lf 1130538755527983112) (lf 128107132035209) (lf 128107132035209)) (node (lf 15906676909) (lf 1071934784022118414) (lf 15906676909) (lf 15906676909))) (node (node (lf 909820592747806859) (lf 1134996726496591896) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 64324987412517) (lf 7527136356769936703512) (lf 64324987412517) (lf 64324987412517)) (node (lf 5839167571) (lf 2056224) (lf 5839167571) (lf 5839167571)) (node (lf 135805928259798) (lf 101158828245024) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 963853893275631750) (lf 878307492533633076) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 105565532881064) (lf 7379481348182792060968) (lf 105565532881064) (lf 105565532881064)) (node (lf 1810637) (lf 1130531063107223622) (lf 1810637) (lf 1810637)) (node (lf 3440927) (lf 936839987327270950) (lf 3440927) (lf 3440927))) (node (node (lf 99517413531813) (lf 10201235480) (lf 99517413531813) (lf 99517413531813)) (node (lf 141300197744825) (lf 918833285130797108) (lf 141300197744825) (lf 141300197744825)) (node (lf 16443613413) (lf 9127198728) (lf 16443613413) (lf 16443613413)) (node (lf 3490125) (lf 9003074058645175894072) (lf 3490125) (lf 3490125)))) (node (node (node (lf 13221798021) (lf 13087522846) (lf 13221798021) (lf 13221798021)) (node (lf 90673421238059478307651620) (lf 13690847308) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 44535388872717) (lf 1130537656284774412) (lf 44535388872717) (lf 44535388872717)) (node (lf 131407344877742) (lf 1153055654555844622) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 9961593105864873598982) (lf 89620801552414) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 103916265447573) (lf 6420241643651337650206) (lf 103916265447573) (lf 103916265447573)) (node (lf 12617996332616565440534) (lf 1130534359360454692) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 2056427) (lf 1071965570347876384) (lf 2056427) (lf 2056427))) (node (node (lf 101715094462601) (lf 138549404860470) (lf 101715094462601) (lf 101715094462601)) (node (lf 1564851) (lf 864783492666884136) (lf 1564851) (lf 1564851)) (node (lf 1843297) (lf 16846323828) (lf 1843297) (lf 1843297)) (node (lf 3391789) (lf 135251071254566) (lf 3391789) (lf 3391789))) (node (node (lf 88859811120682653817520134) (lf 138549069316126) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 42336097181701) (lf 1135012667535654966) (lf 42336097181701) (lf 42336097181701)) (node (lf 7986798631) (lf 9002893888271801679880) (lf 7986798631) (lf 7986798631)) (node (lf 3424599) (lf 17181474884) (lf 3424599) (lf 3424599)))) (node (node (node (lf 11208351879) (lf 12885450816) (lf 11208351879) (lf 11208351879)) (node (lf 61026184060943) (lf 6420178589958019465240) (lf 61026184060943) (lf 61026184060943)) (node (lf 8707854109071898132676) (lf 1130538755930636302) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7986913395) (lf 90170020102166) (lf 7986913395) (lf 7986913395))) (node (node (lf 1220629) (lf 92369916117032) (lf 1220629) (lf 1220629)) (node (lf 65424633159703) (lf 9297969747952281223198) (lf 65424633159703) (lf 65424633159703)) (node (lf 761939) (lf 138001057775664) (lf 761939) (lf 761939)) (node (lf 210014103650366) (lf 91270471270436) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 18144022421519) (lf 112155421147203) (lf 18144022421519) (lf 18144022421519)) (node (lf 16980123837) (lf 864785690750533676) (lf 16980123837) (lf 16980123837)) (node (lf 106994141370981130044981282) (lf 1108019656671526939) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3522869) (lf 13153894448) (lf 3522869) (lf 3522869))) (node (node (lf 26940786663433) (lf 105564659515436) (lf 26940786663433) (lf 26940786663433)) (node (lf 98530627489893313900199942) (lf 105558754050112) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15638257865) (lf 82472767504396) (lf 15638257865) (lf 15638257865)) (node (lf 3309923) (lf 129756331606096) (lf 3309923) (lf 3309923))))) (node (node (node (node (lf 1204359) (lf 3375481) (lf 17181884534) (lf 1204359)) (node (lf 128104447402121) (lf 109963242962996) (lf 128104447402121) (lf 128104447402121)) (node (lf 57729259970569) (lf 1130493675550572552) (lf 57729259970569) (lf 57729259970569)) (node (lf 68726792429613) (lf 738668407435853838) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 756688309476966532) (lf 16912449603) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 1369121227842879528) (lf 783709903281045528) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 53331750412361) (lf 1130512368188047382) (lf 53331750412361) (lf 53331750412361)) (node (lf 138554908754100) (lf 17181098006) (lf 138554908754100) (lf 138554908754100))) (node (node (lf 47832447049751) (lf 95668450803758) (lf 47832447049751) (lf 47832447049751)) (node (lf 31339638497305) (lf 963857187447930910) (lf 31339638497305) (lf 31339638497305)) (node (lf 1126021967398977738) (lf 140754334187576) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 3293449) (lf 114360215797796) (lf 3293449) (lf 3293449))) (node (node (lf 1351843) (lf 1135024764781297750) (lf 1351843) (lf 1351843)) (node (lf 12819226783) (lf 963865983540707374) (lf 12819226783) (lf 12819226783)) (node (lf 7047258149) (lf 90169080578056) (lf 7047258149) (lf 7047258149)) (node (lf 3227973) (lf 108863999754296) (lf 3227973) (lf 3227973)))) (node (node (node (lf 2483200005) (lf 3383707) (lf 2483200005) (lf 2483200005)) (node (lf 11745452171) (lf 112163071557696) (lf 11745452171) (lf 11745452171)) (node (lf 1044945627757707400) (lf 137998104789004) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 139104127590605) (lf 107761669537806) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1207006484530044932) (lf 774708756708950046) (lf 1207006484530044932) (lf 1207006484530044932)) (node (lf 64324987297813) (lf 7527172385566955733016) (lf 64324987297813) (lf 64324987297813)) (node (lf 16309215443) (lf 138005084799008) (lf 16309215443) (lf 16309215443)) (node (lf 16577773782) (lf 134148203610144) (lf 16577773782) (lf 16577773782))) (node (node (lf 13745439023113) (lf 1135006073083625524) (lf 13745439023113) (lf 13745439023113)) (node (lf 864792845361676440) (lf 7084360464600666636328) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 6510338127) (lf 1130538759688732742) (lf 6510338127) (lf 6510338127)) (node (lf 3211553) (lf 140748628820006) (lf 3211553) (lf 3211553))) (node (node (lf 125905424130181) (lf 92369580261406) (lf 125905424130181) (lf 125905424130181)) (node (lf 140750441922744) (lf 864790090139303988) (lf 140750441922744) (lf 140750441922744)) (node (lf 16443547813) (lf 7231952413996934955016) (lf 16443547813) (lf 16443547813)) (node (lf 3539279) (lf 108864805060676) (lf 3539279) (lf 3539279)))) (node (node (node (lf 2617319431) (lf 11543273516) (lf 2617319431) (lf 2617319431)) (node (lf 95119232770189) (lf 138552156323916) (lf 95119232770189) (lf 95119232770189)) (node (lf 100344237589254090412032012) (lf 137998239006734) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 17248936169) (lf 101165002326036) (lf 17248936169) (lf 17248936169))) (node (node (lf 86871016292486) (lf 963877533244899358) (lf 86871016292486) (lf 86871016292486)) (node (lf 134702322458773) (lf 7379472335485979164702) (lf 134702322458773) (lf 134702322458773)) (node (lf 118211661586583) (lf 137999849750566) (lf 118211661586583) (lf 118211661586583)) (node (lf 1711436585662906428) (lf 1071971067906097184) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 101165338640532) (lf 918841539252813888) (lf 101165338640532) (lf 101165338640532)) (node (lf 2056371) (lf 900812289685913640) (lf 2056371) (lf 2056371)) (node (lf 1585320401457250336) (lf 2097403) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3506479) (lf 9076897053841562697766) (lf 3506479) (lf 3506479))) (node (node (lf 127005338427527) (lf 11274731560) (lf 127005338427527) (lf 127005338427527)) (node (lf 97926681079912863791333380) (lf 1135017065582231606) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638257863) (lf 8707754990291166740488) (lf 15638257863) (lf 15638257863)) (node (lf 3440987) (lf 114362497499206) (lf 3440987) (lf 3440987)))) (node (node (node (lf 13356032135) (lf 13691543628) (lf 13356032135) (lf 13356032135)) (node (lf 91277957943850287122169894) (lf 7526983234382605828120) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 8707854107422429315212) (lf 137998641790996) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16577880275) (lf 9076545764274534137878) (lf 16577880275) (lf 16577880275))) (node (node (lf 10182836929063844724740) (lf 963877533915988008) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 93696104703966975552176150) (lf 86867056181278) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 778315) (lf 2056240) (lf 778315) (lf 778315)) (node (lf 141304224555201) (lf 828752495148138532) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 86441664369572064459407374) (lf 963882476215304259) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1548461) (lf 1008900880973873196) (lf 1548461) (lf 1548461)) (node (lf 1876163) (lf 140754334695542) (lf 1876163) (lf 1876163)) (node (lf 3506487) (lf 1044949469739221040) (lf 3506487) (lf 3506487))) (node (node (lf 57727112241161) (lf 11543412780) (lf 57727112241161) (lf 57727112241161)) (node (lf 127007083520135) (lf 918844280784126024) (lf 127007083520135) (lf 127007083520135)) (node (lf 15638241449) (lf 8707800028486463782924) (lf 15638241449) (lf 15638241449)) (node (lf 3211625) (lf 17181573200) (lf 3211625) (lf 3211625))))) (node (node (node (node (lf 1335435) (lf 3506553) (lf 1335435) (lf 1335435)) (node (lf 128105521160329) (lf 117659824472116) (lf 128105521160329) (lf 128105521160329)) (node (lf 128106595147973) (lf 1130511267736879112) (lf 128106595147973) (lf 128106595147973)) (node (lf 13429720636300764741676) (lf 747675606690611214) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 900812294652502150) (lf 774708756306296856) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 3691421747) (lf 7379508360984463310872) (lf 3691421747) (lf 3691421747)) (node (lf 1513262256791076936) (lf 1130534358420930582) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 2023543) (lf 828752495148040224) (lf 2023543) (lf 2023543))) (node (node (lf 87421443301511) (lf 918829992434565166) (lf 87421443301511) (lf 87421443301511)) (node (lf 4362543145) (lf 6420241649148895789096) (lf 4362543145) (lf 4362543145)) (node (lf 8389402717) (lf 1130531062973005892) (lf 8389402717) (lf 8389402717)) (node (lf 3162383) (lf 134151425392676) (lf 3162383) (lf 3162383))) (node (node (lf 1351717) (lf 94568200896536) (lf 1351717) (lf 1351717)) (node (lf 35738356162593) (lf 900815588623450158) (lf 35738356162593) (lf 35738356162593)) (node (lf 7852564549) (lf 6789149491433807593480) (lf 7852564549) (lf 7852564549)) (node (lf 3227975) (lf 8707800052675719594040) (lf 3227975) (lf 3227975)))) (node (node (node (lf 10000343173) (lf 3506559) (lf 10000343173) (lf 10000343173)) (node (lf 26941055131685) (lf 123158187999296) (lf 26941055131685) (lf 26941055131685)) (node (lf 15772262603) (lf 1130504670935449612) (lf 15772262603) (lf 15772262603)) (node (lf 1957999) (lf 8707800029585975410702) (lf 1957999) (lf 1957999))) (node (node (lf 13758472325) (lf 86865915330590) (lf 13758472325) (lf 13758472325)) (node (lf 93091568007182266614972436) (lf 7896125281440327368728) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 12544200348022960848916) (lf 1130494776941264932) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 7986815033) (lf 12348489760) (lf 7986815033) (lf 7986815033))) (node (node (lf 31338296188949) (lf 109964249595958) (lf 31338296188949) (lf 31338296188949)) (node (lf 516147) (lf 8264952085320225423400) (lf 516147) (lf 516147)) (node (lf 778327) (lf 1130533262801600592) (lf 778327) (lf 778327)) (node (lf 3309861) (lf 107763280150566) (lf 3309861) (lf 3309861))) (node (node (lf 8412526040113757855906) (lf 10603642910) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 614467) (lf 8265042163909842763828) (lf 614467) (lf 614467)) (node (lf 7449944167) (lf 9002839845076273135624) (lf 7449944167) (lf 7449944167)) (node (lf 3277139) (lf 8560226106682844512324) (lf 3277139) (lf 3277139)))) (node (node (node (lf 4764852231) (lf 11677491246) (lf 4764852231) (lf 4764852231)) (node (lf 1062952877763674276) (lf 16912449614) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 130306155323595) (lf 1130504671069667342) (lf 130306155323595) (lf 130306155323595)) (node (lf 15906709713) (lf 17181081620) (lf 15906709713) (lf 15906709713))) (node (node (lf 1543675923) (lf 878296496611885096) (lf 1543675923) (lf 1543675923)) (node (lf 9002839869819446395028) (lf 6641611579735509680158) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 135804116066455) (lf 1130517866820010022) (lf 135804116066455) (lf 135804116066455)) (node (lf 9445872513900345131196) (lf 16375513120) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 221203) (lf 963877535526600768) (lf 221203) (lf 221203)) (node (lf 4362575917) (lf 9298059825442386935848) (lf 4362575917) (lf 4362575917)) (node (lf 1153045214564942032) (lf 1130538761970434152) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3326257) (lf 936849882931986480) (lf 3326257) (lf 3326257))) (node (node (lf 1035920284480454790) (lf 11274928168) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 112713432342661) (lf 5637783606) (lf 112713432342661) (lf 112713432342661)) (node (lf 16040911015) (lf 8781587002582412951560) (lf 16040911015) (lf 16040911015)) (node (lf 3408225) (lf 127556637229126) (lf 3408225) (lf 3408225)))) (node (node (node (lf 9740061028098481635332) (lf 1335374) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 131403384938639) (lf 9297870665461944008728) (lf 131403384938639) (lf 131403384938639)) (node (lf 61028331806791) (lf 1130517865612050452) (lf 61028331806791) (lf 61028331806791)) (node (lf 2007157) (lf 8560117995003019984918) (lf 2007157) (lf 2007157))) (node (node (lf 10268876933) (lf 810742501865848876) (lf 10268876933) (lf 10268876933)) (node (lf 31339772813353) (lf 864777995511398430) (lf 31339772813353) (lf 31339772813353)) (node (lf 614427) (lf 138005084799024) (lf 614427) (lf 614427)) (node (lf 3195139) (lf 1098968476816900132) (lf 3195139) (lf 3195139))) (node (node (lf 122058542669966) (lf 1135019264605519939) (lf 122058542669966) (lf 122058542669966)) (node (lf 4362592311) (lf 900814488709169196) (lf 4362592311) (lf 4362592311)) (node (lf 1892547) (lf 81372987424776) (lf 1892547) (lf 1892547)) (node (lf 3440955) (lf 15972810800) (lf 3440955) (lf 3440955))) (node (node (lf 31338833158153) (lf 98967723868206) (lf 31338833158153) (lf 31338833158153)) (node (lf 1035937878814244998) (lf 1135017065582329928) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1925227) (lf 8781325797102559870990) (lf 1925227) (lf 1925227)) (node (lf 3178861) (lf 8781713142954398154832) (lf 3178861) (lf 3178861)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3211631) (lf 17181769832) (lf 77978150488493595035746308)) (node (lf 57727649128457) (lf 11677581358) (lf 57727649128457) (lf 57727649128457)) (node (lf 57729259987013) (lf 138546787287118) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040943819) (lf 828740400520101902) (lf 16040943819) (lf 16040943819))) (node (node (lf 9740205152083657170948) (lf 1597524) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 1071961176664227982) (lf 7084324427007554584600) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 61028197523471) (lf 1130537656821645332) (lf 61028197523471) (lf 61028197523471)) (node (lf 8389566517) (lf 114359276273686) (lf 8389566517) (lf 8389566517))) (node (node (lf 17044108140563) (lf 900814494413422636) (lf 17044108140563) (lf 17044108140563)) (node (lf 4362543159) (lf 8265042151815214858270) (lf 4362543159) (lf 4362543159)) (node (lf 2056413) (lf 1130512370469748792) (lf 2056413) (lf 2056413)) (node (lf 3416479) (lf 8560118002699601379364) (lf 3416479) (lf 3416479))) (node (node (lf 53330676293657) (lf 138546787237955) (lf 53330676293657) (lf 53330676293657)) (node (lf 4228309023) (lf 918828887621337132) (lf 4228309023) (lf 4228309023)) (node (lf 1990851) (lf 936823494652723208) (lf 1990851) (lf 1990851)) (node (lf 3408193) (lf 140753461166128) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1089541) (lf 3391869) (lf 1089541) (lf 1089541)) (node (lf 1044936279962468488) (lf 13690830902) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 128107132035269) (lf 1130533257969762312) (lf 128107132035269) (lf 128107132035269)) (node (lf 130307900154029) (lf 936826793187737614) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 13624254603) (lf 864780748853870616) (lf 13624254603) (lf 13624254603)) (node (lf 1089970077883973778) (lf 83568521297944) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 15101206729) (lf 138001997414432) (lf 15101206729) (lf 15101206729)) (node (lf 7986798679) (lf 828753594659684384) (lf 7986798679) (lf 7986798679))) (node (node (lf 711652314142883974) (lf 98966985687092) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 101716973658265) (lf 7895981175048344272936) (lf 101716973658265) (lf 101716973658265)) (node (lf 16980386013) (lf 140754334285892) (lf 16980386013) (lf 16980386013)) (node (lf 3424537) (lf 1153055656032239652) (lf 3424537) (lf 3424537))) (node (node (lf 88255274414894044227608610) (lf 109961363914776) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 11806208975238779502624) (lf 963865983540903982) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 16443580645) (lf 828737101985349640) (lf 16443580645) (lf 16443580645)) (node (lf 3391821) (lf 134152767569976) (lf 3391821) (lf 3391821)))) (node (node (node (lf 13221601413) (lf 13087473688) (lf 13221601413) (lf 13221601413)) (node (lf 59926672416781) (lf 117661166649416) (lf 59926672416781) (lf 59926672416781)) (node (lf 59928820162635) (lf 1130531059214909452) (lf 59928820162635) (lf 59928820162635)) (node (lf 13503516619794991923246) (lf 17181032462) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 43432789794823) (lf 918821190502998046) (lf 43432789794823) (lf 43432789794823)) (node (lf 134702322573477) (lf 756691602441043998) (lf 134702322573477) (lf 134702322573477)) (node (lf 65426781003799) (lf 16845668388) (lf 65426781003799) (lf 65426781003799)) (node (lf 206715971502136) (lf 1071964470836232224) (lf 206715971502136) (lf 206715971502136))) (node (node (lf 10330428900450345582600) (lf 13086916662) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 1548467) (lf 963862685005824040) (lf 1548467) (lf 1548467)) (node (lf 15101321431) (lf 16846225512) (lf 15101321431) (lf 15101321431)) (node (lf 3260711) (lf 1153035864956862502) (lf 3260711) (lf 3260711))) (node (node (lf 30239724216359) (lf 10603888670) (lf 30239724216359) (lf 30239724216359)) (node (lf 1728707) (lf 918839882200645686) (lf 1728707) (lf 1728707)) (node (lf 7449927751) (lf 107761266884616) (lf 7449927751) (lf 7449927751)) (node (lf 3490133) (lf 130855037943876) (lf 3490133) (lf 3490133)))) (node (node (node (lf 11208302727) (lf 1597494) (lf 11208302727) (lf 11208302727)) (node (lf 1433647) (lf 138552827412566) (lf 1433647) (lf 1433647)) (node (lf 114912724033677) (lf 1130533258372415502) (lf 114912724033677) (lf 114912724033677)) (node (lf 140753462198480) (lf 738672805482364950) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 14161191059) (lf 900812295390167080) (lf 14161191059) (lf 14161191059)) (node (lf 65424767508519) (lf 7084360459103108497438) (lf 65424767508519) (lf 65424767508519)) (node (lf 1108007568553853078) (lf 1130537658029604902) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 210014640652382) (lf 140753998102560) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 14765490316) (lf 918844288233209928) (lf 14765490316) (lf 14765490316)) (node (lf 12953559221) (lf 1134999473396285480) (lf 12953559221) (lf 12953559221)) (node (lf 140752589652176) (lf 1130537662861443182) (lf 140752589652176) (lf 140752589652176)) (node (lf 3424565) (lf 1098979471933243440) (lf 3424565) (lf 3424565))) (node (node (lf 22542605918217) (lf 95669054717996) (lf 22542605918217) (lf 22542605918217)) (node (lf 1026932878448541828) (lf 918839882737614912) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1908841) (lf 135249057988616) (lf 1908841) (lf 1908841)) (node (lf 3162467) (lf 17181491270) (lf 3162467) (lf 3162467))))) (node (node (node (node (lf 1335429) (lf 3342703) (lf 17181818990) (lf 1335429)) (node (lf 128104447402149) (lf 138550143057966) (lf 128104447402149) (lf 128104447402149)) (node (lf 57729259986953) (lf 1130481580922486792) (lf 57729259986953) (lf 57729259986953)) (node (lf 68726792478797) (lf 1062927584633028622) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 92919001325701) (lf 15033172035) (lf 92919001325701) (lf 92919001325701)) (node (lf 35737416622121) (lf 6641611576436974796824) (lf 35737416622121) (lf 35737416622121)) (node (lf 1712209) (lf 137998776008726) (lf 1712209) (lf 1712209)) (node (lf 139104664461493) (lf 130851950936086) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 47832447000599) (lf 1008900885470511148) (lf 47832447000599) (lf 47832447000599)) (node (lf 35737953542185) (lf 9298077834343338311710) (lf 35737953542185) (lf 35737953542185)) (node (lf 1728715) (lf 1130534360702631992) (lf 1728715) (lf 1728715)) (node (lf 3383707) (lf 8560172045895129923620) (lf 3383707) (lf 3383707))) (node (node (lf 319523) (lf 138549404860500) (lf 319523) (lf 319523)) (node (lf 516127) (lf 918829986595913774) (lf 516127) (lf 516127)) (node (lf 7315726437) (lf 6125057697579801018376) (lf 7315726437) (lf 7315726437)) (node (lf 3547567) (lf 107764488110136) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630585349) (lf 3506557) (lf 4630585349) (lf 4630585349)) (node (lf 11745468587) (lf 15033172022) (lf 11745468587) (lf 11745468587)) (node (lf 1044949476249747652) (lf 140754333794312) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 16980484301) (lf 1107963581577953294) (lf 16980484301) (lf 16980484301))) (node (node (lf 1155085) (lf 1134990677303123992) (lf 1155085) (lf 1155085)) (node (lf 31339638464533) (lf 864774696976515096) (lf 31339638464533) (lf 31339638464533)) (node (lf 7718215763) (lf 138004279394336) (lf 7718215763) (lf 7718215763)) (node (lf 16577872102) (lf 114354578391072) (lf 16577872102) (lf 16577872102))) (node (node (lf 963857191877664902) (lf 918833290969448500) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 105565532881048) (lf 783718699374067752) (lf 105565532881048) (lf 105565532881048)) (node (lf 2072797) (lf 1130533262130511942) (lf 2072797) (lf 2072797)) (node (lf 3473695) (lf 11140464678) (lf 3473695) (lf 3473695))) (node (node (lf 95119098552453) (lf 117657945423896) (lf 95119098552453) (lf 95119098552453)) (node (lf 106115624304824) (lf 1008905279020384308) (lf 106115624304824) (lf 106115624304824)) (node (lf 15906676933) (lf 1044909887320358920) (lf 15906676933) (lf 15906676933)) (node (lf 3359055) (lf 9076897063737167347768) (lf 3359055) (lf 3359055)))) (node (node (node (lf 1105927) (lf 11275624488) (lf 1105927) (lf 1105927)) (node (lf 90673421238059478307651596) (lf 13690896460) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 59928820162573) (lf 1130538755796418572) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040960233) (lf 82473304375316) (lf 16040960233) (lf 16040960233))) (node (node (lf 96217938911371) (lf 86867056287774) (lf 96217938911371) (lf 96217938911371)) (node (lf 101716973625493) (lf 6641602572536254922782) (lf 101716973625493) (lf 101716973625493)) (node (lf 12618104422856248672278) (lf 1130537657895387172) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2072701) (lf 13959299104) (lf 2072701) (lf 2072701))) (node (node (lf 101715094446217) (lf 138546787147830) (lf 101715094446217) (lf 101715094446217)) (node (lf 1564843) (lf 8265006128515753967656) (lf 1564843) (lf 1564843)) (node (lf 1585320401457348688) (lf 16509747227) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3440941) (lf 17181229094) (lf 3440941) (lf 3440941))) (node (node (lf 96218610196615) (lf 94569274638376) (lf 96218610196615) (lf 96218610196615)) (node (lf 55531042086981) (lf 109956397858870) (lf 55531042086981) (lf 55531042086981)) (node (lf 6912794663) (lf 7674737322161552801800) (lf 6912794663) (lf 6912794663)) (node (lf 3490135) (lf 8707908145663846449220) (lf 3490135) (lf 3490135)))) (node (node (node (lf 13355835527) (lf 13087801408) (lf 13355835527) (lf 13355835527)) (node (lf 61026049810471) (lf 6641539518842936737816) (lf 61026049810471) (lf 61026049810471)) (node (lf 8117504253868195217548) (lf 140754333843470) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16577896691) (lf 8560027923010472411158) (lf 16577896691) (lf 16577896691))) (node (node (lf 46732801122323) (lf 107213658636328) (lf 46732801122323) (lf 46732801122323)) (node (lf 93694038668630720082395158) (lf 864777994169139230) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 761931) (lf 138001863180336) (lf 761931) (lf 761931)) (node (lf 1720439936224313406) (lf 8560036937906308562980) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 52229017165839) (lf 112163272900684) (lf 52229017165839) (lf 52229017165839)) (node (lf 12685058221) (lf 900814488306368556) (lf 12685058221) (lf 12685058221)) (node (lf 1892581) (lf 1130538762775740532) (lf 1892581) (lf 1892581)) (node (lf 3359031) (lf 13288128560) (lf 3359031) (lf 3359031))) (node (node (lf 57727649128487) (lf 109962706092076) (lf 57727649128487) (lf 57727649128487)) (node (lf 98531217785703672605851654) (lf 1008911876090347584) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15638257833) (lf 828739301008474124) (lf 15638257833) (lf 15638257833)) (node (lf 3342691) (lf 130855843250256) (lf 3342691) (lf 3342691))))) (node (node (node (node (lf 1335431) (lf 3408249) (lf 1153055660864077932) (lf 1335431)) (node (lf 101716168319113) (lf 112162266251316) (lf 101716168319113) (lf 101716168319113)) (node (lf 57729796874249) (lf 1130494775062216712) (lf 57729796874249) (lf 57729796874249)) (node (lf 59930162339885) (lf 6789140487533087719438) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 900803497552822404) (lf 16913031292) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1369129474381430824) (lf 783709903683698712) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 53331750395977) (lf 16845553686) (lf 53331750395977) (lf 53331750395977)) (node (lf 134706416615604) (lf 1153055655092715542) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 84023517546404981246148614) (lf 864786796906020910) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 3825639465) (lf 1134993975838146590) (lf 3825639465) (lf 3825639465)) (node (lf 1810525) (lf 1130512371275055172) (lf 1810525) (lf 1810525)) (node (lf 3326217) (lf 127554355527716) (lf 3326217) (lf 3326217))) (node (node (lf 1368227) (lf 1135024762163740739) (lf 1368227) (lf 1368227)) (node (lf 105565935485086) (lf 8265006131814288850990) (lf 105565935485086) (lf 105565935485086)) (node (lf 7852630117) (lf 8560027915313891016712) (lf 7852630117) (lf 7852630117)) (node (lf 3293509) (lf 9002902921859335503928) (lf 3293509) (lf 3293509)))) (node (node (node (lf 4630683653) (lf 3408255) (lf 4630683653) (lf 4630683653)) (node (lf 15772016811) (lf 12885540928) (lf 15772016811) (lf 15772016811)) (node (lf 1044949476249747592) (lf 1130493675819008012) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 139104127590573) (lf 9002893891570336563214) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 11610988683) (lf 783715955963707422) (lf 11610988683) (lf 11610988683)) (node (lf 93089501971846011145191444) (lf 9298059816646293913624) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 14430134419) (lf 138005219033120) (lf 14430134419) (lf 14430134419)) (node (lf 135805928259798) (lf 135247849455648) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 18143619768329) (lf 1135006070465912884) (lf 18143619768329) (lf 18143619768329)) (node (lf 516157) (lf 7379508369780556333096) (lf 516157) (lf 516157)) (node (lf 794719) (lf 140754334302278) (lf 794719) (lf 794719)) (node (lf 3178789) (lf 101166210285606) (lf 3178789) (lf 3178789))) (node (node (lf 99517413499013) (lf 94568603549726) (lf 99517413499013) (lf 99517413499013)) (node (lf 140750441906360) (lf 8265006135112823734324) (lf 140750441906360) (lf 140750441906360)) (node (lf 15369543845) (lf 7674674271766769500168) (lf 15369543845) (lf 15369543845)) (node (lf 3178833) (lf 8560181070686570725444) (lf 3178833) (lf 3178833)))) (node (node (node (lf 4764803079) (lf 13087637548) (lf 4764803079) (lf 4764803079)) (node (lf 130303739125901) (lf 688206) (lf 130303739125901) (lf 130303739125901)) (node (lf 100344827939109294114947084) (lf 1130493675953225742) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040927441) (lf 1153029266679037972) (lf 16040927441) (lf 16040927441))) (node (node (lf 95667109314694) (lf 1134996726899245086) (lf 95667109314694) (lf 95667109314694)) (node (lf 6936804533563976614036) (lf 7527046288075924013086) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 135804116164759) (lf 1130504672680280102) (lf 135804116164759) (lf 135804116164759)) (node (lf 1711436585126035516) (lf 15570108448) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 101165338640520) (lf 105564055699520) (lf 101165338640520) (lf 101165338640520)) (node (lf 2056363) (lf 900812290088566824) (lf 2056363) (lf 2056363)) (node (lf 1585320401323032608) (lf 1130533264412213352) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3178801) (lf 1153055656166457382) (lf 3178801) (lf 3178801))) (node (node (lf 783718705347707014) (lf 105564391079976) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 97926681115941660810297348) (lf 112155421147190) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638257831) (lf 114358336749576) (lf 15638257831) (lf 15638257831)) (node (lf 3490139) (lf 8560226107782356140102) (lf 3490139) (lf 3490139)))) (node (node (node (lf 7305658333200028598407) (lf 13690830915) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 91277957943850287122169870) (lf 711652309242986520) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8707854109071898083468) (lf 1130504671472320532) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16577880243) (lf 10066722838) (lf 16577880243) (lf 16577880243))) (node (node (lf 10268876947) (lf 1134999476013858856) (lf 10268876947) (lf 10268876947)) (node (lf 93696104730989123407757334) (lf 1134993975837900830) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 778267) (lf 138004279394352) (lf 778267) (lf 778267)) (node (lf 17248821441) (lf 891802890870849572) (lf 17248821441) (lf 17248821441))) (node (node (lf 104464276177038) (lf 963882483530252364) (lf 104464276177038) (lf 104464276177038)) (node (lf 16980091053) (lf 864785692092792876) (lf 16980091053) (lf 16980091053)) (node (lf 1876131) (lf 7674476113383164837896) (lf 1876131) (lf 1876131)) (node (lf 3522871) (lf 1062963868517138480) (lf 3522871) (lf 3522871))) (node (node (lf 31339370061861) (lf 117659287601196) (lf 31339370061861) (lf 31339370061861)) (node (lf 127008023044231) (lf 963880277192065096) (lf 127008023044231) (lf 127008023044231)) (node (lf 128108474212521) (lf 129751768203276) (lf 128108474212521) (lf 128108474212521)) (node (lf 3228009) (lf 8707908152260916215888) (lf 3228009) (lf 3228009))))) (node (node (node (node (lf 1597579) (lf 3539321) (lf 1597579) (lf 1597579)) (node (lf 828755251310133384) (lf 123157382692916) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 110514274869385) (lf 1130512367248523272) (lf 110514274869385) (lf 110514274869385)) (node (lf 16980484331) (lf 9076545759876487626766) (lf 16980484331) (lf 16980484331))) (node (node (lf 900812294652502148) (lf 783715955561054232) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 92487031301390908245950482) (lf 810731501447970840) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1513262256791060552) (lf 1130538756467507222) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 974963) (lf 11006148640) (lf 974963) (lf 974963))) (node (node (lf 118208171548823) (lf 918829986596020270) (lf 118208171548823) (lf 118208171548823)) (node (lf 4362543129) (lf 6641602578033813061672) (lf 4362543129) (lf 4362543129)) (node (lf 6241820749) (lf 1130533261996294212) (lf 6241820749) (lf 6241820749)) (node (lf 3244303) (lf 135250937036836) (lf 3244303) (lf 3244303))) (node (node (lf 29140078370853) (lf 95667712540696) (lf 29140078370853) (lf 29140078370853)) (node (lf 35738221944865) (lf 7896107279136445759534) (lf 35738221944865) (lf 35738221944865)) (node (lf 7852564517) (lf 91268592222216) (lf 7852564517) (lf 7852564517)) (node (lf 3293511) (lf 9002947957855609290808) (lf 3293511) (lf 3293511)))) (node (node (node (lf 11074084997) (lf 3539327) (lf 11074084997) (lf 11074084997)) (node (lf 59926672416811) (lf 138551351017536) (lf 59926672416811) (lf 59926672416811)) (node (lf 13758980235) (lf 1130511268005314572) (lf 13758980235) (lf 13758980235)) (node (lf 7449960527) (lf 127552879132686) (lf 7449960527) (lf 7449960527))) (node (node (lf 13758734477) (lf 107212987351070) (lf 13758734477) (lf 13758734477)) (node (lf 93091568025196665124454420) (lf 963853888912998424) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 12544308438262509879316) (lf 137999715532836) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 7852597305) (lf 1044936275599491104) (lf 7852597305) (lf 7852597305))) (node (node (lf 31337759285257) (lf 112163272884278) (lf 31337759285257) (lf 31337759285257)) (node (lf 516123) (lf 9297969753449839362088) (lf 516123) (lf 516123)) (node (lf 6376054815) (lf 1130534362313244752) (lf 6376054815) (lf 6376054815)) (node (lf 3326245) (lf 108862791794726) (lf 3326245) (lf 3326245))) (node (node (lf 8412490009117514285188) (lf 105563719991326) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 680003) (lf 9298059832039456702516) (lf 680003) (lf 680003)) (node (lf 7986815079) (lf 9076626821371245559816) (lf 7986815079) (lf 7986815079)) (node (lf 3293523) (lf 8707800059272789360708) (lf 3293523) (lf 3293523)))) (node (node (node (lf 2617434119) (lf 12080930868) (lf 2617434119) (lf 2617434119)) (node (lf 1062944631225090188) (lf 14362001492) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 114912724082829) (lf 1130511268139532302) (lf 114912724082829) (lf 114912724082829)) (node (lf 17248919761) (lf 82466593570838) (lf 17248919761) (lf 17248919761))) (node (node (lf 3422740499) (lf 783718705078321192) (lf 3422740499) (lf 3422740499)) (node (lf 9002857884217955877012) (lf 783713200205316126) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1108007568553951430) (lf 16845684774) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 9445872513900345000124) (lf 16509747232) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 12684796045) (lf 1135012670153392192) (lf 12684796045) (lf 12684796045)) (node (lf 8389140541) (lf 918826688195428392) (lf 8389140541) (lf 8389140541)) (node (lf 123709958095056) (lf 140754334580840) (lf 123709958095056) (lf 123709958095056)) (node (lf 3195187) (lf 12348489776) (lf 3195187) (lf 3195187))) (node (node (lf 1035923583015338118) (lf 11274977320) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1026932878649893058) (lf 138546787237942) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 16577781959) (lf 1153035862943596552) (lf 16577781959) (lf 16577781959)) (node (lf 3440993) (lf 129755660517446) (lf 3440993) (lf 3440993)))) (node (node (node (lf 9740205143286557491204) (lf 639043) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 855780147877691534) (lf 6641584554839210524696) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 44535523106831) (lf 16845537300) (lf 44535523106831) (lf 44535523106831)) (node (lf 8389566579) (lf 9002839852772854530070) (lf 8389566579) (lf 8389566579))) (node (node (lf 12147957909) (lf 94568939175980) (lf 12147957909) (lf 12147957909)) (node (lf 31339772813337) (lf 7896071241543333707806) (lf 31339772813337) (lf 31339772813337)) (node (lf 12765570287955020955674) (lf 135247849455643) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 3219847) (lf 140748494602276) (lf 3219847) (lf 3219847))) (node (node (lf 999903581552427150) (lf 1135019269370642508) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 4362592303) (lf 900814489111822380) (lf 4362592303) (lf 4362592303)) (node (lf 1892515) (lf 82472499068936) (lf 1892515) (lf 1892515)) (node (lf 3473723) (lf 16375513136) (lf 3473723) (lf 3473723))) (node (node (lf 57728185999397) (lf 11677384750) (lf 57728185999397) (lf 57728185999397)) (node (lf 8486466154191170060422) (lf 9298167929425630068808) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7449976939) (lf 9076473702282449567758) (lf 7449976939) (lf 7449976939)) (node (lf 3195245) (lf 129757942218856) (lf 3195245) (lf 3195245)))))))
set_option maxRecDepth 524288 in
private def p30237 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x460e8c1879ea32f11ac1f144d389a614523f4c8230fd215b20eec19703b946562ea841d232716a42fd513185a61a5a2e6c18f00aa021e2e69130810b02140008086a32309ac323518f8296433a3c9c4db0a291c4e3898792a31b063c2e682ed0399462e33786aca313063c2e781cca1b3175c86c51878f3e460c0e55185898a1ac2823c0090032411a8c1c7d90e914606285846ca2ff176435b917d8b0219328bdd0fd0fe5139e13581ca89cb139428484e6a17f01d485f51798cde16cc2c551778782411a8b5c2ed22d545d63ec8714a2e700ec8a251718b4e17ea8b5c18f22d545be3a2871f90261c7a8b6c00d0012049a041c18f03e2072c8908082a2d7170c02f81cc87f30f0c1fc472590161c92170c06f07f90b76170834705b945a62a3855ea13f01d484f4ea1823e152c2714d8b9d7a04be09f8e50825704bc00a812a9b0336046c58ea103fa3afa6c5c20104123a726c0cd8b1b0a07fc6c05167832a01140dd469b86420c7454d46958d3615cc34a5165803602e482551638a4e129c8b0c6f10ac5457e127915d905a1d464088750a2b71a1c3448bf0a2b3058c071904aa2af03ac0125155868a454e2a4817ca2a314a489b514f8c8a122c3d388290f611fee3c187faa29b0e4c816817b2297038c08151498146035a8a3c0a301a5451605180c08d6b1b2437c46b18d6215ec35a50b3872242ca8a1c5290abd159e1e0852507cd15962b385010ac91e0641f83430f1e1e028a0c2f3227f20e43b9c81b0ee544f63529010a2770f042d983e6a2730f042db83e6a26f15242af513581460352899c1990462009288ac057222944c617381cca25f0e441d7512d802e162a895c5cf07df0eec1f75129a0221afc7d45127877601841f851258d763e8a891c1970bba162a890c0db0e21447e10885dd00ce076a88ed11d14421a1450d511d8d0e1a24531473981021ce4389c8230e251d6e409875aa23717ac0e5911981b61fca3abc8210ead445e87e87b6a22b0eec1f780810f371e6c4108710906720cc41a87c0a227005400d80d4a22333f435c8d00a21f1ae46a1510d882e102c60f510b845e09fa884c47f1485441e68882af190d44163428c86a20712ec880c82b0f8b206c3e246758b161b2c33a8514904f0dfc1d14707904e1c1c3ee8550903320ac36187098e12206287fc51d0da10f561dc83d4a1fb20843cd41a9831a06a287dc99b063e275a87cc9af134604544cc50f78772164c20883d4a1eb10ec28d8454a1d743ac2a850f382b60e1c0858170a1e3056c1c580c902e543be35186e6a1db0d9430c86d6a1d70e9c874c7e10fc61e2a873c5190a9d439626790990e591b8629586e0876f1b2436f86e10cde16b42c543b5832a00fc2da82d1042e070204fc3b7068a0ed204ec09f0012027237fc04b07c11bf600386ff0df9181e3038440a1c7029c22f80c089af135c28a440180e61002870c55321bf1bb486ed02f0fb51c9e40d872688030f0c26e85df0801436e2d483dea1b3065c10981dca1af16540d450d58bae0772869c6bd1e9943460258102a19f038c09650cd878206540268024a19708bc12d472190461c82864c5b7009a0f8a3cbc7d90f2d431e4118738a18b1754861473f81ca0d62382c7050e7d02ae05580d487f70f0c1fd50c387860ff2860c5db0bc60a0285ac197216942fe1e190bea16b07742eb85e308691cae85a872aa08718f4142472f8e161cba3d9d0430f6542fe2f183fca17b17840ee41df832e077a85dc0e3024d42e6250855ea16f14a480f50b5906a1f6a859c22f050942c61e18400a15f0f0c2f18400a15b065c2f181dea1570dac1d950a98a4a128423750a78f2a1c6e409871aa14b0db41d947af906a1eba400c81310011db633786908e1b1c343b650a38d921b82850c8230f25427e2f181dc8f9320d43e4470b8e161eca3a6c8290e99427681c87dca1371f2441a88248f9f1f8c3e750998e121f323bac7cf0fc61dd284bc52d212b0dac0b3473d8f2e1f6439e509386d241c2810c52d2041423e297908ea1231e4c41187f4a11f0de40b3508d8d0e0d8c36a508b85f242261b583aea10f0be41d746718d9619c428a5085906620d43b15083845e0a02840c56f0d5d41fe76b86bf1d7941f62ec86aea0f740bc412507986d20eba83bc329075d40ae192902aa0eb02f40b350738332066c1ac506fa0de0e92838c22f04c141be81186eca0db1b241bb86390dc541ae35c8ed68e1f1c3c3b782f2a0d30df48245067a0a60e92832d0530745418e1af835d17094186068817ca0bf1e1c3b2c8290ec941761e283c70a29416e14e82baa0b312b425f5057895a133a82ac22f06de0d62829d0390f0d2a7618f8313153941461b8904f81fe0592826ca4301922702825c16702c60dc40815049853a0bca823c5b307c9411639b80db90421d0206cc0d90026036a3f3c83f07461e36386878c8df71bec3f3856ca087204441d50418dda09dc81fc83b0ea720443a9503d8a8a1bb281dc0e3004940e64148826a06f018c06a50358f0a40ce41a872aa06320f4398c7e30e6140be41a8832a05b0c8c815c367075d40a61b7825ca04f15b43f988210fcd40961d39023906620d43c25021817e407e1ba8166875716042b883790a5e059437180ff0d2d0ea61d58337075140760ad8539070205c22abc43d08d915562ab84eb0aa9) (ReplayFast.packedGroup 6 0x3c7478f91871e36202c1388f11031e107c06d91e71e193c3e0a78f0ea3eb017c8ce51f3890242c42ed8f1aa3e30e441d851ef8bb642c2877cf1500b63c448778ef8a3db016c87751eb8b863be478688299052474a8f4c5c3105207328f3c7f32311445e88b8498a2f300cc8bc51878cde473a2cec59d07ad44e602e9139230e3bd2735c10f0395399e24c85eb0886399a732ce6b08fe39928f2c269031d47862d483e29cdf0dac0b24e678b1a0f8a04dce1920ea026a732ce6500b639ac7378e6703de44e28c3c2e5230d446e5128115148d446615080eaa2132e3408a8b9e9e1f27140bb8179068a2e9e280816497232e9c08a8b9097ef28641898a36904714b40b1409b9e2a3c3c411809b1e2239b423f8bf709921ac478f50f58a16157a41ac7bb0f29208e41a806910463c342088f169e1f3c3c70c50d38a9205e2787d0751e1e3c548848f109df73bec782507580d20fea787c0411e1e3c4e2d491a49e1f3c5487a806920e910fe21f80ac9e17331428a4e699cd205b474e449b87aa15a41f7409b8136019424d882321a63c5204dc0650936208c04d80411e0720d478a449b9e063c5404d804121a6019424d4f0380ca0fea780d091231120a688c918889370fec7878f1308223c2a04dc0651e2a20a41fd911b0136078410a821d1dea3bac70b8f030b9e016c134847f031e44e48b78745080a1eec78085a907c6110c74e849b0ead026e04d814d1e09446e0328f1510520fec88d91e1012d478e8c48593006e1fd485083d6a3c3053470b91091e05126e0c2849aa3bb17041f751d380b609a42e1818ea313164c2f5449d8b820fbc88b849ca2df016c134818f22de03328c3d12b2307460c8c4482990523a7a8bcc44d21ed3c3e20584051e1d44e62e7826920d341a4895482980ca20a404c512587224222414c06507f63c548698829042a446e03290f587f641d478a50efa3be173c1349068a1af1bdc04f482985f2019477c8e19074220a2869ca431e2211fc70c507f8a52058a83acf1108163c5a834c7a10e96063a77dd0691df607ac777506983e6081477450618bba076a41acf11080a3c32414cef903c20884776882304d2016c78885cf0ead0ffe2f183fe904717541ff481b8bc21aba041c0550105204e2e1911a9023163c8e9480b8b8e461a3f8c04d22711fbe8698f3687571b341d547eda0fe3b723f5c3c123b91f8e1e091788fc31ae489247d9831a435a097c141025d1f5e29e90ee8fab124c87a417382b605ca3e9c52d20e9069e0c681a6835706340d543d987720f621f8c2fb20d105d60ad817482e3056c0b841cb87760fc20c7c18f039507260c781c88f1f0e5483043ed87760fb23bbc78f0eed1cce3c787328eff1f8c3bf47c78fc61f823d6c7e30f8d1e0e3f187ac8e531f8c394475d8f061d7238bc7830e2d12ce3ec84b28e071f64381479f8fb21e7a3d5c8110f55168e40d85a28ecf206c3b3477d90521df23afc8290ebd1e9e41487a68f7b20d43de476f906a1dba3bdc80b0ef51c0640587008f77204c3dd429f90460a7a38cc8230e31168e3f885a28adb1fbc2b647d18fda15b23dfc7eb0ad913fe3ea84fe8f7b1f4427f477f8fae13fa3bec7d309fd12ce3df84b28ef71ef425943438efa0d0a3b0c77f06851d7e3bd8342853f1d7c14f47018ec20a7a003c701000d1c0e3818006a3bf173c030847f07dd46ce02e91b2a31301848c442e187860b8288fc197223d44ae030912a8c0f0f1430346e18d921b82878c54321e11bfe1e086fea0f30e4483c50db8782436a33dc6cb0cf508e60cc823883b7065c0ed41d9832e0762220c3c5088140760c2901c838706540e141c1832a07020dec195037906fe0ca81be83af065c0eb43e187820f821f3c3c107cd182e366860a8dbf1b2436f46dd8d921b7236dc6c90db50ffe1e183fe854f066c15341bb832a06ea371c6c90dc50f8e1e083e287bf0f041ef51bd8bbe46f286cc07121b142b603a90aca1930f04864506d8a5641b28eec46707c5476e08c802484cb084484f425f84be0d2413251d980d242c288dc1ef2235475e2ed90c2a32f16bc8cb51d580ce084485e474b8f061d2a8e9c2050bd546760f9919ca3a317648be907ca39f1764356511b831e09ac88d51cda23217aa870c53721c1472e04a91c98016035a8bdd17b0bd5143e28784e8a38f065c2f081d8a2cb14b48b250bd832e42f28e2c7dd0f8720a43e150af80ea42ba1ebc3b907ad07360c781cca33b063c2e1919ca30f063c8d98271230d139e0c784e68f9b13fc3e6881b0fa9470e03790b0a383164c2de85eaa37f00ac04047158ff21f6438a80808ff71c5c3fd85eaa36f1fec38b44d9829e46da269c4d909a546f61e1807309ba0ffa410c5d507fb0f0c03483fc87cb006400483e48fff208c3ff471d90421c72404c813101146ee123859908a2466a8dcc74105291d5e0c78756a36f00f404d480f8c8e1d2c3c1880e816b091c05a4779906a1de41a151b5880602628d9c5c7090e0fba8d8c39302ed46be33786aea35b0f0c2ea842507f9427e0cb909ea357052404d50d5832e43528d4c54b234f0e4c0be51a587820f928d1c0cb0e3e1e728d0c36b02c1467e01d80988eaf072c14b87418eae1d028cec2e50399465e1e08047232d0b3616682c506b1021e0c78086a33717fc30e40dd81ba045a8ccc26701ad)) (q (ReplayFast.packedGroup 6 0x1b525fec0ff05b52fee1b492528d8b20e438486c48e5f15141c7872f06d22fec1d9809f07220be41928329144a28544ec928114052fee3798e010e5e2fec1928545144a292c522911b14291c2e21d870a97f715141c7928517f62f545df86a506021bac41c8bfd0e12496e34486c297f74a142a2838f20f2496c5fd8825205e1bb49228bcf8c8a2f3a5fdd28917f645fc5de52898a3a423450a5285944a292c2a292450d4a20dc41c90390e124a145225287838e0bc2942c369075e0d3c34285210da2183412e81ad0d864a0e18589d8a5030a7435281c705e21dcc41c9244a4ff1a8c3528bd0a4fb151c2b0527b8d122ff2700c6f71c0149e60368024a4b72e8c5c58b9d171a446e92d917e9c031cbc294836902ca0ecc04f8391029615842a380d91406446c8268e0097771a143438bba8e5f1cbc4d352778c62428a93ac82f0f8e153a939c6a524e3497c92250ffa48a1a1441b903921fd48fe18686a5248a1a1492f517f8a42423286ac2d30d2937f603990ba8e5f060c524813106ea14a48108a41030228cc6fe8545071e1bdc2b183b31486123c1c8843b140628948268645021648fa245c72f091537f62a390d5148e290c512812b0d561bdc1d9839101b2280c82686451bfa45fc6ff5255938206044d347b58d560a7492a47b1a06205ca399c5df07f11c2e06485430c8a122c3d887b50e161df4399883b02ea131c377526f8a8210ec3d9526d8ce21a5a935c6450dd948fe91f848aa4d320dc933d03921191ece37687b3091549961a9825ca4c7148434286d4a4c341ec36a525f8d8649763848838a4b741ec92252598efe20f292bc7c5097549563c086eea4a70e441d95249a4921d8a928c0ed249f14a47374e49848a3922926c6ab0dd5492e352810f05e549268179244a48f1504922c38924871a9437552418652027a91fc72f02e948f62eb81d8a4771c2441547cf8f9e20f291cc5df07f948de71f8ed702da3a2a91ac049037548ce2949094a46314a40b3522f80e60fea916c5a1006148ae4d5899f01922662914c5ab244f00fc0df522583ee00c281dc06b2075488e07282a68e3f01b438f522180de475a2cec4b90b3918160368604a43f1d8c15d521d8b52012c8d252018092480290dc673054d486602183c1004a02e41f3521780e2077290ac0490b6a0b540e052138872430a908c04707c1483e2ca8030a41b029c303520b8b82103c01685950ff516062c085710d2d48262ca85bd227200c2903c20b213d1fee3fd8080a40b16dc02691a4a3d7011c8f5517b8b7a11f48bd44278b52109c3f55203809645da3f5c0470fd5139e2e484e6a40308642d591ff859e07022cfc2b10b3d47f62d083d488431754210459f8b3e06aa8fdc5c7005211f488a51f9887a182a8d9d121031d108621082e08f3701448d9879b00fd47ce0338094a3d7119c1f051e9881617aa8bdd17b07dd479e1ea90910bd5477e03180a30fc500c60188243035146b602f82e50399468e3e284fea33b16d40e051998ade430a8c5c11b01d5461e2d581bea2df0e448165139a18e1fd42f5449d88fe127288fc5090abd1e4e26a8792a1ef124c4d550ef8b6e070286aca47134e04344e050a7851a2672834c369075e0d3c1305061808210a404c4f1b8b6e06fa782c065029a0252780c06923592d1e1728b469d3f03fc1b88e6d8a5a0592733c0390b2a17ac3fa90a1218e0f540d48443047645ca414c5c3105111de2e181f5031d11c6238850508ed38662e7806104d611f483447e38b9e018406d9199031d1d2e2e0840b07de1e7487e87bb0fe6399a38fc27d0bba077a302c27d20c1095e78091788137026c70c423984ae181411c46a78066113424d45fd8aa21df43ee449b89321ee43db90a121fa126a132c05d236609b48d140cd846e162a04dce9f0e9617f48ea826500ba3c5423f809b08061f8c066879d07de0fb43538f1e819b019c10885d703b6099c38f80cc8fc73c542fe826500ba11fc3a5809b08063c5c77c85c107de1e7438f80cd04ce09b488f8f1a819b43bc0668e6d02d6053409545fd8e96019c3f190d504ca1d2c2fe809a8fc709943a5809b042a17f602e8f1508fe0fa40cb8403085e3c1478b8ef90d7a1afc2e08f1f1e3a0fbc2f087e3230e1e742fe8f1b101209b432342658136479c85383c90bce099421746098c1208e6052823884cb1d2c2f190f704ca3c1287bc6bd0d7e3c7c8c58f1ca1df016487b50a79e22109478b4e65888a1ef23a5c74b1c31202e1c983b28e973bb478a8e6500ba11fc3a5809b0806477c3ce871f1df209a4066880b1d3e05b4736480b90160332787c599014200cc12380b3214e0f52732ceed013639942128f109ccb026c8f383c908063be478b81ef23d5202e0b5812a8e973bb478a809b0806016c405814d0e961094788847f23be1e7438f919c8e97202c0a6809b1e2a1d2c405814d1e2a3be474f8f171e1e39b42e181ef02da45ba405c09b0806202c21290ef1df207ac782480b88063c5477d91e907d211fc89c880b1cc947a602d840323ce202c8f48e6ca33b3be474f8e6d04d243de0b680cc9e1f3c4403491f28f43112c87b474b80ba11fc20191df0f421d2c78b8e9f1cda05b48ce8f0f1e0947a678b8efb1e0a0b948f451f7906a12628f3cf11083e3c32405c403029a3c5c7768efb1e0a1afc2e1805b0d7a) (ReplayFast.packedGroup 6 0x7ec89c87d88c571884315858aa52b1dcc3c4528b8332065c13f52838696059a940d08f00862d6293dc123024a0092813c235050918a628d92c88c3f18a430f858a8d1f1a34347858a8c2f14dc95990dd0aa1184e30b8613204d49762bd856f0d2d496e847852f06f2059402183e7227618a437152558a96047c0bc52498a96047c0bd52438b66480c8d28fd7817a05a27dec1731bb31cac2a8472f9f7a37642048fd684831cbc12092548af315bc2bc863b0cc9409e81385ea948f0de436f42418482270452392951465471e29792d496b314bc5ac42dd81fe0b72884c51b0f5a4b3a15fc29d2486421415f4b818a5e2e02143c4f9088a12f2141c287069e0a0a876c37125d139a628d927521d9387e317846c975714fc9564a47848228cc4e0854507022eac5228a470d462e8a523c9c1070215145d58a4506b62ffc37588372072498c5234e178242055a523c529148e151c2b086f114952ffe3528a24979f39a470b4ba38dd649745d14bab973a28525d1c31324b52e863519056973b14a48284b8181fe2d625bfc6a3095a10ec28f92590dd52d661bc816496870de484784690dc11cbe1208a328e17408c375424186d609021a1c527257109061a1872f138209042948bcf02b61bdc92983b30ac215941bd8547091e12945a18b57165a2d4c5ac8b550a3e1c2a5a1c72f13820d0c1208bcf0a52059407f90d70dee494c2b280fd24661294060801303ae45142b085470d62052c51286a5170205b488481c71c3d09061b58b4316fe2f3c5ce809f07660be4192837b072209045e98b5b17422ef42a29280848309045d54b9d973a4a0c5124b9d97fe0e441d6924906f628944ec86a5248620dc81c91c717460d949318b9ca4932f4c5ad8ba10d4a0c2c8e3c28b038e3da48e38f2897ff0ebc81582f917560d841208bff17a62d6c3438545053a067c92482b8848309045125241815e0582120cb830a720d841c3829d24820ae40cf8b5d16ae4a2c12090fea4834bbc3b14b8d8a3a42325c1c68724f52d0e5bf8bcf0de6027c192836d24a614bc36f90a30c521a5c3378b4284a70a2c1294b4397062e345a1828b1f012e0e352901496ff2f3c5918b8306d62dfc5b7838f0616490c35288390e121b0c33e8685170a14bc37986de979f27bc1948bcf17aa4b741b5924117572ef45df8bab0a720d9428e924517764982920c0ff02ca14b45248a451496290451285390c3243fa5e7cbcf17ab1bdc9204bcfa5f60dac97c832925ba0e3c29c836102b62f3c9218e73106e20e411687650ee61c2496f8ba2979f2f545c6851d211a20948178bcf20794bf607b84b701d54bee0ad838f0a8a0dac1b092f917422f4c1168e72a5f30e4483b50878722421a851c36d21454bde1b686f507654bd629485608ec315141c786ab0ec14bce1b38325076144961949124a5e301b40eb52c3a58620aa81ec38f20794bbe8179242a5db0d840cf831705814bae29c854ea5d303fc0b052e78b6206fa972c39120554ae637a90a2a26311a42b25043a262027a739c6a5053a1e043754b9f8d462e2e361925d0dd51d8608a87558dde40c40ba43438e5e27041a1836b13de1bdc9298a431406150c1c5875514960d9432286ed106e40e49318a448eab0dac37b9253140614a452180c901b2428c2b2865325711d3e3528e98868729240c189a6856f030c82142778eaa09da129c361053a0bf40cf82b70e9e094a0dec5b103790bbe0e3838702b60d0c3b087730ea60bba5c0cb8b16d22e040e386ab1ce92e2e73981c717162e7c919819f0d56459c7384e739cea39cc14586ab173d1d563988754a5c7115c27a854ea5c30d0415c52df853a0e2434383010d4a0ae436082f1033a179c0e28220a5bb1bcc04f52db8b6a16c437152d9864a027a921c53724854b5e24792c4a5ab0de485152d38a4643b2968c62921c649b23a7c7670e9d4b3e3e384c30896153a966c341047a0ae2965c33d05754b2621d8456a58f1a1436152c58a8e158a386c70d103d4b0e3e284bea5831c0c3e846238c5a188c2c552bf87064a3629e928ca57b1a8c95dc3830dd54ae63228e4aa5271a1c949472f8e5e2702267c7cf099d4ade2a787c710394ad614e830122354ace29b924490e31a94361472f8e5e21c451952b1895a1a8c25f88330dd54abe29f902f255b0e3c946527786ee49da951c1ad05ad4a7e2858472a52f1ef43e2844509754a3e2d791a490e34a3c1ba92950a524954438887302ca4a8c94b80ed01fe29141ad8689144a0a7417d929f057604140908763148e1dbc35483f0a557419436a529f8d12055c94f808913b14a7e187929f24ee292a94ac18514914a3e94a8185251e2922954c29d0d16446a947d29524aa2894947829d25454a9e412902f254b1514922523b8a421b0c91d86d4a5470dd4294816501fe2852947d28f06de14a482752a1a0a61b5a947ca25252a0e1c17c8a1506ea14a40b2835b148a03b4344928f05754a7e50a8375204214a40b28a41148a03b428f911a88a710ec229529d8a524a5a94dc53f022a4a663549056a52f42dc0b28043016e03dc01252958e5e28ca949c29d22370d8c88d52778a4e49da948c52902c94a3e3b1902f0a8a490a93bc6f124ed4a3635186eaa517056c28e83630ef24a26412908c85df0bbc0b68272a50b096c2d881c0a2370aec3b38e019056))) (q (q (ReplayFast.packedGroup 6 0x500635586eea7ff206c14153698d964da29fec28504fe17740ee53fb8012035a9fcc00b01294f669ec8a469faf14b41b88fd6a7ef1f3c265472d86ba0e9a0a1c72d0e4e050a9bbc3710a5a3a7c3e9916526ee4d329fac67d01da41629f9c53d27e31aac92684ad021e133a9f7d07b27654576352923a8db30b5c2da82da849f0d94127915d0db14fb60768b58a7d70d9493141df844208a403381dea7d314ac31786e2a7cf20f4398932ea7cb01ac093426f870a40bc3b7826f0ef14f8e0318094a7c3414c1d351fd889647f29efc393205507fe0ff8f30a7bb36746c781ff1b414f6e27987c3097d4f661698b58a1cb14fc87253d78a5e2d6416986e2a7ab17b433247b38a821eca9e9cdb31e6a079c77f53d187ce1fc4023825a836f0dbc0db93a6a79f1bcc31891c6a79b142c05b80aca797080c10381ed1e714f26110865b013d4f1e283934ca42f485c9b7817697c31a8c5f04dcf880e373a9e2c17b00d605f29e1c36f020202ec0b053c1812a4ef401e8160a77f2094817924c9d4b3a9470282711d6545268a48176a77b00ec04a53bb8d220b629dcc065024d4ede01d809685bf1a4416f53b58ba61aba9c9c53f071e493408a9392a7670e3494651cb80c6472a9d8c1c7061236729d7cfab1d2a04e46f453ad80ca04b29d5c77305e94ea6006812ca697019c0ee5055872a4152316c62d26954e9e05d825aa74b042c17953a386fa0c141d253a1821e1aac17a539f86be1b52374c4f70dd509be13786e8a73b06b412f539b8c1a093a370c62f0dc149ae2a0926a9d731be475c539980c601ac0a95397a6b620fa9cac12107e613929c9d03102e12ff61a68bfca09f0dbc1ca90ed209e02dc05d85010a0e1e3c9c48024856f40f415b930ca53f140494f5391869a0b5a9c7c51720a14ce6366823306b1476e99c935a823b04748ed538d80c602629bdc0bf26f549960d6860d0cfa49921a0c15902aa019404c426f868209bc178538ba0721b5a9c4c2a120a919ee068867aa4771a1491d4fd782023f5a9c3c19d05ad09ce1a08272a70b05f40518ff8a7071a4416d538181f604040124ae586fe0e0457252fb812a4bea1a9c3530692033233dc0cf00490a8e151867aa6ff01240df47298e521e2a13bd0f1071609da99ac06726694df68198172a6f714b40b453798a5a0dc43e981650f1e45949bbc0fb00494dd68ec8009008242c421b537385024dbc142536d82ca4db40b340cda0e603341ac537180da42f29b7c06d03b94db602180c0a6d7059c0b2804322894da615183588d6715cc2b786b2a6c3200439d530986de4d82982d30521e53fe60bd817d00d6035a7a2cf4526123fe29b3c04707cd4d9600d812ca3b310e48ec842ea6c7019c0eb536184ba4d7e1618358a6bb08cc8fc535b8f1a0e929acc375017e09829abc375017e41c29aac31f07494d4e08a853f02e14d460d98228a69f0c6c1d4534d86e205929a5c36f03724d26117825ca6431924325858a8d4f101435352198b664862985c40b264113be2e1930a850f13bc14353478a3212fa966c361259943fe29b90fea2f7102c8bd51e98b8247a212bc41104ad20a62088828a2cb002c8b252438b66490a9a2c53320ad18a6249862897fb0dc45fe520983f64822905c2012415479602d91e489670efc259477b877e1dea380c1930e010a7e0c9829ea6671514999524d871249328cfc069233d47f601c91fc8b3b00dc2ce51d383de474a9a1c39322a544a624385c704da17fc32342f7a2521ae435e8fa6859316c417b40e58592039278dc04d1e350d0e1b68342948f14bc5235229843648a21ffc07507fd4b861c9924884974b841255341a192465c12d533f82ce4a040605333871e1baa926c53d24991c2e29e83830d461c2c999533d8a4a4cee252855ca4870f7c2969242a6731514819902f02e20ba437553378a6e154294ec37525394cd60318282a6670c7c1d44c45988a1452872d0e502e14cc61a2825ca65f14fc0868170a14b1bcc852532d8dee158a995c55126534374375532782fa090293cc281050a028c93c526586de499416c433d86be498a17bc04504b2070a17ac2f7067a0bd2072c0e5243511de02a8476a33f108c8cf532580ca038c0a4812ca6470aa434a532180c245ea98fc009218547368e6818e958b05b4562504da09a280a98ec0390b4206a2896c0192259445623e9114a6370154409531988864c5e2c983d4a62b106c23290c8a6230114988531382920252988c5b104b206fa5c8c271090e2e4457147398e7206a2987c20902720212986c54502e520d641a83d4a617163c0fa85eaa61307a478a5307a1e24c1681a83a4893b102c24e53038a8a4a9481890f2a5df483c96ad2d5052948b61348b1ca3f710348fd4b2984d646e4273492183d60b9459440b380721684059922c8e7b121c49047198b5e010421492ee81671cf41ea4005889a101401984990d4e1ee40028719016544562e39114a417015c905426580c2204a050c0a1090e0992907c1fb241d4c0602b81caa5ff180489152fb87820f0c21a52ef88ca0f8a2b6c7050ad92cce1738b32a5d3028405952df80ae163c103840f0b821fea787c4511e1d200e401879707a94b568638758a59f14e47de40dd80a604d406e52c98bae076a3a0c26b0b92015414a8741031d4ae61c083a4a55b107c20e8222a273) (ReplayFast.packedGroup 6 0x1ed61c487b49ce70e24739449b880a126a5d1c38317450b2e16793c7059536ee0fd81e31e8136566ca8dbaa1bf14dc86f8550a9a30f0c0cb94d0aa07371c2088de09fe33fc47e484131bc94e2e1b286d485430d7c9c540f981f20a82a6fc5a929bd54061c0932ea9ff4b4c4f654fd872e0d62a7dc5e30b1553e6a088166a6cf11ac9b354f7a9ae53666e394d91bc14ca69948552a9eb14dc95d54f3869a0d1416c54f18036003406054db832a536aa77c84729db061c43754eb8a5e1b8aa74c38321c1539e30b89bca9cb105c90454c9a992185c51254e3882a3eeaa70c879092e21ca6d7d38102c9367e6cf8dae8b9309ac2e454df808e4692a6ec3c70b0e15f435784e8a9af535c7e184091fb9536e0cc825ca9b3101c6e854d7881e10547da54d58a3614645f354bba97626d2a69c5b10c750a8625b82a0a9a3178c31554cf8a36146452754cd871e4b3a7d2cfa5136d532e297908f01464cfaa64c4970c2e289aa63c5a70b560b623abc5371cd117262e487569ddb3bb41f054c586e64f5a5f8c51d0a322fc2a61d09d0da91eb63d6878a92e7146c28c8972a983146c30b54bf86e61a3c371532b8a6e4caa9e5c99b030626d2776c3710202011c0b04dbb9df23cbc0f38dac9b3f4f2c6cf81ef040a36726cfd3cb1b4207ac6dd4d959dda367c0f18d949ddb07e40f68eec9da314b42364d879b0e3b44764920b1e2952f642d828d10a5462e2bb85850c750a86150918aa97726dc14889bea9733f547f5840f1bad4f762d783dea6cf16bc9b3535f85f20e92577caef063a0c1c5635157829e05348ab4f0780d200fc04c4dd98a7237640b84eef807e4e32165c2cb26bd365e29985508413365c1048eef03d208049ee42099b2e08240f993dc9ddf36440fa8eea9b2f365c77781e503fa4f72777cf3903ce36ea6cbcf071dde07c46cb54b7a96e52e40f482011b3d52e66ca81f51dd952de78b8de103ce3d22a54c5b30d213cc6a5789be9b5f36bc7948f310412366a6d7d4a91b5e07cc6d354a983ea07c47b05499940a0a344f84b0f8a3a146c5875497a6a6288a590d49916412fae28e851b17d53aa613682691d512c86500949729522c82a5ac57b0ade1a429ddc19503364eea9f0c35f27c24e7aa59c9b9137e0a3c4da53bb8b1215dc9dd424f845a1a1430c824ea0cf0cf41af9066a96340e496954af936e0a344dc472b8aa61cac0b954ad93ae06144da4aef95920c2c5774fa5a5a6273279bcf5f1e6e09ac7d254ab870a4a1aa54c28b13ad301628e851b0a323012a53d4a70306061c4df54a7933206144d24fbd8a720e047de54a586360c144ea538385b619bc36c9382a93352644f3829113a1528e18389a2a9430d741af89faa93f0d7c91d549d8a66132aa4dc30d14454d960099364a9330a3414789cea92f0a2c4f654958a7e04540ba47e787061f9c94654938b0e15d434b5491851608b413a41bd9e3606f48b38470a91f04340a1932ea91b0a74a2f4c09a2ce48d40b04bc58b6a1a4a5e1cbc318122f125e1c68717854e9e19182a6835f06bc9d3548b817603f40b053f980c64fe406a53fb80164feaa44c14d02f5521e005800901a952160e080150ae60a9aa41c03f012950060cf8ef48cef19dc153513f87121aaca00913f250d52060cf8b4ea8ff1a945a45465906e12b43be5289a8ca4a229c8c1ad27211f8e3f18736a7db14b407e93eca8fb1f9c926547b86be0bec8bf9053104d51e6953917ea8ef0454a1454758242018c0ab537b86ea4deaa39c38928012f0e3428bc29bdf37bc8b38e9ca8e309c479a546f86b60aeaa36c04904b54fb605e816296d70d6c1ae8b6a8dd34fb415d426fa05e1ba4137546b86be1b5aa34c3790a5e0e54a33d08f25024cfc8a29026a8cb0d8ca1fd02f287e13dc92246758bbe19d280ac6a32029518e0789058a8c30ca496e545f845a0d843af545d8c664d629d2c29d05fe4e92a2dc56f0b62077a8bec57b22f94f9e1c793e725195166005801b02050ab65ac9281020509363a6875f055a0932a2bc36b10154a5614e837d28464a54178528b803a005c945545586ee0d62a29c01d002e034aa28c6a90d8530263448c088cf319e425b82a6a89f408c9524bafa89e2ebc5db544f86260c045e5544d853a0ae2837c38320dd512e2118096a2830e24a0086ab021e4502152c6cb054a0d6215bd033205e0adaa24c68b0a4203c488d544786b650f2a00c53d280150fe14e943ea88b06540cb8220a0ef0e4c83b5443821e50a2a20c369076550fe352826ea87b0e0ca15543b85da4ccaa1cc785286f40bc94654358692504aa19c5d50b1550c625684bc975f0c1c5d7542f8cde4974357542d872642921f8c77307e150ae18983a4a8530e2435591412499509e12e8045284b16ac0e0536f8bae4dbaa11c37d07490ade1c782b6a6a70e1c9a95421a4d24a92877c04d21dd507e2d38692a83b018c06b541b801a005404a519d808a46721d8c37327b20ec25f0c6a517c150661c890a4a75350449d480c0a82f1a9492f5415a26a01bc0318432a8270a14140806d2269504600980090181503e2a2838f02e14c361c7930ca81b0e549e080d100ca05daa05c367225d10fe11a80b9087d207e31e80c305051dde3bb881ea81301c414154078332065c14047b1a07a0e3c2a287b0a5170354945540580c644d2a01c1d10505)) (q (ReplayFast.packedGroup 6 0x474caa281e10b8601540e680830d961b242ec957b2afa547464487ef09de1ae4867957f05922f14626557f8d961b245e28d62a19f16dc36686c905a206b46b18c4d08d618ea3f7d56f03c2020c2e18055039a474caa285d92af655f464487f321fa1fba644c0552a3a31b46278081010a00ac0988c89059e0b2480484ef0fe643f489384c5021e327c03590ceaafb170c36586c90e2245d487e87f9224e17ac35485912af235baabdd5450bb2176c36586c91a6a1ae4699957985a22f12abbcbc51acd55d6017951eaae7338467b86cd06ae0d4413f8c650c9a47b4ab8c5db1a5955be04182191a8d55ae366835706a2176c910827f0c99556e20192049a2b55142ed8d59047601545948cf68b9b04c48a540838106021c11340838bde06542d594332ab6345436686cb2a8a162c69585cd005e1024ab680830bf235d6352893c8b9f1a8c8c140839a0233a42e785f9127a0c340418d7504d619546b45183a306449a2e6c6cb0b9a1abc69245cd99b2173c0f085cd0e921e7c02b86a31a4e072c20686611a31556eaad8d15010e065461285ab0bde551460e94330d9a1b2c2c5956b185a55b636586aeaad7305c173956b0bf224f2ab5cc1f080a30843308c2ea8671b3436583c3286555a636685130a1a141c6928d17078619d2ab3c6bf1a9955962db95638d961b2434855618d7e30aaaafc5d91851557636486b9296a344268acd151a0a5514aad85ef1a1534560438227010e306caae8d07081206542d585ef19da335c36683570d960d442c58d150502343c13585f91235345632a8d14aabb1b3436581950786556c68585ab2865556e04385e7044d556622883d4aaaf34ac68d8d4b0bb65512aa9c40f082a345aaa6cd47081e308aaa1c6a3172954de351894aa76b308c69584091a35386636593b4810f021c2018e192a6e48e4aa155499a36104469c55438a1a144427086b0a64b4c946835537aa86085ca9a53258d7e34ca8d6c4e320e9386610b8087080638648de95352a853866aa1808718e7100c90282968803100420584111a2d100669484071a310a5e69584071a3507262da8690810f086c6a3954901b6085c0f086cd19ea021c20085c3192e017c8d6916b031e139c6878d1304ce551a043c1e1041a085c67a8e190fea428404385bb0b860a5ca9e408783c2552467a80db0d96072420091d3039a021c63985df09ba1ada639d0fd03c2036c273818f04ce1ac436684c5039654da043c1e12a92036c27390fd042e021c6898c5d1a1e554c68387ef8d56449a043c1e12a92036c27390fd0696141c0438c6d1ad2554c69a9127098a4c940b24401841a337a14bc20d078600fc36686cb032a55142c58cd90b6a06cc673859d18e605248a541c9839210043f78296aa6f551c69847ef80c234aa14bc20d042e1fbc0f08cf51c321fdc3ad803f2a6e099caa683a1052d54de3f7834b06a20ebcaa683a12ab226940498a328393083410b81c90fde555ca9b555980ca04c409e8c73217614341a88507270a4562aabc0612aab1af469a554d994e018465147ef9a0e018466b41c9841a085c0e4954d0fdd554e1a882170786086c36686cb0696143428381950bb648842c584230b6219ac1d795518abe1ad2aa6d54d2a96344aaa6c2e71aa1072610681e12a92036caa681c919bd55361068cf50d9a099caa68ce904d635a4aa7c5db0c99553610b954b8d7a3422aa4c21704361b24aa48cf719da1afc67e85b50d7a1db46805549841a078410b87f31c32550aaa3c5d90c99551636686cb032a0f042db858aaa87086c6a3554184ce193270cc6cd0a26143428381951c320f0ca9d85b70cea54d2a9dd53b19ae34142e19188aa770f0c36685130d96143428381952a7619d42c585db2a821af46925541a3821af46b4553f9ac2470468f553b8b6216d440885c30d7e339a408c8112a731afc6b14e199c3254e4a9e953b23123412a9ec5c10b86336aa9dc8112312347c3288d26aa731b343658195078216dc2c585d92a6954de35e8ce8aa6b342435e8d509c3334ac6a585c1238217ac2c78d1b19be38646a487191a7120d62c985911a45127e2258599106a127a822d0452639545e1b69516aa67019c1088098aa6307bc03091cc80b7016c0f78269239954be033803f041a0262a96c5d10bba088aa95c405089616641f7800107a947362e191ccaa270e0c28e9512aa5305ec1205423860e508aa93c549072605eaa92c10b21e60bfc0a154ada95a278a8cec2d12339548e7c581eb1ead46ae032803d23553976a918fe6827f37a409f8e5c9feb3fd47f355239bd210247e64ff59f9a10147fa552180c6025aa8ec0292a39547e02a951d83da0202893c5cf224d200e2288033100646ea994c5372651546e1b686dcaa33042c1c38dd8aa2f1bd436f55158a5205a2a21c29d2885544e1af933726561f743f290390f1a4e7c35d83a4aa231a1429184ad0a66439c3ed87dd0f8640e425d86d50da20cec22487bcaa1f0e948748554aa1b0db437986e0aa170bec1d155098baa0fe2a83c55521d250f28fcc3130fcd189631291f8a8570d6ca1555058192122a961d17f0d164b0aa80c06d259105d61c7817489a31a8c2685495871a4caa24ec05d093920a60f78828a78f0604a8052b1870e5252935c38d24d549e6a03927884970d841254f418a7a4ac215fc389057d) (ReplayFast.packedGroup 6 0x357c35c8d7085130a242d581b5191a558c68d8d4d191e31fc90086bb1a11323e2e580570b3a1e4487e86a3039532362d5828901061b3436581951aa2174c40d858b19ea337c0f68850885b33ac0f68d0285d309ac5964289984616ac1f480830d9a0d5c365850d06a2144401f842d284a195c777809900ca54bc144912d0cc2174c2748c9905d2340a0dcc1b9081a102468c41b99842101460e41b5880648140dc81b5276931ce02a81ed1651314e04185130a0e11bc988846c972b308c2068d389723554c60f840718392b168868c21081e34a20dcc1b5010600fc0dc942521de2b1414b8d2c958b020c0dc90ef007e50941a88d1500c61434032817f00ce2e4468e8ac519252e462038d46968f11fc5034ac586a20d5c13f8cd918be33bc652826903de2b120dcc1b90106100c04e49218a0e4a0a0dcc3511a2a018c0328067003206d436683570d9606540dc8c6119b632544908d2d0b56162c13f8cf10ba609a469a82ed13fd06e60dc8921836a31ca0dccd1506a2018c286806502fe019c0da808306ae144413f81b91242174c2e884e919320ba467d8c5b19aa2e4464742e986a214340bf82e9191a32746488c5304d2121c0f58b2e85d30ba462c8c5d168e31b2174ccaf19ae33a467284c905d209b45ca4caf9722343c6b48b4783d613245a34c998a0e48049a6492186a20d5c13f850d02fe319467b8ce1193209a44908325195e433e0b694b29243326467089211a1506e61a883571a2a018c033827f0032020c36686cb032a162c2d581b919ee40ac5904d15807e100c0418098968334b468e84051a75259e17283a11681082e68d8d2b080a34e20dac403041606d44b34c1b81060d5c1a581bb038216c4130420b8416021c60d8d1d010e06542db8d1319c2020c78d8cf703da345260dc20b1a36551460d86bd0d72557464dc7ef1a99306e28683c3032a141c36685130b6e2f0633a8d50956f1af435c8d050fde348a55acd6915131ae46b349678416556c60e45e58d7230aa105c1b3082a100c61181b581063c1a0d9cd47010f06542d594328107020c0438403217e06ca043c9670106083c2f28a891a5a021c694820b1a0e306c0f08ab51a6206d48e04ab58cb234da544c1950106344c2da820b1512020c1078d469513559c684496792ce1794041820b041e065468b8d051a3a344c2da8bc092cf1794041820b041e06542db95451a26178468395551a59021e0ca8083010e16d468981b38bca34aa043c083041e021c0d985e32a8a204624785e300ea484a2b4cab7156a186454441b3836618342b48c1b0bca020c105820f03c2341c6968cf1036a20422e6c02f0f4106ce2f28083041606544b381b30b6e433a0dac7f922ea02140a08ca68367259c2b48c1b0106082c0f0910f0b6206d40d98d0d1a3e33e46b188110fea1fe485091750b3a4c3c0428c830b9a326a887c9670bca020c1058195219f4c94689c6cd0d960f0ca7d49678bca020c10786cd0d9606546968d570786178c689456998361794041820b041e021c36686cb032a16ecaa2856912ce34b46ab83c31a2716c42c549678106083c10585e5183616ecaa28087032a15a436686cb0b7a259c2d8858b078634c43288d3692cf54e468645698a26123c283860d08da16ec36686cb1912112c2b493510b160f0c21989669913341468e8bc18d7e348a2b4c513091e141c306846d0ad215ac017844b07aa1e54400861b1a9a1a143438bc098371794041820b041e021c36686cb032a309460d8c1f0786178c644858a8bcb17940438083041e30941058c1b0d961b2468986bf0d2230aa689c083041e021c2f28c250416306c644c5b52ac11c562ee86cd08fe193413e8c0e8bcb020c1078d4701061794aa285e10e2a1afc35e95651add1c5604185e52a8a1784105955d1a2517962f287119a9a072636586c903911796041820b0bca1afc68245e583c2103c02b802f0e2a16462e091888107337c0438c2301061fbcab7871101b61fcc644840f03c216442e188350bd5164667a956f0e221d248ba80db0fe63224207879f224e131402a951d09de144c28685070a2216446a482c918891646aa283e92ade020c10c81e1219e1ac42c886b90bca47a480486531a85322638880db0fe655bc2e1808303c21b2c364910f23a655e42db83c1032a32242c88d4ca21f443c8e9c5c31a3610548c4510fa21e4c54695510fa40a100c20d84ef1a5d322664484170bd5322636685130a1a141c6948d410cea443a388c0552ade07843888415081e32228b5ccf323a6139c8b551b79a661ae469a516b9a7e34a49108c62991333d427395568e23020c36586c92af255bc3888cf519121fe48ba957500aa0784041956f0e2233d43fc91750fe643f427391d308ee099c6908c5f236e45ac649806b237e345c89384c5231e02040158c78a37f1b34aa751b79a421b34aa38d24991320d40f085c30bd51fbe36586c92af11c4667a80552ade170c04181e109ce1fbc38882d1059e359c642859100562f162f591b72a3d1c4602a84e723a631a42db83c10b86073436685130a1a141c0ca8c891ad219d469887112a3a021462582c91ac213bc3f990fd224e043c64e806b17891c463889185a1fa43368c291269913015427386cb0d921ae4abb4bc580aa0b240518d61219a13bc07187f9190a45d48df47efaade)))) (q (q (q (ReplayFast.packedGroup 6 0x18ec625823b19f61134002847f18d2164461485e11ab208140f78d0f19ca0ed48ea8ab48bc3196c6b5459187d21b2c2868511040e080c0f68d591a1e339486c85d726e213a464e86231ad213244bb407f806e0b6c0e581b50b32112c2c88c2900ae00bc1ea87910f3243f438b85e119f6080c0f6807f1a1e339490090d9190a04d464e45e1985235642e081f52602339435190cd1ad1164616d844b0c1a00dc1448c530cca00fc0da80830d9a1b2c0ca85ab284a0fbc23f8c6907db018c04185070cfd00de1448c5305b60fa41f6847d039606d404186cd0d961b240ca8591262216c431d823b0f3e00dc311896b12de10cc2268c3b040a30f464783b50db2313425c8980806f0b6c23e808326220a2462986cd0d9216c431d823b0f3e072c2be8037089a30ec102820703de30f46068c39076a178462686b9189d00de16d847d01064c441448c530d9a1b242d8863b04761e7c2c981cb036a2fcc01b83d521421e723cfc005188d00de2d88083262200dc0198c3318fa30ec647820518791e7623e81b50f7212622c8c28918a60b6c33283ed88fa1b3436581950b5616442c5896f089a0fb422586cb0d921e743488d628f3b1b244c486851301164623e85d70b5606d436683570d960d440ca85ed07de112c22683ed19c633e4140826b17350fb60418b3685b70b6c68e83ed1a3e196c69343ed851234643ce8d2108fa0fb416d8d1d036a020c2c8880d0f3e44ac9b78cd88f3b0fb404182db1a3a16ac0ca86cb0d9a17442c580110382181466c912d0396141c67781ed183a19fe82894828b230b6c68e85ab0512314c0da80830d9a1b2c0ca83ef19de16442dd85d10bae348466c85ff2321164636686cb0d92162c89689890c1e349c32a8d210b8e191c133826b259233621f7cbf312de30421f6c2db1a3a0a2468c81b518be11fc1f6879d0b2233ba1f6c05d0d960fbc1f685bb0b9613143568d248b2320248948d210caa349a16dc1cb19de020c10381ef183a336403390bd0cfd076e217809883970a2462981b501061b340e58d190b2231e490a82db1a3a170441a8841187e4c4468f85eb0fe61fdc87e875b19de2ce464782cf0ade48d411d829504ce076c23e864d1a41076e89591dd19b2013c0ed4b39994a33bc1a583510d9234141d78b3891d3017423f91dc908302bc16d80830396164463c92150092306c1678c888b23072c041834b0a0e03b42c88d1f262205a22c8c1cb0b2215bc420956d1a4921060e582db1931164616d81cb1a3a164433fcab71a4916460e582db1a3a163c1448d190d9a1b2c0ca85910b1617842ec8cd9261634822c8c28905b6072c68e858f0b8206d42f587f318a60eec04186cb0d9223e442088eb0c1e1bec33f86911a450b6e0e58289036a020c0ca85ab05b6346436686cb11d2162c2e88d2108fa2d5216dcd190d9a1b2c2f68d270b161954690847d11dd072e1448c53036a020c36686cb032a0b6c2c885ab0396112c5a988eb1821072e2c885ab03960a240da8083032a558c36686cb1a822d7425c88f31821164616d81cb006e0a2462981b501062d142da8b570b8216445b18d408b231e84848859096af34ec6ad844b09722d825a2c2db0b32072c01b8289036a1b2c3648b450b8217ac8f187f5097242843d08b56968b0b6c2cc860d039600dc1448c5307d206d404186cd06ae1b2c1a58d3b08962d4c47583d508661e443ca803f100206fc11d919b1ab2448c130957323be338216dc1cb051206d436586c9168a34f42d882db1a7617048f184b916af1a446a04b4583960a2462981b5010607246058b4516be12e45ab88f31a9231f604186cd0d96065498885b1188e30462f6858a968b020c2268b610972358c5a2864f1ab5302e2e08257039607242e081b516be2d8e25c91e296bf020c6b1931118992d763648b570d0a2d720e5c1cb16a30a2469c4b3987422d445a58619053111ee019955885b7196c6a241cb81060b6c0e5844b089a11ec6a48b37a622196c628447b889a112c041921508f62cdc041921526223434a9c8d56966f30f462686bf188d11ee041921505120fa40da86c9191e0b3c2d88d6308f62cda0e5c2db0512314c1f481b501062d4c5b081cb240211ee657843283970a2462980830d922d8c34282db01060a2462986c916c614840da921518162ce46ad85c10396358c98882571899072e2c985c10bd61fd43f990a121fa1e84a95800108f611e40e584ad234641625a2cd6708fa2d7a59ccd11010623ac36686cb032a16ac2c585d70ba6339c6b782e716890b6e1448c53010631f436c82db16c2020c3648b630fde441236cc08308961134641931118650b6e1448c5318fa1b6436586c90d220a2463e83e9036a020c36686cb06961b241aa8195190e0b6c59b81c1002200fc022858b182210cc61991fb0ba2321236cc08306961b241aa85b10b6a1b646418c8708962d845b1868b16711c46613820719f10a26648871105121afc68450ef89061ef22cec59d1a394336365881a8b3b16743c890fd2ada17848668ce0a10307b467b4c91992206d404186cb1a3635443f78d4d21de31fc8408c8ea1df1b2c40d8cdf0b3a46143c84b3796ba2d5c3458b369a2b07bc67a4caf807e326e167814f2836040a64ccab71a3932461448c9119271ae464d4c91aa960a22647c04923fd0a261448d46991b) (ReplayFast.packedGroup 6 0x129c218842f0bf20252226c39502f510b62be85870d590fbe1c183a487db14d4299898287b312e41ec43d780ce13621eac051082e02020e6c0db21fa39ac0e642db80ae00b439c42058b2a17aa0edc36b24a502ce22680b28397072c76b8ecf08163b2a0e5c1cb03b63a0c0b68e3883b7102c91b41cb9d0e05b471d41c98b2a07ec8f441b588ca16b41ef408780720f5a041c5272a2d009e12281f70351000e0138d390006481425187f0806700cc66a81f319d901fe3228d4a807f07bc66f402780061fc401380831e3618cc6a4403383de081466b402780061fc40418f1b0a26141c306848f017e11ca001c1db0006021c01980791022009a01bc1872a25000e00181db010e00cc01381b5007e163c03f8cef19b2015401b881304ce46fc690407f804e000c0da803303b6021c01f85cd21421fd42778cde807f347467b8ce1005e166422581cb07a900160fa85c31789000e6a4803f03b6021c1e18033004e123c62981b501061b2c0ca93110b6200143118d130bb6000c2268c47189630ec61c85932635000e0ca81db0b62021c001807f1a3900fe019807903b6021c013848f0872009c2478c53036a020c01f8b52836742fc671403f807e076c0438033032a33dc67c81f50b62344c66a403f83b6021c1e18033004e123c62986cb032a081c0f68d5719c200142f186228067009c2478c53000606d404186cd0d96065401985ab010e345c60f803f284a06cc697844b039234c41f783ed08ed072632a8d368367000c043865b1a6d00ce00181c9183e009c0018d171a5a00cc697844b007e123c62981b501060d2c283819519e210b462082db19b607bc41488eb18c2018c0d944778902318216dc0030106009c68b8d2d006634bc678844b091e314c1a5835105b6341c1028499194d0b6e00182da885b164c4018f0f085a34c43028c608067000c68b8027091e314c0da8083262200146208cf1047600cc22691790f2a428438d87f525d2318421686051a62470410282db1a0d10b666d953d08ed072621681c91a8d11de0f78256839307241e186cd0a26143428381951a9235342d886b9178110b66118d471a3610b423b81951a2616d46a64477885a009c225848f18a600fc041847b097231fc64d8cad19ea0d2c1a884771a1212661d783a1169511ee0418b61240e11de67a82051a1110b6013860d091e06d43328cdf1a2a170c2ed858f0d9a17ac3fa90a10f420004aa091cc8367028c04a802501ee0592013c1db004e06ca1dac065262500de0fa80552399009e0138d391a9619646aa402799ea34e404181db006e346c69c8027184606d404186c9005e081c8e087f50fee42843ad83b5262d108e5aa863d0c8a42fc1408b2c876b279430c89dd0c8a0a520edc0031a55009e001802703b634ba16dd1d5076a46da144c6b91a65076e32f8d3683971c4ca8f4027836a020c36686cb032a0f0c04380271a3a355c98885b1188e344c2c58cf7006633842dd85db1ab209ac06580371849032e0f680552366547a013c3c30d9a1b2c0ca80270bb6162c2d886591ac902d685f956a804f065401380b51a2616c485f84230e2102d604180b519aa07d401b8c18816b020c0f78207182e00de2118f06804f02d401b81b50106009c6b0800509462762013c1b523821fd48508d49036a020c9738005004e4c6205ac003032a347c2d8807f956e55a201bc3c3036a1b34289850d0a0e065401b807f2a7e47042d88d130cea54ec6b487ef151101fe1e186cd0a261434283819519f216c433a8d011926552a01bc03719f2197c68140379a961fcc06d80370106427a01bc08306ae0d2c1a88281006e197c1308ce3233e09ac23b8c26806f06d40418ceb04d611dc5968423185d001636686c929a5000e5a882db039606d404186cd0d96065400280370b561744896858b0022461c0e0864f06ae0d2c283865504c202d42258d03000631bc302842d00fe30ba05ac6551ac901fe82893bc806f0b6c04180370896113403f8d572622311a03fc00505b600dc226808300fe4c443288c5080ff0b6c01b844b039633e4388820503de343467191d5076a402435c8d62806f00140da8083006e01fc9888c47016a076c618407f800a0b6c0e5828907d206d4041807f1aae33dc0018c650c0a33840f68c25085e3bba001c59900ba11fc24c849b0f721edc00187ff214243f438e952b019615ac145861c80ff001401b81cb036a076c05a807f18b6081c1028c0f18ba47541da8c6d0d7231aa0edc1cb05120fa4041860508f601142c88cd5040e076c60b4591808a072c14483e9010607d40f78c1903b7018c0ed447b987607bc61c40b588fe445c4744037800a0b6c0e58037016a16440da80830d9633e467b8c5b0b3211ec302879119aa43f40fa81f3224e306467684c5076a473c88840b5806e0b6c2c88033000a072c0da80830b3a081c8bc81ef0f2a1c6c3dd8499016a17749a58714816b02d4671459d8d96355c632859908f618143c88ce121fa449c26286a3239e357201bc0050ca20a2462985b1000a072c041803719d616740fa90808b3b33ac0e58d0303de30940e581b5010607bc0f58d0b076a323c6ad8c8d190216746ae459180ba11fc353407f98ca316c0f78c58806f1b2c30292ff12de11fc637400585b6072c1448c5301061b343648195006e01fc6b093110b62)) (q (ReplayFast.packedGroup 6 0x1e7ca7447f18a6e0e0c37687f1238e22c23f8c8a3106e40e48bf88aa8c47160c2be864c841b188c22185830afa0f0c1e283c10fe214b44828ed108de19447e08fdb1ef23fec40785c10b26235478a931103c2479c0178ddf041a19347a382672a612416311863d0b0615f432c86530c9a471c0ed8897110221bc28e853511f30e0c475c59d0dd923761b4907691ab164c01c81fb23cd188e1e283c1091e188c76848cb81861ec2311c6230c6618342478465112e232c41b90390a3a1b5c1b28856919718f481e884c8c47123c232860d0c661944a2b88cb112e147431186d691971944a2b8825205e18f429b86ed10830e0c437462386be0d9448245eb8c4617aa41ac8dd11d639a447c48298d4a54da408c00304b9203e1e183c11f823f6c2038ffa901b000c1ab834b04b920260868dfa8fdf1fbc4374805a78e40d495c45cd8b9a252c08688be8fff21340c188468fef103c6e247f1878a0f0432b864f1da11fbe0c2884c8f7743a41d247b98926154a3dbd2670fb91e8631791c68f3f147428d897e8f3b14d429c88ca8f3303c4a924795a4ea4232050ce8f1cee3a0c6fd80a11bd91e463798a470aea161c8218b588ebb15d42c386908eb30f0c2a5811f29b91d1634490588e73007c38dc52f06f2471c370871a8dbb0ddc31886dc8e3b067c1488ef488cb14ac232471b8c624cfa23ac3c5078218cc23a4277845a032413b47178de618c485147138c624d22388c323013d1b661c186d88e0b0de40b446d986b650e4a1e46c5838e1a947998ef103f2368a353c35f25551a661b1906522fd19fe364852f20b9188e34286228ceb0d7c9d14663892639a2311c68712611876082869d09c911d629680bf08e9186e3ee8605a07245fa2e3c6eb0b3b43742a74465878a0f0470f43cd8a520f32216c6a30d8a4a321e6c3cd094e1594378855f0a8e10b42ba858708ca222c82886a30d324474808456b83021c2a2acc29d28ed13be2a384e0879b009c43942998722442a0d3c54925e9009e2ce83c3078219fc0f08605004e188c10a86d9034e3cf47fa8fbb0c46195432d861d1f8a11f42ff856a8437149c96241a78c0a101401381a71fda0f0431183c30cb63fd20d3c605004e167433f83c10c46101410e81a704361a9c36c81e1048a063c39d875b1d9e0e8414c41a79f1e10147cd4027834e19fc2ce802704363c8430284ef00c20f340d3867f004e1c5c0f083c11f9a402c0c7873701b6139c32b900e89df069c2ce867f004e08547a743cd9f02069e3308026831f091498e40278e2e181433f81e10b3a0f040c781a71f8638fc7ff859909de19648008f7b0b8e17fc243826d225215ac38888071e920f348638211041a3e8c0138f1689df401c0d3c18f0e2e18141e084071c6a3f147b684ef07821814203867f0b3a17040c78e350e2e3f142c785591e1a186c3318f3d04223e3c0f0873b034e0aa415894931f91198e33f81e107823db413491b923c9186e30284070782167433f818f1c6a1c5c7e285591e1a09147b645598b8207841068f6d1e7a47943a284ef901244a433a8fc685270e54924418f8022100c00c859d012e1c5c302867f03c20f0400f85590886129406a80d704ce13bc2038f6d1f8a163c33a86631f8e063c108820d1f1e3c34122919b100a1c143ae81a706260a4a0c7cfc70bfe163c2e08267072a078479e828100c2063c1a4874320ee1ffc30d86cf0df119d632c8fcc89df1c5c00f80190ab2035c06a84ef0cb2401a277c3c11f863dec1ca84430022100c00c859d012e19fc0f08575200213bca9790831d3e070a277cfff0b323c5c33a84ef26391c467ff85ff03c215ac3238f49100e08343ff86752335156620187110e261564254456b8b8e15aa38bc65d0cbe1c4e8038605080e0f047e6471187860f0414b8d468c0b0f0c1e08fb50b3a19fc3028f3f042a3f742088fd5041a3c442d080391ede08447ca81e10022007c388920f0fb2009c6f8823b0e2d1c461e18fe7078616741e08fb50cfe181479f8f6f041a3c4410a8fdd080610447ea873b1002168469586590cbe15647f08fdf048a1c42302c3c307823ed433f859d0806006400887131e221c6c7ca821d1fba10447ea809707863dbc1e08fb503c20534741805f1fce196432f8fe10c0a3f7a38dc3c30e2619fc7b782f907863c440e281e104420f0c1e08fb50b4200e47f386550cb63f847ef826b048a4b540134717818211a47ef471387860f047da867f0b3a086c7ee84111faa085c0f084030032004404b857500221c4c0e183c31a563f9c2ac8e9f09511c4e1e18f951ede3f7476583a107823ed42c98d2b04763f9c32c865f0ab23f847ef826b05261d643ff8711a336110c25446d99ee610147b646a787860f04781467f802200648da859c8ceb3c5c1228ffe8c47188c7dd84071fd5188e20584051f8518767f784051f8d1816122904509cd17868e284bc8b9b042c08788d48b3b0f041e185cd0b3a535c3308e5c8b9b16742e686610bc117ae4c98689127117861e183c129b117361e183c11cb916761e183c10b3a371c6e884051bad16761e183c10b3a10342098fb48b3b0f0c1e08fbb08123f522c8c6a31dbd15661e283c70ab2156c28a456b80c209ac40784e689df4d848cd44b9882a373a24cc19103261d7a23dd02f24d511de3428edc88cb0f0c00c80110782) (ReplayFast.packedGroup 6 0x119444b401987da00443ae8019003e03542e6888087db0f34448857500221e743ae83c3091e128c2c385530fb640bca7a83ed08ea15f21f6c3ed1115161e1e68973112115f600886a5117d0fb62ba83cd112200443ce92bc841b06342d080392581004601183cd0eb200443ae83c31d96008c1e688910eb22e041f68933130615d41ad875d041a3b6c23e950687db008c1e6889117021d742ba83ed0db224c21f6c0230eb20fb43ae820d0a3212b42a88edb195617f43ed8483205e49344a0401180221d742be85870d5a1be44148ee68ebb0f343ae47918d462e8a3aec8910aea0e0c00887ef00461d6444583ed110e1a8c9468ba3106e218c81c8b81067a225a3a1c7c50f511ce635187078a7a12b428c854f0fb640bc3e486eb0dce132c19f90ee8b9b08342e640238046214233fc6850a423d02011c011004621ba243ced50e0e3b22011c01f00321d0c4239513112e19fc3ae888b0a960354426888106f20e0c18f83c30046221c15685191f7a437c243873911563aec32f93d68ebb0e0c351932b0a32221a3a1c01129dd15d6008886e88d30d6c2344475a06640bc80e861d257511a618883a4878b191486f43c18a9214a42b140278186009a16ece3128e23e1a138c391210507760ee8e2e841f40647aa826b1f11077679982711f09009e7548ea480231e441e68891004e14dc00884750f3e219c050c59d2565009e00883cd11224084451401183ba009c10780190022007c43984a305ba030442380d501410b761c9836b03ba083c00c8011003e128c060936d234214047fc92530cc2453497d427b8d4640320ffcefb03fe07dc0fd81e31e7107fe13d81e503fd077623481dd05ba4b84008857508d206fc1e683c1078a224235bd2b30bd7437487343c5905215f42c386b707da08341e18fa9201a3c7c7a68fe51a9e079447788f511ca23cc95984830a3251921e0c2dd25c220a42be85870d6e11a400c801f064a0f0406b9493202250642f543c1826200448d88f05004e08341e183c1201a379c7228fe51f9600bc3cd41dd8afa00640ee42dd802215d423481bf041e123c1e68891078a1d7416e85eb112e147442b938b105e1f1c97588d10a6e439a16ec32505b911a6892820f0afa15d4008801f0e86030487684688e874494107857d0aea004474f846983860ca404f866103bd0f161b5820f0022007c847852f1702030423494930dc5083e1e68891041e54341e283c11da2183444b888721fe219a39ec52d08dd17362e688ab1daa1c1e2438e0c8b9b0834455847d08fe38422c1c7070dad086624a8880841f0f34448880329c2200c2be85750b9a17ec1e088350b063efc1e18fd90b9a200c2be8587041e08746ed86af081235d4804420f878220d42c18fbf07863f642e68803041e08546ed840906d63b4c1d783930481083e41a85831f3a0f047df820f1e2a16840f0820d1ffa0f0c7ec8f4300c208647bb826b09ce1d0c86392251bea45cc71e82830e79086610f820f841a20d42c18ffd07863f641e08fbf0b9a200c2ba80110386086410792291eee0d9c7a18ddb04d61024897891a8b07160c2ba890c906b18341e68891041a199c379879f106a14dc2a787db205e49144804835879a2244306820d0cce1bcc3cf88350a6e153c3ed902f248a24fa41ac60d041a199c30c86f3079a22443cf85370a9e1f6c81792b312a1200e1e68891125a100c10685830aea0f0c00883c1003e1e4431d80c111d610cc2fc81bf1e2a20d443c8ddd1b5635dc6e28ddb0b32200a43cc5830aea18ec0fc88791eed23ae3c8892d0806160c2ba863b041a0f0c1e08fbb1faa3fb47b98fef0b32200c47584871be645cc71d48358a6e20d2496c3cd11462242486c7910c75173610685830aea19a433286f30c750286106857d0786008c00c85870d5e049c27285cd014121e643c88970c32215a482c003198d23e60018f15048a33ca475c98912de1864486481186ae2042461c40b082e370a455c20d07863b2470584811d9922a683d92d2841b0834428c3cd11211ffe351853d17451fc60fc81e303f63682311ceeb1dea07b46c8427b9e5207a47b0420d841a18f4454827b0a6e21e4437851b11f109ee45487f10afa15d400c80110b0e09ec31183910ffe225c815836b03b64be432a88870d22077442881c10d0a3d123ffd4190c4509ee2c1857d0c9a1ffc1c9820d0046004400f836b28ae422432888ab01824db48d085010a0e05f4081827b059922ae1c98575004600442c3880d045e09741ac9309274e07023ffc8a9041a18f43ff87910f3e43841c78389117d22a610688a390f2124c4404841869a40aa3f8c5370fe2083432c86531152123c31e884111d5203e28084e88fe31fc41b388aa8fe318f4106848f0fe219644518653115243841bd90aa8fe3228c10686590ca622a4247863d101e1fc4482853721c2154c1c787db118640bc3eb875912b9241631e820d091e196432988a329d222a68e3879e901f228c3298659091e08342aa87dd207222a48e3880e91532554496851b211a471c4b148a38ca6196431e88a3120a53b43f8c7f1115124161b588ab8cb2160c2be92530c99228e3298659114622aca49951a91633bfc79181ef1de522ae2ba85870d2617ac80948a38ca6196410691c7091e1fbc3ac8887112e222ca888878901f061c247820d0c7a))) (q (q (ReplayFast.packedGroup 6 0x81422187f50fe6431c98e823b0c7616b41058e67264e32d401c90c703564284043818d07721b241e6868117f218fc37d420b8b2600e486381ab2142021c3448c4c80a735540b4818f0822164c0298651010200bc1038005041616f488a8257188242fc61c420b800633340598c4a8103020461440539aaa05a40c7841100a602043288c288103000c60a81fb0072164c36686c90b7a470446a87f5088642848638087263a06ac11d863b0b5a1a2461540539aaa05a40c789051aaa01fc10580112416081c01781970822164c32882e923821fd43fc90a1218e45d404381ab07aa021404080f100a642fc6308c9518f6028c021903a85d342fc698420b8822000c1ab83510446082c65e8c1703f6482c3288cdb08463392105c4110b26000c1ab835103de19441408b2d04d6333461480390009063e0018cc30b2a063c1218c3f041633641748c1d07b3105c1ebc02d00090ba666c8003198616541a585070076552402d8c5f00c6025c0a781648417000c661818f048630fc174820b18390ba60018cc324160f5a0c7c003198616540c78c1d082e00b4002920b07ae33620c7c3570696000c0c7825b198616540fd850d06a200ec3288d21041633649858d1700d2025c0a695492a523292105c03b2a6506e604b9489228d063e0018cc303f6063c60e81b90802194485f8d2106ae0d4466c828104d6279a0dcc35706a22c8c32882111a423364140826b16d1063e0018cc3082e00b43ec8651218e34843fa85bd040905a603f800306ae144c1a585070d92097423681691a32330c68e8d1f031a166c12281fb03722e145bd89091646183c2278c3f031e088c60e90cd005a34943ec85bf0d3e15b20c7c211031d06e60dc856f1a3a346420b840107fa30720dccd1d2a92004468e8003198607ec68f82450b363464283851308da0d5c1a5825d0d9a1b2c5bd89071646113c332858b2a5a30fc891818fa2e6336402d8c5e82d3141c289846d00fe000c0b481b90b72082c69c801105d2000c36686cb089610440c789650cca333c2c585d90d723342174c01100060d5c1a5825d0d9a1b2c6648d3b048a112c5bd890b080a1994ab8858a84170044283851308da000c1ab834b04ba1b3436585bb0b16082c6648d3b048a112c485420b832e170caa48cdd089625920dcc07f02d2141c289846d00060d5c1a5825d041606e42df85c32a92084c2258b7b048a33448668cbc8427350c8668cdc841719f400183570696097403f82f90a1a0d446648d3b048a112c5bd84050cca1b1c696863d244220540be902f207a2b5a0dcc5070a2611b4aa48003031e3c542258a40831f166401c8245227105a600186c91a7a332c6ab80390b4207ec2088169031e46243fa90c7264606aa0c7c5bf0b8640248668ce282d300446ab80030d9a1b2c2dc8d6302d216ec2e1858b032e338a0b4c0031996168401c91890fea428486380870d1206aa03fc0111aaa000c36683570a261b2c1a5850d06a2141c03f81970bae084c86c90cd0b16196c8b8858d0b521954330825d08da082c17481692a5232946588003194209145918b7b03f2112c2288c2122e6310a0b4c06d0a0e144c236818f02d206e41ebd0bf1a2d063e00885070a2611b436586cd032e162c2c690cd07ae34f46a08d430cda34fc0018f15031a0ee42ff85c50df61ff439b91bb031e310c0fc917318410f5e202841300da05a485f8c1e82d30d2c28384d922e605a2123c247186d0ba60018cf3197e33ec67c8cef19fa34040c680390bfe112c1dc85c50cda1f443cb91fd07b2104c63a83d71831082e0088d5500fe175c32d86610a0e144c36586cd032e162c2d4846d0caa42fc1058cf319f633c41f68cf919de11f42258bf28417004403f85d7042635541ab865506a20a1496480670cc242fc36586cd032e162c2d48d4b0416000c69c8d2b198e308c68d803903f2445203fcd5500fe195433085750cb633d48ca882106ae0d441408003069609742c38d4b05d234e42098c2285d31734482824509ce0ba467145cd9646139c4824575843a196c67a8d4b0006331c66f8c230aea35222c3c00319b2347c60e8cc31a4215d61228c7289cf078c0fc8c1688eb000c66a8cbf03ce306203fcd550caa355470c847509ce08741ab83510502004436686cb0cc217bc2fa8b950b1625a403f891889cf144428684df00060d5c1a583510caa196c140825d19ea337c27385750afa09ac5968b2f07d62cc22bec003199a09146b04575800615d2273c00309ce15d60f18cc689cf2c9459183eb164d11d6001835706960d446628cdb08ea000c66281e1043a307c678802d00aa196c697859b048a06a439b80db09ce1954698447599e2195432d81e3050234c412e8d2f04d6091458e43ed99de101467943cd8072428486380870d1606aa1e3c6a516dd008e1358022878700f40328149012d08665c18bbb177d008e0fd824325dd007e00f8a81062629fa00fc319063e2cd200cc0ff2545004600f80110aea0e0c1e688910eba1a9400c81051bb214644a340198046007c00c83c707861a741f6880f20a1006600c86a5127a08644944465a4d640c48784219879a22442ba875d06b60864a8340118aea0e0c1e6889100221d7446885190afa4caa1f6c829003f0f34448857500221e7495d883d0f8e00641c1875d2656155428e848f29c2) (ReplayFast.packedGroup 6 0x337c6a881e5166501566a38d550002015202bc041234901561a8834b075e143428386b50cc2157a018c0030062330466782b318e100c688382b1056a31da015c5d7042a4d2a000c00100fe351a000c00100fe35540018cf5005600c403c822300aa00fc4ec4055881e00fc0018cc719be34ac02a80b51a962ca4122865f1a9100c60188d5500fe000467a802b016a015c1ab8351050200fc001834b182e088c614826b0cbe09740c68b1c80af1434288923900ae05348d6405780d20d2c283805a8063015c6a880311a5601fc358805d2a9a0a5c032814d0082025a02ec50d0a22138202bc0310d720d2c28382971a9a480c0b2403199ea00ac01f80011aaa000c1ab834b0a1a0d4401880570102017465e8ca32a5201940a693b704b6018461c408180060d5c1a5850d06a23314653952900ca05349db825b1882018612189ee80bb1a9467a802b007e173a02bcc17183e1a8c35291828063000c0188c17182a30b460f85952ada0994aaf4031807e000c02b805d006216542c9858f19861c64665405d80061b2c2868351197a328ca948065029a4edc83e8c3924123392018c0030a261434283851100623c2cab682650bb23332018c6cb0a1a0d440188ca72a5201940a693b720fa31049048d30806314341a8956d04ca15fc2ec8cb32a524c9c032814d010e025c625800b0fc600c202bc00319d2334469a80610b2a204c32c8d68805733d400090cd005642fc02b8c2d00ba43346168003182a14341a88c13264e1c7c6149209181a02cc0409197183902ce0018357069609740c683c680af000485f802b219a015c86680b30a1a144426f8bd10d4a3542059ccad0696141c1a8850d2a5201c4262918f02c9015e2078b911a6a015c144405d9722015c2f2402b8a1a0d4402e80b300560a5ca948cac816708440a6809c80bb0844033906080b74edc0b340578d961b24a5440399846105c69c4001800233d2011d4b10f0d00162008b40800300e400091971241000601c80010082032c01195330009008e020850d06a2522404b400580ae01fc01c890501660d5c1a88241000a099c140827f0c7a030c9108023048a355c6978ce30b2a54c2011c7b115a9001603f80390002241404280cb00ae0104059800502d2016c011805d04d247b45b482451a5d01766708cdb00ba11fc3a54169804606a2002c2410a26141c002847302d22dec6588ca9089e30d20d4c241010a319462c8c6718c216541228061239a2b542328b7c8197015c00083570a1a0d44033806500c654a40bf827f209a3152042c1fb03c6338202dcd3b19ba165402d405780fe00e4000890501660d5c1a8805700ce01a4031808504fe06a413489e7019609145a38d2e835306a463241ab8ade469202bcd550072015c00041a998c6102c630408599c2336c2058cdc80af010402b80970a1a141c194955080af010404c4053916622dc14588b48057143428891d509c60ffa011d1d70cc9001628683510371000601c80b300fe355400180050056014c0008f151992332c60a8cc5082e163c10391e9164619943f9822321fa23a40118c568003000c02b8ac503f616545918223010a1fd43f990c721fa1f64000802d1842307c8bd91dd0e2a30a2042c1fb010a34a42e08204810b07ec0e482050d42433469a40579a76355c6128d2d0b3607e420682da80a700ac05986cd0d9216bc8cb863b0ca2014c02b8d3b184a311c6968d5903f247ea02bc01100a6000c3658ac503f6241c5918b7d0c56088c2dd81d1040a2da43fa8645218e483c62540538006015a015c0030056465c328805300af3c546648c15198a30dc666820723f5014e1218c47181a482c620402b8006032c0c6802b1996355c9058d2e805700440c68169008e000c1228cc9198a105c103858f23d2170402b92df0fe61fe48bd874b005645d42be847f18e2021462b80a30046088c65e88e7039a40ec64540238d9a177413e864c800b00e403f8d550006008c029818d000a33241228d56831b000c60a8245184d00166aa807f0072008c02980cb0006105c0c68ccb0b2a00b400281b2831b032c20b80030b1e091485f8cbd00b619949108c56819723e469e405387d2000c065818d1e2a30840fd802d00a61f620c6c023031a4884332418fa17e088a0c6c0cb000602cc0c78c1503f642fc607800306ae0d44111827f245a305a065c0cb0046000c3668cc91aae30942cd81f9005a06a439d88010eb60a5413392110886466caa78d588197008c05985130a0e11cc0b480cb1a76355c623844f13e1032e01180b3031a032a0c7c41713dd06360b489ef082e308a0b4c00302d2091c6654169848a090c62440cb87d2000c78a8c21188607ec90780538e6e036c0658cdd032e344c2d98052819701548b540238166000c36686cb0d9216bc8cb863b0ca25344111816901963c546218d3f00463372065c35706a20a040c681ef019506360018c17197a3394a728c388197000c2e1818d031e30546668c37082e09ac01480ca831f165412183d9181906365918b1d082e09ac6144169800633246128c471ab233843f882430e8102ce00183570696096c8cb8810807301fc6a380391a71014e6a086b9042500e60b48d55031e014c3288038810f004401d83550a22028c8ab80968073352c48285bd0822164c366850d06a21b240fd80b311aa)) (q (ReplayFast.packedGroup 6 0x1abc069809507220e4c1bd8197002e00840ee8323064a049c10780530a8a0bc446f889b0d4a042c73a826904d61d52178c197032a1a94178889f021639c40f18e7485e3065c14581c7113a042c73a420f841e1a940cb8f331cf2071c45b810b113d083e459889b0d4a042c73c41dd832a02141a2809503360772069c095010a0d140cd819511fe034c471832303bb0b6496e85770b121a42069c391122a0a2c1a2819b032a077406982d9075a3e020eec1951df1034e2c4857f0d5e0e4448a828b03c20e4c0cb80170042065406981e903ca07749e98f6b1f1a3e0c19286a322e2049c4a4842509c907761c88915032e06541d681ff0caa3cda069c1971e5d025604283910aee16240ca85d701a61b3c0ee8693012a23fc493891511c60a2c0cf8efc812b15dc2c480d30d9e1a4c042857f0d5e07742eb83910726065404a88fb1226237c0cf86a51e4902562bb85890d9e1a4c10788b311b623840ad854506ca0252107c197038e1a947aa41dd90ca034c36785d7010a0e442bf85770b121abc34981dd12260c043528faf075a406a0eec5770b12034c36786930bae02142c4857f0d5e065c352901b041e0eb432a944482671a9410741118a3a4e2a069c5d7010a0e441c9837b002e008406988b511ae22e445d88b7045a0a741b0811111665184093889905fe04cc35281dd0ec61ba20eed02f0ede1de417884f70b1504ce1c988bb05fe0a741bd857f0b121abc3528cff1d6e39e43bc8133243d04460cb81950516071c0cf8ee881a721942c480850afe1abc0ad85450bea0e4400b801d0726034c1bd8399032e217c42986a506020a74a2f88370ee21bbc179928705e218f408885c903b917d6042839110b5179632280c90ec1177631e82dd04da09ac71045d78b7a19f43798a468b871a1c49743b386c2056c2a28095845a39ca042c5770b12139c364834b010a1a4c04a83b30b7a000420186c9032e06546678ce719fa090c1228c4d1ac6462c32d844308d6356c69185c311a915f62de8cfc812b02142bb858909ce1b24349857d1ae21bdc04284e70d92244447e890f0a3a14dc8468825205e491447f4085a05a139c1a583af0bae139c1928095010911d6352894c812b139c2c4857f0d5e065c0ca809508ea33ac0f18cd288eb065c0cc81950caa196c1408475199a32f4668826b0d4a245223ac19703c633a467186a5048a23fa04ac197012a11d22ebc5d90bae139a2ecc3232889175e01f834b0d924eec042c2f90bad00fe0cb8195007e33dc65f81e919a900fe0cb8195007e021466445d78d9223dc47888db11c60d948ae4095801e005c04a45cf9f16091479345cd832e065445845c18c46079e6d381e71e5116fe0cc819b06d20d622dec8930d0e217a097c12f1b7204f46be412f825e04ec72a45bb8b7604dc09d8e4e8b7735f40998d7e8b3f050409b8e7a8b3749ac81188268b33152400b801d21a605ec1ca80d68b2b0dd4060459386fa0dfc48a458f870645fc82984688b1b235c1ca89248b1709ac3774587894215922b6c6c90ad9160e007801d1cda0302159c2b3075115f647e8687122115d60cb8199288a193c140456d86f241ca273c36b20e5137e3528a2e89b3271424989c288f30a14a0381b28007000c1ab881104b605a6328816888db0e4c97b4451822a0c0435483872091113e31c93588847115427c84bc88030e548a94237846e18920eac1d505050fb60868dd887b3167493543d781c6059214fc619053d0f561ca8170879b0d6c8fc43c7863e4ae21dbc28d104d0d563448f4086a745fc84e90e685d30d9430c8038855f0dac2949231055e0592171c0bb28da058216dc53304150ad634484be856743a42a842b188f211f43be88370dcd0abea93824726850a7e1af92a1074d0a5e31c9356852b471425f4147828e1ca41d24289872205a213ec5490f1d05c62a49153002205ea0a1c14302e1099618f835f03022012131c3730dbd095ea8290f084930e0c99540918122022c01242478146010c008422582fa0d140b342138a4e15241bc816524624a048a9817b0146004203ec22f2662420a028c06f07f500a6028802900f9084606f82e3053e1c8c08b420b8a321542102c35f24c6414c33a41ef8c06029c2204011802240ea0e8c0111b5d073600894be839300449c0411d802204720dcc01126ed06d600893788367004433d40cd802203320d4c01106a50636008904e82d3004493c40db80224a72065c011264102d6008927a8167004430f4087802218aa040c0110d1d01fe008913280c30044891405d80220eda02dc0110b150096008802480ab147429b932b0aa20cdca6140398a3a14dc2c14033895a00c629092c2805b01041f04001805a015400086cb103654d2016c0550bce0004001803300620894030803919be34240168c2300060d5c289834b0a1a141c1aa8511082a331c6a68d1b0b66480c0da87eb05ae31fc6a48263188a0abc1248b1e805b000c2f382251846000c1aa834b0cfa0b64019840f198e34ac016805d0b3e016c39b91bd01b647d464b406180aa00c40018c2319ea331c66f859507ad00c66568001000601542f3822100c246ac1a8834b075e00cc0188d09074233d2018c00306aa0d2c16b80311669018600185e7044200cc4ea8d0919be0b9464b403180621b2434a405d9a120ac46a6405b9a12) (q (ReplayFast.packedGroup 6 0x11d476f81dd1182226410288ba83bb188c17c838f0d4a07742e64027909e15f42bb85890d26009c2de86d2804f065c4af88d7126a0d6c18994470a8a13dc3c2906f124a40cc31e802726191b4e2be81951d6a3b947518005048a0d9477186d30cb620c43a594450f1a4d7c435468f8a5245a22bec57700a609ac2c4868f06461a4c11d80050afa16f47c5457d8aee16243498053075a15f439d468f80a60da4a6d8197032a4f2211ec23d1ce5164e2c9868e8e970e0c43547418c32457c969430386060c6c452473b86ea41ca23ac57f0b121abc23a8ede8e6f0cf4412902f257d1ca629087048e3f0f2c71b4705a4c22eaa2cac529001e00740b2859520fd160e1b880ff0b0643b237dc3710e09188e1b893ba83cf065c0ca86230df6079a0d8c1b126911c5629586e28c0319a4300866a85a32e9c0bd42c985a20b2236bc44b23ee47f2365c5b7191d035689b80d48ceb00241fd445f814e117c30346538a3a1a1c40c908c8c570de4a75462786260332268c53d09a117761ad85dc8c3f14dc95e44b9882212e2231c2ff28850ed601e83b4842715b410941758a8a05d20d4c34f035107be23181ee8c07189c9ae424d86c209322fac30124bd06d674f81b48bbb0bec94a45d9a6ca4ea22e1c53d0f6907461b881d08b7f06147de458d8b4a516a2bac30d24950d5e1c393a483530d5c0d4425fa42a097a13fd2af0fb5078e117945c819b1eec2a8400590a609ac0f180cd10a60dd40078021000a09fc42d400590b600141ce852902ca03b42ba886b29b61834449885f0b7a16fc4324575873a536c0cb800f033200840cd886b1086060442483950a92415414080030ca6158a1cec5f510d500160cc819529b618cc2bf8577032e003c00b802107ce0e7433d8395249241cc14090b10006334c6758d270c9e194c0028d370b4254c46af439da9b6183431985750aee16242948b9d02ca1a4c2de80ed073a16341ca88bb117223042dfc39f0da620ac3b386cc8b1b003c0109073000635c21cec95f12f6235c4c7858d073a492428f8f41132915d63158529173a05942de80ed112615d41cf86d3254e21922bac953125624ec29192b484ff494c1c880030b7d078e06681e310a509ae1bb86ca83c7078c13385850afe065c00b801d01ae193415041e383c609ac1ba94db0d96197c8a886f884d7078c33d8197032a0dd429494db02ca196c435828f1092213c0c094450446053c42141e386d2536c31886330c1a099c0cb889310ea2194291826b28ae514c42482a10bba193c81e81e3106e213c81c85d90b7a1b42135c6f7111a43fc44140cd90a6033413f836929b618c413542a18bba392c1348f5284d70da4a6d8199032a096c05f82a10c1a065c13589251226247448a83630a461b5c4129033205e15d47559457116e50eca0745758dee4acc491426b832e09ac1c994530aea1944013871485430da4a6d8197054209ac1c993bb28a60eb42baceab04d2384a150c9150afe162430f889f0d5e4c0c35288b7072632dc273427f90a609fc066885310d60a841a2837b0c1a18c4319889310ea0d7c29186d710621e342e183a48543183431982a106ea09aa150c19b03320b6448e82a106ea0d6216cc6c928a90a86000838310b60a3c449884f06be148c2fc86d7288a20c417c935a84d741cc0cb8ca3197609ac328860284ff0dd4a6d40cd90a6065c0cc8017032a033413885bf06d20a64406825b226a1944a2b40cd90d6214c13f80cd063e210a066c57f0aee065c0cc858903360dd4a6d82a1050203343288cba85430b641ba94db0332065412d80bf0c1a0e54150857506be22b4981894c8543226446b88c5117619d429182a10f0d0b660ca86b884ff214c13f819506ea0b641af835b0d7223dc49a8705864e4eea16cc199032a0dd412d80bf29b609fc35c82d90aea170e17c93bb0c1d15d60cb84f685b3183416c83830aea0e9427585410f0e40e4a3589848aeb099c0cb819907060e943c28787205e40e4376863d05020e542c688c50737148ca3542d98c1a099c17c839b0e0a170c41b903905b223dc2c685748e0b150446483950aea23b22e1c19703321bb431e8281072a0c1c45d42d983360654369946b0cfa148c16c85c284ff065c0cc81950d72224c1af838304fe21241ca828110fa18f42a086ed107e1e3438283a484ff065c0ca827f09ee0d1417c81eb03ee536c0ff865b1de513de27b92b884ff065c0cc827e85e3014c48188b5113a0604178427f850209fc31e88ca8e334c34136903c84df1a9413747138a5e1b8c2bb85890e251ad601386b48e2b38441358e028b9b0c9c49d9303114d078e0cb85cd03c63cd40f48f8283c7078c0fd8f508e274f5c34b470583ee07ac74d46fb832e0654374c62303c607e46ce46cd85f60a74a3746cb8c62536a35cc3770e2516fe1c885be8d6b380c708826b1c0904ce34481328d230b4c197468f92760e1448b46818ca60a0a33dc8490c5722340c2886a8c4b149c89b403fa9b6196c01f461f864a4eea307c313060e249a301c199033632cc1ac44f78f0a40cc81784f68bff42746cb45f59086061c44645d7853a51222e4c53921e5162e29c820a89ef4c3440f903c85e3227447f93031169083e81c8b8c840b081446641dd9286419c4a640d38a6e1bb204ac431043a10ba042c52f0e09014e2c480850afe) (ReplayFast.packedGroup 6 0x1bd436d8743132d07360e6833f0b090b5e34c82af07720efc1dd8e6f01da12f43e087c905ae132c0ad86ab11790b5e1df83bd0a7a1ef2157c6db13160b5c15788ce8e870abc46c42d7832a0b5c4ac473b86321b0a38cc83926651c4e36d853d0a8a065446941cd877e0eec1de853d03991b6e36d848f0d32151c294932c8db71b6c34c83b9077e0ef429492331cde02bc07688850a3e1bee22a874309791b6e43b86990daf14a4369c5470dee4cea11dc3b9077e08ea34cc2d710d91a4e81e848126191a4605784548b271eb40f842d78b060b5c2c986f11129164e25285290ac6151c3d08593132d0b5e16b897d070616144ba867b8a8e0b7a33ac525094a157a307c0010a2901ce03990c28b9f1bfc908951485af0b5c442419786ea42dc05b81650176065a16fc5270c1d0b5e16f86f10b9e0b5c4a78987173a1a942a08ba3126d0b7e22182df07720eec7e68fe70c770f841ef8009233118961dc83bf22fe188e34591028c1f1bc42b045cf888621141cc83b905ae0c7c44a86f116b2496c52386911f2516ce1ef93dd0b661b6a2ded1a30979166633a83e085e70bcc17a833904d20e8a16fc4a705bd16561ae83a28aff14a41ba90b7000a059216fc2df10960b7c2bf862522a223622c9c3830b09162607680f1269a24da2c2c3bf07761a8c946853d27ed13fe3be84fe8aff15fc2c1c2d7110915fe16f884b032a21b22bec7c3097915de306862a85bf081437882de8adb129c8b444ff906e4a32273c31f0805130640a86c288070d7c95c43d5863e419a1cec68527c10dbe29290b885bf0b7c44a430385ca3cfa16fc15b05be2212178c15b13160b7e2a281fe85af0ee41df86850a42440c19e41cd8efa07320ffc52103fd0abe29f83bf07761a8c12184ca848f0ee4041867d24a207c2121d09910722eaa11dc6850a4212ea0ffc3b9077e0ef4342925709fd07363e581cc83e3130427684c283cf19f436341dda06640bc38c41d189da13ac0e6c6a3099507268bf8031105e13cc3e3820a83730de42979466836b0c1c1868301153506ce28e92692565066e1bc94ca833336cc0f88f34800b00141234091800a02420cbc00507a905c60028170832b00141574011800a00420c6c00503a104ce00281cc823b00140e440db800a047206ac0050371032e00281b4816b00140d940b3800a0632043c0050195020600280b480fb0014059405f800a021a02ec0050101016e00280da80a7001490c403f800a0172013c00500b5009600280248043060ca8c400f80be4632002c005007e066c007801783c20cca002c053032e003c0ca81ff0bce066c12181e10afe15dc00b80210bf6001432d8655280e01f41bd8391072a009c09382f103ce0354148842509ca04ca029c57f0b121aba002c197001e06540ff82430cb6066c0cc800501aa0c7418b8321114207744534005800a0e7411d805281ab003c0f081e7032e06540ff857f0aee17ec212842b0806090c32a86610cb63bd47b18f5d1eca3d6406a847d0dad077681480528337066c0ee836f0b0507760ee84e70606065c007819505be07fc2c4885f283e0c3c2de8f66833706540cc8197001e0b7c0ff82430cb609740cd84e70606217c429831d2801066e0ca82df033603fc16b44e790d6065c007819505be07fc121805306d2196ca6d439d8606139c48b42df873a15dc2c4819b032a0dc407f8b8105bd139e007828b00090e761ce803f8486003c0298369007e090c1d684e68497067c12544758a0205ea1cec00f03c20cb213bc64504ed0c0e00782910009090e1218053047600147c0426b83d607dc6c742439f02003c002829110d5009e0078303004e24ea102c4a70ac903560078197032a3bdc79581e51eb5009e18488a6803b147429a84950f29003e06a854d003a009c427857d001e08141ce8eb8840b007442786fb040a009c06a800f10be224c2de83130a3a1a9c1be8864840b213c2be886a82230e34820400f8afa21ac2be80050476003c0cc8021297a224c3a583950a6e11e431e86ed106e40e4102811081ab03544464133885a256a06ac027109e04cc25285990b2a069c2538197001e005c0ca866101aa088c0a58096840b224c34288828267454401340d5832e0654110866122a100764278197001e005c0ca837903ba0074389822108ea087a00ed08f04d6003c00e862f0181009e42780270afa19ec427802701aa15b42bb81dd0b121bec3498585032a16f47938f8b000a08ec2e78243202e37e4898863a81ab009c427857d0b2608140cb8195044217e400086610caa15f40ee86230df215f406a834506ea501c099860f10be0c0449d40d58a52065c00b801d20e60e5c06a82828b27213c2be80270aee065c0078589032a15b40ee83270df21a4c29485bd0b2605940a782230bf2198412091a51fe1164e1ba83450afa15b40ee832705f216142bf928b0c9a04ce2c9857f0b121abc2bb8693032e217c34c8957122e04cc49d4699a97a224c34c88828b9b1514939456d8afa0816435884303022122013c84f004e07740cb8021032a0ab4102821f0446531432d93d8840b00840ee82ad032e003c00b8195040a088423ac5f9012d0816847856d04d615f40cb94c527b218bc328839722e60a0a0eec3790a5e09ac2bb8589003a2e0434b93e926d9009e427857d0afe162401386fb0d5e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4ac08586b10e9d0b66059924f01da0b645ce8a5f143a28b4345852125690b6616c89ae8b7b49142c4c6a50be913de88d829d14590b66059819513921514516923f14bd02ce53282c709ee282c16c8a3b030a061c4e489af072a02cc53386c916b24a041bc80f7016a05dc06d8235204e0d640728a470ca218aa059c2c714b2061c4d78537016627dc2de8e9f0cc62942059c2c7030a272452c8187135e14dc81080b314a2297c50e858589260d4a16cca650b0a299c2de8a6509ee282c16c873b13ed161627b941914150b6616c8a672042294428d853714b2124c3be85850a9d0b66117839121121b245ac82d9059a28743588a5f145a0394344913c89ef299416387671476061c4d784f714ce0d7c2c489f7045a0a343a08a1d145a51ec52f4741a1da3a7c057874114a116261638187135e06144e48a5f0f2e28742c4917e8f2f4084528838d278641448768501016e036c0bc80c314b21dc6322849324dd13de1638187135e2e0450e835b0ee227dc1468313104e13dc3c2477194be146429b902114a229642ced26b092616723b3ca650ee227dc8108a510a364f3c533877d0ece28723bed02114a20dac29b8a2d14be4acc34290ff107a49cc88482f9061603b41d7939113c11dc629b822d0e7628741b0877114ce42941c989c9145a056c73947718a3a1d9e2c4908c8e771cec53387618de61d669ec809e8e770d945168a5f0d33498c312d07b2565162641284f7a05e49ac52c448b887643c4064864509150b1e163854114b10b1e27b89c9058e29942c48213072a282c2368a3b24ee27dc3ad8a588b1313dc4e482c714ca065451d873b14cd0b1e3b382c6889f191483742c794b2162427b89c90ec218c431587591476189450583950d7208bc16c844f058e294450e86990f711d863b087678a32297a3b0c4f7139216243ac8a3b13ee29643ad8a0b072a0e0c1ae876114a2124ca74863d03711d862c48759147613dc4e4876116b203dc847928102ee02e406d4761935e1d7618f80cc8eb70e0c1ae926b051a40923acc4f7285a27222c4c58914cd189638b86248e97498c84e820a8e2f124c32294e88d331f943c694468c4b408452845a78f0a12049be44f789ee282c2328a588b0b1f749338a1c8b070be493244f78b0a160c50e85a713ee0d84a0c8a3b145a0bec27b81c50d4a17722d3c583143a14bc93b871714ca28ec31294468b07169c4fb83790a8a160c51d835d0d3228b22d3c22f089e28b493b8a65299e185a2c2ca670b0a15143a58a1d0bc2169c5324755810e504a2c2c5450b0a1d2e51d873b945a1b861af8699a48a408ca11466b8d4a28b2312c785205e4acc51645e18dee076a2deca1d0b4f06cc51645838de6160a2c4c51d0b11160e2c191f08b13185c5164585a816160e19289af260628b22bed0e9284512f62f9866a877f0604a2343bd8726152c39d91a882ff152c040817e8777417c36643b988ce496a19dc3790676490c3aa8084848f0484847823b817202f401241ff8b4e169431541cd8146054c9cc803b004900de0e68699048e222401b884503fe212c970858310d900de44480370a3a1b8429b884b0a960e4c8d4817b110a048c2be8861047603b408084bd016a1f0443f847b10b908ee2a58393278a22142be886101aa21dc28e8624806f00dc0c3886c806f00dc28e8537047500de01b895885e31edc2a8423b84761542123c1cd1112091c34c82f1112a1d0c1dc83bb119e146430b88bc877754343a183b90b0a1d2a1dcc84b03062112178c2470d3214dc1dc8961115e061c1dd897d0a360bc21ddc537132214b40c385890bc10ee612386990a6e2d64076886d0eb6061c422433b8096480c947862a85e30c7c19d4247848e1a640e6888905e20ee4076853702b60eec44243b98a6e0ee41df83bd16b225849708e6f2342236428b852d015e056c4be87bd0f4a16f2123c699073214dc12383bf077a1d643ae8b59132214642fe86f919711d7629b80ed0eb722142f0c3b9077e14642f0820a8eb31a640e6818511120bc64259249072a1d64178885c8eb32d6444a42f187720efc076888510fe1464178926a8e331a941abc3570ee61c6225ec3b9077e148425e4755a6ce18aa2c9c35b0d12164c1d2474b877e0ef40ad85390bf91d0e2a591a90726423c5ac873b800a05ea389c5350cc507fe29c815b03fe2212370c3bf077a056c29c81830bf91b6e25b812301f644620e6c247039a223a312c62507720ef42a78e690fba21543d383752482115234cc247111d1896249887e8b0b091c2c2898d0a3e25e22ffc0db05ad16f63ea89868b0b146428d897082ef0e5405a81768afb148431243bb87720efc1de85190b7907360e685850a320e244a2433b877e0ef42a883bb0fb60cec3de448d8a3a17fc84643bb877e0ef4066833f0bf90bd6351873a85e315f441b42d7872611d4737423b8fba1f0c11d42af838e0bd2123c2470db614f434c8529032a0b5a123c6db055e148428f853d05e21a641dd83bd0dc21c4c4be819503b6091c463891f0f82032432287af09191c4e34c82af0a42543444a46e1930e54344b646db85e21a6415786db0e260dac3a1851f0a4225d437089968e871b6c34c819511a6056c2948e6f01da0abc1dc83bf077a16f2178c699032a1d2c3a186db05e2234a3a5c2af0e8614840e647438d32) (ReplayFast.packedGroup 6 0x6be11781ae8fc71ed48e48102835f0dd40d747bf8fca1e34a15411f8242047a0d1c0b7034518de034944a898318c431541238a960e540be817b024602d215ec5190a362c2a07cc30b2955002e15e8183001603e4a5393cf0fe226cc3df81b313450af600580f920421f6428d94a7279e1fc429b87bf0fd2124c4e240f981f2002c15e907925ca4f3c17c8637139a28c488e87e30d4a130231bc0f9057a4b949e7800b0c6e41e417c85370bae1f8c412917f14221fce88e92728fc70dd497c92e507221e5c117902f207a18f49b9856f0382504c12d45d793760afe0d989bc857b03e415f81851472175c51f8b5917021ae40768a13033a1a2451192b3053a0c0441b87650579175e15f81851472002c07c8537045e153436786850df2175c51190ff24e618341859029035a52b22ebca390d0a1b3c34a9012857f002c07c9021137e270c4e385d7067a27345ac8b810d7203b44dd819d06b61a2415f89bc823f046c01240f9823e002c07c87e30fe340843ec8375279e14dc3f78183136626b44d18685256643fc939883d22120be418580ed21124e449e547ef939a26644e3923f13791f8e00580f90fc61fae4dc8183133d1f8e00580f920421f643f584930fc627123f5c00b023e14dc9e780f90f7e40843ec851b0fc61fa63ca89cc8fc7060c0aa47d99352060c4e147bf9342060c4dd41558f7626aa07cc11f06ea083407c811f279e18dc0aa8a0f13fa06cc4ff463794c6286c2f5c1b314550556005811f0c6e14e43df8155144228c434485898b124aca0aac00b023e18dc1c586950a72083481087d9142e284424b911d21fe49cc120860d05f241a40aa85ea8fb31a2c8bf8825205e1bb47bf80d904da390a3dfc7bf0fa30d4c35bc6b714611efe35b8a108f770e2c06487708c6f4f3c4dd9021299e27348468825205e14dc92289bc8bd702dc0484155823603dc0aa40f9a0a22e0407f832501f243b42818501016e0094090815100d213a44209382812300940488e168baf20bc3e389c50b6b14d424990e68b0b14d42c2411f8016047c17fc185138e26e481089c30a6e2714171c4930bd649aa08fc00b204226fc500838b146e032408f4125946a28fc1a98019892628da005c54b06ea002c1ca822f02fa05ec06782e30101002e00c854b072605ec09191a925c2002c03fc07f0ecd002e1c993c501ae4e140058103234101fe2a5839302f6048c9e293c300fe4e1484a91a10a0e0b3200cc01920420bfc0c3899f1352146c2da89a306ea152c0be8179069e048c09289ad015a009494080bb278626cc0b089a10d1603b414e82fb223516d61bf90211352030c3b889aa85ff269417f80c31402288c1c29021023d0bfe511854b02fa05e41a78a39015a020494093c3147e073450940ad816e02b4282901e839b0bfc2eb411f940228d43b88a368033495408f80190f7e495408f81cd24aa0064978854d24920d3c08f854b0c6e16d437c46378c6e1a543dd47bf865a073636d80ff039a43b23ddd11d1f623a5c7ab8f8b2a46259a00cc54d24920d3c1a6854b00320be419385b50df21a543dd8a2b142216363449012803300642da86f90d2a16345188a2314221a1c1898fb08b6b40841ba86310a5e423c31583ab04ba02dc2da844124d91eee35292b310721c243dbd11d0d8518de297908f238e291c0f7863724d900661ba80188b1b163434a911d1f163ec41d0830114251636297908f238e291c0f7858d24d91ed600a800902051ec69598aa88ccf021c33347ad8de21e82363c6890d8d084e1ca82128b270c4407885928373291c315865103711ea687493368f4b146428d8c00834702ec01241a18342068c36040a18a6e02823cfc395045e0dd43cb82d102ee02d406d93cd02f90b4608c80f705a11e769d588388f370d149c24455879611523cbc375291517fe05b85fe857314e415c46c18d821bf23bec51d0aa642749694767872642223a7c3650e951d0635295428e770d9429b874a8e0703fc0aa420d81fa02ec8d041978a52065a01bc0370419184e01b8612800f00dc00346fd806e1f42373c0370fd11b1601b87be8d8300dc381466b806e1bf2331c3332761172e31980bf253d13de21785df23b1122690886ff20fd11e61868685258e49cc9ed88168687190c37385cb091106de1178375072a18b49b481b7010e0a1423c80d1019e0d0c9c443f1816a10fa1a1c50703190ca629a8abe85b30c6432942c98c2e2f62163c30526090ae629a8b1084df4bc40eb8071236102ce0648e4c806b00d450e82c9147629645168a5f0a821a945d1403581662e7401a80b3059228ec16389af030227240c5c54905bd00d653382d901662e7450e8131059228ec1af854d058e0e0c1898687065227240c585490e6a28b4863829d0d4a0d0c505826f0ec61e1440a86cd05720e8c3608035051a0a3c3ec43438d4a0e5452c817b248e04141f8883886530ca453382d901662e7450e8687059228ec189852920420dd452881650a4603b427b43298a8a056c53382d901662e7450e8687059228ec189838306be27dc51692a51ce620dc41f87650f1a4b341d142d9859228ec4d7835f063e297c335923a859302cc919924f05b2299c37a834301064bdc04f82c907224f645168a0b0cc6053c358832924ba27840ec86c48cc702cc16c8a670dea28b40ca89c9135e)) (q (ReplayFast.packedGroup 6 0x1c24981b0800f00dc262800b101a471c3a1860d010a146c29b85530fb640cc4dc89e702b6001c98640858a3614dc2a987db205e49ac4e281dd1f01001e28d85370aa61f743e187a70fb61ebc8179033140e267c4dc8859087618a481e940f26660314063869f0bfa0d0c0588107010a1dec003480d8de600da3dcc5350f711dc61c687708f73146c3dc4703825e214a123c3250e05046e08d82468fe3061c3f847d5801600d21a8c0632779096e83c822f07220da412d42b18a820ac2001c35100051d5e186945087db060c1f6437786ee18c4371424d8cfa15dc12640618a3a0182388c00b13e11b0657082bd0789114e1ae875c80c30d7c3ae4037806e114c03081871351018601b8a4d0016114c3888a04806f00dc249845300c2061c4d5462586220d6c06640618a3600dc24984530016281c03089f306fe0d7429b90ea8baf18949694453803200da042c51b018a18fc1e784530faa1834057862b010a19f407684c2879f0f441e786c08b07160c1d242338f1a175a118c2310466110238bcbcd25a62db216ac38b05a919264f38a050a6e1df212ec31f2a1d070e147934e806f070c01b8649140a097452687118eb627c2324c649140e09740e186490a3614d43dc87e50f1a0e0c4cf871106ba4d52388c03713cd192628d8037038609742da85370aa61f943c689f30baf0dfc146872c8b6b146c38b459b860e4acc81182ca85e70d7c2cd42cb86ba0eda12ec1c3030a061c12e8a6d14ee14d453a82e314f109760e1818704b90a9e34a8fb10d0e1a1454f425d8a96267c4d189ab04ba26a2138c33d213a16d212ec30706fe1a943b8926b018620e441f81790ee61e3408282f28387288c51a851b014107063528aa0836328a4a608a4c835f14dc1714061940e0a344f9405580aa061c51a8a3f0eae27b202ac9b3133a1d5c4d44049949a18644f94019803228d2022c1c300920114042400b806e01545fd803700aa002c97092e5072208bc1b480612226521c0018359054e15cc2bd92f9045e06c49b94061806e015400592e5072208bc1b490b30ca22034849825d008a4be4388400b80aa078c01b86f3180a01541c8822f06d2002c03081af281618b419193690596021c865825d04e2196c32f806d213e4ef40e094c91b0d06be005803700aa018437980c3035e301413094cd0bad06be1b48331035e048a030c391045e0da485982990c921944406909304ba0184165940a80c308bc12e804500c21c46a4293fc8dcb0adca7346dd971a2732130c9cd1366077e9818a3080ff274432289dc80ab00dc02a807f25b200dc9e7886280ff015401b83692882027c1a781df0e2201fc31886dd04c101fe01b805528820e4c005807e83bf00dc9e7803700aa51041c9800b03bd09b61c4885e83bf1a543fa8537103e154488e87db0fba3e2c81c81dd03bd015601b80550de61fd4005886520560dec86f8617035b28a432289fe80ab00dc379800b00aa01fe3fa85370aa21f6c817885d292a49ac3528a2880ab015403f803680ab00dc37987f500161a5429b911d0aa201543ed87dd205e40e40d688610dca077c967881f04da3ad240fc99f141e28240e489fc83bf207c4e641ad806e06b41b48330835b00dc379836910ca0c8c0d6902d069e53cc12e94b50cb6077a432c0370de6218e0058695223a3b72430d0df207a0e344dc41eb85ee400a02ad49500aa283a0ccc1991ed63cec0f68dc08333066410181ea90bf0e344ff485d937227fc981899e85bb43249a0825c85430a8416e46dd8c621b748ce90288d5f1abc27242a59b760a9242dce151c5607a470e42a59e5a07a47ba41c1a7a210ca0d8c1c10ca20972030c22f039e06c40d182a500c120361c8822f06d20d64328880c8c731a2458b425b8596096a1d7c5012301097e31c825f20d90cc61c992e106620eba357c4b50d5d215e9998a6c8cf31a945d64677a84e0982271c3590cf219dc2714855808244ea09fc13f1f55214e6c58d888c0319a4300864c83d707ac6d246798a2219e41ac40ad846202b2428c4b50cf24ce401342d581920b5223dc55108f61f6a427d2cf019228da426c42f008210da295ca25092e289a099c52b0265212e1c180cc909340e44024847940243c451b484594ba124c52a4843a23a3b0a420d4a3134920d618f949a901f01ac85d472b86ea059216ac5390e5506d640781b505a9203e0da831f06262a6216acaa106322ea2027d15b17721a145da4037a042533c41a800b266e1f943c6803710861a941244037901e2e0440784c1108220d40059021299e14bc1ba8165203e03ec16982d5015e068c02782490d4a4cdc3ee87a70706437c2e289bd1452289c4d192cf1bb218fc3ea869f063e031408380371d39210641a800b2042533c99b87e50f1a092442086a51087511c5084841a042533c00586170a6e289c5158a2905c606dc4ff4835a04228d428d800b0c2e288a414c3830fb6476c3f24827941e20862328a5c903f271c8bf89ba9037293c2498a56902743dc4d44811947228fc8bf8a12901f002c40047f78d2a1fda402c9c7137e0cf44e648038ade174c1f384349003153437c8ee08ffb26ac52e8a190392295a3fcc537147228d451b82e314011fde88e8ee48feb147428c8a628fe30e0c234472f8e5e12e43fb8fb28fd302dc3f441c981e207223f4c0bb0101) (ReplayFast.packedGroup 6 0x5b413947b381921eca431d1d11dbd217e2919292853f0a7c4d885e1032a217c4cc48618d462a32370c6a315850a7e4d289b10dc20a7a429c785205e49ac4d546e18dc2214a42fc99f08ca26aa370c9a30dc215044d54853a4ee26ca14fc9b1053e214c4d4485d869208d49b6485390a6269242cd4872a41214e4ce885306ba26cc96988310f1a2162429c99d042626641ae88530f0a2166a1189a290a740bc99986a513451fe6148899a885b10b41fc44ff895a13fa14fc9b10ff2267c4d28853053e2672429c853031626ca429c99d051a266413b89aa8ff32ab45458a930eb62ae23dbd43f0f090a7e291829e8f4b513ca234769a72e4aea34dcedf20d63b72267c4e109ca12d483e93fe885b01441f6c5db217e0a0a00fc01f062e1a6a14fc28d06fe0a7a164c6a90ca50ace18f82b283bb0e1c35490e480ab015402483ed085a061c0c181dd059250b4a6a442d87de012402a83ed099e1e9428c942d24b6535418f861f070620e441e842d21321f1c2f381d10aaa0fa4205848f085e2fd2267c05507de1e949f382bc83cf179c32d81e68907493408784ce80ab0fb40248055030e060c0ee87b705931d8457c41dd87de01240c3818303ba1edc0c1804915d2118c57841dd8ed22c3202ac3ed00aa14dc02483ef0592365c3ed902f0f920774a1686a3251a1f5c5f3833f095a17f4a4e848317c91edea168a348ed350b45f443ed809214dc3b48a2683bb0fb40ee477f821e4a62314c825252e20aa2bbc64522810b6633e85770c510b56087810d13790a1e24982d484931c0436240498092061c28d805587de00d4351824880930fbc02480350a6e1edc0248a3907de00d416c86a300aa423c3588a230bb21f6202ac3ef009200d435184ad05b227b429b851b0a9a1be451f82e900aa354c1b2923b105620bc3bf813d0f8a0a1a3dbc51b0aa21f6c8178a39251a12b419f85fd087628da16cc51b07de012401a853707da26fc16c8a13036e1fe216cc6a306320b6451f84c10cfa1b0c00c92b68efb19f4260404980924f3c28d83ef006a0fb4847852f06d64db4a78941103360fbc01a877d26ca46c23bec6f302523a5408789bc80931df41f780350a6e146c3db854f092601223dbc7db0fba40bc81c924d13d64b4c518477d87de00d43be8852899f1aac267477d87260fbc01a853721120be43db81b7205a09b494688390ee6426438486a30efa4b1c82b810f14611df65158a090efa277a3dbc53707de00d428d87b70a9e124c42286a305b228623dbc7db205e49343db81b7276627fa3dbc7df0e120e4c84482f90f6d214e28d83ed0fdf14dc3f7482981da041416b47b78d461eda40fc7110069203635182d88fb3043c74946b7a49a1ada3bec1c727411c46358859087db0e3c1f646b7a7662b7a324c6a329290fbe0be89a902fa192418f800b030e0fbc1ae8b710d6e185a1f7c18707de1e1481792b3144d1ade28c8b868c93001c0be8a34878f0d741e34007800e50640be826194aa1c4451383650d32293a0eec61715e107061b2869882fb07042a58007001607741ca817d033609820eec77d0d6e19241ae851b030e07723ccc35d03b91e0e1ae835b13d11df600581c10d6e124c00c87430093012442246b78382001c091800b2502146c3be85371cd21adc531477d814227aa0eec53707061d720e0c1dd133207040ee80070016529ca0c8260838307743be800b10260e3c29c851b0aa64ca44ce81c106ba20a44d1477d83ba001ca0c800b0a722674409877d1365114e325940285d353fc51f41dd8016001c0ee8183294e506417441dd82aa002c28d81dd0f0626fc29b89b70706114a3c1c00703ba1f7481c941900163e920eec7db2066002c28d853921e607741c789eb08a6288a0eec7db206614e487981dd2832001a0eec7dd2072002c0ee40858c9602123bdc35d159d079e0f3862a82ab14dc0aa45d7803e0c5434d4385830614e43cc41558a36154201bc3850bad001e0aa8007006e1f644d48537144e1d0c3b4ca55247e293a2ebc1c7292111e635284788577146c3e3878325c50556003803702aa1dec37991c7148e4f3c5ac908f0c1a19f407680af101a2a0c04f82f927b22a445478361053a0aec3b487ab0bad203684780af16b203b43798a470cfa471c30693cf0e86060c566809f05f24f6456f8add06c20a7415d87690f5618a4571477b82aa002c4f38a0f0ee318644ff90ff1411175e3148a9482ab00dc2eb942d02aa00dc2eb86f3000e060c523867d137a0c34360d4172565175e00585d704c309844d9415582aa26622ebc0370016175c2a591a701861dc452e804994ae28a402490fe8baf001c00581830a36175c57b80a109262c4a2ebc183071a14dc2eb92d3104a40bc93586eb0d4a2bca2ebc51b15b22b4424980a085d314dc4e689b709b239a2130c9a30bae2672058c38d2919001e003803704c202c45498ba5285a2b849818b8e816309840038037016250b45ed8c050c2d02c61c680b108ca1b02058cab901622c22130c00704c2147430b8b8e84c3001c1c6851d078a185c5eb40b1a6062f5a003c77b0162001c249851b05d209823bdc0b10c93124c00589f284c3185c5ef40b1800e002c0588649141d077613092d313d502c6003800b016106c61669088816315543ed902f24d614dc4f98e6914b902162f68668800f))) (q (q (ReplayFast.packedGroup 6 0x297213ac00b04e90ae615c8447097a146423d44bd88ca2fb223dc38b109d0ae622380610b9212f458a851916220ae423d44bd8b923a7c25e46a790921e1a25ec6a7097a14644e344bd801652bc3d484bc8d4f2bf428c838d0d4e172486f46a78c8a2bea318c05514f5182628e8519162d172674f94a68b8f147428c8c06897b0dfc39683a9063e29aa23cc83921324a6a223c9fd04df09bc03084790a3a3a7c4dc815b0a72281450484bd001600d44ff95110ebe111c87f44bd940a1dc44f3427f84fe365a23cca0f170209be03087eb137214e41378a9704161f6c81788570d4a2a42137c9b90a7209bc1e2c20b141109be4dc87db206617241e28519172506c628d815080c301840d8826f13fa4f7c500426f836209bc23c8055133d11e6a868a0f133e14742968e6f01da27fc23c8a08878b185c4ff426f8362018450041b183620f140308a13097a23744e9800b006a1ac4508826f0d46071c7a644bd878a06c40308a1325c200d41c9836b1436146435193b3106e20e43e19099268a041416b817b236203b4280886d26d6543451043c583620184509839306d6268402a90970a5a0ab63e98e6f22961ed48a4401b80360ab2172c4a3097906c60d8806105c90ec615884ca85cb4f7c5c08e9f17d614dc1c682e5001600d400c86a30b8d0b965c08e9f21da14dc5f5801905ca495401a854f0fb61f748179039249a1c5c5e341b180c20f140d883930de60ec22cdd50d00a90f164d283c5036114d633e8f40878b01541b993e90cfa28dc93588390e12288c13dc30d10e106c60d889a5036214dc51f8a39247e288a0d8c3670362001c1c98035135a26cc342908b0ee9001e1de800683630d9c1c98055204203542968e6f02ce0ef49e280ed006a143435883c50c8a09ec30481b0878b00d41c68a5d0cfe295a1dec52d1cde0ef40b343298a6a12542a74327860e0c9a171c6b10e823b7a138c3070d81097e28c875c822314cc194406180c227f403081111702267c138805506ba097c4f342718a6e0e0c4cf81870eba1464504411180c2283c1af8a090d3227fa030c27100c228641e2853524d6191441c883b107e42643a9878d14360b8c0888a17204227a21e2c9a1063e0154435875b13d21f54836867d0ee909c60308a2114320f144f49021142e09c450d43c580c2166c508439d8d322842193c6a9293d01860308b81064e002c01a853304be01544d489ab05c626b2193c275030e26742cd89a284eb09d428c82b284eb0dfc13a828d078a27ca159ca570eb627d213ac53721d60acc1ae899c84bf18c405f937b273a097a0a8cd97286e1f6a030c061001600d41ce8e9f02a20c9c0d78275051e1cdc4ef427586be09d21cec39d2a26061c81089ab135a09c44d4439d801600d429989b3030e015405f87f505660a3c319939d13c90186a5080611d3e43b40d782e524aa00d439b827505cf0a344fa42e5a7f645120d7ca5d14aa06bc531406186fe0b9428e8061030e429c4d6868529461a9a030c37f05ce0a34853806113e50b9e28e839d14ae26b4030c53500c10b96a50837f14ba26cc29a81870fea1d7213ac7370fce0c1c51541118a6e0dfc146822d0222030c92a8275059600d450882e505ce4d123e7c6ab249a1f3c9a2415181fe43b49a680bb016e140406d8179283a054243ad24d1455214e42982ca90d7061c4d0477788a21ddca2846438c7e190c3734347868e03aa433d5031bad0f8e02583e283eb378c7ff81f51e951f365e18fb08eff1dfc3e794728ebf12b43e6929a8e1b0d6c352944d210a4aea13cc70d0d8d09ce1c7822d0c8a03243af827304f120c637992d88eff14f43bf417581921cc40ba40f990761d4c41c8773070e0a2c07c4277851a060413b4037a07e00da2e1c361045a170a3dbc3ed21851e3e1b087b70595122e2a2848a8e1f2e5c580846517dd18d61c788668beb17d437540b1816220da19cc3390e1d0b1e1be8181058d064e1898192826718d4099404586f214bc96d80448eeb1a8c92f93b28b8719142e145638eca1e1c165421182b640bc3bc93330d3e084222ac38328f90a7e354830b022a4a6c3ba82ae83270c7459e41918322064c3bc40cf853e26c4067819513521e3c37b85470a5248cc2f0856d0ac602bc120848f133226b44d5922b133e150c21d914f08a91e3e3c789a88f6714f435190572136498a3c7c0350bc2065429e89ad133226ac4cf815b071e0ede21d8645076d1a4634383630e0915a632287b2876f147c35184ad24b21bba153c43b0a82056c1c7886a819f033c4d241f191524a32067c9b1053e26a443a86910a52454425381f1094e122436785290a920edc3c78401019e063434a81b5065e0a9c32f89ad0d9e1a147c88fad079615a20f8c37502ca03b44d685230d0a0cf4412882b205e1f140f884bf079613cc9228aa2876f26b41af833d10621e344ce89a3133e0c1c1db48759366062c348c9ad0a3e0e0c43b89b30d0a0cf4415882d0f8a1eac43a848f094e09041e581f1097603b427c869120fd21de3788b59148e03b433e8f410cf600d243ac5290e6e45a401a43a385220c741d1487382b62dfa437c22d051a21962a2886490674a34419943090db1a1482c44558a3e10ec248845490d7147c27f48678a3e0d52432c64501920442175c313059509ce175817481f30c2c0e382af01f2) (ReplayFast.packedGroup 6 0x2e0474f80490a6e136406641dd86ba0e8a066c0cd0a9d037e3ce924c81a3077415480df03120e448b78367000e503401a9419281608cc02a80d50a5a3f5c00a80d103aa39bc0bb9217059e05746ca863d13aa1dfc4ef41dd81be0124154818928321fba06fc36705520c941338e9f04c21b3c02482a903ba09bc06f84c50a6609d411584d90a9d09d623d8ad883bb1b3c2a681dc84c30c941b382a904c2099e897806084c301245c089cc84bb1a14124c8192715077e3428704809301740ef8049030a28fc11bca3913da0d9434c8a2283bf012402e818303be08ce4d981c1933a26b40e089a283bf0aa42a681dd01be09bc1c58e9f03be04542f28a5683bf27ac51881f1144d077619281df013d045608a87ce8093077402e8185030614e40ad816b0b922d645c0908f01da2ab41f78aaf015e01241c784ff175620cc41e844508920aea0eecb81055250640c4405d8552017403080df0a6608dc0ee860904ba15420eec2a900ba09bc06f81dd00424e3c154802100ba09bc1c58dd9020a091a0eec2330a3207745154233871614cc6ec8551049204543f28233144509763ed902f276609ba124c38b1bb204544f5422b8fb61f74817903904564b4c578924d161908ae57b924d1631033642487dc80bb08dc02e916f100101760108b81019a017411580ff81fe14e44df422ba5ca0082066c22b0a7252843fa80cd063a27943a589de84570e6402e94bb15de0e64115423797020082066c53907025284066422b8d4e0ea20efd40b0df10576035940882ab531c2fd41079da20ebc28740ff8b8e28fa070d24d0a5501761ca80212492207a01cc6df0cbe1b8a010c02107a21f52010c02100aa09841f78039020e14dc1c1805d07de03fc28d855126561f6c351902f0f6101761f78631057a054201cc02107de0aa40aa826704c20154a0c81df05d214dc0ad85510fba0e3c81c90df2656376496785c50dc221841b280390daa126430885970cda1bf437388070c8e12142fe80e1098e498c25940218042017413082e90a72077c30b815c83bf147428c8ac082bb2aac553874f1509017602e881e820f09845398ab1071e057202ec02104c20dcc9f4867d020e077c1c182a902aa1a340998087046e0174221822b0a3209c4553422b87ee376430e932a83bf09c45384107aa1a2692010c107260600840ef8519063e4c0c1c7853916e60d7495c906f04ba169c5ee41df8a724c0c1c7875d06ba27aa010c0211445041e08380210a3a14dc2a887dd20720984a898ad306ca498c57e410784c200841b881070a32182457e93e90cfa09c457a41078a6e008413085510fbe1c240838b030f322b6a083c37127d219f421f402183be08ac15481550a3a00841c889eb0a3a14e42a887db205e4ccc34f87dd207200841b2938b00721a0c30881068457077c28e826129cd041e817903302b60e3c15b940f207a4ccc11581070b8a1264124877883bf09d4a8681de84eb543413089cc81ff01541f780ff04e904ce2b785710265110e2969165031910fe13d89bc85cb10347ee42078406081c75f40858946021402f82e50ccd098613083d1898a1c4215cce8709923f520eac64b03a90a1e2f885f7004d09ce35784e084c30aa40aa803507de05fe1ca86db1fae02d421f817e8313037c030818902a9093e3e789a2831309840c4824e84c31d84a53425194e629e439b8a7c849f131409590f9134626cc35489ad1d261a14359876d1d21062626286b10256060c4de86a30fb105560aa80df00c203d64cc818920661f6c16d80f483bb4d4c08a90330fb6365c27681dc83134d4c4d1415581be111c03093e702aa271a0bed02f0d6d0576557851902a1055628c864881ff4e4c55240f5a7262a9a06fc035049e111c13080df01ea0ae4221817d01fe43b40578367088605f4192800b0f760e2c0ad8a5d02aa27ca07ac061001626dc2238061088605f415c838d21da02bc07f83250262146c1b38399045a2734969861904a220ac41689c7031213f427d815d0f8a1eac342873508b24d1c39083d101e903e695986a501f10556116825081bf093c130800b088e01840aa851b050e27cc223851b00c20554143827301bd094612892d281bf037c410425186ca1864128415580160ae40aa87dd20723e9215cc443106205f2139c443170205f2130c2731d3e2e0413042738b7e0fbc12784470016543415c8183133a26cc1b289ab04e6268a15cc44707de543400582b91042111c1c592cf019227cc06fc87b06ca037a2dfc0610c2a16fa01bc38d006e034a30ace9f138516fe12783ef2a1a111c030800b139a271423dd26b106e40e44db93eb138d0ba65358a7d0e7629e2128c825105a1de43a8829b270e0942024c0491561093e127803484eb015455e424f849e0ba422382750faa16fc0c2847a85d309d430a8a3500160dc41f780ff02c22e0405789ed05d218644178019057518561f78b81147d171e4f6874f1471093e13a844700c2171c2df8b0f07de270c005837101fe05840578f31138e093c4db45c7939a16fe5c083ee84eb09d401a40df845a0e2c29c815b0aa2376430b932b21be00e43ed86a10d3e190430a87790d8a037c380427382b649ac41b883b107a1d4c3988272857311942e3427580c2172415c84471d3e09d225ec0c914b911ee3fa85390b7e52840648a570e96)) (q (ReplayFast.packedGroup 6 0x437ca07930d26561a8402c869f146e18fc06281a1079e3c32077c689096203bc9a34211818e049451a4019824a006451f80c7146a1c4c51b4019818e04940cd908f0a5e0de49b680a700622d640768a350092084400c925b0a6e28e407680af034a0904364851b0a9e1f6c3ee902f0f5e1d943d387c3137e284c434868925da12fc4eb84f9095612bc04985f908ae145451b843509b60d0c3099236842328e451a851b006a084450987450f86099a130c689062e17a413c92ec847f1a241808776842314cc29c8afe837308b414581b882e7105410087fa824b08fc0b98185024a09841088381030a1efa130c125041d08fe09280c713e108463dc89f2841f01244f44173824a00c44db4125841e05cc28d8049024a0614108878b0f8e1ee450c4211830a0d74a118a10841f00c402489bb041e0afc4e6420f806201244dd81730a362d6484780ed015e271429b82b71379073e31192d2835b14dc42541a58a36125c1e581910fba153c27a84f30df506463d387c3084505ce0b980c7299e01240928a1682e7031c01889c2822f0eec08b412586ba0e040c28124822f0df4a8540d38f22271a063c0c7039e14dc06987db205e4acc51140d3841628e2063c0c7039e00c44db89f50a720e0410580490f7e27a2063c20f06ba073c0248261098a031c069858b14ad034e3f2878d17ee4ae2063c1310092031c06981170f09034e29c80490416034a08bc1ad0aa9031e1ae87db0fbe1f942be878d018e034ea238a1a818f14e41c0903302e640bc069848529ea056c1ae8191018a031c1d392b9203a14643de84b1095e045c391866b0c860f4c0d2944704221aec35e823f0b45098601a92af0fb60b6c13742358c360b6a107c1cf0062012429b89bb288e1e2c3e3820b138d073e01881cf13da06144db41cf84c200c40248537046a284c51b81cf147e0acc15a8a39017214749f682bb0482128c2fc82bd01da03dc019820f047600d41e483f3085d0af615d824101260af401a811f02a50af68bf88250ede114451142bb892a0d4a15aca3f0a3a284c4118811147203b441787c7003a439c1078241091e0f2404985f908710ace13081cf009200c49f6854d295a06ec51c8a3f14261a2c0cf86951e39073e1308049046a284c1b08a37006215343178b59211e01141bc8a3907561c5407680f70a321a2492e823b071e3d0401a82b325da52b40e780d91402193411680c90c8a21947248e1a839f02240e7821f14460be482d42b38ec61dac81787c726660ca434e9395048108d6130823484e30d14a1a4261830a00c402489bb030a271c3448271137908d601889be841f1a2c8bf9101098506e614e82fd05dd06b6819902f0d2505a6187871c824b14e431341079452125451240db824a4eca058c2fd227d00c601880db01620184070c5eb14c502c601880db020e066c5ac80ed24aa00d4030908f015e1ac44fa8a09145602c407086ab0de635ca070c9f501c22822083c10701b601840188a571412298c9358125841e20da083c0db00c200c44fa8a57141249ac41f878d2a1a0bac51c40e194720acc51540db80620464024803713ea295c527871314c500de08c83950d922d64297837901ee4db411a8359243606e2018c03701c201840838031006a4b841304031895a018429b80db108a1e441b187b3006220a40924107806e066c92a803516b203b407080610a320aec136924d035a034a070c037052600d40708537020e1a8c3c8812506d605a442290870ca505a629b83530e0e2972083c04913d2286450b8713144103861498035095a00dc29b851916b24a0492d8169057a1f043e18105029240bc3e487dd099a153c1f4848f0862038201bc10702324b8401b806104c301242a686950df21632083c0370232018429685370a32012401a84ad0d121e440838e6f01da00c47a0838d141d041e40893ef1401036e29b851906a6283c1ec8a5c806f04649f6804916b2423c02280f7017208ec06d8261006a152c970925500da018c0378107140227b451b8a230c8a00dc4eb82230bde09ca083c261006a2d6407b908f04764954037854b27da02e406d80ed06f2046403085370a32012415a854f091e18bc9f4942f272a411c08342b58a321f6c3ee902f0f8653d434e84e909560ad2130c2d116b203b408c80610a32543413042bb857620da130c26114010b4608c8061059314dc3c84119a7da0af408c83f101b50af61ca817702f603dc1688509068d05a61ca8b590a5e4a04847837901da03dc9b684bf046a19f452381690c550aee3e18744856f124c2a787dd0eca1e9c16c86cc856708b4146835b05f6158c16586cd0f0e19f43a6939b0c5509d61598a3884df1b6450d42678fba00642a74261871a0d52058ca2b016221d2119d26924d505fe18082c882671a2418087748093017402485190a3608cc0bf8133049f26b40c189c682ff015455d41338466017402485190a3a145c1b881650456298c22182a9031203ec7eb817700e205fc9d6916f02664dfc6ca89de84674e3c02440d1864a44ba024c0d10092017411583ef006a015440989ad0e7226aa115c2a90312529c065844302fe3f5c2988015006a05dc082822b134a288c9f88a388457061c12789ac83530d743f340cd8352182a024cb8101a20aa40248061072a492401a86b10a9a1be480a404981a2) (ReplayFast.packedGroup 6 0x2d640768a2308c649344d2883704221f0c51c94cf0e8903e61c6801d16b203b42978a39294e03d628c801900160ddc29a803480bb118c5184021824e09ca00ec0f5070614dc00e802100aa078c02e80f90f06097c50d40f580ba008407c8a13024a1a5450d847714410176010805d01ea14dc1c181b081eb017401087f10f161f1c2aa848f00aa14dc3c4870906220d6c837863d0c5e1e840f3866480bb09e402e8021024a03e40a889cd000e1d9c52e803505f2447407a4151804201740928a63070a28c202ec27900b903d635186c3102a207481787c90f8e1f5c6cb855508fa074202ec05d179a2fc430b405d804201541bc8031a7d219f42c48a22804301740188021051626cc15a8537171a1474a898035104a20bc4d28007206640bc3e38999261a40f42a98481135500c602e801d00320adc3cf815100624b9407a89ba8063007400c879f056e14cc3fa855100621f6a0a8c05d003a00643cf82b7056603d61c787f502a1017607a801d0516006415b805d003a006415b879f052e00c43ed94cf266d00c6819902f006103d607a81ad056e00d4a8683ee835b14dc0d689ad1356146416d84ad0d4605443ed8707067e1f241d841ad803a006402ec79f00b903d607a82b7134a26b41ad83130a3206b207ac2a9052a0bf416d87db205e40cc00e80190f3e00c202ec05d042203d202ed4cf1b2e1f6c817805d00322eac4cc405d803a0e4411786e48063187c175401d8062072429b8031003a0174030820b0fe21e2c3e383c48417007450040318062131400e82e28063007415b899e803b007401881c983920172018c01d00ba018429b80310faa08d41058274846b1f6c3f2902f0f1a49ac3f88a36839304c402a8061055209320d8c7f50c4900c6154825705f9007601881b100ba0184003801c836300c402e8061055a08d40d88211135906c6018805d00c20ab411a86cf05a2295c2da8a4e8063017413f8031006a001e9708006806309fc01882112a1a26ca018c05d04fe0e340e48031036107269e781c884ff017413f82ad8faa0ab213fc05d00c20ab413f8211052b1b644d2427f84fe0a52156c031133a26943ad89aa852b28fc52a85b514b909fe02e8061055214bc1bb867d052a2d62126c3930a5a0dac156909680bb017412689b884f3147429b82f0849b017415d80e1133226ec12687d5136e2714935875b106e26fc81c81250db9093602e838d049a273428e827921bd093602e82bb133203844dd838d04fe04944db8f3104990aee02e838d003209fe3ea81510a3640844e141c9980a05420d8c055036226a202ec05d04fe084407082bb088e28244cf81c9141d0aee23287fc84ff1fd415e827f00690176177950d00ba18bc315867d061e00641c78539057611942238a09133e28041ad825e85770bbc317862b2a1a017433e830f0032295c1c785390a32082c96787db0fca40cc3c682bb24560efc50c430f8faa4dec14ac0ed052a0bf650d86d914710bbe15e8035071e533c0a8424d845a0e349d9831902a220dc3ba84f104990baea4b89be85d306144dd405da042017216cc53306a50a5628c82db095a0a52168ca3f046a28e215ec3ef0016006215dc847137d08ae1158034856f1f5400c42b5934212344d942b3891a2732158c05f094611ca145c021134109e632289c484df29342f28a2684cf12f4507412980ca04a20b1d167246a058a130c41d075d009608f92fd004906e61b081b884af14cc10585190d124714a31425381c20184537422b8a661e52058c29d016108468108018841f08ac01040df8d56037a0edc5bb1ca1075e18c86c6839f0c4c3c741a58a4221b20d0c53d0905062629092a882ff150c12b41258262166a003c36b000d041e40980ce81ff0dac1de40f982620082070c2a9031101560988054818b177c40140038696000a00ec48d0069006600c89f50032083c344858913d5006600c801d0092286c070805996b2423c3799461283203b405791c713be282430682531455007600c801d00b203e40248695006203141b080ff0d1645fc412882f205e1f1c083853921ce1a64999903d0d3a4e5451487130902289c84b91351c85041e34c89bc81ff012407c80c5223a162451840c594420d941ce405981f200d429980490a3200c407f810706a604940ad80c500b104960bf89bc820f0d944dd911d0e0903fe4e68a21047e28c207cc01900620124379950d211e51840ed819b2822075c37991c70c1a423c0578b5901da076ca30851901e61bcc0ed946101fe284407c861681ff1bcc523867d03b603fc7c08f4f04d2391a07fc58913fd03e64e9844701f22842079c9bb136a26e412989bc803b006428c80310092007412089c1142a14e41b086890aa21d2c3ee8a4b0eca2d6407692ed28c2276200ec031009203cc00e80ff223a041a089c7090d8d041e29c87d10b12041a07fc519144244749c5882f0f8e0ca450c40f3803201245ac908f01da02bc0d294612a1a285c13089da803b26ec4e6801d138903be4e681151461031e26e94f6818b12b496988251cca073a02cc15b095a14cc344838f17561a8c7a08837107220f407987c321321f1c25d8ba10996439c08982b10935006609289ed024a006401880ff0422049406394d5003200c4024804524b614dc4df8a13147215443ee87c301de21a43ed9033071e)))) (q (q (q (ReplayFast.packedGroup 6 0x2e7400c8a211376284c93b89e910de286207ac0f50679041e0728b9d0032288429483752042059450b911d143603b429186d501eb44040d240efa77e1b52072c01901de03d403080e481eb0e4c815803281cb001c00c80e481df001c5308007139628bc23c92a480c3034c030800a81cb00cc5c08a6881a7001c5304061800e0c9c5174033800e287a00cc033141200cc00c80e500c20b9c07a4019898a006403080d3032a039436782a90d621a8c0198695009e2f245bb8bed1ada170a019c01901a6018401980ee81f3434c0bd80f3868a4daa077c5290a9241fc3cd816481cb006403080d3032a1b3c154902101ca03bc07940f586c647e2079ca4f1456148c17d928881df1a8c189949e81cb13143588695009e1a8c80840d3800e2834030800701a64eca06dd17f14c1034e41b860514c102c62948549211e4a0437892770782291c96891c680fb19c403e4061800e00640308a0d032a28243ff8a0080c30064058854901a60b7c29e806081a700640588195144604cc51c40b1800e29a429e80b100ab015451e40b1800e0e3429e8a6116b203b452d86450d461a2437788370f86416428f950d14a5006606d8019014314f4069401981b6271c00c80e5014202c206dc01901b6282452b85e5145503964df801901c328e406dc5210d2102c6154801906c6001c3678bc30162272a05ec00717c102c6003872914c10286927803381da00ca02ec007211a45fc2918c028063001c4e58a61047e28ba00cc05d003226e429f803080bb017400c89cd0a7e01863c88a6280bb0174294801905521bc493b908f148e471c0f785ad0d2e19c429883cd0f220b9a02ec0070032272c29f805480b305a44f14055800e1e4453040318f22282200cc0190062283c00c80310092015457b8b130c8a02c45ea8aca80ab28c42f28a5c8093001c5344031aa1a00c44dc853d02b628145038a0913fe10ec28f875e80632d64379908f238e51849e7860d01da02bc154803101e626da018c15b06d61bcc26286b116b2291c07286c9211e471c11c835906f64f3ca30950d0a7a09bc01880590d460edc76f8a2903722772018c9f30bca27aa00cc01900161eb451f4019947e2d640768018803b488ca7e4019947226fc31a8a34801728f4003c019003a001c0c38185073226640188035057a083c4d189a105f6002c4cf8123017a4a0441189b301da06244d6400b803a001c0c38019073200c401a82bd041e26844d182fb0016214c4ce4031803200740038187006201544d04031803200740038187030a266401881b70091015600e8007030e00644d682c9000d00c6003801d0032061c0c28253133e00c406d89b28063006400e8007030e267c0c28253079a0c4c853877d0ee9006602a801d000e00640058035030a1e7c4e380310e6e2732018c01900aa1e7c018405580ba01540308019204202845038a090b0a2812050c0192042017428e800b006a14cc0508a570b3a293a050c05500320174030800b006a4fbc8bf405d800e006400580350c3e00640059021299e00d42998837107a1f0c3e3854f108a206c5ac93f50981015600e800705fe0062018c01d000e061400c89c7001600d42998b810f220ba2003c05d0062007407080ef06d644bc17c80a100aa060c810804901ea26ec4f4800706ca00d4351923b143503d605080f5000e03e207ac01d03060afa050c0a120420702050c51d0222049c08380f5036e028454c4127934201241b58391045e096c31693690ea9044615e81110a3a041c3ca411580e20a6207ac049134103be01880ef00aa408411b40ef80ba2692070c05d006203bc07a80e1000e018407cc80d0069038600e80f5030603844dd89b9138a49ac41b903922fe093a07ac51d01ea267c11989aa81eb03844d040ef81de018401881b3144503be02e94a70039017607780310032002c01a87972042017407c806101ea03b4019881b0a3a0064005822a81eb17fc8d0405d81de00c407a801925ca40840058035024e05440be8019001600d4299851d00ba26ec08a8a1080bb12b48bf805d104a0cfca1b41278032002c01a8369225e0be497290210a6614742a787db0fba1f7c81790390e1221d48bf95110cf24b1a07ac0192042002c01a80f502a2049c0bec9c3022a289a0a8c0192042206a093c0f501de006401886cf001600d4299851d095a049c2238151106e1f0c81c817d0cfa44741928bfd205505f625d844b0da1054600c800b276600d2093c4ad22fe0174412815b02f903d600c8031001600d4299851d0a9e1f6c817887505b24ecc22340ef80620064077879f1472002c01a89bf022a288a077c0192042002c01a85330a3a28d4500859d146d01768bf868b0c5100c601880f501de001c01a812701f226cc02a902100920174510412781de283c03082a9024e26cc1268054824f08440d740ef803a27340c189b30032002c53180ef006903d651f803180624f3ca8694190de6012400c804500aa0af4523899f1342267401a867d071a0d8411687751e42354c9d982ab0f0100c65ac80ed06f24a0429b803101ea048c01a80f9134a015481093e9041e27b433e8a130d460c641b0812585ea205440b902f0eca4b2c37540f98f3e006207ac01d16b203b429789bf1472529c1c780f480630de450080f900c2049401a80310579049650080f900c2) (ReplayFast.packedGroup 6 0x60c0cf403183fe196c31581830309009601b8025000e179c50f80db00b62984089882a804b00dc0308019006a14bc1bc8b59211e07fc9408025234a00c452391c724ba160401f87a10cba5044862812702961392018c0370062196c3154031800e006401a803703fe1a5c25a866f1d4219f45ac80ed00c22ebc0488192804b00dc0ff908f06f214bc00c8035004a291c8e3925d0b021a5c9b3803f096a4e5475091350c9e17e485a800705060a845064025800e006401a908f015e2d6407b9281006e07fc03083790d92196c32a85f90bda0eac3158121004e19f425a866f0ce64e547509135004a014c052835906f642d41418031295a041c51e4037800e00dc34a8bc30072404a022c521049100e637c803796b200dc0a7814b00b20cec84780f706f214bc00c8035008a4fa411d925d0072152c92a806f04e501165ac8037029e016419d806106f214bc00c80350336495401cc00b07060be40228189007219f406840458482067201bc00716b203dc0308045211e0de400c8035011200dc92a80ef175e066c9f4823b285e018c05e408980b2423c0578b5925020184022837901260524044812101324e340be9411070605a49f44089a11e2d6407b80930112018411d819b029201640228019006a044485f822081a3001c4e584df01a10446003804506f214bc272942f0072044412081cb1395024e0038059067601840228019006a055c08d8baf0452024c25481508127001c1208d8116b5016600c803516b203dc0768061211e0de42978059029e06b41f9823b0336496c92a8439007219f400582f90123001c0998a1f13f2272c517815b0a8a045c11e870c80b3423c5ac80f7250201840228019006a02440519255035e0524049812100b205f20b4c1210cfa05a4a568107800e27e4083878703b905a6099816882fb001c580817d179d06be847928116b203dc04880a70a5e1b240ab8793035b10dc1dc843480b3001c50f805913f1067e52383790a5e018400c803524ba160401f87a109ca5044861419d800e2ef458387a517a5064e0038b010b9a2f2a0b4c3a50f0e041e00389f902d20a444f14031820e00c20c4c86703123fac2098fc28313105ca714187800e1a543e64185a4ba1a5c33783fd09c9060e2f68425235e13920bec00716f252045db4107800e041c52d411184420714003811082d3001c3b2874d143e27e412589e2817b08a477a8da71ec23da410080bc82a3219c7d184151f1d04ce0038b6a824f036c0038f931f4237042098a488243001c0c98bb7062e2d3a088ca1f147a28bc26f85dc820f001c57287831396283406d930681df001c51e89f9051a2832070c0071491036e0038bae80c3005400c803500c2151c29486f70ac103160628b670d0e2cea062c6850d122cfa030c015003200d49708061000e0312068c545171503165e18007143e272c51785450b7902f6003947e8163196c33b4061a79e005202ec007143e29a4517818914c1016e0038a1f01b629a200ac375003200d402e85470a52016c81087970ac2048400a822f0f3e0184037806309ca09cca17856f0ba603149e894f704821bc4050c2191db9018600a805d003200d42a385290ac2016c09091690cb20754141807504e5005600c803500ba016c1ba90210a5205942a3856100c215b48b486610b9e03b400a806f00c651d4a7b82f9142a2914525818914490056030837500ba006401a85470a52158488e805b204205942b691690cc2173c000865f0d2a048400a90b724aa0e5c02780a1029e0cb42718255046216e4111851503a62142050c15701121fb40508313063a274a050cf671cfe433c719404f81b21a545008a39146a26fc5198a37009e032438f4061a4ee0176003806100ba287c5348a5b03c6294c291908d104a40bc9238a2e80c3001c005805d0f3e287c4e5831314b6150c260867d0d7206743868a2e80bb001c0309021143e2834534805d104a40bc9358a5a80c3001c5ac80ed143e283451e8a610d12296c93588370eca1b3451740558a82113a018c0070e1d006601883710032034402a8031173a01840244055970200c600c80310bc202f40508055024e2882050c0310f5a015405080bd01620e0c5108a1703e227a2058c03100aa2d6437880ed040a02c205ec055142502c650b8a1514360e0c1e5851f1065028600c8031032e01540508a191376285c50d853b070621ca050cae717622ecc1538bb480ab015400c85e10061015602a8313017a0284343853d07062e7a050c53d0f22006405080b114c502f629f80550626156405e405580aa0d8c34380e10032288c4df80ef0232148c51a405580aa00c205ec7911455015600c8a23147e0c041098559137d00c60038a1f000e0064262805506d64be4a0c912f17861a5435880bd05f2041c0888031181204cc0cf8f24806300643cf8030820f001c26280bd020e2f8a088c00706c62d240888b648267001c1b18b7517120446345852101dd041e29e927081cb1a8c1c78b8a81631e7c01b407d8a5e291c8e3925d03de01f202ac0070a7a015200cc01901ca2e744fe80b101ca06545ce8019137628442f28a188163041c00c80e502222e740588a20820f1b3c099835f01ca2e7400c8a11020e0c1c4f4828d08a904ce0728b9d0032284a088c11101ca2e7400c8a13024f1cdc50d411181ca)) (q (ReplayFast.packedGroup 6 0x34e252800a8143277c4f2873713ad023e87d8321063a0c2c5504089906a210203dc07b0001016e21b811500010166219810300010126a7b800080670f2c000400b8016034c019804900b602849228837207248fc9f58059011e0222005c05b00660124050800b248a20dc81c833d01a500ce367803281a314f45cf40a78a7e0392048c3190d4614f409240558712051a00ec47f1d99000600080a701c20044120801d01a100060008055014e00444e080f706d603845128091002214a406c86f70232044c70941198dee290c21d85e50c8a05fc96b803481ef03841b580911405032e702811d1cbd029e0008a3280ab09040088a32800305a4053805520c60e0c0a580e117fe27bc52185410eb61bac07b8a03106e40e49698a41000227042a4811901962a72000c055014e418c0708001142a2e740a689a6800305a40a58399055200040ad4169814e292a0abc32b1b090156053814b149601540ab815b934e163c522415780aa0aa4030405581c228545ce80a714960d7c4d38055138205362a282c7144901560538a4b06be052c0708197144a280c18280551485029e0ab80a70299055e3d680e0814f052c0708a2501a21a9476f87ad24ee4a0484785490a4e1b240cd80c121a6029c26b41518d4600d20a6c9c1144a052c0708399260600fc003414b81c2052c0c582408297289435283071496527c5224147861a1a9413d8b8b102e13ac9ed4143820e001a099c03913ad047e18a8a128237142c2b040a9820a02a200acb9d0029008e1c1802281df1a5434d40d18d6249fc76f408f841a018400c90ed006a02dc08f824680bb1bc410d40538a5241fc0b293b700c64552019c05300ba0164418803280bb014c08d805880a701740298049011e002c050837d060a14bc02d80ef01a22e2c95d867d107e0ddc3c68595011103be00580ef0cfa02841be830501a22e2c02dc54100b503be1bc852f148e18ac1bb93e90ca251a4077405380ba04cc37980528267017409980538022014a099c05d06da202c047405d826601740248759006504ce099805d814204c402e930282671bcc024411787da0ff208ad4b9022a045c6e8412da182430a093c5d50af1048641a8a55146a527c527411d8a5215fc9b6402386ba008c1d2411b9702000208bc40b1bc1045620b82e482272e645f980c916090446281911e82130c7c5648b2b08ca2d32081c1030e5e12e446141078b76076c6c481351cc5040e3978103082610146e941039b9210347db40ff8a0a43d207ec10b015103de1c1876881e712dc08140e981e21a24188818107020d6c2a294471746050c3c387890b26051c35081090eca1c2401782c103ae16840b940db8a4e098a05ac04723c102a618686a507121a1413d923b06722052049c4ad27d6426c26540918dee494a02ec00b03020162019c091009200cca0c8092806700cc02e80890022023c1d980a080bb00cc0508011011e018402e80588123034c290803301420044a10808e80bb03441ab4011832a004497080ff0e86001c02e80910092034c044852301420344186825c80bb01741b583930022152c0bd87e902ce141c0b093c523521d9c054833080bb0dac1c980110a9605ec3f4816101da1d0c0ca902d0ece0be402e40a9823a02a41664011832a00d400c8059002200d40ca80a10126016c32280f680230e4c1b580e920f208bc06d80bb016e00440bb81a3016a0452074c39306d61d9c07480db82ce036c28093c481d300d400c819501d2010c07980fb02ee04b40ae863d00b2028407bc77f01a503ce01a8019032a01640508463006503a601a80191cde0b5c29685d881b705840b3918f08e900461c9836b01b6469c0bd80e900220d642838e6e81b70e4c1b585010a1a1cfc73740578856015a063c413018d033e5ce8007800e033a068c00709bd031e003849e817b001c24e40a1800e28ba049c007141902460038a52811f001c4e54089800e27e202dc00714b5016600389b080a7001c58d404f803200d201fc52920a2000201cd4a50612288a01bc5292699009600c803524aa03cc924400180c2006401a80250a8e14a4000925524920d1433a936a8003009401f8019006a151c33a8489006e1a5429491690ac2196432f86610002018488e8039009e05340a7832d20fe0594047914504e23b747bf94af1d2205b4721404f8fda3dfc1d08fa6807328cc51f89ed146a28e41e586191fa1000601b8019006a009401f86950a8e14a42b0800122d2018433a86610cb24dac24480d9068a0d2414090bf29ee0904050403180622bac3428aec80631a1c31c4001803200d40128001003b151c33a4001800200942948019006a45a42a386610ac1000601b8025003200d42a385290ac245a401f8695091219640008031029641fc0b28271003900c63f68039018e0902000c0250a52006401a91690a8e158432c803f091200dc0009231068a0d24142801d8d2a013c88e80311bca400c20a8fc88003009400c803502a603f40ab852922d2151c01f800100c250440af90e30182145405284b5065a007422990c3099d00fe0128019006a14a42b6403983d619f43f082f7200900de00c80350cf60092018c241138228543d28a24804b00dc0128031007e001c5d78039030d00fe01b802500621be201cc21d065900c600c803516b2423c0a48031148e) (ReplayFast.packedGroup 6 0x9b42a086ed10721dcc03189bd146227fc34280b280c748fc35289cd141e279408582ae8073002c5ce8007249e03b400889c514ae151401c8a5d010619f402a8a28807348fc514402380162e74003801100721bdc04f93d90046271452b8a5d01fa28a2011c00b0dee027c9ec8b9d000e15043228022807318f4005924f01f604049198529018e0a22011ca0f141248fc4ff400180162e740038023030228e44eb81af146a002c1b89231015e00dc0768b9d000e14a401c8a3f22c206bc2479163000100e651c800b173a001c4eb8321146a008c342806303a614a48b480390069018e0058037173a001c04e8eed00f600cc6da82d31b9900e634280a68047002c01b80ed173a001c2948005136a271c4df802322d200d401c80f5139900e618d838301a2009633e86f101b5008e0058b9d000e00144da89c3138e123c1b89231015e00dc07681d3000301ec00040058016001425280e1000b0044002800b002a14a401240058016008c01b80fb06e248c4003801100c6039401c8079032e068c05b800521a6030c97880711d5a360c09c80ca80e302ec6c28ea71cc207b44ea807f05da218c7604005832e018c008800500e2020405d8e071d4e09a44e881ed1b0902eea528132810300440478eac80f300e4011803702020dc4918801100f23ac201cc0e500c6008c01b810106e248c40038011007201e409b406b949a29541798a048047008c035800700220cd409e8eac8047037c035800700220204005852901f2276c4eb89d30622008c4ea807906ea0594076927710be279203ccb21228a1002011c01100d6037c040800b00f202ec940802281f302bc00881f9040603e405d81f081f3080c0fc832b040e509474e408180d6001c008800b00c6175c0ab4023800e020403d89cf13ca276c4eb89d30622008a06fd08f00d6001c0088695066a04c442140a183fe0812035c011000e01ac01c80df00162c8413e8529018e0e540318213010204b419584890141037e1d0811f13ad028634a911d030d02062948163000e0cd42b686950262447401a8f091b7a07e4050406b8072002c07c817100d6037c294936b02be018c0038011066a02020b8c039001614a48aa816502ab51649b6413d802204c207cc5290a9203e206fc00b20fe038c06f813d0283069c005413d801641fc91883450692152429482250fc64344330800b00c604f40968048827b002c03180110942001c19581379ebe05046d640dfa2a2002a031c06300ca0ed49de907e80c71524869817b00c60d149e040818102050409e8d7a8103369c09d8e528073002c06f801120420054003803901020ccc7af40df810240840088015000e27544eb8305032e27444ee82f324ee2792040c011010227544eb839f074249dc4f286a52476277a040c011032e0204511828f13fd02060089021002a001c01c8197010200d408780df038e0862040c3750022408400a8007007242dc2a4852902ca05e405b80bb032e020486992f102e2055409b83331b3e1a942e98dbe82e300e450081370cc505561ba8011204200540038039032e076485b80b7017614a40b28171069e0d342a48179051e27fc09b82110666367c0cc8155016108669f98a08842314a4008856d06661ac40a88dbe826f14a409b807b03da15b406f803482f30d441da817880b34d9c02c41879f2e36f40c38f90841f061c7f3420d9f76375c0c38fd4840b08147df420b8ab6183a102cfd9030e376a0ffc1ff0306062c6e541ff9f7206546ea41f1866a37ba0f7c48108fa382a0f5c3cd0ef61f9a0f3d1210051077e7ff8fdf0322378a0eecde3033b3f140ce8ffe83b7378c7e281871fbd075e0ca8fc483ab061c6e0414b8296002a0e9c4a7001507460898dd083970ae47f941c99c8a37ec2648e38838b108432b8282838338d471c81851c7d048e80281851f95047686c811c81af028c89a812301ad048635281208373494403a41b79cf63e542648fa880bb129c02e41b38a42077a0bec075138d00060be8000836314a400c927d006906be0058547006a00644d28a390016151c01a86a30a9226fc298810d0486415a0a6c5610cb2157a000c033000205343d1414f833e053c0d6d24f0015069676581851d89046e282811a833f00fc0054001883200020cec4150001066e2488000832b104c0004193882200020c8c40f0001062e20680008313102c0004187881200020c2c4070001060e202800082ff105c000417d8bd200020a9c1531fb900e60f08038818f08bc42e402f805e031a098c1310bad015e2d4805681b7036c00541778a5241fc01e904a82e741d4a84811482d316a41f1415b84ce27320acd021000d054e74584c920090516250800a814b04c401a814b021a1aac00884c502561ac464f8387249e03b4294836b2466493474c8839107a1bd4393877321321c2439892b101860c342ba84d10eae051406f8e8105360fa403c81c5075a0d6403b911d014a06320a6c51f0321052e4d18007002214a44cc85e10da6267c4d585e5006901d633f81a50d0a148419b87c51c01013600585b7009a01d485f841b0bc642c42b39168828f149400541438bc601d42a390b0824b1ad4171411d82b21c0c003411982a6050a08ac18908720002089c3eb000103de07b83fa8207152400540f7a3de4f5485840e580220cca070c525226d))) (q (q (ReplayFast.packedGroup 6 0x3fb49028f19040218ec85f8f4b23d637dc06784c51a92051c22d851509a613548048e8d05da003c3a387490e4a45d406e80291cb6390402581ab05c1053e1fd83f90ade0f920a6c5e70339048e0918fe4822302c408841499b5237541228d92812302447b941438096037a005c00b017904e64dc8a01141e28241c083d4826704f409980070272005209dd0db07be00b41f0856f263e016a09cc0990272027410e813b02860c7c51c414380663eea09ec19b002904ce061803e825f044c7ea411f828e042e238846f0cb6142c05b4099841a02646e381831ba10266106818b032a3ed2045c08b0266067a045c08b0132047a066c027010e0332045c10b029e0194a3a80690116019c92a812f027a3f72097c5e7034a07047ca8e831e7e04bc0b681f3158d026604c803d0076037a04cc1d3013104be1818e82821704fc0a78f9500ae04fc0208fdd029a39640a4812f021610a48bb8142829b033c09f80571fba01040a780ed068203e442a81438d7e3f8a09fc04100d2107c04c413d89ca174c0678272824b0a0c067812482773e547cd81831f1d04e609c8fbb1f6a06247e1413982723f540c28fea8273060c0c98fdc8017082c0054137829a002a099cbd5001504be277800a825b050c005412182ee002a08dc11b0015047e347800a80a7014c0054111a58a002a087d1430015042e088800a81ff03fc0054037806e002a082c7ad001504062b6800a81fb122400540fb8cea002a07cc36f001503d62c3800a81e34cf400540e9a4ee002a072d2310015038e919800a81c3434c00540dfa0fe002a06dd0a90015033e2a3800a81971bc400540c38dee002a05ec561001502ee2af800a816f157400540b18a52002a055d1c3215e0a0a03bce851d1202f46ff40639db204ec6f1406180161444283850d0a2615840e9820a80bb26743fc89a48007002c030815900160184054832f016e065c001813f275e1ed485d40038016018c03080a9065e06d405b8375045e065c0588d9f00ba45b40558003025e26d498189d48007002c0cb8061025645b40f180b7101e42ec0718dfd01e6000c03b406380160184054832f016e089c2fc800b015202dc03081b5065e030c113821f032e01744078dfd240a0a0c32a806280ef002c03081970a5201dc141812b241a151c28a40b7801602ec0cb83750a52059ca028283018e032c0548061019e4d2410b80b6819f002c34086510ac9032e0058375017602a4030819706564f0403480b6818f01a48f740b7836a02da05dc00b017601842948547018600f407984e10c6e45a2061c00b06ea4a4205dc00b00c20dd40cb852907ae4ee2059c12b0d6202ca05bc03502561ac40db40b38d460b547404049886a0122057d0b7001502ae117928520e1017602e8db88153178400540a581523be405285c081531ba4101826a814b07940fe8d9a812336b40c58f6e8107088c856805a810348f4856936300b501d6087810d15ee01d457a406b80de02aa02ec59f1d7a04e473140558362002a01fc565001500968b4800a802b005450b8025004628d2012c015004a285a00aca4f00aa002c01f8007146a005407489c280ab00544e18055000e1c645134055949e289c00a89c300aa51e452a405580161bd40d84015802a004451a4015801615240128a17002a00d402a8a55144e0bec14e8081285202445024055804a285c02a800700ba289a02ac04f002b009450b83990016289c17d806b14aa0174003801500a901ae5138025142e002c0408213140900960058025019d0156149949900d500961cc80250242289a012c00b006e03b45278a27004a0152040c00b039e49dc4f8405d839a293a00cc00b0102020c04089ed063e006400589eb0d4a27d4a4f86f113f500664fa808113da00644fd94a10016020c931882b0e121a1413d89ea803302044f6800b007e267400c8035014a002c02e831f0016149c9628b4306f2291c92189f513e200cc9ec8f92814b27d452391c70b5a0204005803f133a149c00c80350a8e27a434b858101e219c4052845d13e2496c02e80330882516472b40a58436002a040c019006a02944fd80812149029600c803513ea02a44db89eb0a8a4a9483d80a48153002c970952713d602a44ce40a5801648fc8bf899d173a27a2040c9eb0d4a0e4c4db854506f602944f480810be9029600586d70045006600580a513da00644f489f5095a02cc05789eb07220e4c4f389b7053e273c19190d68167002c37a81b913f502be00c89e925e627ac0d0899c814b27ac1cc800b007e26749f989f4812304142264083807e267200cc08300322672041c3190102002c04189fb08da029c4db40838102002c1b1925101210206005867d0d0e020c4fd407f8016129403f80070dee020486b82f9015e05bc91985e1004602cc052854700fa1fca059ca29019227fa057c00b094a01fc00386f702d6178497a80d90a8e00d409588088103020400584a500fe14a41b5924f00460552040c00b094a49dc37b80230fed01fe00586f7036101e61c7807880e342fc0384079887615a2038d0c90091018e7cc81d51f2501865ce806080733f341078de88047002c2f080390a82008c0058b9d000e004403883890d4a018c37789c7141220f4085817480e328ac031c0230ec2004406c803900162e74003924f0dee027c17c82d30646) (ReplayFast.packedGroup 6 0x440058f7309023df2029ceaf1c0a1204759404d801600fc07d86650087030c008800b00aa45f400485cb133600644da89d704ee2742020d3e729661c2c564403d938e273439b89be80570b0c16780ea804f01540a5402585aa00d2010c011022600d200bc1f704063c540158d92801f52dc0f0909f00b5002600b80090042002c02d81e100aa00f401280910026196c2e8802d00224084902800e804b002c02d91930059005e01080090016016c2f6802d0b52009c230805f07ba00440a381e1004a00fc3568655002e010c6ca805b21b2540402080348087078404080a4807b00f406180f4807b00f406780c301e100f601080550012052c03d801103a200d2007c00f03c2017403d8019048a052478a802b88fa3662010c04d03c20154021802b0042027401e91cb006a506c09480110012014c02091cf0cca11ac090405383c20154021809d007a0024217404ba0422c82020c1cb039211fc3518fe4807b010c02b85ed0be600f2010c0cf03c201540218020805700ac02081e100aa02748f993e307b6021c141402b809600240f08055008600ac217404d83c20012025c1e100aa0272015c04300ae00aa021c145013900ae0218087009600ac141404b828e0d440854043828e16941d7847106a24ef403380398506195405b4033835e02ea004c03900120514019841d023d00ce01c800900960f6c01385e30065009e0a38027087a0ac2019c0090086078402a804b027e00cc19982088097002401c80db028a03fa024c0190522011651c8a3f0d0a1a8c022403983c2015401c80692779010e0a280df0186176c0428600807300e4019800901f204b4a5b403d828e00f201cc009083a17540a28147007200f601386210aad00e620e81450b4a0ebc07c403383c200e400480430066078478d86cb26f500e60f080090086051401e83f50072045201ec1e10012051401e8147004e16c406e403d828e00f2021c145028e175420e85ab004e00f621e855726221cf2019c1e1006601a401cc055290500ce0048145022a01346cf400983c242fc01980391e0e00246cf4017804e180c0df4009802e00cc01e800923ae002c06f403da042078401c801703760b3c0d64017806600e400b90bf03c23c1c6cf4017833e005a01cc033007242fc1f481e1296e022c04e4039a17e41d4a5b403383c217542fd85ab1e0242fc6ca402d88620262011c13500e900860a380ba80230044009c00b007d004602a89ab0026004418f8a57014228a2009c0cb14b900460618a36801b05a40b0400b8016034c0e98055000a004400681410cc2004c0108011006e0cba010c32f1dda0b3c0c78048802708a40388226801b014c01e83c32a420382005c00b03a6008c00690bf002601ac141401381a6074c8eb80130c0d00360118021001a0124330811a804700840068023009219840e98021001a00e4011c0230016074c05880610a2a033c21640238046039c28485030042003400581d300aa02f409b8661009242fc2168283290e01bc06b904a8047008c02a802d22264f92016c02300160034010802d02ba034c0e982830f6e0474024402d83a6195c32580730091008e00680d30231008606981d301f90036006805503a602740058657009500360e980d3005a002c02a81d310b2045c0068015806a1ac43518122801b002c02a81d3013a216408b8453002a025c0068020802b074c02a80cf013a045c229806504e5002e02a80d3000e123c00a800b004601fc0c08a0100f228da011c9b901a6271402a8007004626fc9358837107e40e43c6831f059626dc0748804804727142a08055000e030c01180e3013e26ec17c89bd053a15dc01a80cf138e01f491f89cc8017034c00a80b100aa001c0e980c11372271409c89bf0186008c07181ad013e26ec02182f90c8a26f414e8577006a033c079800b01fa271c22f80331d8d04e606089c51372034c00a8055000e0dfc935875b106e20fc4db90390f1a03a40e18469139a26d44dd852306be0e6c2c1939e8183034c00a807f029a04e402a800702aa030406980150162074c24780cb0b663b140198a090916295a0aac0d3002a01fc0a68055000e4c3481980190f0a0f1a09cc13901d24c34819878501a6015400384e7104d04e6074807f01a6015400380c1818203260648138829b123c500848b146d050e09d81148043033c0104111835e06040f540cd80aa0cba053c15b014e05f202fc05f0199037e061866881bb0ebc05d40b5813202d402d40d78086035a02ac0550186067a060c38f146e29740c0831f20ce295a050c6a5293d018e39580c101bd012e10a8859050500ee3518ab08053003401d8120801f00a4025800f014201467898047808e050a025c029001e012c6ea8ddb031237aa025c04b02fe062c7f4404b9fee06447ec4029801e076c0ef8427243a037a007c00f07920774007802900963fb2014c6610051012e1e481d71bc500a600780290baa0b8485f80d30cae00540e2803305422822014c1112a11003e0078fff00520144069806300950146007804b0c763f3c028806383ae3efa028c6611fa5012e0078dcb1bd600a62d483e52189003e6f1814d001e012c37f8028809705fc0698fec8053018c72d400f82fe179c7f6802907fe07d41ff8f4b245e1ccc2cc80511d1a40242338e41001e079c6fb402982fe)) (q (ReplayFast.packedGroup 5 0xb14a6280ed059e03941518075002e033c35880350bf203dc0a9815100ed005e081808d28224d241cb9339050e020a001c1030a0203648899487209644d4051914500da018c0018375059e4d22007c13d025d003681080191fbe09147b740058d4600140128026800b015409586b11d25000600080a90009002624381ef003a3842002c00100aa02c40048005013a005c006822f05ba002c0a1800f218a00b200bc37106f200440048005027a015404e800700160cd400f86951b6e3e7c03d80c4801b002405894f90019003e0058143027600b40b990bf00de033c01c400d80aa001404e80090022002c0a190c5026602d400640058162040401a80550012001c0028333011e02ca004c009019e00fa004c00103c60414002800b00aa00d40098043001215cc2bd804b001e195405580172836015c99a823b023d005e02180110016005c77c802f03fa015400c803d008206a44d24041803215ac02240178022002c00b8048801f002c00081e3000a041401a8043001215cc0258041001d012e0de8fd7037d010e02a8042808300d400081e3020a001402a80410087010c4cd89b50ad6275a021d4bb00ba275c13289e48083001402a941b02524fe401a800103c6002c00485730af6489c04d8041297601740fb81fb021a0ccc73e4041800a01549fc809d0022002c8ec9375083e47cc77c82a510b611fc79581e91ee100fe005810e805f36ac6d4847d1b61000600280d90022002c02a803f0186032c02086550cb6000402994b3008603ec00380c91c1a3844707813d03de109420e8d79005e3822021c043001600fc061801101b2010432a800100a652cc1c780cb00aa033c01a804b000e4cbc8198785104e100c0d7404b801600fc061801101b2010432a80010096014a021c00b007e030c00880d90082195400080530cb6015402180fb075e015c8ca848703de43ec1018d8c8003002c01f80410cb6195406180d90022015405880bb00c2017c0268e271c5a007c23e83710002389407283af083a537a030c00b007e030c02a94b3164200cc0ac404d819e0364008800b00aa017c7138e2d1c4611f419a8e2500020984a84404180820182021c055000e030c19081088083010c0268055000e002c01f80c3296600cca59838f01621cac05d80ed019e00d40208321291d00ce005803f01860604058803280c301540218007001600fc0618eb100020cd40988f5e809b002c087800b007e030c5908055000e033c01a804d22fa473c2c8800102620442026c00b007e030c5908055000e0364008805300be000419a81311c45010e005803f0186036407d8043009a18cc5908e2900bf) (q (ReplayFast.packedGroup 4 0x240a781728013033c081800f22ca00240148217043a40dc00a809b251e0032004c02d00a2016a001c00301964f6400d871a8007000c00580010bf200642808009015a4084057800726ce09640098017003a016200bc0010bf2002c0678501025a088c04684f7031a03ba009c0af04b2140439590d501da000405685f900160be406780350206004c0968223011a031c019818d050600c40538e42802702bc9b380948013000c00580010bf2002404a805b109a16bc1f3808d01aa0332004c003001600042fc80190026194400482f9019e00d408183e9025a0a0c00f811523b2023409380d5002e0094128401f825a000400185010a12011c9b392ad22b2412c01580cc801300440058009025a049200cc1030a02444ca43904b26ce5052001c0030206033c0954017819e00d408180331e620442001c50b0a02000c0a28473017202fc00b80cf006a040c00085f901960064128801f00b60fa4012c023019e00d42988ab300762a1c0498aae804752844d681b31365007e00085010039006600085f90a02006400ec08d031a0cba00cc0cf006a040c083805b01da0fa400c8033138e12b403a80cf006a040c29884cd10921f2a00cc0cf006a040c6c480231cc5005e07a8003801600040018007019e00d408185090d620cbc01b837105a6) (ReplayFast.packedGroup 2 0x3f0002033c01a40018002033c08180048003033c02780cf006a000c0d78001000e056408280228003000c00080cf006a040c086812b0d6202243518e808007033c01a8103035e26641c1831f01a219f400192bf109220da001c0cb148d00060678003006a002c00080110042)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30237 : (runProg 6 (evenMask 217) (s30237,get4 s30237 0) p30237).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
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
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3910 := (m.poolC true [19] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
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
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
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
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 58] [12] 0 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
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
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6645 := (m.poolC false [43, 58] [12] 0 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6701 := (m.poolC false [57, 58] [12] 0 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6709 := (m.poolC false [58, 63] [12] 0 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h44 h60 h63 h64 h72 h78 h80 h88 h91 h103 h106 h108 h120 h124 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s30237 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3813,(R (R Z7819 u44 44) u108 108),(R u1 Z3 1)⟩,⟨Z1005,(R (R Z4815 u8 8) u72 72),Z1005,Z1005⟩,⟨(R Z1817 u103 103),(R Z5796 u106 106),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2708 113),(R Z7067 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z164 u8 8),(R (R (R Z4020 u8 8) u72 72) u103 103),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R Z1196 u88 88),Z4941,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1987,Z6212,Z1987,Z1987⟩,⟨Z2956,Z7351,Z2956,Z2956⟩⟩,⟨⟨(R u78 Z502 78),(R Z4324 u91 91),(R u78 Z502 78),(R u78 Z502 78)⟩,⟨(R u60 Z1417 60),Z5263,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u109 Z2313 109),(R Z6488 u88 88),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3323,Z7512,Z3323,Z3323⟩⟩,⟨⟨Z783,(R (R Z4624 u103 103) u106 106),Z783,Z783⟩,⟨(R u29 Z1556 29),Z5467,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2515 113),(R Z6779 u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3596,(R (R (R (R Z7672 u44 44) u64 64) u88 88) u108 108),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3866,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1037 u88 88),(R (R Z4836 u8 8) u72 72),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1850,Z6000,Z1850,Z1850⟩,⟨(R u120 Z2763 120),(R Z7106 u64 64),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨(R u1 Z195 1),Z4070,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1286 93),(R Z4991 u91 91),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2067,(R Z6296 u80 80),Z2067,Z2067⟩,⟨(R u63 (R u60 Z3004 60) 63),(R Z7405 u80 80),(R u63 (R u60 Z3004 60) 63),(R u63 (R u60 Z3004 60) 63)⟩⟩,⟨⟨Z547,(R Z4392 u103 103),Z547,Z547⟩,⟨(R u60 Z1433 60),Z5316,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u45 Z2335 45),Z6556,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3413,(R (R (R Z7551 u44 44) u64 64) u108 108),Z3413,Z3413⟩⟩,⟨⟨Z900,(R (R Z4738 u8 8) u72 72),Z900,Z900⟩,⟨Z1623,Z5546,Z1623,Z1623⟩,⟨(R u49 Z2532 49),Z6812,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3651,(R Z7711 u64 64),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3910,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1102,(R (R Z4859 u8 8) u72 72),Z1102,Z1102⟩,⟨(R Z1920 u103 103),Z6068,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u63 Z2802 63),(R (R Z7153 u44 44) u108 108),(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨(R Z296 u72 72),Z4210,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1333,(R Z5040 u106 106),Z1333,Z1333⟩,⟨(R Z2160 u44 44),Z6360,(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R (R u60 Z3074 60) u64 64),(R Z7440 u80 80),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨Z582,(R (R Z4484 u91 91) u103 103),Z582,Z582⟩,⟨(R u29 Z1477 29),(R Z5352 u91 91),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u63 (R u45 Z2396 45) 63),Z6620,(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,⟨Z3498,Z7606,Z3498,Z3498⟩⟩,⟨⟨Z933,(R (R Z4774 u8 8) u72 72),Z933,Z933⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5618 u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2578 49),(R Z6838 u64 64),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3707,(R Z7747 u64 64),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z3999 u8 8) u72 72),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1145 u88 88),(R (R (R Z4884 u8 8) u72 72) u106 106),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1957,Z6136,Z1957,Z1957⟩,⟨(R u120 Z2883 120),(R Z7296 u80 80),(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩,⟨⟨(R u1 Z421 1),Z4262,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1359,Z5226,Z1359,Z1359⟩,⟨(R Z2237 u108 108),Z6428,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3208,(R (R (R (R Z7473 u44 44) u64 64) u80 80) u108 108),Z3208,Z3208⟩⟩,⟨⟨(R (R u78 (R Z718 u77 77) 78) u80 80),Z4547,(R (R u78 (R Z718 u77 77) 78) u80 80),(R (R u78 (R Z718 u77 77) 78) u80 80)⟩,⟨(R u29 Z1505 29),(R Z5383 u106 106),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R (R Z2484 u80 80) u108 108),Z6676,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,⟨Z3559,(R Z7637 u88 88),Z3559,Z3559⟩⟩,⟨⟨Z989,(R (R Z4793 u8 8) u72 72),Z989,Z989⟩,⟨(R Z1760 u106 106),(R Z5693 u91 91),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2616 113),(R (R Z6863 u44 44) u108 108),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3762,(R (R Z7778 u44 44) u108 108),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3821,(R (R Z7825 u44 44) u108 108),(R u65 Z19 65)⟩,⟨Z1009,(R (R (R Z4819 u8 8) u72 72) u106 106),Z1009,Z1009⟩,⟨Z1822,(R Z5845 u106 106),Z1822,Z1822⟩,⟨(R u113 Z2720 113),(R Z7072 u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z175,(R (R Z4027 u8 8) u72 72),Z175,Z175⟩,⟨Z1200,Z4956,Z1200,Z1200⟩,⟨Z1998,Z6228,Z1998,Z1998⟩,⟨(R u60 Z2962 60),Z7375,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z517,Z4331,Z517,Z517⟩,⟨Z1421,(R Z5277 u103 103),Z1421,Z1421⟩,⟨(R u109 Z2318 109),(R (R Z6508 u44 44) u108 108),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3333,Z7519,Z3333,Z3333⟩⟩,⟨⟨(R (R Z798 u8 8) u14 14),(R Z4644 u103 103),(R (R Z798 u8 8) u14 14),(R (R Z798 u8 8) u14 14)⟩,⟨(R u63 (R u29 Z1566 29) 63),(R Z5489 u106 106),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u113 Z2519 113),(R (R (R Z6786 u44 44) u80 80) u108 108),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3616,(R Z7685 u88 88),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3875,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1041 u88 88),(R (R (R (R Z4841 u8 8) u72 72) u91 91) u103 103),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1857,Z6016,Z1857,Z1857⟩,⟨(R u120 Z2771 120),(R (R (R Z7111 u44 44) u88 88) u108 108),(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨(R u65 Z232 65),Z4080,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1307,(R Z4996 u91 91),Z1307,Z1307⟩,⟨(R (R Z2078 u72 72) u103 103),(R Z6320 u80 80),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨(R u60 Z3009 60),(R Z7419 u80 80),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z560,(R Z4424 u91 91),Z560,Z560⟩,⟨Z1456,(R Z5328 u91 91),Z1456,Z1456⟩,⟨(R u109 (R u78 Z2359 78) 109),Z6572,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3437,(R Z7567 u88 88),Z3437,Z3437⟩⟩,⟨⟨Z906,(R (R Z4742 u8 8) u72 72),Z906,Z906⟩,⟨(R Z1631 u64 64),(R Z5587 u91 91),(R Z1631 u64 64),(R Z1631 u64 64)⟩,⟨(R u113 Z2551 113),(R Z6820 u88 88),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3674,(R (R Z7716 u44 44) u108 108),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z3982 u8 8) u72 72),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1114,(R (R Z4863 u8 8) u72 72),Z1114,Z1114⟩,⟨Z1930,Z6084,Z1930,Z1930⟩,⟨(R u120 Z2817 120),Z7163,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z320,(R Z4222 u103 103),Z320,Z320⟩,⟨Z1343,Z5197,Z1343,Z1343⟩,⟨Z2209,Z6380,Z2209,Z2209⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7453 u80 80),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z593,(R Z4490 u91 91),Z593,Z593⟩,⟨(R u93 Z1486 93),(R Z5358 u91 91),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2412 109),(R (R Z6636 u44 44) u108 108),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3505,(R (R Z7612 u44 44) u108 108),Z3505,Z3505⟩⟩,⟨⟨Z958,(R (R Z4778 u8 8) u72 72),Z958,Z958⟩,⟨Z1712,(R (R Z5656 u91 91) u106 106),Z1712,Z1712⟩,⟨(R u49 Z2588 49),Z6842,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3716,(R (R Z7751 u44 44) u108 108),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4005 u8 8) u72 72),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1154,(R (R Z4896 u8 8) u72 72),Z1154,Z1154⟩,⟨Z1966,Z6156,Z1966,Z1966⟩,⟨(R u120 (R Z2891 u88 88) 120),Z7309,(R u120 (R Z2891 u88 88) 120),(R u120 (R Z2891 u88 88) 120)⟩⟩,⟨⟨(R u65 Z446 65),Z4276,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1370,Z5238,Z1370,Z1370⟩,⟨Z2241,Z6444,Z2241,Z2241⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z7489 u88 88),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u78 (R Z722 u77 77) 78),(R Z4558 u103 103),(R u78 (R Z722 u77 77) 78),(R u78 (R Z722 u77 77) 78)⟩,⟨(R u93 Z1528 93),Z5421,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2490 49),Z6696,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3568,(R Z7641 u88 88),Z3568,Z3568⟩⟩,⟨⟨Z993,(R (R Z4800 u8 8) u72 72),Z993,Z993⟩,⟨Z1765,Z5719,Z1765,Z1765⟩,⟨(R u60 Z2648 60),(R (R (R Z6868 u44 44) u64 64) u108 108),(R u60 Z2648 60),(R u60 Z2648 60)⟩,⟨Z3767,Z7782,Z3767,Z3767⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3830,(R (R Z7830 u44 44) u108 108),(R u65 Z23 65)⟩,⟨Z1023,(R (R (R Z4826 u8 8) u72 72) u91 91),Z1023,Z1023⟩,⟨Z1830,Z5964,Z1830,Z1830⟩,⟨Z2743,(R Z7078 u80 80),Z2743,Z2743⟩⟩,⟨⟨Z182,(R (R Z4032 u8 8) u72 72),Z182,Z182⟩,⟨Z1212,(R Z4967 u91 91),Z1212,Z1212⟩,⟨Z2031,Z6252,Z2031,Z2031⟩,⟨(R (R Z2993 u106 106) u124 124),(R (R Z7380 u44 44) u108 108),(R (R Z2993 u106 106) u124 124),(R (R Z2993 u106 106) u124 124)⟩⟩,⟨⟨Z529,Z4362,Z529,Z529⟩,⟨Z1425,(R Z5286 u103 103),Z1425,Z1425⟩,⟨(R u109 Z2323 109),Z6524,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3351,(R (R Z7532 u44 44) u108 108),Z3351,Z3351⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4667 u106 106),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1581 93),(R (R Z5524 u91 91) u103 103),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2524 49),Z6795,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3632,Z7694,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3879,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u93 Z1076 93),(R (R (R Z4847 u8 8) u72 72) u91 91),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1866 u108 108),Z6032,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u120 Z2775 120),(R (R Z7117 u64 64) u88 88),(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨Z266,Z4116,Z266,Z266⟩,⟨Z1322,Z5006,Z1322,Z1322⟩,⟨(R u45 Z2090 45),(R Z6332 u80 80),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R (R (R Z3048 u91 91) u124 124) u127 127),(R (R (R (R Z7427 u44 44) u80 80) u88 88) u108 108),(R (R (R Z3048 u91 91) u124 124) u127 127),(R (R (R Z3048 u91 91) u124 124) u127 127)⟩⟩,⟨⟨Z565,(R Z4444 u106 106),Z565,Z565⟩,⟨(R (R Z1463 u91 91) u124 124),Z5334,(R (R Z1463 u91 91) u124 124),(R (R Z1463 u91 91) u124 124)⟩,⟨Z2382,Z6588,Z2382,Z2382⟩,⟨Z3465,(R Z7572 u88 88),Z3465,Z3465⟩⟩,⟨⟨Z922,(R (R Z4746 u8 8) u72 72),Z922,Z922⟩,⟨(R Z1655 u80 80),Z5599,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2555 113),(R Z6825 u88 88),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3682,(R Z7731 u64 64),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z3988 u8 8) u72 72),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1120,(R (R Z4870 u8 8) u72 72),Z1120,Z1120⟩,⟨Z1943,(R Z6100 u64 64),Z1943,Z1943⟩,⟨(R u120 Z2868 120),(R (R (R Z7195 u44 44) u80 80) u108 108),(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨Z343,(R Z4228 u106 106),Z343,Z343⟩,⟨Z1348,(R Z5210 u91 91),Z1348,Z1348⟩,⟨(R Z2214 u44 44),Z6396,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R (R Z3179 u61 61) u64 64),(R Z7462 u80 80),(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩,⟨⟨(R Z612 u80 80),(R Z4508 u91 91),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1492 93),Z5371,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R (R Z2458 u44 44) u64 64),(R (R Z6648 u44 44) u108 108),(R (R Z2458 u44 44) u64 64),(R (R Z2458 u44 44) u64 64)⟩,⟨Z3531,(R Z7622 u64 64),Z3531,Z3531⟩⟩,⟨⟨Z969,(R (R Z4785 u8 8) u72 72),Z969,Z969⟩,⟨Z1730,(R Z5666 u91 91),Z1730,Z1730⟩,⟨(R u113 Z2602 113),(R (R Z6849 u44 44) u108 108),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3733,Z7760,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4010 u8 8) u72 72),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1167,(R Z4925 u91 91),Z1167,Z1167⟩,⟨Z1973,Z6180,Z1973,Z1973⟩,⟨(R u113 Z2927 113),Z7318,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z475,(R Z4286 u106 106),Z475,Z475⟩,⟨Z1382,(R Z5249 u91 91),Z1382,Z1382⟩,⟨(R u45 Z2301 45),(R Z6460 u88 88),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u120 Z3304 120),Z7499,(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩,⟨⟨Z747,(R Z4595 u106 106),Z747,Z747⟩,⟨(R u93 (R u78 Z1532 78) 93),(R Z5445 u91 91),(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨(R u113 Z2507 113),(R Z6708 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3574,(R Z7654 u88 88),Z3574,Z3574⟩⟩,⟨⟨Z997,(R (R Z4804 u8 8) u72 72),Z997,Z997⟩,⟨Z1789,(R Z5736 u106 106),Z1789,Z1789⟩,⟨Z2664,(R (R Z7002 u44 44) u108 108),Z2664,Z2664⟩,⟨Z3778,(R (R Z7800 u44 44) u108 108),Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3860,Z7849,(R u65 Z27 65)⟩,⟨Z1030,(R (R (R Z4830 u8 8) u72 72) u103 103),Z1030,Z1030⟩,⟨(R Z1844 u44 44),(R Z5984 u88 88),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨Z2754,(R (R Z7088 u44 44) u108 108),Z2754,Z2754⟩⟩,⟨⟨(R Z190 u72 72),Z4054,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R (R Z1227 u8 8) u56 56),(R Z4979 u91 91),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R (R Z2053 u8 8) u56 56),Z6272,(R (R Z2053 u8 8) u56 56),(R (R Z2053 u8 8) u56 56)⟩,⟨(R Z2997 u106 106),(R Z7397 u64 64),(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨Z539,Z4382,Z539,Z539⟩,⟨(R u60 Z1429 60),Z5301,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u45 Z2330 45),Z6540,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3373,(R (R Z7547 u44 44) u108 108),Z3373,Z3373⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4734 u8 8) u72 72),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1606,Z5542,Z1606,Z1606⟩,⟨(R u49 Z2528 49),Z6802,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3641,(R Z7704 u64 64),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3883,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1091,(R (R (R Z4852 u8 8) u72 72) u106 106),Z1091,Z1091⟩,⟨(R Z1870 u108 108),Z6052,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2780,(R (R Z7138 u44 44) u108 108),Z2780,Z2780⟩⟩,⟨⟨(R u78 Z282 78),Z4202,(R u78 Z282 78),(R u78 Z282 78)⟩,⟨Z1329,(R Z5021 u103 103),Z1329,Z1329⟩,⟨Z2156,(R (R Z6345 u64 64) u80 80),Z2156,Z2156⟩,⟨(R u60 Z3054 60),(R (R (R Z7433 u64 64) u80 80) u88 88),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z573,Z4464,Z573,Z573⟩,⟨(R u29 Z1469 29),Z5343,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2386 45),(R (R Z6604 u44 44) u108 108),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3489,Z7582,Z3489,Z3489⟩⟩,⟨⟨Z927,(R (R Z4770 u8 8) u72 72),Z927,Z927⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5606,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2574,(R (R Z6832 u44 44) u108 108),Z2574,Z2574⟩,⟨Z3690,Z7736,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z3993 u8 8) u72 72),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1140,(R (R (R Z4877 u8 8) u72 72) u103 103),Z1140,Z1140⟩,⟨Z1949,Z6120,Z1949,Z1949⟩,⟨(R u120 Z2874 120),(R (R Z7258 u44 44) u108 108),(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z4247,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1355,(R Z5214 u103 103),Z1355,Z1355⟩,⟨Z2232,Z6412,Z2232,Z2232⟩,⟨(R Z3183 u61 61),(R (R (R Z7469 u44 44) u80 80) u108 108),(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),(R Z4527 u106 106),(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u93 (R Z1499 u77 77) 93),Z5376,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨Z2469,Z6660,Z2469,Z2469⟩,⟨Z3546,(R Z7633 u88 88),Z3546,Z3546⟩⟩,⟨⟨(R Z984 u91 91),(R (R Z4789 u8 8) u72 72),(R Z984 u91 91),(R Z984 u91 91)⟩,⟨Z1737,(R Z5674 u91 91),Z1737,Z1737⟩,⟨(R u113 Z2612 113),Z6857,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3756,Z7771,Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4016 u8 8) u72 72),Z141,Z141⟩,⟨Z1174,(R Z4930 u106 106),Z1174,Z1174⟩,⟨Z1978,Z6196,Z1978,Z1978⟩,⟨(R u113 Z2939 113),(R Z7341 u88 88),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z488,Z4308,Z488,Z488⟩,⟨Z1413,Z5259,Z1413,Z1413⟩,⟨(R u45 Z2306 45),(R Z6476 u88 88),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R (R Z3313 u124 124) u127 127),(R (R (R Z7505 u44 44) u88 88) u108 108),(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨(R (R Z772 u77 77) u80 80),Z4603,(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,⟨(R u93 (R u78 Z1536 78) 93),Z5459,(R u93 (R u78 Z1536 78) 93),(R u93 (R u78 Z1536 78) 93)⟩,⟨(R u113 Z2511 113),(R Z6733 u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3589,(R (R Z7666 u64 64) u88 88),Z3589,Z3589⟩⟩,⟨⟨Z1001,(R (R Z4808 u8 8) u72 72),Z1001,Z1001⟩,⟨(R Z1812 u103 103),(R Z5766 u103 103),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u120 Z2673 120),(R Z7035 u64 64),(R u120 Z2673 120),(R u120 Z2673 120)⟩,⟨Z3799,Z7805,Z3799,Z3799⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3816,(R (R Z7820 u44 44) u108 108),(R u1 Z4 1)⟩,⟨Z1006,(R (R Z4816 u8 8) u72 72),Z1006,Z1006⟩,⟨Z1818,(R Z5797 u106 106),Z1818,Z1818⟩,⟨(R u113 Z2713 113),(R Z7069 u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z165,(R (R (R Z4022 u8 8) u72 72) u106 106),Z165,Z165⟩,⟨(R Z1197 u88 88),Z4952,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1989,Z6216,Z1989,Z1989⟩,⟨(R u60 Z2957 60),(R (R Z7363 u44 44) u108 108),(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨(R Z509 u106 106),Z4326,(R Z509 u106 106),(R Z509 u106 106)⟩,⟨Z1418,Z5266,Z1418,Z1418⟩,⟨(R u109 Z2314 109),(R (R Z6492 u64 64) u88 88),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3325,Z7513,Z3325,Z3325⟩⟩,⟨⟨Z784,(R Z4628 u103 103),Z784,Z784⟩,⟨(R u63 (R u29 Z1557 29) 63),Z5468,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u113 Z2516 113),(R (R Z6781 u80 80) u88 88),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3613,(R (R Z7677 u64 64) u88 88),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3868,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1038 u88 88),(R (R (R Z4838 u8 8) u72 72) u91 91),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1851,(R (R Z6004 u44 44) u108 108),Z1851,Z1851⟩,⟨(R u120 Z2764 120),(R Z7107 u88 88),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R u65 Z221 65),Z4072,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1287 93),(R Z4992 u91 91),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u120 Z2068 120),(R Z6300 u80 80),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u63 (R u60 Z3005 60) 63),(R Z7408 u80 80),(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨Z551,Z4402,Z551,Z551⟩,⟨Z1450,Z5317,Z1450,Z1450⟩,⟨(R u45 Z2337 45),Z6560,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3424,(R Z7556 u64 64),Z3424,Z3424⟩⟩,⟨⟨Z901,(R (R (R Z4739 u8 8) u72 72) u91 91),Z901,Z901⟩,⟨(R Z1628 u64 64),Z5549,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨Z2548,Z6816,Z2548,Z2548⟩,⟨Z3653,(R (R Z7712 u44 44) u108 108),Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z3974 u8 8) u72 72),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1107,(R (R (R Z4860 u8 8) u72 72) u103 103),Z1107,Z1107⟩,⟨Z1924,Z6072,Z1924,Z1924⟩,⟨(R u63 Z2804 63),(R (R Z7155 u44 44) u108 108),(R u63 Z2804 63),(R u63 Z2804 63)⟩⟩,⟨⟨Z300,Z4212,Z300,Z300⟩,⟨Z1335,Z5045,Z1335,Z1335⟩,⟨(R Z2162 u44 44),Z6364,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R (R u60 (R Z3075 u44 44) 60) u64 64),(R Z7441 u80 80),(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩⟩,⟨⟨(R Z588 u44 44),(R (R Z4486 u91 91) u106 106),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R (R u29 Z1483 29) u61 61),(R Z5353 u91 91),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u45 Z2397 45),Z6624,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3500,Z7607,Z3500,Z3500⟩⟩,⟨⟨Z934,(R (R Z4775 u8 8) u72 72),Z934,Z934⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5633 u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2579 49),Z6839,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3708,(R (R Z7748 u44 44) u108 108),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4000 u8 8) u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1146,(R (R (R Z4887 u8 8) u72 72) u106 106),Z1146,Z1146⟩,⟨Z1960,Z6140,Z1960,Z1960⟩,⟨(R u120 (R Z2888 u88 88) 120),(R (R (R Z7300 u44 44) u80 80) u108 108),(R u120 (R Z2888 u88 88) 120),(R u120 (R Z2888 u88 88) 120)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4266 u91 91),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1363,(R Z5227 u103 103),Z1363,Z1363⟩,⟨(R Z2238 u108 108),Z6432,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3209,(R Z7480 u80 80),Z3209,Z3209⟩⟩,⟨⟨(R (R u78 (R Z719 u77 77) 78) u80 80),Z4548,(R (R u78 (R Z719 u77 77) 78) u80 80),(R (R u78 (R Z719 u77 77) 78) u80 80)⟩,⟨(R u29 Z1507 29),Z5388,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R Z2485 u80 80),Z6680,(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3563,(R Z7638 u88 88),Z3563,Z3563⟩⟩,⟨⟨Z990,(R (R Z4794 u8 8) u72 72),Z990,Z990⟩,⟨Z1761,(R Z5700 u91 91),Z1761,Z1761⟩,⟨(R u113 Z2617 113),(R (R Z6864 u44 44) u108 108),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3763,(R (R Z7779 u44 44) u108 108),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3823,(R (R (R Z7826 u44 44) u64 64) u108 108),(R u65 Z20 65)⟩,⟨Z1017,(R (R Z4820 u8 8) u72 72),Z1017,Z1017⟩,⟨Z1824,Z5942,Z1824,Z1824⟩,⟨Z2731,(R Z7073 u80 80),Z2731,Z2731⟩⟩,⟨⟨Z176,(R (R Z4028 u8 8) u72 72),Z176,Z176⟩,⟨Z1202,Z4957,Z1202,Z1202⟩,⟨Z2001,Z6240,Z2001,Z2001⟩,⟨Z2965,(R (R Z7377 u44 44) u108 108),Z2965,Z2965⟩⟩,⟨⟨Z518,Z4334,Z518,Z518⟩,⟨(R u60 Z1422 60),(R Z5278 u106 106),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u109 Z2319 109),Z6512,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3335,Z7522,Z3335,Z3335⟩⟩,⟨⟨(R (R Z799 u8 8) u14 14),(R Z4651 u106 106),(R (R Z799 u8 8) u14 14),(R (R Z799 u8 8) u14 14)⟩,⟨(R u29 Z1567 29),Z5511,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2521 113),(R Z6787 u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3618,(R (R Z7686 u64 64) u88 88),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3876,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1042,(R (R (R (R Z4842 u8 8) u72 72) u91 91) u106 106),Z1042,Z1042⟩,⟨Z1860,Z6020,Z1860,Z1860⟩,⟨(R u120 Z2772 120),(R Z7112 u88 88),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4096 u106 106),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1309,(R Z5000 u91 91),Z1309,Z1309⟩,⟨Z2083,(R (R (R Z6321 u44 44) u80 80) u108 108),Z2083,Z2083⟩,⟨(R u63 Z3018 63),(R (R Z7422 u64 64) u80 80),(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨(R Z561 u91 91),Z4426,(R Z561 u91 91),(R Z561 u91 91)⟩,⟨(R Z1460 u91 91),Z5329,(R Z1460 u91 91),(R Z1460 u91 91)⟩,⟨(R u109 Z2363 109),(R (R Z6576 u44 44) u108 108),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3460,(R Z7569 u88 88),Z3460,Z3460⟩⟩,⟨⟨Z907,(R (R (R Z4743 u8 8) u72 72) u103 103),Z907,Z907⟩,⟨(R Z1632 u64 64),(R Z5588 u91 91),(R Z1632 u64 64),(R Z1632 u64 64)⟩,⟨(R u113 Z2552 113),(R Z6821 u88 88),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3675,(R (R (R Z7717 u44 44) u64 64) u108 108),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z3983 u8 8) u72 72),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1116,(R (R Z4866 u8 8) u72 72),Z1116,Z1116⟩,⟨Z1936,Z6088,Z1936,Z1936⟩,⟨(R u120 Z2820 120),(R Z7169 u64 64),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R Z323 u8 8),(R Z4224 u103 103),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1344,Z5206,Z1344,Z1344⟩,⟨(R Z2210 u44 44),Z6384,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R (R Z7454 u44 44) u80 80) u108 108),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z594,(R Z4492 u91 91),Z594,Z594⟩,⟨(R u93 Z1488 93),Z5364,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2421 109),(R (R Z6640 u44 44) u108 108),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3506,(R (R Z7613 u44 44) u108 108),Z3506,Z3506⟩⟩,⟨⟨Z959,(R (R Z4779 u8 8) u72 72),Z959,Z959⟩,⟨Z1723,(R Z5658 u91 91),Z1723,Z1723⟩,⟨(R u49 Z2589 49),Z6843,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3718,(R (R Z7752 u44 44) u108 108),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4006 u8 8) u72 72),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1155,Z4922,Z1155,Z1155⟩,⟨Z1969,Z6160,Z1969,Z1969⟩,⟨(R u120 (R Z2892 u88 88) 120),Z7311,(R u120 (R Z2892 u88 88) 120),(R u120 (R Z2892 u88 88) 120)⟩⟩,⟨⟨(R Z455 u77 77),Z4280,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1374,(R Z5240 u106 106),Z1374,Z1374⟩,⟨(R u45 Z2297 45),(R Z6448 u64 64),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7490,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z724,(R Z4560 u103 103),Z724,Z724⟩,⟨(R u93 (R u78 Z1529 78) 93),Z5438,(R u93 (R u78 Z1529 78) 93),(R u93 (R u78 Z1529 78) 93)⟩,⟨(R u49 Z2495 49),(R Z6700 u64 64),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3569,(R (R Z7642 u64 64) u88 88),Z3569,Z3569⟩⟩,⟨⟨Z994,(R (R (R Z4801 u8 8) u72 72) u91 91),Z994,Z994⟩,⟨Z1770,Z5723,Z1770,Z1770⟩,⟨(R Z2651 u56 56),Z6869,(R Z2651 u56 56),(R Z2651 u56 56)⟩,⟨Z3771,(R (R Z7797 u44 44) u108 108),Z3771,Z3771⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3854,(R (R (R Z7831 u44 44) u64 64) u108 108),(R u65 Z24 65)⟩,⟨Z1024,(R (R Z4827 u8 8) u72 72),Z1024,Z1024⟩,⟨Z1831,(R Z5972 u80 80),Z1831,Z1831⟩,⟨Z2744,(R (R Z7081 u64 64) u80 80),Z2744,Z2744⟩⟩,⟨⟨Z187,(R (R Z4042 u8 8) u72 72),Z187,Z187⟩,⟨(R Z1223 u56 56),Z4970,(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨Z2032,Z6256,Z2032,Z2032⟩,⟨(R Z2994 u124 124),(R (R Z7381 u44 44) u108 108),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z530,Z4370,Z530,Z530⟩,⟨(R u60 Z1426 60),(R Z5290 u103 103),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 Z2325 109),Z6528,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3352,Z7533,Z3352,Z3352⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4668 u106 106),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1582 93),(R (R Z5525 u91 91) u106 106),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2525 49),Z6797,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3633,(R Z7696 u64 64),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3880,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u93 Z1077 93),(R (R Z4849 u8 8) u72 72),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1867,Z6036,Z1867,Z1867⟩,⟨(R u120 Z2776 120),Z7125,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R Z270 u8 8),Z4190,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1323,Z5010,Z1323,Z1323⟩,⟨Z2107,(R Z6336 u80 80),Z2107,Z2107⟩,⟨(R (R Z3049 u91 91) u124 124),(R (R Z7430 u80 80) u88 88),(R (R Z3049 u91 91) u124 124),(R (R Z3049 u91 91) u124 124)⟩⟩,⟨⟨Z566,Z4448,Z566,Z566⟩,⟨(R (R Z1464 u91 91) u124 124),(R Z5340 u91 91),(R (R Z1464 u91 91) u124 124),(R (R Z1464 u91 91) u124 124)⟩,⟨(R u45 Z2383 45),Z6592,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3467,(R Z7576 u88 88),Z3467,Z3467⟩⟩,⟨⟨Z924,(R (R Z4749 u8 8) u72 72),Z924,Z924⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z5600 u103 103),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2556 113),(R (R Z6828 u64 64) u88 88),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3684,Z7733,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z3990 u8 8) u72 72),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1121,(R (R Z4871 u8 8) u72 72),Z1121,Z1121⟩,⟨Z1945,Z6108,Z1945,Z1945⟩,⟨(R u120 Z2869 120),(R Z7227 u88 88),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨(R Z347 u72 72),Z4231,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1349,Z5211,Z1349,Z1349⟩,⟨Z2229,(R Z6400 u64 64),Z2229,Z2229⟩,⟨(R (R Z3180 u61 61) u64 64),(R Z7463 u80 80),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z4518,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u93 Z1493 93),Z5373,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R Z2459 u64 64),(R (R (R Z6649 u44 44) u64 64) u108 108),(R Z2459 u64 64),(R Z2459 u64 64)⟩,⟨Z3540,(R Z7629 u64 64),Z3540,Z3540⟩⟩,⟨⟨Z972,(R (R Z4786 u8 8) u72 72),Z972,Z972⟩,⟨Z1732,(R Z5667 u91 91),Z1732,Z1732⟩,⟨(R u113 Z2603 113),Z6850,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3735,(R Z7762 u64 64),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4012 u8 8) u72 72),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1169,Z4926,Z1169,Z1169⟩,⟨Z1974,Z6184,Z1974,Z1974⟩,⟨(R u113 Z2928 113),(R Z7320 u88 88),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z479,(R Z4288 u106 106),Z479,Z479⟩,⟨Z1383,(R (R Z5250 u91 91) u103 103),Z1383,Z1383⟩,⟨(R u45 Z2302 45),(R Z6464 u88 88),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u120 Z3305 120),(R Z7500 u64 64),(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩,⟨⟨Z748,(R Z4596 u106 106),Z748,Z748⟩,⟨(R u93 Z1533 93),(R (R Z5447 u91 91) u106 106),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2508 113),(R Z6709 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3575,(R (R (R Z7660 u44 44) u88 88) u108 108),Z3575,Z3575⟩⟩,⟨⟨Z998,(R (R (R Z4805 u8 8) u72 72) u103 103),Z998,Z998⟩,⟨Z1800,(R Z5753 u103 103),Z1800,Z1800⟩,⟨(R u120 Z2666 120),(R (R Z7009 u44 44) u108 108),(R u120 Z2666 120),(R u120 Z2666 120)⟩,⟨Z3793,(R (R Z7801 u44 44) u108 108),Z3793,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3861,(R Z7852 u64 64),(R u65 Z28 65)⟩,⟨Z1031,(R (R (R Z4831 u8 8) u72 72) u106 106),Z1031,Z1031⟩,⟨Z1845,Z5988,Z1845,Z1845⟩,⟨(R Z2755 u56 56),Z7091,(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨Z191,Z4058,Z191,Z191⟩,⟨Z1254,Z4980,Z1254,Z1254⟩,⟨(R (R Z2054 u8 8) u56 56),Z6276,(R (R Z2054 u8 8) u56 56),(R (R Z2054 u8 8) u56 56)⟩,⟨(R (R Z2998 u106 106) u124 124),(R Z7398 u80 80),(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩,⟨⟨Z542,Z4384,Z542,Z542⟩,⟨Z1430,Z5305,Z1430,Z1430⟩,⟨(R u45 Z2331 45),(R (R Z6544 u44 44) u108 108),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3375,(R (R Z7548 u44 44) u108 108),Z3375,Z3375⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4735 u8 8) u72 72),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1611,(R Z5543 u103 103),Z1611,Z1611⟩,⟨(R u49 Z2529 49),(R Z6806 u88 88),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3642,(R (R Z7705 u44 44) u108 108),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3884,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1095,(R (R Z4853 u8 8) u72 72),Z1095,Z1095⟩,⟨(R u45 Z1873 45),(R Z6056 u88 88),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2785,(R (R Z7145 u44 44) u108 108),Z2785,Z2785⟩⟩,⟨⟨(R u78 Z290 78),(R Z4206 u91 91),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1330,(R Z5022 u106 106),Z1330,Z1330⟩,⟨(R Z2157 u44 44),(R (R Z6348 u64 64) u80 80),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u60 Z3056 60),(R Z7435 u80 80),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z576,(R Z4470 u91 91),Z576,Z576⟩,⟨(R u29 Z1471 29),(R Z5345 u106 106),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2393 45),Z6608,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3491,(R Z7587 u64 64),Z3491,Z3491⟩⟩,⟨⟨Z930,(R (R Z4771 u8 8) u72 72),Z930,Z930⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5610 u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2575,Z6833,Z2575,Z2575⟩,⟨Z3691,(R (R Z7741 u44 44) u108 108),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z3994 u8 8) u72 72),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1142 u88 88),(R (R (R Z4878 u8 8) u72 72) u103 103),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1951,(R Z6124 u88 88),Z1951,Z1951⟩,⟨(R u120 Z2877 120),(R (R Z7273 u44 44) u108 108),(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z4254,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1356,Z5220,Z1356,Z1356⟩,⟨Z2233,Z6416,Z2233,Z2233⟩,⟨Z3205,(R (R (R Z7470 u44 44) u80 80) u108 108),Z3205,Z3205⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4530,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1501 29),Z5377,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2475,Z6664,Z2475,Z2475⟩,⟨Z3547,(R Z7634 u88 88),Z3547,Z3547⟩⟩,⟨⟨Z985,(R (R Z4790 u8 8) u72 72),Z985,Z985⟩,⟨Z1750,(R Z5678 u91 91),Z1750,Z1750⟩,⟨(R u113 Z2613 113),Z6858,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3758,(R Z7775 u64 64),Z3758,Z3758⟩⟩⟩,⟨⟨⟨Z161,(R (R (R Z4017 u8 8) u72 72) u103 103),Z161,Z161⟩,⟨Z1190,Z4931,Z1190,Z1190⟩,⟨Z1982,Z6200,Z1982,Z1982⟩,⟨Z2942,(R (R Z7346 u44 44) u108 108),Z2942,Z2942⟩⟩,⟨⟨(R u78 Z491 78),Z4314,(R u78 Z491 78),(R u78 Z491 78)⟩,⟨Z1414,(R Z5260 u103 103),Z1414,Z1414⟩,⟨(R u45 Z2308 45),(R Z6480 u88 88),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3318,(R Z7506 u88 88),Z3318,Z3318⟩⟩,⟨⟨(R (R Z773 u77 77) u80 80),Z4614,(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,⟨Z1553,Z5464,Z1553,Z1553⟩,⟨(R u113 Z2512 113),(R Z6752 u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3591,(R (R (R Z7667 u44 44) u88 88) u108 108),Z3591,Z3591⟩⟩,⟨⟨Z1002,(R (R Z4811 u8 8) u72 72),Z1002,Z1002⟩,⟨(R Z1813 u103 103),(R Z5769 u106 106),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R Z2678 u124 124),(R (R Z7061 u44 44) u108 108),(R Z2678 u124 124),(R Z2678 u124 124)⟩,⟨Z3800,(R Z7807 u64 64),Z3800,Z3800⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3817,(R (R Z7821 u44 44) u108 108),(R u1 Z8 1)⟩,⟨Z1007,(R (R Z4817 u8 8) u72 72),Z1007,Z1007⟩,⟨Z1819,(R Z5800 u106 106),Z1819,Z1819⟩,⟨(R u113 Z2714 113),(R (R Z7070 u80 80) u88 88),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z166 u8 8),(R (R (R Z4023 u8 8) u72 72) u106 106),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R Z1198 u88 88),(R Z4954 u91 91),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1993,Z6220,Z1993,Z1993⟩,⟨(R u60 Z2958 60),Z7368,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z512,Z4328,Z512,Z512⟩,⟨Z1419,Z5268,Z1419,Z1419⟩,⟨(R u109 Z2315 109),Z6496,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3328,(R (R Z7515 u44 44) u108 108),Z3328,Z3328⟩⟩,⟨⟨Z787,(R Z4642 u103 103),Z787,Z787⟩,⟨(R u29 Z1564 29),Z5471,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2517 113),(R Z6782 u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3614,(R Z7683 u88 88),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3873,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1039,(R (R (R Z4839 u8 8) u72 72) u91 91),Z1039,Z1039⟩,⟨Z1854,Z6008,Z1854,Z1854⟩,⟨Z2768,(R Z7109 u88 88),Z2768,Z2768⟩⟩,⟨⟨(R u65 Z226 65),(R Z4074 u91 91),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u93 Z1299 93),(R Z4993 u91 91),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u120 Z2070 120),(R Z6312 u80 80),(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u63 (R u60 Z3006 60) 63),(R (R Z7411 u80 80) u88 88),(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨Z556,Z4414,Z556,Z556⟩,⟨Z1451,(R Z5319 u103 103),Z1451,Z1451⟩,⟨(R u109 Z2357 109),Z6564,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3427,Z7564,Z3427,Z3427⟩⟩,⟨⟨Z902,(R (R Z4740 u8 8) u72 72),Z902,Z902⟩,⟨(R Z1629 u64 64),Z5557,(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R u113 Z2549 113),(R Z6817 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3671,(R (R Z7714 u44 44) u108 108),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z3975 u8 8) u72 72),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1108,(R (R (R Z4861 u8 8) u72 72) u106 106),Z1108,Z1108⟩,⟨Z1925,(R (R Z6076 u44 44) u108 108),Z1925,Z1925⟩,⟨(R u63 Z2807 63),(R (R Z7156 u44 44) u108 108),(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨Z315,Z4218,Z315,Z315⟩,⟨Z1336,Z5194,Z1336,Z1336⟩,⟨Z2189,Z6368,Z2189,Z2189⟩,⟨(R (R u60 (R Z3077 u44 44) 60) u64 64),(R (R (R Z7446 u44 44) u80 80) u108 108),(R (R u60 (R Z3077 u44 44) 60) u64 64),(R (R u60 (R Z3077 u44 44) 60) u64 64)⟩⟩,⟨⟨(R Z589 u44 44),(R (R Z4487 u91 91) u106 106),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u93 Z1484 93),(R Z5354 u91 91),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u63 (R u45 Z2398 45) 63),(R Z6628 u64 64),(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3501,Z7609,Z3501,Z3501⟩⟩,⟨⟨Z936,(R (R (R Z4776 u8 8) u72 72) u103 103),Z936,Z936⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5645,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2586 49),Z6840,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3710,(R (R Z7749 u44 44) u108 108),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R (R Z4002 u8 8) u72 72) u91 91),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1147 u88 88),(R (R Z4889 u8 8) u72 72),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1962,Z6148,Z1962,Z1962⟩,⟨(R u120 (R Z2889 u88 88) 120),Z7307,(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4268 u91 91),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1368,Z5230,Z1368,Z1368⟩,⟨(R Z2239 u108 108),Z6436,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u63 Z3229 63),(R (R Z7487 u64 64) u80 80),(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨(R (R u78 (R Z720 u77 77) 78) u80 80),Z4554,(R (R u78 (R Z720 u77 77) 78) u80 80),(R (R u78 (R Z720 u77 77) 78) u80 80)⟩,⟨(R u29 Z1509 29),(R Z5398 u106 106),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R (R Z2486 u80 80) u108 108),(R Z6688 u64 64),(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,⟨Z3564,(R Z7639 u88 88),Z3564,Z3564⟩⟩,⟨⟨Z991,(R (R Z4797 u8 8) u72 72),Z991,Z991⟩,⟨(R Z1762 u106 106),(R Z5717 u103 103),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2626,(R (R Z6866 u44 44) u108 108),Z2626,Z2626⟩,⟨Z3764,(R (R Z7780 u44 44) u108 108),Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3824,(R (R Z7828 u44 44) u108 108),(R u65 Z21 65)⟩,⟨Z1018,(R (R Z4821 u8 8) u72 72),Z1018,Z1018⟩,⟨Z1825,Z5956,Z1825,Z1825⟩,⟨Z2734,(R Z7074 u80 80),Z2734,Z2734⟩⟩,⟨⟨Z177,(R (R Z4030 u8 8) u72 72),Z177,Z177⟩,⟨Z1203,Z4960,Z1203,Z1203⟩,⟨Z2003,Z6244,Z2003,Z2003⟩,⟨Z2979,(R (R Z7378 u44 44) u108 108),Z2979,Z2979⟩⟩,⟨⟨Z519,(R Z4340 u103 103),Z519,Z519⟩,⟨(R u60 Z1423 60),Z5279,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u109 Z2320 109),Z6516,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3339,(R (R Z7524 u44 44) u108 108),Z3339,Z3339⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4655 u106 106),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u63 (R u29 Z1568 29) 63),(R Z5522 u91 91),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨Z2522,(R Z6789 u80 80),Z2522,Z2522⟩,⟨Z3619,(R (R Z7687 u64 64) u88 88),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3877,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u29 Z1044 29),(R (R (R Z4843 u8 8) u72 72) u91 91),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1863,Z6024,Z1863,Z1863⟩,⟨(R u120 Z2773 120),(R Z7114 u88 88),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R Z244 u77 77),Z4114,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1316,Z5003,Z1316,Z1316⟩,⟨(R u45 Z2084 45),(R (R (R Z6324 u44 44) u80 80) u108 108),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R (R Z3046 u124 124) u127 127),(R (R Z7423 u80 80) u88 88),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨(R Z562 u91 91),Z4428,(R Z562 u91 91),(R Z562 u91 91)⟩,⟨(R (R Z1461 u91 91) u124 124),Z5330,(R (R Z1461 u91 91) u124 124),(R (R Z1461 u91 91) u124 124)⟩,⟨(R u109 (R u78 Z2364 78) 109),Z6580,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3463,(R Z7570 u88 88),Z3463,Z3463⟩⟩,⟨⟨Z920,(R (R (R Z4744 u8 8) u72 72) u106 106),Z920,Z920⟩,⟨Z1639,(R Z5589 u91 91),Z1639,Z1639⟩,⟨(R u113 Z2553 113),(R (R (R Z6822 u44 44) u88 88) u108 108),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3677,Z7724,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z3984 u8 8) u72 72),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1117,(R (R (R Z4868 u8 8) u72 72) u103 103),Z1117,Z1117⟩,⟨Z1937,Z6092,Z1937,Z1937⟩,⟨(R (R Z2839 u103 103) u127 127),(R Z7171 u64 64),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R Z325 u8 8),(R Z4226 u106 106),(R Z325 u8 8),(R Z325 u8 8)⟩,⟨Z1345,Z5208,Z1345,Z1345⟩,⟨(R Z2211 u44 44),Z6388,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7457 u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z599,(R Z4506 u91 91),Z599,Z599⟩,⟨(R u93 Z1489 93),(R Z5365 u103 103),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2435,(R (R Z6644 u44 44) u108 108),Z2435,Z2435⟩,⟨Z3528,(R (R Z7616 u44 44) u108 108),Z3528,Z3528⟩⟩,⟨⟨Z960,(R (R Z4782 u8 8) u72 72),Z960,Z960⟩,⟨Z1725,(R Z5661 u91 91),Z1725,Z1725⟩,⟨(R u49 Z2590 49),Z6845,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3719,(R (R (R Z7753 u44 44) u64 64) u108 108),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4007 u8 8) u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1158,Z4923,Z1158,Z1158⟩,⟨Z1971,Z6164,Z1971,Z1971⟩,⟨(R u49 Z2895 49),(R (R Z7313 u44 44) u108 108),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z459,(R Z4282 u103 103),Z459,Z459⟩,⟨Z1380,Z5245,Z1380,Z1380⟩,⟨(R u45 Z2298 45),(R Z6452 u88 88),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R Z7494 u44 44) u108 108),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z729,(R Z4591 u103 103),Z729,Z729⟩,⟨(R u93 Z1530 93),(R Z5443 u91 91),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2505 49),Z6701,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3570,(R (R (R Z7645 u44 44) u88 88) u108 108),Z3570,Z3570⟩⟩,⟨⟨Z995,(R (R Z4802 u8 8) u72 72),Z995,Z995⟩,⟨Z1787,(R (R Z5725 u103 103) u106 106),Z1787,Z1787⟩,⟨(R u120 Z2660 120),(R (R Z6925 u44 44) u108 108),(R u120 Z2660 120),(R u120 Z2660 120)⟩,⟨Z3773,(R (R Z7798 u44 44) u108 108),Z3773,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3858,(R (R (R Z7832 u44 44) u64 64) u108 108),(R u65 Z25 65)⟩,⟨Z1025,(R (R Z4828 u8 8) u72 72),Z1025,Z1025⟩,⟨Z1834,Z5976,Z1834,Z1834⟩,⟨Z2752,(R Z7083 u88 88),Z2752,Z2752⟩⟩,⟨⟨(R Z188 u72 72),(R (R Z4043 u8 8) u72 72),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R (R Z1224 u8 8) u56 56),(R Z4971 u103 103),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨Z2035,Z6260,Z2035,Z2035⟩,⟨(R (R Z2995 u106 106) u124 124),(R (R (R Z7382 u44 44) u64 64) u108 108),(R (R Z2995 u106 106) u124 124),(R (R Z2995 u106 106) u124 124)⟩⟩,⟨⟨Z531,(R Z4374 u91 91),Z531,Z531⟩,⟨Z1427,(R Z5292 u106 106),Z1427,Z1427⟩,⟨(R u109 (R Z2328 u77 77) 109),(R Z6532 u64 64),(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨Z3357,(R (R Z7539 u44 44) u108 108),Z3357,Z3357⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4686,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1593 93),(R Z5526 u91 91),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2526 49),(R (R Z6799 u44 44) u108 108),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3635,(R (R Z7698 u44 44) u108 108),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3881,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u93 Z1082 93),(R (R Z4850 u8 8) u72 72),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1868 u108 108),(R Z6044 u80 80),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2777,(R (R Z7130 u44 44) u108 108),Z2777,Z2777⟩⟩,⟨⟨(R (R Z273 u8 8) u14 14),Z4194,(R (R Z273 u8 8) u14 14),(R (R Z273 u8 8) u14 14)⟩,⟨Z1327,Z5012,Z1327,Z1327⟩,⟨(R u109 Z2121 109),(R Z6340 u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R (R (R Z3050 u91 91) u124 124) u127 127),(R (R Z7431 u80 80) u88 88),(R (R (R Z3050 u91 91) u124 124) u127 127),(R (R (R Z3050 u91 91) u124 124) u127 127)⟩⟩,⟨⟨Z567,Z4462,Z567,Z567⟩,⟨(R Z1465 u124 124),Z5341,(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u45 Z2384 45),Z6596,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3470,(R (R Z7577 u64 64) u88 88),Z3470,Z3470⟩⟩,⟨⟨Z925,(R (R Z4768 u8 8) u72 72),Z925,Z925⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z5601 u106 106),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2557 113),Z6829,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3688,(R (R Z7734 u44 44) u108 108),Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z3991 u8 8) u72 72),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1127,(R (R Z4874 u8 8) u72 72),Z1127,Z1127⟩,⟨Z1946,(R Z6112 u80 80),Z1946,Z1946⟩,⟨(R u120 Z2871 120),(R (R Z7241 u44 44) u108 108),(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z4232,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1353,Z5212,Z1353,Z1353⟩,⟨Z2230,(R Z6404 u88 88),Z2230,Z2230⟩,⟨(R (R Z3181 u61 61) u64 64),(R Z7464 u80 80),(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z4520,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u93 Z1495 93),(R Z5374 u103 103),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R (R Z2460 u44 44) u64 64),(R (R (R Z6652 u44 44) u64 64) u108 108),(R (R Z2460 u44 44) u64 64),(R (R Z2460 u44 44) u64 64)⟩,⟨Z3542,Z7630,Z3542,Z3542⟩⟩,⟨⟨Z981,(R (R (R Z4787 u8 8) u72 72) u91 91),Z981,Z981⟩,⟨Z1735,(R Z5670 u91 91),Z1735,Z1735⟩,⟨(R u113 Z2604 113),Z6851,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3737,(R (R Z7769 u44 44) u108 108),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4014 u8 8) u72 72),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1170,Z4928,Z1170,Z1170⟩,⟨Z1975,(R Z6188 u88 88),Z1975,Z1975⟩,⟨(R u113 Z2933 113),Z7330,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z480 u14 14),Z4292,(R Z480 u14 14),(R Z480 u14 14)⟩,⟨Z1384,(R (R Z5251 u91 91) u106 106),Z1384,Z1384⟩,⟨(R u45 Z2303 45),(R (R (R Z6468 u44 44) u88 88) u108 108),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3306,(R Z7501 u88 88),Z3306,Z3306⟩⟩,⟨⟨Z750,Z4599,Z750,Z750⟩,⟨(R u93 (R u78 Z1534 78) 93),(R Z5449 u91 91),(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨(R u113 Z2509 113),(R Z6712 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3578,(R Z7661 u88 88),Z3578,Z3578⟩⟩,⟨⟨Z999,(R (R (R Z4806 u8 8) u72 72) u106 106),Z999,Z999⟩,⟨Z1801,(R Z5754 u106 106),Z1801,Z1801⟩,⟨(R u120 Z2667 120),Z7011,(R u120 Z2667 120),(R u120 Z2667 120)⟩,⟨Z3794,(R (R (R Z7802 u44 44) u64 64) u108 108),Z3794,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3863,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1035,(R (R Z4832 u8 8) u72 72),Z1035,Z1035⟩,⟨Z1847,Z5992,Z1847,Z1847⟩,⟨(R Z2757 u56 56),(R Z7095 u88 88),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R Z192 u72 72),Z4062,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R u29 Z1255 29),Z4981,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R (R Z2055 u8 8) u56 56),Z6280,(R (R Z2055 u8 8) u56 56),(R (R Z2055 u8 8) u56 56)⟩,⟨Z2999,(R Z7400 u80 80),Z2999,Z2999⟩⟩,⟨⟨Z543,Z4386,Z543,Z543⟩,⟨(R u60 Z1431 60),Z5313,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u45 Z2332 45),Z6548,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3382,(R (R Z7549 u44 44) u108 108),Z3382,Z3382⟩⟩,⟨⟨Z883,(R (R Z4736 u8 8) u72 72),Z883,Z883⟩,⟨Z1614,(R Z5544 u106 106),Z1614,Z1614⟩,⟨(R u49 Z2530 49),Z6807,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3645,Z7707,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3885,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1096,(R (R Z4854 u8 8) u72 72),Z1096,Z1096⟩,⟨(R u109 Z1905 109),Z6060,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2787,Z7147,Z2787,Z2787⟩⟩,⟨⟨(R u78 Z291 78),(R Z4207 u91 91),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1331,Z5023,Z1331,Z1331⟩,⟨(R Z2158 u44 44),Z6352,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u60 Z3061 60),(R (R (R Z7437 u44 44) u80 80) u108 108),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z577,(R Z4476 u91 91),Z577,Z577⟩,⟨(R u29 Z1473 29),Z5347,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u63 (R u45 Z2394 45) 63),Z6612,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3495,(R (R Z7590 u44 44) u108 108),Z3495,Z3495⟩⟩,⟨⟨Z931,(R (R (R Z4772 u8 8) u72 72) u91 91),Z931,Z931⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5612,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2576 49),Z6836,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3703,Z7742,Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z3995 u8 8) u72 72),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1143 u88 88),(R (R (R Z4881 u8 8) u72 72) u103 103),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1953,Z6128,Z1953,Z1953⟩,⟨(R u120 Z2878 120),(R (R (R Z7277 u44 44) u64 64) u108 108),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨(R u1 Z408 1),Z4256,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1357,Z5222,Z1357,Z1357⟩,⟨Z2235,Z6420,Z2235,Z2235⟩,⟨Z3206,(R (R (R Z7471 u44 44) u80 80) u108 108),Z3206,Z3206⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4532,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1502 29),Z5380,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R Z2482 u108 108),Z6668,(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3551,(R Z7635 u88 88),Z3551,Z3551⟩⟩,⟨⟨(R Z986 u91 91),(R (R (R Z4791 u8 8) u72 72) u103 103),(R Z986 u91 91),(R Z986 u91 91)⟩,⟨Z1751,(R (R (R Z5680 u91 91) u103 103) u106 106),Z1751,Z1751⟩,⟨(R u113 Z2614 113),Z6859,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3759,(R (R Z7776 u44 44) u108 108),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),(R (R (R Z4018 u8 8) u72 72) u103 103),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1193,Z4935,Z1193,Z1193⟩,⟨Z1983,Z6204,Z1983,Z1983⟩,⟨Z2946,Z7347,Z2946,Z2946⟩⟩,⟨⟨(R u78 Z496 78),Z4318,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1415,(R Z5261 u106 106),Z1415,Z1415⟩,⟨(R u45 Z2310 45),(R Z6484 u88 88),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3319,(R Z7509 u88 88),Z3319,Z3319⟩⟩,⟨⟨(R (R Z774 u77 77) u80 80),Z4615,(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,⟨(R u29 Z1554 29),(R Z5465 u103 103),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2513 113),(R (R Z6757 u44 44) u108 108),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3593,(R (R (R Z7669 u44 44) u88 88) u108 108),Z3593,Z3593⟩⟩,⟨⟨Z1003,(R (R Z4813 u8 8) u72 72),Z1003,Z1003⟩,⟨(R Z1814 u103 103),(R Z5772 u106 106),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2681,Z7064,Z2681,Z2681⟩,⟨Z3810,Z7808,Z3810,Z3810⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3820,(R (R (R Z7822 u44 44) u64 64) u108 108),(R u1 Z18 1)⟩,⟨Z1008,(R (R (R Z4818 u8 8) u72 72) u103 103),Z1008,Z1008⟩,⟨Z1821,(R (R Z5821 u103 103) u106 106),Z1821,Z1821⟩,⟨(R u113 Z2719 113),(R Z7071 u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z167 u8 8),(R (R (R Z4024 u8 8) u72 72) u106 106),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R Z1199 u88 88),Z4955,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1996,Z6224,Z1996,Z1996⟩,⟨(R u60 Z2959 60),(R (R Z7370 u44 44) u108 108),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z513,Z4330,Z513,Z513⟩,⟨(R u60 Z1420 60),Z5272,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u109 Z2316 109),Z6500,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3331,Z7516,Z3331,Z3331⟩⟩,⟨⟨Z796,(R Z4643 u103 103),Z796,Z796⟩,⟨(R u29 Z1565 29),(R Z5474 u106 106),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2518 113),(R Z6785 u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3615,(R (R Z7684 u64 64) u88 88),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z35,Z3874,Z35,Z35⟩,⟨(R Z1040 u88 88),(R (R (R Z4840 u8 8) u72 72) u91 91),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1856,Z6012,Z1856,Z1856⟩,⟨Z2770,(R Z7110 u88 88),Z2770,Z2770⟩⟩,⟨⟨(R u65 Z227 65),Z4078,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1304 u91 91),(R (R Z4995 u91 91) u106 106),(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨(R u120 Z2073 120),(R Z6316 u80 80),(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u60 Z3007 60),(R Z7412 u80 80),(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩,⟨⟨(R Z559 u91 91),(R Z4422 u91 91),(R Z559 u91 91),(R Z559 u91 91)⟩,⟨Z1453,Z5321,Z1453,Z1453⟩,⟨(R u109 Z2358 109),(R Z6568 u64 64),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3434,(R Z7565 u64 64),Z3434,Z3434⟩⟩,⟨⟨Z905,(R (R Z4741 u8 8) u72 72),Z905,Z905⟩,⟨(R Z1630 u64 64),(R Z5560 u103 103),(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R u113 Z2550 113),(R Z6818 u88 88),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3672,(R (R Z7715 u44 44) u108 108),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z3976 u8 8) u72 72),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1111,(R (R Z4862 u8 8) u72 72),Z1111,Z1111⟩,⟨Z1927,Z6080,Z1927,Z1927⟩,⟨(R Z2810 u56 56),(R (R (R Z7157 u44 44) u64 64) u108 108),(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨Z318,Z4219,Z318,Z318⟩,⟨Z1342,(R Z5196 u91 91),Z1342,Z1342⟩,⟨Z2205,(R (R Z6376 u44 44) u108 108),Z2205,Z2205⟩,⟨(R (R u60 (R Z3078 u44 44) 60) u64 64),(R Z7449 u80 80),(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩⟩,⟨⟨(R Z591 u44 44),(R (R Z4488 u91 91) u106 106),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u93 Z1485 93),(R Z5357 u91 91),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2409 109),(R (R Z6632 u44 44) u108 108),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3503,(R Z7611 u64 64),Z3503,Z3503⟩⟩,⟨⟨Z941,(R (R (R Z4777 u8 8) u72 72) u106 106),Z941,Z941⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5654 u91 91),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2587 49),(R (R Z6841 u44 44) u108 108),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3713,(R (R Z7750 u44 44) u108 108),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R Z4004 u8 8) u72 72) u91 91),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1148,(R (R Z4892 u8 8) u72 72),Z1148,Z1148⟩,⟨Z1963,Z6152,Z1963,Z1963⟩,⟨(R u120 (R Z2890 u88 88) 120),(R Z7308 u88 88),(R u120 (R Z2890 u88 88) 120),(R u120 (R Z2890 u88 88) 120)⟩⟩,⟨⟨(R u65 Z441 65),Z4274,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1369,Z5236,Z1369,Z1369⟩,⟨(R Z2240 u108 108),Z6440,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R Z7488 u64 64) u80 80),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R u78 (R Z721 u77 77) 78) u80 80),Z4556,(R (R u78 (R Z721 u77 77) 78) u80 80),(R (R u78 (R Z721 u77 77) 78) u80 80)⟩,⟨(R u93 Z1527 93),(R Z5401 u106 106),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R (R Z2487 u80 80) u108 108),Z6692,(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,⟨Z3566,(R Z7640 u88 88),Z3566,Z3566⟩⟩,⟨⟨Z992,(R (R Z4799 u8 8) u72 72),Z992,Z992⟩,⟨(R Z1763 u106 106),(R Z5718 u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2628,(R (R Z6867 u44 44) u108 108),Z2628,Z2628⟩,⟨Z3765,(R (R (R Z7781 u44 44) u64 64) u108 108),Z3765,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3825,(R (R (R Z7829 u44 44) u64 64) u108 108),(R u65 Z22 65)⟩,⟨Z1019,(R (R Z4824 u8 8) u72 72),Z1019,Z1019⟩,⟨Z1828,Z5960,Z1828,Z1828⟩,⟨Z2742,(R Z7077 u80 80),Z2742,Z2742⟩⟩,⟨⟨Z181,(R (R Z4031 u8 8) u72 72),Z181,Z181⟩,⟨Z1206,Z4966,Z1206,Z1206⟩,⟨Z2030,(R Z6248 u88 88),Z2030,Z2030⟩,⟨Z2990,(R (R Z7379 u44 44) u108 108),Z2990,Z2990⟩⟩,⟨⟨Z522,Z4350,Z522,Z522⟩,⟨Z1424,Z5283,Z1424,Z1424⟩,⟨(R u109 Z2322 109),Z6520,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3341,Z7525,Z3341,Z3341⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4666 u106 106),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u63 (R u29 Z1569 29) 63),(R Z5523 u91 91),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u49 Z2523 49),Z6793,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3620,(R (R Z7690 u44 44) u108 108),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3878,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u93 Z1070 93),(R (R (R Z4844 u8 8) u72 72) u91 91),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1865 u108 108),(R Z6028 u64 64),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u120 Z2774 120),(R Z7116 u88 88),(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨Z247,Z4115,Z247,Z247⟩,⟨Z1321,(R Z5005 u106 106),Z1321,Z1321⟩,⟨(R u45 Z2089 45),(R Z6328 u80 80),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R (R (R Z3047 u91 91) u124 124) u127 127),(R (R Z7426 u80 80) u88 88),(R (R (R Z3047 u91 91) u124 124) u127 127),(R (R (R Z3047 u91 91) u124 124) u127 127)⟩⟩,⟨⟨(R Z563 u91 91),Z4434,(R Z563 u91 91),(R Z563 u91 91)⟩,⟨(R (R Z1462 u91 91) u124 124),(R Z5332 u103 103),(R (R Z1462 u91 91) u124 124),(R (R Z1462 u91 91) u124 124)⟩,⟨(R u109 (R u78 Z2365 78) 109),Z6584,(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,⟨Z3464,(R (R (R Z7571 u44 44) u88 88) u108 108),Z3464,Z3464⟩⟩,⟨⟨Z921,(R (R Z4745 u8 8) u72 72),Z921,Z921⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z5593 u91 91),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2554 113),(R Z6823 u88 88),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3680,Z7730,Z3680,Z3680⟩⟩⟩,⟨⟨⟨Z88,(R (R Z3986 u8 8) u72 72),Z88,Z88⟩,⟨Z1119,(R (R (R Z4869 u8 8) u72 72) u106 106),Z1119,Z1119⟩,⟨Z1940,Z6096,Z1940,Z1940⟩,⟨(R u120 Z2867 120),(R (R Z7181 u44 44) u108 108),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z340,(R Z4227 u106 106),Z340,Z340⟩,⟨Z1347,Z5209,Z1347,Z1347⟩,⟨(R Z2212 u44 44),Z6392,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3158,(R (R (R Z7461 u44 44) u80 80) u108 108),Z3158,Z3158⟩⟩,⟨⟨Z605,(R Z4507 u91 91),Z605,Z605⟩,⟨(R u93 Z1490 93),Z5368,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R Z2456 u44 44) u64 64),(R (R Z6645 u44 44) u108 108),(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,⟨Z3530,(R (R (R Z7617 u44 44) u64 64) u108 108),Z3530,Z3530⟩⟩,⟨⟨Z968,(R (R Z4784 u8 8) u72 72),Z968,Z968⟩,⟨Z1729,(R (R Z5664 u91 91) u103 103),Z1729,Z1729⟩,⟨(R u49 Z2591 49),Z6848,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3722,Z7754,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4008 u8 8) u72 72),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1161,Z4924,Z1161,Z1161⟩,⟨Z1972,(R Z6168 u64 64),Z1972,Z1972⟩,⟨(R u113 Z2921 113),Z7314,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z469,(R Z4284 u103 103),Z469,Z469⟩,⟨Z1381,(R Z5247 u91 91),Z1381,Z1381⟩,⟨(R u45 Z2299 45),(R Z6456 u88 88),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u63 (R Z3237 u61 61) 63),Z7495,(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨Z733,(R Z4592 u103 103),Z733,Z733⟩,⟨(R u93 Z1531 93),(R Z5444 u91 91),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2506 113),Z6704,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3572,(R (R (R Z7653 u44 44) u88 88) u108 108),Z3572,Z3572⟩⟩,⟨⟨Z996,(R (R Z4803 u8 8) u72 72),Z996,Z996⟩,⟨Z1788,(R Z5727 u103 103),Z1788,Z1788⟩,⟨(R u120 Z2661 120),(R Z6935 u80 80),(R u120 Z2661 120),(R u120 Z2661 120)⟩,⟨Z3774,(R (R Z7799 u44 44) u108 108),Z3774,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3859,(R Z7847 u64 64),(R u65 Z26 65)⟩,⟨Z1029,(R (R Z4829 u8 8) u72 72),Z1029,Z1029⟩,⟨Z1837,Z5980,Z1837,Z1837⟩,⟨Z2753,Z7084,Z2753,Z2753⟩⟩,⟨⟨(R Z189 u72 72),(R (R Z4044 u8 8) u72 72),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R (R Z1226 u8 8) u56 56),(R Z4972 u106 106),(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨Z2041,(R (R Z6268 u44 44) u108 108),Z2041,Z2041⟩,⟨(R (R Z2996 u106 106) u124 124),(R Z7396 u64 64),(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨Z536,Z4378,Z536,Z536⟩,⟨(R u60 Z1428 60),(R Z5296 u106 106),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨Z2329,Z6536,Z2329,Z2329⟩,⟨Z3359,(R (R Z7546 u44 44) u108 108),Z3359,Z3359⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4687,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1604 u91 91) u127 127),Z5537,(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨(R u49 Z2527 49),Z6800,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3639,Z7702,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3882,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u93 Z1083 93),(R (R (R Z4851 u8 8) u72 72) u103 103),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1869 u108 108),Z6048,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2778,Z7134,Z2778,Z2778⟩⟩,⟨⟨(R u78 Z281 78),Z4198,(R u78 Z281 78),(R u78 Z281 78)⟩,⟨Z1328,Z5019,Z1328,Z1328⟩,⟨(R u109 Z2122 109),(R Z6344 u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R (R Z3051 u91 91) u127 127),(R (R Z7432 u80 80) u88 88),(R (R Z3051 u91 91) u127 127),(R (R Z3051 u91 91) u127 127)⟩⟩,⟨⟨Z570,Z4463,Z570,Z570⟩,⟨(R u29 Z1468 29),Z5342,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u63 (R u45 Z2385 45) 63),(R Z6600 u64 64),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3488,(R (R Z7581 u44 44) u108 108),Z3488,Z3488⟩⟩,⟨⟨Z926,(R (R Z4769 u8 8) u72 72),Z926,Z926⟩,⟨(R (R Z1658 u80 80) u88 88),Z5603,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2558 113),Z6831,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3689,Z7735,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z3992 u8 8) u72 72),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1131,(R (R (R (R Z4876 u8 8) u72 72) u103 103) u106 106),Z1131,Z1131⟩,⟨Z1948,Z6116,Z1948,Z1948⟩,⟨(R u120 Z2872 120),(R Z7256 u64 64),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4246,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1354,Z5213,Z1354,Z1354⟩,⟨Z2231,Z6408,Z2231,Z2231⟩,⟨(R (R Z3182 u61 61) u64 64),(R (R (R Z7468 u44 44) u80 80) u108 108),(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R Z4526 u106 106),(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u93 Z1497 93),(R Z5375 u106 106),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R (R Z2461 u44 44) u64 64),Z6656,(R (R Z2461 u44 44) u64 64),(R (R Z2461 u44 44) u64 64)⟩,⟨Z3545,(R Z7631 u64 64),Z3545,Z3545⟩⟩,⟨⟨(R Z983 u91 91),(R (R Z4788 u8 8) u72 72),(R Z983 u91 91),(R Z983 u91 91)⟩,⟨Z1736,(R (R Z5672 u91 91) u103 103),Z1736,Z1736⟩,⟨(R u113 Z2605 113),(R (R Z6856 u44 44) u108 108),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3739,Z7770,Z3739,Z3739⟩⟩⟩,⟨⟨⟨Z139,(R (R Z4015 u8 8) u72 72),Z139,Z139⟩,⟨Z1172,(R Z4929 u103 103),Z1172,Z1172⟩,⟨Z1976,Z6192,Z1976,Z1976⟩,⟨(R u113 Z2934 113),(R (R (R Z7336 u44 44) u88 88) u108 108),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u78 Z486 78),Z4306,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1385,(R Z5256 u91 91),Z1385,Z1385⟩,⟨(R u45 Z2305 45),(R Z6472 u88 88),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R u120 Z3310 120),(R Z7503 u88 88),(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩,⟨⟨(R (R Z771 u77 77) u80 80),Z4600,(R (R Z771 u77 77) u80 80),(R (R Z771 u77 77) u80 80)⟩,⟨(R u93 Z1535 93),(R Z5457 u106 106),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2510 113),Z6723,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3579,(R Z7662 u88 88),Z3579,Z3579⟩⟩,⟨⟨Z1000,(R (R Z4807 u8 8) u72 72),Z1000,Z1000⟩,⟨Z1811,(R Z5762 u103 103),Z1811,Z1811⟩,⟨Z2670,(R (R Z7017 u44 44) u108 108),Z2670,Z2670⟩,⟨Z3795,Z7803,Z3795,Z3795⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3864,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1036 u88 88),(R (R Z4833 u8 8) u72 72),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1848,Z5996,Z1848,Z1848⟩,⟨(R u120 Z2762 120),Z7105,(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨(R Z193 u72 72),Z4066,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1278,(R Z4984 u106 106),Z1278,Z1278⟩,⟨(R (R Z2056 u8 8) u56 56),Z6288,(R (R Z2056 u8 8) u56 56),(R (R Z2056 u8 8) u56 56)⟩,⟨(R u63 (R u60 Z3000 60) 63),(R (R (R Z7404 u44 44) u80 80) u108 108),(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨Z545,Z4387,Z545,Z545⟩,⟨(R u60 Z1432 60),Z5314,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u45 Z2334 45),Z6552,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3385,(R (R Z7550 u44 44) u108 108),Z3385,Z3385⟩⟩,⟨⟨Z894,(R (R Z4737 u8 8) u72 72),Z894,Z894⟩,⟨Z1620,Z5545,Z1620,Z1620⟩,⟨(R u49 Z2531 49),(R (R Z6811 u44 44) u108 108),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3649,Z7709,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3886,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1099,(R (R Z4857 u8 8) u72 72),Z1099,Z1099⟩,⟨(R u109 Z1906 109),Z6064,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u63 Z2801 63),(R (R Z7152 u44 44) u108 108),(R u63 Z2801 63),(R u63 Z2801 63)⟩⟩,⟨⟨(R u78 Z293 78),(R Z4208 u91 91),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1332,(R Z5030 u103 103),Z1332,Z1332⟩,⟨(R Z2159 u44 44),(R Z6356 u88 88),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u60 Z3067 60),(R Z7438 u80 80),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z579,(R Z4480 u91 91),Z579,Z579⟩,⟨(R u29 Z1475 29),Z5350,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2395 45),Z6616,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3496,(R (R Z7598 u44 44) u108 108),Z3496,Z3496⟩⟩,⟨⟨Z932,(R (R Z4773 u8 8) u72 72),Z932,Z932⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5615,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2577 49),Z6837,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3704,Z7743,Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z3998 u8 8) u72 72),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1144 u88 88),(R (R (R Z4883 u8 8) u72 72) u106 106),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1954,Z6132,Z1954,Z1954⟩,⟨(R u120 Z2880 120),(R (R Z7295 u80 80) u88 88),(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨(R u1 Z420 1),Z4258,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1358,(R Z5223 u91 91),Z1358,Z1358⟩,⟨(R Z2236 u108 108),(R (R Z6424 u44 44) u108 108),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3207,(R (R (R Z7472 u44 44) u80 80) u108 108),Z3207,Z3207⟩⟩,⟨⟨(R u78 Z714 78),Z4546,(R u78 Z714 78),(R u78 Z714 78)⟩,⟨(R u29 Z1504 29),(R Z5382 u103 103),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R (R Z2483 u80 80) u108 108),(R Z6672 u64 64),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,⟨Z3555,(R (R (R Z7636 u44 44) u88 88) u108 108),Z3555,Z3555⟩⟩,⟨⟨(R Z988 u91 91),(R (R (R Z4792 u8 8) u72 72) u106 106),(R Z988 u91 91),(R Z988 u91 91)⟩,⟨(R Z1759 u106 106),(R (R Z5685 u91 91) u103 103),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2615 113),(R Z6862 u64 64),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3760,(R (R Z7777 u44 44) u108 108),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),(R (R (R Z4019 u8 8) u72 72) u103 103),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R Z1195 u88 88),Z4939,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1984,(R (R Z6208 u44 44) u108 108),Z1984,Z1984⟩,⟨(R u60 Z2947 60),Z7350,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R u78 Z497 78),(R Z4322 u91 91),(R u78 Z497 78),(R u78 Z497 78)⟩,⟨Z1416,Z5262,Z1416,Z1416⟩,⟨(R (R u45 Z2312 45) u61 61),(R Z6485 u88 88),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3320,(R (R Z7511 u64 64) u88 88),Z3320,Z3320⟩⟩,⟨⟨(R Z776 u77 77),Z4616,(R Z776 u77 77),(R Z776 u77 77)⟩,⟨(R u29 Z1555 29),(R Z5466 u106 106),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2514 113),(R (R Z6772 u44 44) u108 108),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3594,(R (R (R Z7670 u44 44) u88 88) u108 108),Z3594,Z3594⟩⟩,⟨⟨Z1004,(R (R (R Z4814 u8 8) u72 72) u91 91),Z1004,Z1004⟩,⟨Z1815,Z5781,Z1815,Z1815⟩,⟨(R u49 Z2682 49),Z7066,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3811,(R (R Z7818 u44 44) u108 108),Z3811,Z3811⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30237 ok30237)
