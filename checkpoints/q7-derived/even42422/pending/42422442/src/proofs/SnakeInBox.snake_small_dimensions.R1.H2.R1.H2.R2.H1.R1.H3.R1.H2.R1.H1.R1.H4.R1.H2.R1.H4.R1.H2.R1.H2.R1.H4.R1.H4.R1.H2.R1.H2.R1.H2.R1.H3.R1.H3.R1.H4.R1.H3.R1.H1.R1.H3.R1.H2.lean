import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H3_R1_H1_R1_H3_R1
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
private def s27800 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3449251) (lf 57349) (lf 57349)) (node (lf 11745452171) (lf 8855211860285916020764) (lf 11745452171) (lf 11745452171)) (node (lf 1679563) (lf 1130531059751780372) (lf 1679563) (lf 1679563)) (node (lf 140203907735783) (lf 90163711967268) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 7453250302387237781643) (lf 918841536836894748) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 7717969971) (lf 9371756731943835041836) (lf 7717969971) (lf 7717969971)) (node (lf 12544308438262509879316) (lf 1130531063107223622) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16577880247) (lf 891820483057057840) (lf 16577880247) (lf 16577880247))) (node (node (lf 117108257235077) (lf 1008911876090257472) (lf 117108257235077) (lf 117108257235077)) (node (lf 499763) (lf 7527136372163099492404) (lf 499763) (lf 499763)) (node (lf 761941) (lf 8707745983091911983112) (lf 761941) (lf 761941)) (node (lf 3219847) (lf 1153051255569743952) (lf 3219847) (lf 3219847))) (node (node (lf 4362313753) (lf 7895981166252251250712) (lf 4362313753) (lf 4362313753)) (node (lf 140750441922748) (lf 8265096218100487585864) (lf 140750441922748) (lf 140750441922748)) (node (lf 7047274567) (lf 1062930883168305172) (lf 7047274567) (lf 7047274567)) (lf 3227973))) (node (node (node (lf 1597579) (lf 3539327) (lf 1597579) (lf 1597579)) (node (lf 90673421238059478307602444) (lf 8855247889082935050268) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 100344827939109294114947140) (lf 137999849750566) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 62129856946225) (lf 1153011673150717988) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 13758734477) (lf 864785690750451747) (lf 13758734477) (lf 13758734477)) (node (lf 64325255864357) (lf 8265060173910305767468) (lf 64325255864357) (lf 64325255864357)) (node (lf 14430134471) (lf 630578717843881992) (lf 14430134471) (lf 14430134471)) (node (lf 17248985321) (lf 1153049056546455600) (lf 17248985321) (lf 17248985321))) (node (node (lf 84023517546404981246148614) (lf 1144024264971190339) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1466523) (lf 9371954894725486215220) (lf 1466523) (lf 1466523)) (node (lf 8523604055) (lf 9076861008551869251592) (lf 8523604055) (lf 8523604055)) (lf 3391763)) (node (node (lf 99517413499013) (lf 7527082313574408159256) (lf 99517413499013) (lf 99517413499013)) (node (lf 46734412128261) (lf 8855446078252865290324) (lf 46734412128261) (lf 46734412128261)) (node (lf 1908841) (lf 8560036930209727168534) (lf 1908841) (lf 1908841)) (lf 3440973))) (node (node (node (lf 11074183301) (lf 864774695835664408) (lf 11074183301) (lf 11074183301)) (node (lf 61026184060943) (lf 7527172387765978988572) (lf 61026184060943) (lf 61026184060943)) (node (lf 1062970472097415308) (lf 138001863180336) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 132507192107241) (lf 9003074047650059616292) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 9597722761) (lf 1008901980485607470) (lf 9597722761) (lf 9597722761)) (node (lf 1499191) (lf 8264952088618760306734) (lf 1499191) (lf 1499191)) (node (lf 15101239449) (lf 8707538817509052563464) (lf 15101239449) (lf 15101239449)) (node (lf 14093889002893308969022) (lf 130849266335800) (lf 14093889002893308969022) (lf 14093889002893308969022))) (node (node (lf 1677910025) (lf 1008923977362178134) (lf 1677910025) (lf 1677910025)) (node (lf 12953559221) (lf 8265096208204882935862) (lf 12953559221) (lf 12953559221)) (node (lf 106994141370981130044981282) (lf 7231862345302922264590) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3375405)) (node (node (lf 1035927981531652258) (lf 8265006119719660945432) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 15503794375) (lf 882790748243132424) (lf 15503794375) (lf 15503794375)) (node (lf 1941613) (lf 7305793441184017317910) (lf 1941613) (lf 1941613)) (lf 3359067))) (node (node (node (lf 13355901063) (lf 1080971123154092056) (lf 13355901063) (lf 13355901063)) (node (lf 8781505959233624260750) (lf 9371954881531346681884) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1513271052884082760) (lf 138001997414456) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 7852433461) (lf 1153012772662345766) (lf 7852433461) (lf 7852433461))) (node (node (lf 29139004497941) (lf 1008906383028650038) (lf 29139004497941) (lf 29139004497941)) (node (lf 1107989974220161190) (lf 8855337970971087274030) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1810587) (lf 882780298319101960) (lf 1810587) (lf 1810587)) (node (lf 8657969217) (lf 1107993268392165444) (lf 8657969217) (lf 8657969217))) (node (node (lf 1946329101) (lf 6641530511643681980440) (lf 1946329101) (lf 1946329101)) (node (lf 1040447) (lf 8265060184905422045248) (lf 1040447) (lf 1040447)) (node (lf 7315726437) (lf 882786895388868628) (lf 7315726437) (lf 7315726437)) (lf 3506487)) (node (node (lf 7046832165) (lf 9371900836136794882072) (lf 7046832165) (lf 7046832165)) (node (lf 12101424440460528091144) (lf 1130511268005314572) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 1080994218402152652) (lf 1153003976569520150) (lf 1080994218402152652) (lf 1080994218402152652)) (lf 3359083)))) (node (node (node (node (lf 548883) (lf 3391869) (lf 548883) (lf 548883)) (node (lf 26941055131685) (lf 7084333436405832597532) (lf 26941055131685) (lf 26941055131685)) (node (lf 1663115) (lf 1130511268676403222) (lf 1663115) (lf 1663115)) (node (lf 140203907735727) (lf 1044925280483147812) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 42334217805837) (lf 963856087936163868) (lf 42334217805837) (lf 42334217805837)) (node (lf 16308936883) (lf 7379562415175108132908) (lf 16308936883) (lf 16308936883)) (node (lf 117112149942421) (lf 1153059506604736582) (lf 117112149942421) (lf 117112149942421)) (node (lf 16577781943) (lf 1153029265336860720) (lf 16577781943) (lf 16577781943))) (node (node (lf 117110136348821) (lf 1080971125838446656) (lf 117110136348821) (lf 117110136348821)) (node (lf 417835) (lf 8855301945472603127860) (lf 417835) (lf 417835)) (node (lf 761885) (lf 8560181037701221892104) (lf 761885) (lf 761885)) (lf 3318163)) (node (node (lf 319523) (lf 6641611576436974796824) (lf 319523) (lf 319523)) (node (lf 565315) (lf 8855446071655795523656) (lf 565315) (lf 565315)) (node (lf 6912794663) (lf 6125057705276382412822) (lf 6912794663) (lf 6912794663)) (lf 3211591))) (node (node (node (lf 1089541) (lf 878287699444989976) (lf 1089541) (lf 1089541)) (node (lf 130304812884133) (lf 7527091322972686172188) (lf 130304812884133) (lf 130304812884133)) (node (lf 100344827939107644646129676) (lf 1130511269750145062) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 70926084202577) (lf 9002893903664964468772) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 7527046286980775231620) (lf 900814488306475052) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 93091568025198314593337380) (lf 8855392013067104190508) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14430036119) (lf 666607514862911496) (lf 14430036119) (lf 14430036119)) (node (lf 140753999134952) (lf 1153052355081388080) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 118207768879239) (lf 1008918477656555596) (lf 118207768879239) (lf 118207768879239)) (node (lf 2056347) (lf 7822284278442500816950) (lf 2056347) (lf 2056347)) (node (lf 17114603743) (lf 675616915288408076) (lf 17114603743) (lf 17114603743)) (lf 3391773)) (node (node (lf 1026919682631049378) (lf 8855247886883911794712) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 112713432342661) (lf 9371954913417183887446) (lf 112713432342661) (lf 112713432342661)) (node (lf 132506789404873) (lf 1044917583901753366) (lf 132506789404873) (lf 132506789404873)) (lf 3211601))) (node (node (node (lf 4764803079) (lf 918817891968114712) (lf 4764803079) (lf 4764803079)) (node (lf 91276186993368266130636814) (lf 7822338307344378200092) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 130856783528134) (lf 16844980272) (lf 130856783528134) (lf 130856783528134)) (node (lf 1153054011731837160) (lf 91264834207782) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1163404) (lf 864790095440904244) (lf 1163404) (lf 1163404)) (node (lf 65424767508503) (lf 7379517380278345973806) (lf 65424767508503) (lf 65424767508503)) (node (lf 1843401) (lf 738665111048454152) (lf 1843401) (lf 1843401)) (node (lf 9445881521099734106334) (lf 1153049056546455608) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 3825410069) (lf 1080987063388209187) (lf 3825410069) (lf 3825410069)) (node (lf 12685058205) (lf 8855401025763917086774) (lf 12685058205) (lf 12685058205)) (node (lf 1876163) (lf 9002749776382260445198) (lf 1876163) (lf 1876163)) (lf 3506477)) (node (node (lf 3288653861) (lf 7822320290746845429784) (lf 3288653861) (lf 3288653861)) (node (lf 1646665) (lf 1044920334828765192) (lf 1646665) (lf 1646665)) (node (lf 7584194605) (lf 8781532967083465801750) (lf 7584194605) (lf 7584194605)) (lf 3490139))) (node (node (node (lf 9740205143286557491204) (lf 878296495806578716) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 4362477615) (lf 7379481350381815316524) (lf 4362477615) (lf 4362477615)) (node (lf 5839167571) (lf 129752774836280) (lf 5839167571) (lf 5839167571)) (node (lf 16443547829) (lf 9076843010646034153510) (lf 16443547829) (lf 16443547829))) (node (node (lf 46732801187861) (lf 900827140743299136) (lf 46732801187861) (lf 46732801187861)) (node (lf 9076653868811560468630) (lf 8855355985369596788782) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1826971) (lf 1062924286098276360) (lf 1826971) (lf 1826971)) (node (lf 17249067233) (lf 8781713136357328388164) (lf 17249067233) (lf 17249067233))) (node (node (lf 990878240020267148) (lf 7526974227183351070744) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12819292335) (lf 8265096213702441074752) (lf 12819292335) (lf 12819292335)) (node (lf 7852564549) (lf 882786895388934164) (lf 7852564549) (lf 7852564549)) (lf 3391803)) (node (node (lf 3825606665) (lf 8855446045267516456984) (lf 3825606665) (lf 3825606665)) (node (lf 15638012103) (lf 1044920335097200652) (lf 15638012103) (lf 15638012103)) (node (lf 1067481769849749676) (lf 9445777883324803252246) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 3244399)))) (node (node (node (node (lf 1204357) (lf 3506557) (lf 1204357) (lf 1204357)) (node (lf 59926672416805) (lf 7895990175650529263644) (lf 59926672416805) (lf 59926672416805)) (node (lf 44535388921869) (lf 90170355810340) (lf 44535388921869) (lf 44535388921869)) (node (lf 17114718439) (lf 1107975676205858852) (lf 17114718439) (lf 17114718439))) (node (node (lf 13758472331) (lf 1008913529384468508) (lf 13758472331) (lf 13758472331)) (node (lf 8929043885775664726162) (lf 8265006130714777223212) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 134704470204565) (lf 140754333728848) (lf 134704470204565) (lf 134704470204565)) (node (lf 140204310192311) (lf 127550328799280) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 7822230220957683957892) (lf 918844288233209928) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1548459) (lf 8855337974269622157364) (lf 1548459) (lf 1548459)) (node (lf 14832804045) (lf 1044909887320621064) (lf 14832804045) (lf 14832804045)) (lf 3514795)) (node (node (lf 1400995) (lf 7527055291976643887128) (lf 1400995) (lf 1400995)) (node (lf 1614019) (lf 8855392030659290234956) (lf 1614019) (lf 1614019)) (node (lf 15638257831) (lf 7305649325995941199894) (lf 15638257831) (lf 15638257831)) (lf 3375433))) (node (node (node (lf 4630683653) (lf 810737553325326360) (lf 4630683653) (lf 4630683653)) (node (lf 1062952877763674276) (lf 9371765730346996776988) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 121509793800333) (lf 1044926383417786406) (lf 121509793800333) (lf 121509793800333)) (node (lf 62129722695729) (lf 1098968476817162276) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1215997189164187654) (lf 963864884029186092) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 99517816152213) (lf 8855446056262632734764) (lf 99517816152213) (lf 99517816152213)) (node (lf 14430150857) (lf 8559955857719852957704) (lf 14430150857) (lf 14430150857)) (node (lf 8658002029) (lf 1044942872669356088) (lf 8658002029) (lf 8658002029))) (node (node (lf 963853893275631750) (lf 1080976073842098252) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 4362575917) (lf 9371810780636921724982) (lf 4362575917) (lf 4362575917)) (node (lf 1843297) (lf 1152998479011184652) (lf 1843297) (lf 1843297)) (lf 3359007)) (node (node (lf 1368103) (lf 7527091320773662916632) (lf 1368103) (lf 1368103)) (node (lf 8412634141899923931268) (lf 698136016694919176) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7449976939) (lf 1153003976569258006) (lf 7449976939) (lf 7449976939)) (lf 3424597))) (node (node (node (lf 9597689991) (lf 954870333587488792) (lf 9597689991) (lf 9597689991)) (node (lf 91277957943850287122137102) (lf 9371864809538799108124) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 130856783495310) (lf 138004547862576) (lf 130856783495310) (lf 130856783495310)) (node (lf 140753663525096) (lf 1098969576328527910) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 10109185075051545919507) (lf 918833285130903604) (lf 10109185075051545919507) (lf 10109185075051545919507)) (node (lf 93696104730989123407855654) (lf 7527136368864564609070) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 761931) (lf 747672308692598792) (lf 761931) (lf 761931)) (node (lf 9408965512754617893054) (lf 891820483728162884) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 10268893333) (lf 1144037459110920227) (lf 10268893333) (lf 10268893333)) (node (lf 4362592303) (lf 7527172407557188288576) (lf 4362592303) (lf 4362592303)) (node (lf 1892547) (lf 8707538824106122330132) (lf 1892547) (lf 1892547)) (lf 3457327)) (node (node (lf 3825606695) (lf 9371846792941266337816) (lf 3825606695) (lf 3825606695)) (node (lf 57729796874311) (lf 1130481581190922252) (lf 57729796874311) (lf 57729796874311)) (node (lf 110016382146554406048989228) (lf 891795194960723990) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3473761))) (node (node (node (lf 10268778629) (lf 810733699330375708) (lf 10268778629) (lf 10268778629)) (node (lf 7583703085) (lf 8264925065921484406828) (lf 7583703085) (lf 7583703085)) (node (lf 16309215443) (lf 107762542051396) (lf 16309215443) (lf 16309215443)) (node (lf 69826975260759) (lf 108856349229104) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 99516071190675) (lf 954868685058244672) (lf 99516071190675) (lf 99516071190675)) (node (lf 4362543159) (lf 8855401021365870575662) (lf 4362543159) (lf 4362543159)) (node (lf 2056395) (lf 891787497708126216) (lf 2056395) (lf 2056395)) (node (lf 141304358772929) (lf 1098987168514834502) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 188431) (lf 8855139800492854706200) (lf 188431) (lf 188431)) (node (lf 1581121) (lf 8855401031261475225664) (lf 1581121) (lf 1581121)) (node (lf 15638241445) (lf 1062930883168108564) (lf 15638241445) (lf 15638241445)) (lf 3522875)) (node (node (lf 1400875) (lf 6641602571436743295004) (lf 1400875) (lf 1400875)) (node (lf 13490495625) (lf 1098963530625744908) (lf 13490495625) (lf 13490495625)) (node (lf 62129856897071) (lf 747687701318516772) (lf 62129856897071) (lf 62129856897071)) (lf 3457393)))) (node (node (node (node (lf 1204359) (lf 3408255) (lf 1204359) (lf 1204359)) (node (lf 90673421238059478307651620) (lf 7084360458003596869660) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 59928820162629) (lf 1062939682415673380) (lf 59928820162629) (lf 59928820162629)) (node (lf 9372026984762366017710) (lf 90165322645540) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 11610988677) (lf 1144000075715076124) (lf 11610988677) (lf 11610988677)) (node (lf 64325255864371) (lf 8265042159511796252716) (lf 64325255864371) (lf 64325255864371)) (node (lf 65426780905495) (lf 1130537662458789992) (lf 65426780905495) (lf 65426780905495)) (node (lf 2023669) (lf 1062977062656868400) (lf 2023669) (lf 2023669))) (node (node (lf 47832447000599) (lf 1008916278633300040) (lf 47832447000599) (lf 47832447000599)) (node (lf 1564843) (lf 8855355988668131672116) (lf 1564843) (lf 1564843)) (node (lf 1826911) (lf 8707908112678497615880) (lf 1826911) (lf 1826911)) (lf 3244301)) (node (node (lf 6778363941) (lf 8855220865286147522584) (lf 6778363941) (lf 6778363941)) (node (lf 1613893) (lf 8855446073854818779212) (lf 1613893) (lf 1613893)) (node (lf 16577781959) (lf 747680004737122326) (lf 16577781959) (lf 16577781959)) (lf 3244363))) (node (node (node (lf 13221568645) (lf 819738699561877528) (lf 13221568645) (lf 13221568645)) (node (lf 1433647) (lf 7896071240443822080028) (lf 1433647) (lf 1433647)) (node (lf 990904631520952460) (lf 1071947981182058534) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 111225898279995991999184944) (lf 8781695104366632828964) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 1171591) (lf 1080958476085649452) (lf 1171591) (lf 1171591)) (node (lf 1098981675319574676) (lf 7084360467899201519662) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1843415) (lf 7231799291609604079624) (lf 1843415) (lf 1843415)) (node (lf 1711438234393477180) (lf 108857020432440) (lf 1711438234393477180) (lf 1711438234393477180))) (node (node (lf 1253401) (lf 1008922877850550356) (lf 1253401) (lf 1253401)) (node (lf 499765) (lf 9371846809433940754486) (lf 499765) (lf 499765)) (node (lf 17248821469) (lf 6051207674188580175886) (lf 17248821469) (lf 17248821469)) (lf 3522847)) (node (node (lf 88859811120685952352403462) (lf 7379562404179991855128) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12027736542807803314182) (lf 85221278351368) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15906726091) (lf 1044917583901818902) (lf 15906726091) (lf 15906726091)) (lf 3408215))) (node (node (node (lf 10134610055) (lf 1008889885857701912) (lf 10134610055) (lf 10134610055)) (node (lf 1071961176664260774) (lf 8265105201110486532124) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 62128917192781) (lf 140747891277872) (lf 62128917192781) (lf 62128917192781)) (node (lf 9224480056519836713138) (lf 91264834273318) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14161207443) (lf 1008913530995081268) (lf 14161207443) (lf 14161207443)) (node (lf 93696104730988573316399126) (lf 9371810776238875213870) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1827037) (lf 8707610875103090622472) (lf 1827037) (lf 1827037)) (node (lf 8658083905) (lf 9445624786226239815748) (lf 8658083905) (lf 8658083905))) (node (node (lf 1286299) (lf 1144046257687216240) (lf 1286299) (lf 1286299)) (node (lf 516151) (lf 8855337980866691924032) (lf 516151) (lf 516151)) (node (lf 1925283) (lf 738671708118220820) (lf 1925283) (lf 1925283)) (lf 3359031)) (node (node (lf 7046897703) (lf 8855355973274968883224) (lf 7046897703) (lf 7046897703)) (node (lf 44535120437257) (lf 1130494775330652172) (lf 44535120437257) (lf 44535120437257)) (node (lf 132507057823949) (lf 9076689879462610255894) (lf 132507057823949) (lf 132507057823949)) (lf 3309923))) (node (node (node (lf 900803497552822404) (lf 864776894858919964) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 3691421747) (lf 7527082324569524437036) (lf 3691421747) (lf 3691421747)) (node (lf 1744981) (lf 1062957274601717828) (lf 1744981) (lf 1744981)) (node (lf 13798732086116386390070) (lf 130849266139184) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 86321931657349) (lf 963875879145463872) (lf 86321931657349) (lf 86321931657349)) (node (lf 35737953542169) (lf 7527091336166825705524) (lf 35737953542169) (lf 35737953542169)) (node (lf 6510321749) (lf 1152996279987929096) (lf 6510321749) (lf 6510321749)) (node (lf 141303419248833) (lf 1071984262045827152) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 794653) (lf 7084324427007554584600) (lf 794653) (lf 794653)) (node (lf 8657575985) (lf 9372026958916594040896) (lf 8657575985) (lf 8657575985)) (node (lf 16443547845) (lf 8560172037099036901396) (lf 16443547845) (lf 16443547845)) (lf 3522881)) (node (node (lf 7181033515) (lf 7527046286976412385308) (lf 7181033515) (lf 7181033515)) (node (lf 1663051) (lf 747682760227078164) (lf 1663051) (lf 1663051)) (node (lf 13503521126143666995246) (lf 747687703466000420) (lf 13503521126143666995246) (lf 13503521126143666995246)) (lf 3309941))))) (node (node (node (node (node (lf 90117) (lf 3187075) (lf 90117) (lf 90117)) (node (lf 15772016811) (lf 9371720694350722990108) (lf 15772016811) (lf 15772016811)) (node (lf 15772262603) (lf 1062934734143586324) (lf 15772262603) (lf 15772262603)) (node (lf 16175194343) (lf 882795691481890852) (lf 16175194343) (lf 16175194343))) (node (node (lf 1155085) (lf 954852741669879836) (lf 1155085) (lf 1155085)) (node (lf 92487031301390908245950482) (lf 7084369473998944649260) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 102762974726246480931749908) (lf 1130533262130511942) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 17114783975) (lf 107757508788272) (lf 17114783975) (lf 17114783975))) (node (node (lf 117110136316053) (lf 1008913531800387648) (lf 117110136316053) (lf 117110136316053)) (node (lf 499755) (lf 7822284277342989189172) (lf 499755) (lf 499755)) (node (lf 6241820701) (lf 9002893888271801679880) (lf 6241820701) (lf 6241820701)) (node (lf 3227907) (lf 8781713156148537688168) (lf 3227907) (lf 3227907))) (node (node (lf 6510092313) (lf 8264916047727113371672) (lf 6510092313) (lf 6510092313)) (node (lf 140750441922748) (lf 8855392028460266979400) (lf 140750441922748) (lf 140750441922748)) (node (lf 7986864231) (lf 8707908119275567382548) (lf 7986864231) (lf 7986864231)) (lf 3293509))) (node (node (node (lf 1335443) (lf 3244417) (lf 1335443) (lf 1335443)) (node (lf 95119232770189) (lf 9371756723147742019612) (lf 95119232770189) (lf 95119232770189)) (node (lf 100344237589254090412032012) (lf 91269867438118) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 70926084202601) (lf 7305793448880598712356) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 95118293049477) (lf 864785697394393132) (lf 95118293049477) (lf 95118293049477)) (node (lf 64325255864341) (lf 8855355984270085161004) (lf 64325255864341) (lf 64325255864341)) (node (lf 14430134423) (lf 8707502788712033533960) (lf 14430134423) (lf 14430134423)) (node (lf 2105589) (lf 1071986461069115440) (lf 2105589) (lf 2105589))) (node (node (lf 100615582834835) (lf 954875276826345539) (lf 100615582834835) (lf 100615582834835)) (node (lf 2056371) (lf 9372026952319524274228) (lf 2056371) (lf 2056371)) (node (lf 778327) (lf 9445795890026731372552) (lf 778327) (lf 778327)) (lf 3195157)) (node (node (lf 125906229502117) (lf 7822230218754297856024) (lf 125906229502117) (lf 125906229502117)) (node (lf 97926681079912863791333380) (lf 9371954912317672259668) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7584161865) (lf 82467130572822) (lf 7584161865) (lf 7584161865)) (lf 3457357))) (node (node (node (lf 13221666949) (lf 878307490654584856) (lf 13221666949) (lf 13221666949)) (node (lf 25841409253391) (lf 8265042150715703230492) (lf 25841409253391) (lf 25841409253391)) (node (lf 13624729743) (lf 108862053597232) (lf 13624729743) (lf 13624729743)) (node (lf 141303419363565) (lf 9076861023945032040484) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 9530605704) (lf 1008913530592428078) (lf 9530605704) (lf 9530605704)) (node (lf 65424767508531) (lf 8855247898978539700270) (lf 65424767508531) (lf 65424767508531)) (node (lf 1745097) (lf 6125057697579801018376) (lf 1745097) (lf 1745097)) (node (lf 14093889002893308837950) (lf 140746078945336) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 3825410071) (lf 1080981565829988419) (lf 3825410071) (lf 3825410071)) (node (lf 12953559213) (lf 8855392018564662329398) (lf 12953559213) (lf 12953559213)) (node (lf 1892581) (lf 7305649321597894688782) (lf 1892581) (lf 1892581)) (lf 3391789)) (node (node (lf 1035923583015338118) (lf 8855301930079440338968) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 15503909063) (lf 1130511267736879112) (lf 15503909063) (lf 15503909063)) (node (lf 62129722712141) (lf 882787995705966614) (lf 62129722712141) (lf 62129722712141)) (lf 3391835))) (node (node (node (lf 13356032135) (lf 1144003925751349272) (lf 13356032135) (lf 13356032135)) (node (lf 3288719405) (lf 9372026939125384740892) (lf 3288719405) (lf 3288719405)) (node (lf 1513271053890756684) (lf 10402529336) (lf 1513271053890756684) (lf 1513271053890756684)) (node (lf 13724904574675183108148) (lf 8707745999584586399782) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 46731190542357) (lf 1008913531129298998) (lf 46731190542357) (lf 46731190542357)) (node (lf 1107989974220161174) (lf 7822338317239982850094) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1827027) (lf 891787497708060680) (lf 1827027) (lf 1827027)) (node (lf 8657838145) (lf 1153029265336959044) (lf 8657838145) (lf 8657838145))) (node (node (lf 10478164998020038557708) (lf 6715317487938654404632) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 12953575607) (lf 8855355995265201438784) (lf 12953575607) (lf 12953575607)) (node (lf 7047258181) (lf 891794094777827348) (lf 7047258181) (lf 7047258181)) (lf 3211577)) (node (node (lf 3825508361) (lf 8265105198911463276568) (lf 3825508361) (lf 3825508361)) (node (lf 12101532530700077006856) (lf 891797947766325260) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 1080994218402152620) (lf 8707908120375079010326) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 3195245)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3416479) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 24741897609229) (lf 7379481341585722294300) (lf 24741897609229) (lf 24741897609229)) (node (lf 1679437) (lf 1130531059885998102) (lf 1679437) (lf 1679437)) (node (lf 16175194287) (lf 1062939679261065252) (lf 16175194287) (lf 16175194287))) (node (node (lf 9887797112474035109892) (lf 963877533110681628) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 12282388627) (lf 7527136367765052981292) (lf 12282388627) (lf 12282388627)) (node (lf 16443416773) (lf 138004279394384) (lf 16443416773) (lf 16443416773)) (node (lf 16577650871) (lf 108857020432432) (lf 16577650871) (lf 16577650871))) (node (node (lf 6641530511650192507012) (lf 1144019869408149568) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1414164371881738282) (lf 9371810779537410097204) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 15101305045) (lf 8707754990291166740488) (lf 15101305045) (lf 15101305045)) (lf 3350935)) (node (node (lf 417827) (lf 6715398552731947221016) (lf 417827) (lf 417827)) (node (lf 581699) (lf 9371954905720602493000) (lf 581699) (lf 581699)) (node (lf 16040927463) (lf 738672805482364950) (lf 16040927463) (lf 16040927463)) (lf 3227975))) (node (node (node (lf 4630585349) (lf 774708756306296856) (lf 4630585349) (lf 4630585349)) (node (lf 130303739076749) (lf 7896026204447548293148) (lf 130303739076749) (lf 130303739076749)) (node (lf 100344827939109294114897932) (lf 1130512369261789222) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 70926084202545) (lf 891802891542118436) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 1171471) (lf 918828892922937388) (lf 1171471) (lf 1171471)) (node (lf 93091568025198314593337364) (lf 9371900847131911159852) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 135804116066455) (lf 666607515399782408) (lf 135804116066455) (lf 135804116066455)) (node (lf 2089211) (lf 1153056753127964720) (lf 2089211) (lf 2089211))) (node (node (lf 118209782145171) (lf 1008918473160097859) (lf 118209782145171) (lf 118209782145171)) (node (lf 9224227824150015983770) (lf 7896071254737473241142) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1827031) (lf 738667307924226060) (lf 1827031) (lf 1827031)) (lf 3473693)) (node (node (lf 1026915284114751620) (lf 9371756720948718764056) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 117111747289221) (lf 9372026971011221946454) (lf 117111747289221) (lf 117111747289221)) (node (lf 16175145189) (lf 1062931982679670806) (lf 16175145189) (lf 16175145189)) (lf 3244369))) (node (node (node (lf 4764852231) (lf 918841536568459288) (lf 4764852231) (lf 4764852231)) (node (lf 91277957943850287122169894) (lf 7896125283639350624284) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 122059348295822) (lf 127553751547952) (lf 122059348295822) (lf 122059348295822)) (node (lf 132507124990184) (lf 1044926379994775590) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 1163400) (lf 864790088998453300) (lf 1163400) (lf 1163400)) (node (lf 65424633258023) (lf 7527091332868290822190) (lf 65424633258023) (lf 65424633258023)) (node (lf 1843353) (lf 8707601867903835865096) (lf 1843353) (lf 1843353)) (node (lf 9445881521099734106302) (lf 1071986461069115448) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 31337759285257) (lf 1080987066810892384) (lf 31337759285257) (lf 31337759285257)) (node (lf 12684992669) (lf 8855446061760190873654) (lf 12684992669) (lf 12684992669)) (node (lf 1876131) (lf 882783597659455502) (lf 1876131) (lf 1876131)) (lf 3359023)) (node (node (lf 3825524773) (lf 7896107267041817853976) (lf 3825524773) (lf 3825524773)) (node (lf 44535120453701) (lf 1130531058946473992) (lf 44535120453701) (lf 44535120453701)) (node (lf 62129722466349) (lf 9002893895968383074326) (lf 62129722466349) (lf 62129722466349)) (lf 3318163))) (node (node (node (lf 10268778631) (lf 783712101566103580) (lf 10268778631) (lf 10268778631)) (node (lf 7583703087) (lf 7527055302971760164908) (lf 7583703087) (lf 7583703087)) (node (lf 14430150867) (lf 140754333728824) (lf 14430150867) (lf 14430150867)) (node (lf 16443416757) (lf 9445777892120896274470) (lf 16443416757) (lf 16443416757))) (node (node (lf 46732801122309) (lf 918839882200645667) (lf 46732801122309) (lf 46732801122309)) (node (lf 35737953558581) (lf 9371864819434403758126) (lf 35737953558581) (lf 35737953558581)) (node (lf 1728715) (lf 1098953083654111240) (lf 1728715) (lf 1728715)) (node (lf 17249067201) (lf 9445795923012080205892) (lf 17249067201) (lf 17249067201))) (node (node (lf 990895282651873428) (lf 7822122132363240767512) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 17114325175) (lf 8855392024062220468288) (lf 17114325175) (lf 17114325175)) (node (lf 15906709733) (lf 891794094777892884) (lf 15906709733) (lf 15906709733)) (lf 3440955)) (node (node (lf 7046897713) (lf 9371954879332323426328) (lf 7046897713) (lf 7046897713)) (node (lf 13490512009) (lf 1130531059214909452) (lf 13490512009) (lf 13490512009)) (node (lf 1080994217999302828) (lf 8781713111068560949270) (lf 1080994217999302828) (lf 1080994217999302828)) (lf 3285391)))) (node (node (node (node (lf 1335429) (lf 3539325) (lf 1335429) (lf 1335429)) (node (lf 59926672416781) (lf 8264925057125391384604) (lf 59926672416781) (lf 59926672416781)) (node (lf 59928551710789) (lf 882795697320525860) (lf 59928551710789) (lf 59928551710789)) (node (lf 140203773452463) (lf 1153011673150652452) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 95118293049483) (lf 1080949679992365084) (lf 95118293049483) (lf 95118293049483)) (node (lf 1482805) (lf 8855301941074556616748) (lf 1482805) (lf 1482805)) (node (lf 9003002017000365523092) (lf 1130533264412213352) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 9372058511608756486326) (lf 129749620490288) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1237015) (lf 954873083104755784) (lf 1237015) (lf 1237015)) (node (lf 1548443) (lf 9371846808334429126708) (lf 1548443) (lf 1548443)) (node (lf 14832803997) (lf 1062924286098538504) (lf 14832803997) (lf 14832803997)) (lf 3547567)) (node (node (lf 1466531) (lf 7822203197156533583896) (lf 1466531) (lf 1466531)) (node (lf 1630403) (lf 9371900864724097204300) (lf 1630403) (lf 1630403)) (node (lf 16577847527) (lf 738672807629848598) (lf 16577847527) (lf 16577847527)) (lf 3408201))) (node (node (node (lf 9463472261) (lf 810731500307120152) (lf 9463472261) (lf 9463472261)) (node (lf 1062944631225090188) (lf 7379562406379015110684) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 130305886822541) (lf 1130531060959739942) (lf 130305886822541) (lf 130305886822541)) (node (lf 62129722499121) (lf 1107975676206120996) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 11745222795) (lf 1008900885470511148) (lf 11745222795) (lf 11745222795)) (node (lf 103915996881045) (lf 9371954890327439704108) (lf 103915996881045) (lf 103915996881045)) (node (lf 1761493) (lf 8707529810309797806088) (lf 1761493) (lf 1761493)) (node (lf 1711438234930479196) (lf 1062957271447273528) (lf 1711438234930479196) (lf 1711438234930479196))) (node (node (lf 963870386017198226) (lf 1144026463994478659) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 532541) (lf 7896107283534492270646) (lf 532541) (lf 532541)) (node (lf 8657838161) (lf 882782498147827724) (lf 8657838161) (lf 8657838161)) (lf 3408159)) (node (node (lf 3691372583) (lf 8264961083723387158552) (lf 3691372583) (lf 3691372583)) (node (lf 8412670170696942895236) (lf 738675560167014408) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7449960523) (lf 882787994900561942) (lf 7449960523) (lf 7449960523)) (lf 3490133))) (node (node (node (lf 10134560903) (lf 963853888912908312) (lf 10134560903) (lf 10134560903)) (node (lf 131403384971431) (lf 8265096193911231774748) (lf 131403384971431) (lf 131403384971431)) (node (lf 1071978770662473870) (lf 130852286480432) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 7986913395) (lf 1107976775717486630) (lf 7986913395) (lf 7986913395))) (node (node (lf 10134659219) (lf 954862087988478004) (lf 10134659219) (lf 10134659219)) (node (lf 93696104730989123407855638) (lf 7896071250339426730030) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 778315) (lf 7231871349203642138632) (lf 778315) (lf 778315)) (node (lf 2105473) (lf 8560181070686570725444) (lf 2105473) (lf 2105473))) (node (node (lf 10268893321) (lf 1144037461594194016) (lf 10268893321) (lf 10268893321)) (node (lf 532543) (lf 7822320312737077985344) (lf 532543) (lf 532543)) (node (lf 1892515) (lf 738671705970737172) (lf 1892515) (lf 1892515)) (lf 3277107)) (node (node (lf 3288653833) (lf 7822338305145354944536) (lf 3288653833) (lf 3288653833)) (node (lf 44535120453641) (lf 698139315498287116) (lf 44535120453641) (lf 44535120453641)) (node (lf 132507057873101) (lf 8707754997987748134934) (lf 132507057873101) (lf 132507057873101)) (lf 3490145))) (node (node (node (lf 13490004101) (lf 819740898585133084) (lf 13490004101) (lf 13490004101)) (node (lf 62126769446957) (lf 8855220876281263800364) (lf 62126769446957) (lf 62126769446957)) (node (lf 14430134419) (lf 138001863278660) (lf 14430134419) (lf 14430134419)) (node (lf 69826975162455) (lf 5369167920) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 117108257235091) (lf 954868679756505152) (lf 117108257235091) (lf 117108257235091)) (node (lf 35737953558553) (lf 8855446057362144362542) (lf 35737953558553) (lf 35737953558553)) (node (lf 1663131) (lf 74772159856648) (lf 1663131) (lf 1663131)) (node (lf 17248952545) (lf 1153030364848586822) (lf 17248952545) (lf 17248952545))) (node (node (lf 1288081174635397134) (lf 9371648634557661675544) (lf 1288081174635397134) (lf 1288081174635397134)) (node (lf 4362543153) (lf 9371909865326282195008) (lf 4362543153) (lf 4362543153)) (node (lf 16443613413) (lf 1098959680723943444) (lf 16443613413) (lf 16443613413)) (lf 3350935)) (node (node (lf 3154485291) (lf 6715389547731715719196) (lf 3154485291) (lf 3154485291)) (node (lf 128106595131529) (lf 1130531059349127182) (lf 128106595131529) (lf 128106595131529)) (node (lf 69826572574767) (lf 747687701855387684) (lf 69826572574767) (lf 69826572574767)) (lf 3482023)))) (node (node (node (node (lf 1335431) (lf 3441023) (lf 1335431) (lf 1335431)) (node (lf 90673421184014633310388236) (lf 7379508363183486566428) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 44535388872717) (lf 1071946881670430756) (lf 44535388872717) (lf 44535388872717)) (node (lf 1974385) (lf 1044925280483213348) (lf 1974385) (lf 1974385))) (node (node (lf 13758472325) (lf 1144000075715338268) (lf 13758472325) (lf 13758472325)) (node (lf 29140480991253) (lf 8855337969871575646252) (lf 29140480991253) (lf 29140480991253)) (node (lf 12618104422856248672326) (lf 1130538761970434152) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 17249001705) (lf 1071984262045827120) (lf 17249001705) (lf 17249001705))) (node (node (lf 5838659603) (lf 1008916274136809539) (lf 5838659603) (lf 5838659603)) (node (lf 1564827) (lf 8265096207105371308084) (lf 1564827) (lf 1564827)) (node (lf 6510338135) (lf 9076842994153359736840) (lf 6510338135) (lf 6510338135)) (lf 3162383)) (node (node (lf 29140078338053) (lf 9371729699350954491928) (lf 29140078338053) (lf 29140078338053)) (node (lf 46734412161093) (lf 9371954907919625748556) (lf 46734412161093) (lf 46734412161093)) (node (lf 16577781927) (lf 747680005273993238) (lf 16577781927) (lf 16577781927)) (lf 3293515))) (node (node (node (lf 10000375941) (lf 878301993096364056) (lf 10000375941) (lf 10000375941)) (node (lf 26941189349391) (lf 8265006121918684200988) (lf 26941189349391) (lf 26941189349391)) (node (lf 1062962225558880396) (lf 10402332720) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 111225898279995991998988336) (lf 9003056033251550101540) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 1433743) (lf 1080971124496269356) (lf 1433743) (lf 1433743)) (node (lf 1098977826827436180) (lf 7379508373079091216430) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1761481) (lf 7305586267904576503816) (lf 1761481) (lf 1761481)) (node (lf 1711431637323710524) (lf 1044943972181000248) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 1677910037) (lf 1080980466318344259) (lf 1677910037) (lf 1677910037)) (node (lf 4094009373) (lf 8265060179407863906358) (lf 4094009373) (lf 4094009373)) (node (lf 140752589668572) (lf 6125057700878335901710) (lf 140752589668572) (lf 140752589668572)) (lf 3211553)) (node (node (lf 100617059360903) (lf 7527136356769936703512) (lf 100617059360903) (lf 100617059360903)) (node (lf 98531217821732469624815622) (lf 137997836484616) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15906726059) (lf 1062931982679736342) (lf 15906726059) (lf 15906726059)) (lf 3424599))) (node (node (node (lf 11208351879) (lf 1008913529116033048) (lf 11208351879) (lf 11208351879)) (node (lf 1071952929991475342) (lf 8855401011470265925660) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 62128917192777) (lf 140754333728816) (lf 62128917192777) (lf 62128917192777)) (node (lf 2007157) (lf 1044926379994841126) (lf 2007157) (lf 2007157))) (node (node (lf 7748434236364146507923) (lf 864791194952532022) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 100617327796375) (lf 7527172397661583638574) (lf 100617327796375) (lf 100617327796375)) (node (lf 1810643) (lf 9076545756577952743432) (lf 1810643) (lf 1810643)) (node (lf 70927023743073) (lf 1044942872669454404) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 1269907) (lf 1144046259834699888) (lf 1269907) (lf 1269907)) (node (lf 8523341879) (lf 9371846814931498893376) (lf 8523341879) (lf 8523341879)) (node (lf 1990851) (lf 8560027921910960783380) (lf 1990851) (lf 1990851)) (lf 3408183)) (node (node (lf 7046750217) (lf 9371864807339775852568) (lf 7046750217) (lf 7046750217)) (node (lf 57729259970569) (lf 85221546786828) (lf 57729259970569) (lf 57729259970569)) (node (lf 132507057823917) (lf 9445624760937472376854) (lf 132507057823917) (lf 132507057823917)) (lf 3342691))) (node (node (node (lf 5033271307) (lf 878307490923020316) (lf 5033271307) (lf 5033271307)) (node (lf 3557187603) (lf 7822230229749414133804) (lf 3557187603) (lf 3557187603)) (node (lf 64327135043605) (lf 1130533261996294212) (lf 64327135043605) (lf 64327135043605)) (node (lf 13798700558169410289718) (lf 134148203675696) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 99516339658901) (lf 963877535526600768) (lf 99516339658901) (lf 99516339658901)) (node (lf 3825639449) (lf 8264961099116549947444) (lf 3825639449) (lf 3825639449)) (node (lf 6510321741) (lf 7305793433487435923464) (lf 6510321741) (lf 6510321741)) (node (lf 1157564758318907584) (lf 1108013059601662032) (lf 1157564758318907584) (lf 1157564758318907584))) (node (node (lf 532505) (lf 7379472332187444281368) (lf 532505) (lf 532505)) (node (lf 96718788228421268288241712) (lf 8265060189303468556360) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 16443547813) (lf 891794095449096212) (lf 16443547813) (lf 16443547813)) (lf 3547567)) (node (node (lf 11745468587) (lf 7822194192156302082076) (lf 11745468587) (lf 11745468587)) (node (lf 7181279307) (lf 85222083657748) (lf 7181279307) (lf 7181279307)) (node (lf 140203907735787) (lf 8560036937906308562980) (lf 140203907735787) (lf 140203907735787)) (lf 3162487))))) (node (node (node (node (node (lf 548869) (lf 3219847) (lf 548869) (lf 548869)) (node (lf 8633859947400709554314) (lf 6641611578635998052380) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 13758980235) (lf 1071941933398343700) (lf 13758980235) (lf 13758980235)) (node (lf 132507192058031) (lf 891802890870849572) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 24740957888523) (lf 954848888547205148) (lf 24740957888523) (lf 24740957888523)) (node (lf 12282405043) (lf 8264961094718503436332) (lf 12282405043) (lf 12282405043)) (node (lf 12544308438262509764628) (lf 1130534361642156102) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 17114783959) (lf 1044942872669356080) (lf 17114783959) (lf 17114783959))) (node (node (lf 99516339626117) (lf 1080969474624847936) (lf 99516339626117) (lf 99516339626117)) (node (lf 516147) (lf 7896071253637961613364) (lf 516147) (lf 516147)) (node (lf 761933) (lf 9445615746041636225032) (lf 761933) (lf 761933)) (node (lf 3260675) (lf 9076861061328427384936) (lf 3260675) (lf 3260675))) (node (node (lf 1297089473536032792) (lf 8855211858086892765208) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 17181450430) (lf 9371900862525073948744) (lf 17181450430) (lf 17181450430)) (node (lf 7449927751) (lf 8781713109969049321492) (lf 7449927751) (lf 7449927751)) (lf 3342661))) (node (node (node (lf 1597587) (lf 734172511369134104) (lf 1597587) (lf 1597587)) (node (lf 130303739125925) (lf 7084369465202851627036) (lf 130303739125925) (lf 130303739125925)) (node (lf 100344827885064449117683724) (lf 137999849816102) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 62129856913489) (lf 882795692287361060) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 112710479093893) (lf 864785690951942188) (lf 112710479093893) (lf 112710479093893)) (node (lf 64324987297813) (lf 9371864818334892130348) (lf 64324987297813) (lf 64324987297813)) (node (lf 14967038151) (lf 6051198663690790535176) (lf 14967038151) (lf 14967038151)) (node (lf 2007273) (lf 1108015258624950320) (lf 2007273) (lf 2007273))) (node (node (lf 118207768879251) (lf 963882476215304259) (lf 118207768879251) (lf 118207768879251)) (node (lf 1400987) (lf 7379562420672666271798) (lf 1400987) (lf 1400987)) (node (lf 1040479) (lf 7231799293808627335180) (lf 1040479) (lf 1040479)) (lf 3277079)) (node (node (lf 125906229436549) (lf 7896017195049270280216) (lf 125906229436549) (lf 125906229436549)) (node (lf 97926681115941660810297348) (lf 9372026969911710318676) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 13282160193960349040712) (lf 891795194289455126) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3490125))) (node (node (node (lf 13221798021) (lf 900809545872900120) (lf 13221798021) (lf 13221798021)) (node (lf 61026049810447) (lf 8855337961075482624028) (lf 61026049810447) (lf 61026049810447)) (node (lf 14966907023) (lf 138001997414448) (lf 14966907023) (lf 14966907023)) (node (lf 141303419363561) (lf 91263223595046) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 9530605704) (lf 819754099167117364) (lf 9530605704) (lf 9530605704)) (node (lf 31339772698647) (lf 9371756733043346669614) (lf 31339772698647) (lf 31339772698647)) (node (lf 14295834777) (lf 738665108900970504) (lf 14295834777) (lf 14295834777)) (node (lf 14093889002892771967038) (lf 1062977062656868408) (lf 14093889002892771967038) (lf 14093889002892771967038))) (node (node (lf 31337759301641) (lf 1080981571400237142) (lf 31337759301641) (lf 31337759301641)) (node (lf 12953559197) (lf 9371900852629469298742) (lf 12953559197) (lf 12953559197)) (node (lf 1925349) (lf 738668409583337486) (lf 1925349) (lf 1925349)) (lf 3440941)) (node (node (lf 1035927981061849222) (lf 9371810764144247308312) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14430036103) (lf 1130512367248523272) (lf 14430036103) (lf 14430036103)) (node (lf 7315742765) (lf 8560172038198548529174) (lf 7315742765) (lf 7315742765)) (lf 3440987))) (node (node (node (lf 1122313) (lf 1143997876692082712) (lf 1122313) (lf 1122313)) (node (lf 35737416622125) (lf 6715398563727063498796) (lf 35737416622125) (lf 35737416622125)) (node (lf 1513271053890756680) (lf 16844980280) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 16443662549) (lf 9002893904764476096550) (lf 16443662549) (lf 16443662549))) (node (node (lf 46732801155093) (lf 1144014369366499382) (lf 46732801155093) (lf 46732801155093)) (node (lf 1107986125593821334) (lf 7896125293534955274286) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1827019) (lf 74772159791112) (lf 1827019) (lf 1827019)) (node (lf 14167680482237615964224) (lf 8707908145663846449220) (lf 14167680482237615964224) (lf 14167680482237615964224))) (node (node (lf 121506572181645) (lf 7084252369413516525592) (lf 121506572181645) (lf 121506572181645)) (node (lf 12953575599) (lf 9371864829330008408128) (lf 12953575599) (lf 12953575599)) (node (lf 7315693637) (lf 81369229557780) (lf 7315693637) (lf 7315693637)) (lf 3277113)) (node (node (lf 7046897701) (lf 8855401009271242670104) (lf 7046897701) (lf 7046897701)) (node (lf 13490512069) (lf 1130512367516958732) (lf 13490512069) (lf 13490512069)) (node (lf 8855504637150434525356) (lf 8781695096670051434518) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3309933)))) (node (node (node (node (lf 1106053) (lf 3441021) (lf 1106053) (lf 1106053)) (node (lf 59926403964941) (lf 7527055294175667142684) (lf 59926403964941) (lf 59926403964941)) (node (lf 44535388921925) (lf 747687708499165220) (lf 44535388921925) (lf 44535388921925)) (node (lf 17114718443) (lf 1071946878650023972) (lf 17114718443) (lf 17114718443))) (node (node (lf 10537246859) (lf 1008895937198424092) (lf 10537246859) (lf 10537246859)) (node (lf 16308953267) (lf 7822284272944942678060) (lf 16308953267) (lf 16308953267)) (node (lf 14295802005) (lf 129752774836304) (lf 14295802005) (lf 14295802005)) (node (lf 140204310421687) (lf 1044943972181000240) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 7822122132367603810436) (lf 1144019866924638272) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1564861) (lf 7896107282434980642868) (lf 1564861) (lf 1564861)) (node (lf 15101305037) (lf 9002902895471056437256) (lf 15101305037) (lf 15101305037)) (lf 3449251)) (node (node (lf 1351843) (lf 7084333434206809341976) (lf 1351843) (lf 1351843)) (node (lf 614467) (lf 9372026963314640552008) (lf 614467) (lf 614467)) (node (lf 16577798375) (lf 738672806019235862) (lf 16577798375) (lf 16577798375)) (lf 3260743))) (node (node (node (lf 2483134469) (lf 774702703288090648) (lf 2483134469) (lf 2483134469)) (node (lf 130304812884109) (lf 8264961085922410414108) (lf 130304812884109) (lf 130304812884109)) (node (lf 112713566560397) (lf 91269867634726) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129856716849) (lf 8560181053094384680996) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 3154239499) (lf 918828887084392492) (lf 3154239499) (lf 3154239499)) (node (lf 93091568025196665124454420) (lf 8265105209906579554348) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 9076798001593970114710) (lf 7231790284410349322248) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056435) (lf 891820483057057848) (lf 2056435) (lf 2056435))) (node (node (lf 118209782145159) (lf 1008918479804039244) (lf 118209782145159) (lf 118209782145159)) (node (lf 1548349) (lf 8265006136212335362102) (lf 1548349) (lf 1548349)) (node (lf 17114587351) (lf 7231871351402665394188) (lf 17114587351) (lf 17114587351)) (lf 3490077)) (node (node (lf 1026919682161262724) (lf 7084369463003828371480) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 8412670172896167502018) (lf 9372026976508780085344) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16175145161) (lf 1071939182068629526) (lf 16175145161) (lf 16175145161)) (lf 3375445))) (node (node (node (lf 4764917767) (lf 954852741401444376) (lf 4764917767) (lf 4764917767)) (node (lf 91277957880799342247591950) (lf 8265060165114212745244) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 130855441318030) (lf 138004279394352) (lf 130855441318030) (lf 130855441318030)) (node (lf 140753663541484) (lf 1062940778772693030) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 1147016) (lf 878307492533633076) (lf 1147016) (lf 1147016)) (node (lf 65424633159703) (lf 8264961095818015064110) (lf 65424633159703) (lf 65424633159703)) (node (lf 1646745) (lf 9445471630853560107016) (lf 1646745) (lf 1646745)) (node (lf 9445881521099733975230) (lf 1108015258624950328) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 3825410057) (lf 1080987063388209219) (lf 3825410057) (lf 3825410057)) (node (lf 1564735) (lf 9371954895824997842998) (lf 1564735) (lf 1564735)) (node (lf 1925351) (lf 6051207677487115059220) (lf 1925351) (lf 1925351)) (lf 3408175)) (node (node (lf 2617548809) (lf 8265042148516679974936) (lf 2617548809) (lf 2617548809)) (node (lf 57729259987013) (lf 1062934733338279944) (lf 57729259987013) (lf 57729259987013)) (node (lf 7315693613) (lf 9076680872263355498518) (lf 7315693613) (lf 7315693613)) (lf 3375457))) (node (node (node (lf 13490004103) (lf 878297595318222876) (lf 13490004103) (lf 13490004103)) (node (lf 62126769446959) (lf 7822203208151649861676) (lf 62126769446959) (lf 62126769446959)) (node (lf 16309199059) (lf 891820488761327684) (lf 16309199059) (lf 16309199059)) (node (lf 1103514964915290292) (lf 9076861025044543668262) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 83417800140907063963435012) (lf 918839882200670272) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3825655861) (lf 8265096203806836424750) (lf 3825655861) (lf 3825655861)) (node (lf 2056403) (lf 1152996279987863560) (lf 2056403) (lf 2056403)) (node (lf 141304358904033) (lf 1044943972181082182) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 990895282651873420) (lf 7895909108658213191704) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 17114325167) (lf 9371900858127027437632) (lf 17114325167) (lf 17114325167)) (node (lf 16443580645) (lf 81369229623316) (lf 16443580645) (lf 16443580645)) (lf 3473723)) (node (node (lf 7046832137) (lf 9372026936926361485336) (lf 7046832137) (lf 7046832137)) (node (lf 128106595147913) (lf 1062934733606715404) (lf 128106595147913) (lf 128106595147913)) (node (lf 1957999) (lf 9445795897723312766998) (lf 1957999) (lf 1957999)) (lf 3375473)))) (node (node (node (node (lf 1597573) (lf 3359103) (lf 1597573) (lf 1597573)) (node (lf 59926403915789) (lf 8855220867485170778140) (lf 59926403915789) (lf 59926403915789)) (node (lf 42336231399437) (lf 1044925283906158628) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040911023) (lf 882795691481956388) (lf 16040911023) (lf 16040911023))) (node (node (lf 112710479093899) (lf 1080949679992627228) (lf 112710479093899) (lf 112710479093899)) (node (lf 31339638579237) (lf 9371810775139363586092) (lf 31339638579237) (lf 31339638579237)) (node (lf 1761367) (lf 1071984265065775208) (lf 1761367) (lf 1761367)) (node (lf 17249001717) (lf 130849266335792) (lf 17249001717) (lf 17249001717))) (node (node (lf 3691192343) (lf 963880277192015939) (lf 3691192343) (lf 3691192343)) (node (lf 2056381) (lf 7822338320538517733428) (lf 2056381) (lf 2056381)) (node (lf 14832738461) (lf 1098953083654373384) (lf 14832738461) (lf 14832738461)) (lf 3178761)) (node (node (lf 1351717) (lf 7895990173451506008088) (lf 1351717) (lf 1351717)) (node (lf 1663171) (lf 8855401037858544992332) (lf 1663171) (lf 1663171)) (node (lf 16040911047) (lf 8560027923010472411158) (lf 16040911047) (lf 16040911047)) (lf 3424585))) (node (node (node (lf 10000343173) (lf 878300893584719896) (lf 10000343173) (lf 10000343173)) (node (lf 1062952877763674252) (lf 7527136358968959959068) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 130306960629901) (lf 1062940781927301158) (lf 130306960629901) (lf 130306960629901)) (node (lf 62129454063665) (lf 1153011673150914596) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1171595) (lf 1008900880973979692) (lf 1171595) (lf 1171595)) (node (lf 846776247694688404) (lf 9372026947921477763116) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 14430150809) (lf 9002677715489687502856) (lf 14430150809) (lf 14430150809)) (node (lf 1711438234930479164) (lf 1098986069003108408) (lf 1711438234930479164) (lf 1711438234930479164))) (node (node (lf 963870386017198214) (lf 963886874261880899) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 4094074925) (lf 8265042165009354391606) (lf 4094074925) (lf 4094074925)) (node (lf 12987084341976450695248) (lf 1062926485121794060) (lf 12987084341976450695248) (lf 12987084341976450695248)) (lf 3473695)) (node (node (lf 30239724199943) (lf 8855256894083166552088) (lf 30239724199943) (lf 30239724199943)) (node (lf 8412670172895966150788) (lf 747682759421771784) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 13355938164705535279146) (lf 891795194289520662) (lf 13355938164705535279146) (lf 13355938164705535279146)) (lf 3539285))) (node (node (node (lf 11208302727) (lf 963877532842246168) (lf 11208302727) (lf 11208302727)) (node (lf 131403384938639) (lf 8855392004271011168284) (lf 131403384938639) (lf 131403384938639)) (node (lf 53331750395977) (lf 134150821412912) (lf 53331750395977) (lf 53331750395977)) (node (lf 16577880275) (lf 1153012772662280230) (lf 16577880275) (lf 16577880275))) (node (node (lf 12013707411) (lf 963869282075697204) (lf 12013707411) (lf 12013707411)) (node (lf 93696104703966975552176150) (lf 8265006131814288850990) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 680011) (lf 747672310303211528) (lf 680011) (lf 680011)) (node (lf 8658083953) (lf 8707755023276515573828) (lf 8658083953) (lf 8658083953))) (node (node (lf 10268876937) (lf 1144037459110920259) (lf 10268876937) (lf 10268876937)) (node (lf 8523358271) (lf 7896107289032050409536) (lf 8523358271) (lf 8523358271)) (node (lf 1990891) (lf 7231862348601457147924) (lf 1990891) (lf 1990891)) (lf 3424565)) (node (node (lf 7046832167) (lf 7896125281440327368728) (lf 7046832167) (lf 7046832167)) (node (lf 57729259986953) (lf 738675560435449868) (lf 57729259986953) (lf 57729259986953)) (node (lf 132507057873069) (lf 8781541974282720559126) (lf 132507057873069) (lf 132507057873069)) (lf 3514795))) (node (node (node (lf 110511187370117) (lf 878301993364799516) (lf 110511187370117) (lf 110511187370117)) (node (lf 7583834161) (lf 9371729710346070769708) (lf 7583834161) (lf 7583834161)) (node (lf 16309182611) (lf 1044942876092203076) (lf 16309182611) (lf 16309182611)) (node (lf 69826975031351) (lf 127550328602672) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 99516339626131) (lf 954870336271843392) (lf 99516339626131) (lf 99516339626131)) (node (lf 3825655833) (lf 9371954891426951331886) (lf 3825655833) (lf 3825655833)) (node (lf 9224371956932425629850) (lf 1044909887320424456) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 17248952513) (lf 8707908146763358076998) (lf 17248952513) (lf 17248952513))) (node (node (lf 237593) (lf 6420241640352802766872) (lf 237593) (lf 237593)) (node (lf 70922862534705) (lf 8855446067257749012544) (lf 70922862534705) (lf 70922862534705)) (node (lf 15906676933) (lf 7305793440084505690132) (lf 15906676933) (lf 15906676933)) (lf 3375425)) (node (node (lf 3020251147) (lf 7084324429206577840156) (lf 3020251147) (lf 3020251147)) (node (lf 15638012041) (lf 1062934733740933134) (lf 15638012041) (lf 15638012041)) (node (lf 69826438324271) (lf 7231871364596804927524) (lf 69826438324271) (lf 69826438324271)) (lf 3178869)))) (node (node (node (node (lf 1597575) (lf 3473791) (lf 1597575) (lf 1597575)) (node (lf 90673421238059478307651596) (lf 7527082315773431414812) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 59928820162573) (lf 1153059504323035172) (lf 59928820162573) (lf 59928820162573)) (node (lf 62129856946281) (lf 1062939679261130788) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 11611119757) (lf 1144021518205829148) (lf 11611119757) (lf 11611119757)) (node (lf 64324987412517) (lf 9371846803936382615596) (lf 64324987412517) (lf 64324987412517)) (node (lf 12617996332616565440534) (lf 1108015261108060268) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 2105591) (lf 1099005860212703280) (lf 2105591) (lf 2105591))) (node (node (lf 5838659591) (lf 1008916280780783688) (lf 5838659591) (lf 5838659591)) (node (lf 2056383) (lf 8265105214304626065460) (lf 2056383) (lf 2056383)) (node (lf 8523620447) (lf 9445777875628221857800) (lf 8523620447) (lf 8523620447)) (lf 3244303)) (node (node (lf 55528894341157) (lf 7084360455804573614104) (lf 55528894341157) (lf 55528894341157)) (node (lf 55531042054213) (lf 9372026965513663807564) (lf 55531042054213) (lf 55531042054213)) (node (lf 15503777959) (lf 7231871356900223533078) (lf 15503777959) (lf 15503777959)) (lf 3375437))) (node (node (node (lf 11074117765) (lf 864774695634100248) (lf 11074117765) (lf 11074117765)) (node (lf 26941189316623) (lf 8855301932278463594524) (lf 26941189316623) (lf 26941189316623)) (node (lf 1062970472097464460) (lf 16844783664) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 111225898279995991730552880) (lf 9076843009546522525732) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 11745222795) (lf 1144008871808360492) (lf 11745222795) (lf 11745222795)) (node (lf 9002857884217955877012) (lf 7527082325669036064814) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1761433) (lf 675614716265152520) (lf 1761433) (lf 1761433)) (node (lf 2089087) (lf 127550328799288) (lf 2089087) (lf 2089087))) (node (node (lf 13745439023113) (lf 1144030862041055299) (lf 13745439023113) (lf 13745439023113)) (node (lf 499757) (lf 8855355989767643299894) (lf 499757) (lf 499757)) (node (lf 843877) (lf 738668407435853838) (lf 843877) (lf 843877)) (lf 3326245)) (node (node (lf 127005875364007) (lf 7822284261949826400280) (lf 127005875364007) (lf 127005875364007)) (node (lf 12027736550504384708614) (lf 85221278416904) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16040943787) (lf 1071939182068695062) (lf 16040943787) (lf 16040943787)) (lf 3490135))) (node (node (node (lf 13355835527) (lf 1080953530968047640) (lf 13355835527) (lf 13355835527)) (node (lf 1071961176664260750) (lf 9371909845535072895004) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 12396716473473078755400) (lf 107762541953080) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 7852679253) (lf 1062940778772758566) (lf 7852679253) (lf 7852679253))) (node (node (lf 1220629) (lf 918834384642531382) (lf 1220629) (lf 1220629)) (node (lf 135801968320663) (lf 7822320302841473335342) (lf 135801968320663) (lf 135801968320663)) (node (lf 1810635) (lf 9445480638052814864392) (lf 1810635) (lf 1810635)) (node (lf 70927023743041) (lf 1062957271447371844) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 1269899) (lf 6346382606463792283672) (lf 1269899) (lf 1269899)) (node (lf 516143) (lf 7822338327135587500096) (lf 516143) (lf 516143)) (node (lf 1990819) (lf 9002749779680795328532) (lf 1990819) (lf 1990819)) (lf 3424567)) (node (node (lf 3825606693) (lf 8265096191712208519192) (lf 3825606693) (lf 3825606693)) (node (lf 57729796874249) (lf 137998104920076) (lf 57729796874249) (lf 57729796874249)) (node (lf 132507057627309) (lf 1044917583902015510) (lf 132507057627309) (lf 132507057627309)) (lf 3178857))) (node (node (node (lf 9597722763) (lf 900805692213452828) (lf 9597722763) (lf 9597722763)) (node (lf 7717953587) (lf 8264952087519248678956) (lf 7717953587) (lf 7717953587)) (node (lf 12544308438262509879364) (lf 1071964473856475204) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 17114783987) (lf 135247849521200) (lf 17114783987) (lf 17114783987))) (node (node (lf 117108525703317) (lf 1008911876090232867) (lf 117108525703317) (lf 117108525703317)) (node (lf 4362543129) (lf 8855256909476329340980) (lf 4362543129) (lf 4362543129)) (node (lf 794717) (lf 882780299124572168) (lf 794717) (lf 794717)) (node (lf 3187075) (lf 1153049056546455632) (lf 3187075) (lf 3187075))) (node (node (lf 794649) (lf 7527046284777389129752) (lf 794649) (lf 794649)) (node (lf 12953567420) (lf 8855355999663247949896) (lf 12953567420) (lf 12953567420)) (node (lf 15369543845) (lf 8560181044298291658772) (lf 15369543845) (lf 15369543845)) (lf 3178821)) (node (node (lf 11611234443) (lf 7895981168451274506268) (lf 11611234443) (lf 11611234443)) (node (lf 5167996939) (lf 1130511268542185492) (lf 5167996939) (lf 5167996939)) (node (lf 16175194347) (lf 8707610890496253411364) (lf 16175194347) (lf 16175194347)) (lf 3228023))))) (node (node (node (node (node (lf 90119) (lf 3375485) (lf 90119) (lf 90119)) (node (lf 1417261) (lf 6715398554930970476572) (lf 1417261) (lf 1417261)) (node (lf 1925323) (lf 85222217875478) (lf 1925323) (lf 1925323)) (node (lf 17114734831) (lf 90165322580004) (lf 17114734831) (lf 17114734831))) (node (node (lf 24740957888517) (lf 954870333855924252) (lf 24740957888517) (lf 24740957888517)) (node (lf 12148170899) (lf 8855256905078282829868) (lf 12148170899) (lf 12148170899)) (node (lf 14295916741) (lf 1130538759688732742) (lf 14295916741) (lf 14295916741)) (node (lf 17114783927) (lf 1062957271447273520) (lf 17114783927) (lf 17114783927))) (node (node (lf 117108525670533) (lf 1080969471201927232) (lf 117108525670533) (lf 117108525670533)) (node (lf 516139) (lf 8265006135112823734324) (lf 516139) (lf 516139)) (node (lf 6241755165) (lf 891787498379329544) (lf 6241755165) (lf 6241755165)) (node (lf 3293443) (lf 9445795942803289505896) (lf 3293443) (lf 3293443))) (node (node (lf 303139) (lf 9371720692151699734552) (lf 303139) (lf 303139)) (node (lf 17181450428) (lf 8265105225299742343240) (lf 17181450428) (lf 17181450428)) (node (lf 7986798663) (lf 9003074038853966594068) (lf 7986798663) (lf 7986798663)) (lf 3162439))) (node (node (node (lf 7158066364012550996100) (lf 702645109250031640) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 130303739125901) (lf 7379517370382741323804) (lf 130303739125901) (lf 130303739125901)) (node (lf 100344827939109294114947084) (lf 882796796832153638) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 62129856913457) (lf 8560172045895129923620) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 112711552966797) (lf 878307491996762156) (lf 112711552966797) (lf 112711552966797)) (node (lf 93089501971846011145191444) (lf 8265096202707324796972) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 16577650887) (lf 6124985639985762959368) (lf 16577650887) (lf 16577650887)) (node (lf 2105577) (lf 1153051255569743920) (lf 2105577) (lf 2105577))) (node (node (lf 100615582834823) (lf 963882483530252364) (lf 100615582834823) (lf 100615582834823)) (node (lf 2056363) (lf 7527136373262611120182) (lf 2056363) (lf 2056363)) (node (lf 1843423) (lf 7305586270103599759372) (lf 1843423) (lf 1843423)) (lf 3375389)) (node (node (lf 810742502000967812) (lf 8264952076524132401176) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 117111747322053) (lf 8855446079352376918102) (lf 117111747322053) (lf 117111747322053)) (node (lf 16175145191) (lf 82468741185558) (lf 16175145191) (lf 16175145191)) (lf 3178833))) (node (node (node (lf 1105927) (lf 918823944382414872) (lf 1105927) (lf 1105927)) (node (lf 61026049777679) (lf 9371846795140289593372) (lf 61026049777679) (lf 61026049777679)) (node (lf 16040648847) (lf 10402529328) (lf 16040648847) (lf 16040648847)) (node (lf 141303419347177) (lf 882796790993518630) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 9530605704) (lf 819754092724666420) (lf 9530605704) (lf 9530605704)) (node (lf 65424767508519) (lf 7084369475098456277038) (lf 65424767508519) (lf 65424767508519)) (node (lf 1745049) (lf 738665109437841416) (lf 1745049) (lf 1745049)) (node (lf 14093884494345342271550) (lf 1071984262045827128) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 1677893641) (lf 1144031961552699459) (lf 1677893641) (lf 1677893641)) (node (lf 12685058221) (lf 8265105215404137693238) (lf 12685058221) (lf 12685058221)) (node (lf 1990885) (lf 8560027918612425900046) (lf 1990885) (lf 1990885)) (lf 3457325)) (node (node (lf 8486322024707295297670) (lf 7527172385566955733016) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8486466154191170060422) (lf 137997836746760) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7584194637) (lf 8707745990788493377558) (lf 7584194637) (lf 7584194637)) (lf 3473755))) (node (node (node (lf 4899151881) (lf 774704902311346204) (lf 4899151881) (lf 4899151881)) (node (lf 62125695688749) (lf 7084333445201925619756) (lf 62125695688749) (lf 62125695688749)) (node (lf 12396716473473078755400) (lf 138004279394360) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 16443662517) (lf 8707908129171172032550) (lf 16443662517) (lf 16443662517))) (node (node (lf 46731190509573) (lf 900825489529700416) (lf 46731190509573) (lf 46731190509573)) (node (lf 1107989974220062870) (lf 8265060175009817395246) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 2056415) (lf 1044909887320358920) (lf 2056415) (lf 2056415)) (node (lf 17249067249) (lf 9445777908613570691140) (lf 17249067249) (lf 17249067249))) (node (node (lf 846763051944411276) (lf 7379400274593406222360) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 17114341567) (lf 7896161332227578953792) (lf 17114341567) (lf 17114341567)) (node (lf 7315693605) (lf 1062930883168043028) (lf 7315693605) (lf 7315693605)) (lf 3359035)) (node (node (lf 7046733833) (lf 9371909843336049639448) (lf 7046733833) (lf 7046733833)) (node (lf 110514274869385) (lf 85221547048972) (lf 110514274869385) (lf 110514274869385)) (node (lf 1080994218401956012) (lf 9076843001849941131286) (lf 1080994218401956012) (lf 1080994218401956012)) (lf 3342701)))) (node (node (node (node (lf 1138821) (lf 3473789) (lf 1138821) (lf 1138821)) (node (lf 26941055082509) (lf 7822203199355556839452) (lf 26941055082509) (lf 26941055082509)) (node (lf 59928820162635) (lf 90170355744804) (lf 59928820162635) (lf 59928820162635)) (node (lf 16040943791) (lf 1098968476816900132) (lf 16040943791) (lf 16040943791))) (node (node (lf 11610988683) (lf 1008892084880957468) (lf 11610988683) (lf 11610988683)) (node (lf 16308920467) (lf 7896071249239915102252) (lf 16308920467) (lf 16308920467)) (node (lf 121510330671253) (lf 138004547862608) (lf 121510330671253) (lf 121510330671253)) (node (lf 140204310323383) (lf 1153030364848504880) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 7822230218758660702340) (lf 1144021520621748288) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1548467) (lf 8265042163909842763828) (lf 1548467) (lf 1548467)) (node (lf 15101304989) (lf 9445624753240890982408) (lf 15101304989) (lf 15101304989)) (lf 3482023)) (node (node (lf 1368227) (lf 7379481339386699038744) (lf 1368227) (lf 1368227)) (node (lf 680003) (lf 8265096220299510841420) (lf 680003) (lf 680003)) (node (lf 15638257863) (lf 7231862349700968775702) (lf 15638257863) (lf 15638257863)) (lf 3342663))) (node (node (node (lf 4630618117) (lf 878296495538143256) (lf 4630618117) (lf 4630618117)) (node (lf 846771849111306380) (lf 8855256896282189807644) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 130306960629957) (lf 137999850012710) (lf 130306960629957) (lf 130306960629957)) (node (lf 62129722695761) (lf 1044925280483409956) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 3154239495) (lf 918841537910636588) (lf 3154239495) (lf 3154239495)) (node (lf 93091568025198314593222676) (lf 8855401020266358947884) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 15101255893) (lf 7305577260705321746440) (lf 15101255893) (lf 15101255893)) (node (lf 2056427) (lf 107757508788280) (lf 2056427) (lf 2056427))) (node (node (lf 819738705199775878) (lf 1080976068271767619) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 4362575925) (lf 8855301946572114755638) (lf 4362575925) (lf 4362575925)) (node (lf 2089183) (lf 76969572433932) (lf 2089183) (lf 2089183)) (lf 3522845)) (node (node (lf 8412526040113556504708) (lf 7379517368183718068248) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 7822338331541218279556) (lf 698134917183275016) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1080992019110461640) (lf 1107967979624464406) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3391829))) (node (node (node (lf 4765048839) (lf 954846689523949592) (lf 4765048839) (lf 4765048839)) (node (lf 91277957943850287122169870) (lf 8855355975473992138780) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 130856783528078) (lf 129752774836272) (lf 130856783528078) (lf 130856783528078)) (node (lf 140753663541480) (lf 1071947978161651750) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 1204243) (lf 900818892459933748) (lf 1204243) (lf 1204243)) (node (lf 93694038668630720082395158) (lf 7379562416274619760686) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1008923978503880856) (lf 747672308155727880) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 9445881521099197104318) (lf 1153051255569743928) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 84122774184073) (lf 1080987068958376032) (lf 84122774184073) (lf 84122774184073)) (node (lf 4362592311) (lf 9372026953419035902006) (lf 4362592311) (lf 4362592311)) (node (lf 1990887) (lf 675621313334919188) (lf 1990887) (lf 1990887)) (lf 3440943)) (node (node (lf 7046750245) (lf 8855337958876459368472) (lf 7046750245) (lf 7046750245)) (node (lf 40136939708425) (lf 1130533257969762312) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315497005) (lf 9445615753738217619478) (lf 7315497005) (lf 7315497005)) (lf 3408225))) (node (node (node (lf 110511187370119) (lf 810737553593761820) (lf 110511187370119) (lf 110511187370119)) (node (lf 4362477613) (lf 7895990184446622285868) (lf 4362477613) (lf 4362477613)) (node (lf 14295916691) (lf 1130512371275055172) (lf 14295916691) (lf 14295916691)) (node (lf 2023543) (lf 107756703383600) (lf 2023543) (lf 2023543))) (node (node (lf 86321931657363) (lf 918841539252813888) (lf 86321931657363) (lf 86321931657363)) (node (lf 31339772813337) (lf 8265105211006091182126) (lf 31339772813337) (lf 31339772813337)) (node (lf 1728667) (lf 882780298319167496) (lf 1728667) (lf 1728667)) (node (lf 141304358904001) (lf 1062958370958999622) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 8117414155484147122316) (lf 8264843990133075312664) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1144019871287656622) (lf 8265105220901695832128) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 15638241477) (lf 1044916484390191124) (lf 15638241477) (lf 15638241477)) (lf 3506491)) (node (node (lf 7046897673) (lf 6420241642551826022428) (lf 7046897673) (lf 7046897673)) (node (lf 15638012101) (lf 1071941932861472780) (lf 15638012101) (lf 15638012101)) (node (lf 62129856929839) (lf 9445840933719586553878) (lf 62129856929839) (lf 62129856929839)) (lf 3408241)))) (node (node (node (node (lf 1138823) (lf 3383707) (lf 1138823) (lf 1138823)) (node (lf 90671650296583557193433100) (lf 9371729701549977747484) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 59928551710733) (lf 1130531060825522212) (lf 59928551710733) (lf 59928551710733)) (node (lf 17114718383) (lf 891802890870915108) (lf 17114718383) (lf 17114718383))) (node (node (lf 10537246853) (lf 1080971123422527516) (lf 10537246853) (lf 10537246853)) (node (lf 31339638579221) (lf 7527172396562072010796) (lf 31339638579221) (lf 31339638579221)) (node (lf 65426781003799) (lf 1130534363923857512) (lf 65426781003799) (lf 65426781003799)) (node (lf 16577896681) (lf 140746078945328) (lf 16577896681) (lf 16577896681))) (node (node (lf 5838675991) (lf 1008916274136809507) (lf 5838675991) (lf 5838675991)) (node (lf 1564851) (lf 8265060178308352278580) (lf 1564851) (lf 1564851)) (node (lf 1008927826794610844) (lf 1152996279988125704) (lf 1008927826794610844) (lf 1008927826794610844)) (lf 3326217)) (node (node (lf 3557138469) (lf 8264925054926368129048) (lf 3557138469) (lf 3557138469)) (node (lf 1728707) (lf 9371909871923351961676) (lf 1728707) (lf 1728707)) (node (lf 16040911015) (lf 9002749780780306956310) (lf 16040911015) (lf 16040911015)) (lf 3457353))) (node (node (node (lf 11074084997) (lf 819744752580083736) (lf 11074084997) (lf 11074084997)) (node (lf 1062952877763625100) (lf 7822284264148849655836) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1062970472097464516) (lf 1130533259983028262) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 70926083956785) (lf 8707908128071660404772) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 11745222791) (lf 1008913530458210348) (lf 11745222791) (lf 11745222791)) (node (lf 1098981675319574692) (lf 6715425586424339398702) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 15101255881) (lf 675614714654539784) (lf 15101255881) (lf 15101255881)) (node (lf 1711438234930348092) (lf 1153029265336860728) (lf 1711438234930348092) (lf 1711438234930348092))) (node (node (lf 963870385950048390) (lf 1008922871206674499) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4094074909) (lf 8855337975369133785142) (lf 4094074909) (lf 4094074909)) (node (lf 17248821471) (lf 6051198666989325418510) (lf 17248821471) (lf 17248821471)) (lf 3490079)) (node (node (lf 56628540203047) (lf 9371765728147973521432) (lf 56628540203047) (lf 56628540203047)) (node (lf 1630279) (lf 1130494775062216712) (lf 1630279) (lf 1630279)) (node (lf 16040960235) (lf 82468741251094) (lf 16040960235) (lf 16040960235)) (lf 3359063))) (node (node (node (lf 13355786375) (lf 1008895936929988632) (lf 13355786375) (lf 13355786375)) (node (lf 855780147877691534) (lf 9371900838335818137628) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 62127843418185) (lf 135250333057072) (lf 62127843418185) (lf 62127843418185)) (node (lf 16577880243) (lf 882796790993584166) (lf 16577880243) (lf 16577880243))) (node (node (lf 14161191059) (lf 1008905279020490804) (lf 14161191059) (lf 14161191059)) (node (lf 93696104730989123407757334) (lf 8855301942174068244526) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1558297154291384394) (lf 8560036922513145774088) (lf 1558297154291384394) (lf 1558297154291384394)) (node (lf 8658083937) (lf 9002902928456405270596) (lf 8658083937) (lf 8658083937))) (node (node (lf 84122707067016) (lf 1144037463741677664) (lf 84122707067016) (lf 84122707067016)) (node (lf 4228309039) (lf 8265042170506912530496) (lf 4228309039) (lf 4228309039)) (node (lf 1925315) (lf 7305649324896429572116) (lf 1925315) (lf 1925315)) (lf 3522869)) (node (node (lf 3825524745) (lf 8265060162915189489688) (lf 3825524745) (lf 3825524745)) (node (lf 57729796874309) (lf 747682759690207244) (lf 57729796874309) (lf 57729796874309)) (node (lf 130307900154029) (lf 9002902903167637831702) (lf 130307900154029) (lf 130307900154029)) (lf 3228003))) (node (node (node (lf 13490135177) (lf 864780749122306076) (lf 13490135177) (lf 13490135177)) (node (lf 1466419) (lf 7084360466799689891884) (lf 1466419) (lf 1466419)) (node (lf 8929188018558074372242) (lf 1130531062973005892) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 65427854778423) (lf 129749620293680) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 117108525670547) (lf 963875884313002048) (lf 117108525670547) (lf 117108525670547)) (node (lf 4362543157) (lf 9372026949020989390894) (lf 4362543157) (lf 4362543157)) (node (lf 1810525) (lf 1062924286098341896) (lf 1810525) (lf 1810525)) (node (lf 17248821441) (lf 1062977062656868432) (lf 17248821441) (lf 17248821441))) (node (node (lf 532509) (lf 6715389545532692463640) (lf 532509) (lf 532509)) (node (lf 8657575993) (lf 9371954901322555981888) (lf 8657575993) (lf 8657575993)) (node (lf 15906676901) (lf 882786896194338836) (lf 15906676901) (lf 15906676901)) (lf 3408193)) (node (node (lf 7181017131) (lf 7379472334386467536924) (lf 7181017131) (lf 7181017131)) (node (lf 1044945627757707400) (lf 738675560972320788) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 69826438291503) (lf 7305658340891777351716) (lf 69826438291503) (lf 69826438291503)) (lf 3195253)))) (node (node (node (node (lf 1204363) (lf 3506559) (lf 1204363) (lf 1204363)) (node (lf 90673421238057828838834188) (lf 8264952078723155656732) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 59928551661581) (lf 91269867372582) (lf 59928551661581) (lf 59928551661581)) (node (lf 62129856946257) (lf 1098968476816965668) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 13758603405) (lf 819749694678155308) (lf 13758603405) (lf 13758603405)) (node (lf 31339638464533) (lf 7822338316140471222316) (lf 31339638464533) (lf 31339638464533)) (node (lf 12618104422856248672278) (lf 1130538762238869612) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2023657) (lf 1108013059601662000) (lf 2023657) (lf 2023657))) (node (node (lf 5838921751) (lf 1080973874818842696) (lf 5838921751) (lf 5838921751)) (node (lf 1466539) (lf 8855446060660679245876) (lf 1466539) (lf 1466539)) (node (lf 794719) (lf 8781713103371979554824) (lf 794719) (lf 794719)) (lf 3326223)) (node (node (lf 88255274414894044026257412) (lf 7379508360984463310872) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 55531042086981) (lf 8265105231896812109908) (lf 55531042086981) (lf 55531042086981)) (node (lf 9076870068535266164902) (lf 747680006884605974) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3391821))) (node (node (node (lf 13221601413) (lf 864780748853870616) (lf 13221601413) (lf 13221601413)) (node (lf 61026184060967) (lf 9371810766343270563868) (lf 61026184060967) (lf 61026184060967)) (node (lf 8707854107422429315212) (lf 107762541953072) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 111225898279994892218925104) (lf 9445777891021384646692) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 11745222791) (lf 864786796906020910) (lf 11745222791) (lf 11745222791)) (node (lf 1098981675319459988) (lf 7896017207143898185774) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 1843413) (lf 8559964864919107715080) (lf 1843413) (lf 1843413)) (node (lf 70927023792239) (lf 129749620490296) (lf 70927023792239) (lf 70927023792239))) (node (node (lf 31337759301653) (lf 1008923970718318659) (lf 31337759301653) (lf 31337759301653)) (node (lf 499741) (lf 9371864823832450269238) (lf 499741) (lf 499741)) (node (lf 876647) (lf 738668407972724750) (lf 876647) (lf 876647)) (lf 3326247)) (node (node (lf 819750800901554310) (lf 7896071238244798824472) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14430052551) (lf 137997836550152) (lf 14430052551) (lf 14430052551)) (node (lf 9224444023324234301610) (lf 1153003976569323542) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3539287))) (node (node (node (lf 11208417415) (lf 1080947480969371672) (lf 11208417415) (lf 11208417415)) (node (lf 1071961176664227982) (lf 8855446047466539712540) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1513262256791060552) (lf 138001863180344) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 7852564565) (lf 1107976775717552166) (lf 7852564565) (lf 7852564565))) (node (node (lf 46732801122323) (lf 954863182198366262) (lf 46732801122323) (lf 46732801122323)) (node (lf 855784546461073558) (lf 8265042160611307880494) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 2056413) (lf 74770549178376) (lf 2056413) (lf 2056413)) (node (lf 8657969249) (lf 1098986069003206724) (lf 8657969249) (lf 8657969249))) (node (node (lf 1286173) (lf 6420169582758764707864) (lf 1286173) (lf 1286173)) (node (lf 8523341871) (lf 7896125303430559924288) (lf 8523341871) (lf 8523341871)) (node (lf 8929278100447367282850) (lf 9002758786880050085908) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3473719)) (node (node (lf 3288637449) (lf 8855392002071987912728) (lf 3288637449) (lf 3288637449)) (node (lf 12101532530700077023300) (lf 882790748511567884) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 130307497500845) (lf 1062931982679932950) (lf 130307497500845) (lf 130307497500845)) (lf 3211625))) (node (node (node (lf 11476770955) (lf 918820090991370268) (lf 11476770955) (lf 11476770955)) (node (lf 3691405331) (lf 8855247897879028072492) (lf 3691405331) (lf 3691405331)) (node (lf 12544200348022960848916) (lf 138001997496390) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 16577880279) (lf 140746078748720) (lf 16577880279) (lf 16577880279))) (node (node (lf 99516071190661) (lf 1008911880586788928) (lf 99516071190661) (lf 99516071190661)) (node (lf 11511056563710617616408) (lf 7379562419573154644020) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 6241820749) (lf 8560172030501967134728) (lf 6241820749) (lf 6241820749)) (node (lf 3195139) (lf 1071986461069115472) (lf 3195139) (lf 3195139))) (node (node (lf 794689) (lf 7822194189957278826520) (lf 794689) (lf 794689)) (node (lf 140750441922748) (lf 9371864833728054919240) (lf 140750441922748) (lf 140750441922748)) (node (lf 9003074085041038983332) (lf 1044916484390387732) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3195205)) (node (node (lf 15772000427) (lf 8264916049926136627228) (lf 15772000427) (lf 15772000427)) (node (lf 12175328511995280900106) (lf 85222083919892) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 132507192090799) (lf 9445480653445977653284) (lf 132507192090799) (lf 132507192090799)) (lf 3252619))))))
set_option maxRecDepth 524288 in
private def p27800 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x38cc7188d590576131c259814b0546075c4d28df90932017c6c9467b838a015433d47e3900a1f8a33dc1d11bf1114620084f4838b38647158fef19920714703444d889a139422841c59c5e1a9c71a837503a237e42c88e2f0d3e38cc3528e310ca62c341e4818f038a401c1608d59054619ec3318e250ec700e42b78f9d098e01e2331c56908f6198a33dce2f0d4a38c458683c9200e3564151869f1c66194c2c387f50fee200c40287fb0ec619ec17f8495093204e46c9901180f20044098471b90061c6a3f4c7ff0fd13fde1098565083e3fda803c155200d35162b78d44a01f1bb4801c5290a7540062978f329f3702ec0e14d45891a3e6a3b3c8170ece0c2a586cb0d2002014c6c980511a89400670c8cc92006017c02d9000a007075c6fc453d8a7a0ee2586cfef199238bc5868fe320051ef60c787bca00738642c783ed1b26403403c80351ab204fc801500d872612f41e3500b8d160b92804c14f00f12c367f78cc91c5e0fd47158b0d02a638641c5869f0d4a38cc718865300f200a401c80351c4a35642b482a308f60e943848662a00b40146fc4b0d87ea364c70c8b0d027204fc6ac9007806a01e2802c1d11c0d2c365868079006a400e3528d591c3238c415d82a3133d2c366c98b0d1c5540066a28d92961b386434f86a5097a05547198e310576356424c82a316193ffe1c883b28e3b0ee4058871d0f153ff628981689ff70c4412b4431872200fc2184ff98802113a7fbc5b10ba13f8e2c7839307d23f8a7fac5510aa6009a218c433076110b6218842d09e93d8e1c9858d07d23d8a7f9c58507713fc633e855e8f07063c0e247098e121e0a7f7ce191fdb07a47034f9b87223e6a7f5c203065535160b88d449f37010c1f783b28917003400e857909160eca392c5550c310eee1c983e71f3504861c4804d079a12641dd872502413fa62bc848b1f393c7e1c88f1e8e4b1c943c643bb8b0e12641dd4fe782a63f96029807885cf166402b83c685cb0b9418b82e68e3b1ffc38e4fe389520f1a7f0c011001a04ba7efc00d02611c963f58724857f1a14343813285770afc18782ba8f7b018c3de4fdd8a4e14ea7a2c52f0c0e1b2209ac36d1e8904ce09a801902653d963438f649fb7063401e81a69fb30bec17682f7135917ae200844a8bcf007c04a8f228a8b17ac2a285e69faf203c3a3c7f30e8d3f560f9824e9fa715f40d74489891213d27e8c36905bd3f3e06981309f9b150c2a286189f9715d421985ea9f93139c2254f1b9e36093a7e3c5751e7d3f16069810e9f8714ac27a4e959d263a5430e8e909f330c2c7cc88069f7303dc7dc4fc186ca10aa7dfc4d909ba1122410c8210ee30c2c3bd87709f7b0b4c7ddc81b0ebb20043ae4fb98a263c2a0b6c15902d93ede1b286189f6b11b432c4fb3832207f40134fb186ca0df23c3c0b901951bf637e878707713ebe2c483b987160ee27d6c18f0b2e157a251c0d9094611da7d5c52708953ea62cb805503853e9e7c887a69f4b0f741e88bc49f4701442254fa188fa3e7e40687b190021ec27cec39107e23e6e01c83b28cab157c356865509e93e6640b87669f2f0d441bd4f9586661ad27c9c4fd0d650e8e1c483a29f23200c3c34f8f89c213cc21c4f8d96b205ec4e74f8b946605ec4b34f8980a2015c2254f8780b63e0a7c2c3390d693e0e031844a9f030e242b183d707453dfe069810c874f14441d384389efb0cf42e786b8885707ec12e4425884a13442154f7b89f214d278ac5050b8e3c527bcc3670d9d3dde7bb8b770daa2dd27bbc6e10db22eb27bac9e90dc227021c3c4070d5e14bc30686cf063216fa1c2c387061a0e12380c043075d1bfe00587010dfd3dce355867d0d9a138c32c4f719e221f327b7c36d0da13db62b783ac9ed715c42d74f69831e070a7b3c18f0b3a070a7b2c36b0d953d8e25383c69ec3063c2c881c29ebf0a341954f5d8a2210f27adc28505c13d66021810e8da31aac36847658fd61d920dfc18f037d3d5e1c8818d008a009a217c575085e0eb23fcc51109e91c8e40287228e131c243fc4f558afa01141d84f538f961e0a39ec0d506551c2e385873c810305740404f518a1a3d3e20084389e9b166c0e24f4b81a604ba7a4c34b02d53d1e08380f7004d04060798101004d05ae289816a9e8705647a14f458d5614bc30b86ce838f063c2ce81c69e830d141c147198ffe1c623abc1591e811c4e389875690471ffc411477f900a1dfa3dec59d03891ede40b87b68e87202c3a147bb8faa1ef2386c70d0f753d0e28a8f41868a05b2396c5150e591b2e35586ca8fbf1dfc40287de9e7f16dc2f147ed8fda18ea40ac755100220323f8c1fb04b11fb640a88170fd91c3e38787f09e5b0cec7964f3d9e22201a79dc34306f93ce60c8819306553cde0fd82348e53202c3944f359e4e0dea799c395072e13d2798c469093d3cbe2e4821c9e5b14242e486b89e570a14794c1fb068e0caa793c8090eed3c961a480fb1e153c8e0b681690692043a790c5090d6d3c7e2bc83b29e3b20841bd87798e261de278dc6c51e3320743a8c7f30ea11d2e40b874a9e2f034c0134f158c761ae43f7880990162022398c8170e613c4e40f87378faa1cda788c81710293c3e18782e09e1b0d041be472d82b2029c1a5816c8e231c44396416b82b203f40b54f0b82b205aa784c4070891) (q (ReplayFast.packedGroup 6 0xbfc1dc85870d3a38f217fc373038a14cc71f87db037201543c6876500ee1f2c2cb8783058205c46ca817d1f9e0bfc6ad82a30d4638ea1d2c23d009607140dc80550fb60f242c083b90f123e443bf87dd0ac220042b185a50c3618d43128e0b1c1a16dc1d28d5302e205547e78d8a90030fc470a81eb1c051fee0a78fce8f970edc226478f8a9a178211ec7db047a1e3c2d088008b7b16f403fc07f04091e3e1f587da8e7f190c2a2422d845a102c2a2423d87d60fd471641b99b1a35040e287db037237c411e83f51bf508f602583c90b0218d41dc8f910fba0fc469e8df483731f6c1fa87db079235047aa878f0e7e16240258d391a8608f40dc87ca874b00c41d183a5081611ec3fd8e0e9a8738240ec8e009a831f6c6a083ed1a8535063ed83eb1ff91f2e0ea901483731f2c0dc4d3f86d60caa69ec5630b4915862b0862f0b4934e603b87db9a7201543ed90189a7700bc7c04d399f5e35346a08d3d0fb634ec69c8d3f058a050c4d7869f05c915a62b483a49667045c08a8b329a8335046cb4d59891a3ffa6a0cfaf1b2134f63ed81c5203a34f469d80550f8e35646a04d3da03a34fc0e88d3ca03b1f6c6a68055203301e401980c8a0270c341745005807236262b783b09a9b3ebc8028faf02e236226a4c4e50a7534de01c805700f11f6e3ed81551a9a34dc69f806b1a7a0dcc6c68fef1a8e16443528f690f060aec6a4836905462bfc1c286f706fa2c3c1a2817914353fbe69f81eb1a79363669f8d3d03a234ea6a6c1550fb63ebc7f786a502e20aec6c68d8b1a9a0dcc57f8ff38d4e0e127f7c1711b1a36540f58d8a9fdb182c7b44d8f868a3c2a6c4cd8903a2362a3edc1c51f5e363c0aa87db019200cc2b78fb48fb73fb40358faf101611340e28ff30722032401984c7075e02443ed818f0b2e1e0c013828b01b53fb6064803300ae0f1c2a18fb5898e3ffa713c7db1f69365e69f90191a8d3646802901503b2404a6c7cd8f1fde406c6a04d8f9b2e05c46c883cb1b1d365e02b87c50f8e3fb46cb83d72029365e71381d91c2935366a68d8d0546365a78fc575199112462488f1ea037015c3e2501983b234ea80bc405010140560b88d94a02705c46c4500582e2363229ec53d0745385e2b58df78c8216ba6a1cdf71c2e07447024d419a860f2c6a048019002385a7fece2d1bee07547024faf9fce0044029813100e23f9a711cfaf1c5a0f5c7114ff78b2a0f1a7f9ce1b07a2385a7f7cd4707ae35027f6cdfb07ae37d27f1cfa708c93f4e31a862d1c713ed670d8df303aa38027c0c41b1f013ebe1e883cb1c4d3cbe2ba83b09e4718d43198e36902f1a7c35286590abd202e27184eb0895200670281eb1c591f5e3eb89ce8fff023401347f38dee0e1237cc6f907091fae28781688fb71f6c3f0c1d903d637c23edce0903a237ea3ecc5971ed11f5e4dc87d58dea0e123e9c5270bd51f2e16081328f9327040bb896e8f8f16741e347c58b1e0f1a3e1c1591e451d8e1f787628ef70cf4797419f8c423fda0c3c187033d06e60c481b8877b0e2c1de47398ef61ce2397c77b0e5d1db63ea876c8f671f543e947a58faa1eca3b9c7d50f491c7e3b9871e8e2f1dcc38b47698f961da2383c7cb0e0d1e8e3f987a28f2f1fcc3cb479590021e523aac8010ea91dae405876a8e0b202c38240d1901603423cfc80b0f3d16d640b85b48edf205c3b74759902e1d62141c7eb05050ffe3ff83fe8f571ffc3d545b58fc216d22a0c7db0a811f063ec85408f371f5c2a044d78f8a135a3ccc7c709ad1dbe3e084d68edb1f2426b476b8f86135a1ffc79907fd1da63cd83fe86171dbc18547538ed60c2a390c76d06151c163b4830a85071d4c14140d18e420342005c70500151c0e381800a8e0f1c1c0054fa98aaa178a7cdc1591ff93de60258ff285cf0e4c1734f6f831a3f4a7b6c18f1f51128e3568fb4872f0e5c2514f458d563d127aac04f1f5d1c061c887009e9b0d9479d4f2b8d563de2217c391085d3c861c88f6c81b7056c06d46598d5a1962102c19104091b2635586c88d9b1aac36646cf8d561b3a0e0c18f0381059e0ac816682d305640b4416f82b205ba0d7c18d035d06b60c681ac835306340d441ab831a06aa1d7c391075d0ed61c883b48b7f1abc2df43c787260f1a148c193052111de1cb8476834f06340d34e35867e3c821d8c39107610eb61c883ac85bb017c16e467b8a5e19ea1d9c5990765071e03181c69c670e447aa4237863e0c6417041c3804e15440e1423384660c4411b4e3189ba113a717c18f1f3538ae305864a9c4b182c3274e1981760322703c3eb0726129c1734df989b2137422544318aea10c26c9c3691e55356601c80788e7f1dcc39f41c5838a3862045c16101153326200843c961b00e41f88fe6934716dc78448058a5a3dba401c05500f10b760c782dd1e9907160e281eb1c0d1ebe20084488bcf14542f3448f90161eba244c48f09111fee2b985e0874b0e241d247f78b020ee205ec0bd004d1fd62db85e08cf7185c7b744ab80c23f8a222c44509e90ece1c9806109560f1a0e2ce19200a0714717858f161a0f241c98063078e38647f186a5097a12cc6c98e311fda33243b190071c4a356415d82a3027e11ec4d141c59c320714664867b1c0d07160e2800d003a38ac58683c91c5e0f3c712869f0d4a15bc6a283b31c32) (ReplayFast.packedGroup 6 0x12043d687b10ede203435d8413081e105c699507b869602740b380ef01f201ac7d986b2a0f3181c32650778c0e1b3a835c09920d541d60fd80bb0c2e0db412e507388d22d52838c2f704ea0dea837c4cb15752ce659c82ad1576132c7c5506d8be61b12835c08f004d41a605a8080a0cf0a1415c506589ca10f2831c43d087241862ba8ffea0bf1db44084b39855a1be45648b38a08b3cd435b4b398e5a0d2c0bf835302ee290482289cd16f605b40b38f4909ee037407d80f901de1c045c08b0f0cc2417c17b83330d6e204c3bc880d0eaa246415582af06f609e40ca8b35167209a456f505f86ee41761bc8e6f1a5e106c739505b86f63c9c35c5019a032108282ccfbb0d85411e1a38abb01f6411a82bc0dd01d228cc1a5904685570ce415586b6a0ab165c0e050498c120db412c805b04b92b261a58ac8a06f3c443624b8588de036a59cc1fb06d208bc0478027162306ec05b825695bb1cbc3da4ac98a1e405255dd037146605fc5214a4191d205fc48e42ad8686410415646b3813a1aca3ebc2cf02e20922359c16720aa08d2156c6b30fae0ab43f98b8a855b0d0c0bc84fd148e05ac04e8b8502ce037407d80f916260ce43308a410da61adc406875506fa0c641b1822f1672065413c82ac94830d0c1c18319046a289e829822e8d671f5c3f98b111e9a0d0c1c2837d0da60c641b186b315922b7c0bc84fd141605ac396809d15ba2b6c0b3822f0b8e037407d8195157609e419c866120921ae2359c3850da614941b085f30d8a206440e88090ea21acc0bc8a271482415c2e0809d1a99415e359834306fa0c6418b83850da63e4c32d904f013a059c6a69055845e03e4829c577035929062f98a4108b2171c13587ec944f0d0c1be8363070a1b4c3968a27014213f46a685c10d720c0c0d9905184d6092a359c34306fa0c5c1c286d30d662dec39680a11486353419f85090b821ae2359c5050b8e1ae4359833f0672196c5218b0f209f03ec15c504d868640a2588c3850fae1fcc1a186d30dea2e240bc837d148a0c641b1816b013a08d41178b371706059c2e0819501ba03ec5888279067219848248f84944f2cd40bc8a26a0970f0c2af5049901a1d5415642d183660b42823c09d02cd411604e8a42a087040c15c503b81ba0ae281cc5f30fd91f5e37c87d7139e0d0c3f989cd02f2259c39689c708b2171c81c904113a140e636f851f06c240e4362881d0e1e18ec7a6826b131d40e62f685f31f82263a3afc7510ebd1f5e37c87d69bdf047c6f7501b90221ecc29a47d78c360dc43eb4b3390123e4a37cc13902f605d40be903920762ccc37c8a43013a04e437a838306320324066822f00a2406a81ec5dd014208d2599d0430e5a29145218b332079410e82187f320892cce36a81390dee12e4814878d02662ccc505826b1b613f0605d8fc0a08b290c80a809d09b213740b38b890daa14941b0813906fa3d3418c836315be08d41178b350be601042bb81150d8a178440f85b70e6e05cc05580c300f2015c229503b9f1640ec2878b56a08740f45c5904186ce40fe3758382a07b40bc523809d1f691fb63f686c4a07740e480a8f8aa0730d0c1a58f8b9f1605dc0ba89b8a06f05e40bb8b56a06b3f5c10c50338ea2092a410c67504f22082155c815055540c618c8230a05f0d9c3788382a05b0424785502b8f6211f2410c8210d8d40a61b28382a04f0d9412e50258a1e363a811c6750d8511162228420a0430cd427f8089203f03a40b1501d8b22070280dc03700f11eee3dd881ea0331dcc4085015813a05b27fec22f1fdf07fc2f04fe38082069a7e9c36102e61b0c089866f05c53f0e2b881a89f6b143c3ab4faf8352069c2a1800d1ed13e06287816c9ef315c4791c03703553c5e1f6901a8523016478b40d581aa0a422b4c47b0ad13c161f78fb4844f016c1134ecd8ece1d0410e4ea5807a06aa736c767100e1ad2721c57b035138e62be8e389c7f1ee424d4d59807e0eba1f2c3e51ab138f62be8045076938ee1b18f0c9c7301147ff44a5894a128427a4e2f891a1c02716c0430921386e21384458f461e62221c4430889100e20185be9a430a141714c9d9d9a327469081e91d4938561fa80371fcd37ee2408d978f62135a6cac57b03593646142836905c532767528c9d1b223c1264fc12501b5327664e8c9f1b2a390c6c68e6d1b2e3a926c6c03700aa36326fac5710355365e0e88ecc88d711ac7e14d959d4a07747664d9183d63b326c6c5910ae21e0c7b481ad1b2606aa6adc57d035935361a1837d1a8f0c6411a4d438afa06aa6a0c037034d34f62958ff89a7303ec400c3490883145478542d38eb60b4a21dc43b09ba11023eec59d1c5d1f6e7a784010f971364224422784aa1f620dcc1b90fb60fd47f78d4680ff089c2dd807e8f1b0d8c1bf402f805e106c29e478b843e1e263a387208a7b11843d487a70efe3e4429e47658c6a18947064561850a0ad2232c59b1ed1117e101855e874b097418f8201004e036c17fc4e309d6113a16dc0db004d08f627484f3089506e63ed83f5037108b62b587f4837308f402581c5037201543ed83c9074a305c60a8e1b05fe382406485610b2e3da43c1836904a6405416e82db1c7a0cac2c383b90f161eac232845f0c3608b479145619c723f4c7f18f7885ff08f402581c50fb60f242998e3f1c12))) (q (q (ReplayFast.packedGroup 6 0x27c5bd80470b9e0cc484b880f0e8e245c56f830d12330c4486a491786620994864471f82d63c2c8398b80808f05fc04f8b7b012e023402384c7170115066658e3703b637f2023c5cf0a0a0cc40bf89191236245c1a986610cba197c587834901f60ae478582bb04ee0c5c14384d9032a009c023806b02ae044c0948b870a4611a45c58f7d100e1cc43db876f0ece05cc24f849d07fa0fec0f980b10b0e1c7c2a04b8b86621b4c1bc86d9135e2e2c0f986cf0c122b7a70fca991c3e429c5bd50cda1462c3a853c5cf21ae2e04198826f20e6059c1a48b0f0cc20bdc0cb9097101a203c3aa8747214d41ce19880dd01f62c3c33082f7032e425c40ac815055d387e86b8b81153214540b480f901f6069c58782f7032e198470f425f95762a245ab833d04be2d4428a809f02d2435c06e80f901f62d4c57f84fd219a069c0cb81c50a6641cc37c90dd101a0e643d88484a0e713f435d880d0f622d4c25e90730901437e8308f4ea1bb170421d425f95120cf42e7825ea1b715ec0d7440d89aa103423f50d98a560f1422950d186da41de342852d0d99097e5ab851f15122aec520825f16b20e9622c90d084bf239c83b80bb0c160324065844d011a025c035802701de096c3e387bd024a0da41d2425b84be0c6412d50d781fa3e6a83bd077159d433607d80fd21b141de27d90d71efa425c866907709ba0c34785816b01f643665a9866115fd435e407874703e6098c86b50778da61b5c8668b5b09ca41da86bc21d0432020c0cb8aff21470d2485150d58176182c12e50d38dce1a147a250d18dbe2a5a867c6850cf5433636986d716b614bc3038f450892113c341868500ba0f1a865c263219307cc10e4b7d8c122df2863d05f0d712e0e3698fdc96fb0db43674ae18a1e3c924e7c09f02d118e61b386f1131d0d361568639139e132c1a64a4586ca09621a6ca45068a0d32522c3850dea29121a6c16b070a0df481f86d30dea1bac1a68365166e2a6c5c48b83171a2b8428f84f9067a07cc1318f4316fa15147be85cf100e39dc788876705861b0a861c27903660bb43904a45971205e452250c18b36070285fc47301b542f61e285ea8e9f14941b086750e9d428602d81bea10b07cc0d9824a9c831ef42264b1387661f1c1704adba10a203254ec5f314d30d8429286c485531d541544a43853e39024e7c639055a42f41c286d30dd6273c53490c12186431c19e83651f620c4454e88191012290a54ec52506c242843624a438b921ae479684fd148529a61a28fb115be147c53483451f623d0c56d8459152f13f480d8f7c939f0e1437586d3217e0d140b58f43153a099c0f98a971716273c5bf84fd067a3df44078747043a0864041819702ce03ec5894a9784ce2a5c27e850117012a7654c8a9d09fa09ac54b50bf870a1bac86090c304ce42fa863cadf02f2282a851c0fb02cd2a5e1ae85250be6428c54c86d7152e43162e387ed88b21fb2851c5f30b920cf485150bf867a17cc1ae90bf148614242e490a38daa428a85fc5f306ba42fa861ca9902f227da860ca4702f22e2a85fc6db09fa172485150bd899618e285dc3651e19408619d90210cc21cbc40990968e4b153c39250b98a0a1ae2789c1f31d99273e54e8f430b962dfa32bc65701a9263e1a0838092cf3eec363474f823e1b1c78981728c730ab43ea89670e9e1b4c37b86eb0c722e240be89ce8c730d144c7817d15322e2c138833d0b920d8429290b715be07cc2f986c5103220743a187510c7142de1a28fb0935f1d9c3a08218931f25ec4e689d1067a13f42e4851f06c21ae44038f110d8a17cc7d8898e8e9f0ab43ea8967135e05f485b83450e9e098c138838306ca2b8285bd0a915311d3e4d7817d12ce1f543a790a917111d3e4d7817d12ce0d143c687d5055a42dc3a78fdd16691d3e1a2816d0b92020c17a81150e9e40a47ee8ade8e9f0d640f981b30e9e092c2f685f31fba2e2c795c52f1e551d3e3a6874f0e861d7484c8301059d42de0be83450f1a14542878b7b0a8a2cd42e5902905ea045456f81b3216b36ec72e90b380be06fa4d7c967068a1e343ea82ad12f6273c4d783592152273428f90b30a2a271c2a285cb08b21b7c78050b3868a40a44c7826702da172404f89c708b20e041b389d10db640e24b3c7f312cd42c62bb81a892cf42c44b38179139942c60ba817d148542be34386cc8faf07cc13181b30e430d643a987210eba1d443eb50ad8366092214dc29b02c542ae40a82a8a153143c7ee450b8a163f72269c6eb0269109e21384d30a69429e10c8309055142961a280dd02cd428e84d86b8a14317b484fc0bb04b942763758384a13707cc403880f0e961d1c31cc70f049608640e786389e87027c7a1509983e6099c10e50978b9e141435d50958a0a3df282bc50f20ad424e200843684130c2410482a8a1230cc417b81970cc20dec18282a8a11f09e4846c6610555422e37386091ec9422630580bb089d421e28790038dd2400a842c7b1090141a62049068a10706ec7e850818e0e1f0283fc5db0baa157a83ec071019941be1aa86c2a0af1bcc7ee504785ee0dea81fc36306f934ce1b38343207d2ce602880788df30ce433086b6881f1eec24f42ad8df20ab459c89b920de0d2c3968f4916a22d4c27f84cb16ae411c28f8aff0672198482b809d02ce1c0425e8b5508d2) (ReplayFast.packedGroup 6 0x1c6438b82bd000f01a4003808a857b01045fd8037028e2ee2152c4e109e60e6421f818717b6313c20f821106260c9411a82a5006e01045dc82bd187607bc3528c4a857b2fec1cc84e109de315424985b0854b13842798399087e061c5ed8c4f083e08441898325046a067c5dc820f981e078c61d419f82b227e401a816117f5061e0c38313064a08d4108819f18f20a945e68037006a300c10784e109e610fc5f68c8d08360af2152c18703d231a20cfc045007222ac60c418786260c9411a8211030e1f9406682a500721f9c0cf81dd18b91f9e27084f3007210fc01a80370426107c15e8bf717fe18cc55181c917f2165c7f642bd82b2271a152cbaf007200dc01a820f17aa07845f486a517a62f545ef831309c20c842778bf1057a124c15247e580ca0332385c5c714fd16c623d8a9e8acf199c15c4187864a0c6c84f8186854b11ec1528a7a833f067c02280391765067e5e080371825061e0cf81870ace2ecc4e581ed1ed2164460a4567830e067c4e581df03c23da42c88bc8830f067c0c38bd503c207245f48f6117ad061e27084f3042200e421f8313064a08d40cf87e5041e00e431081871826107c5358aa3047e29046064187807207840e48187083e31d47b08c26830f07242b380350c4216c4014815913f2174455187e70e1601c4520818712fa03845fc47e5983607840e487e4833f08441898325046a13cc0ad815909c205747ab8041087e067c63e8bef180a107c10989c782c227e23f2cc391ec232520cfc4e109e605740ad8f57087e084401b802906260c9411a819f175e074c5eb8f690b2207b45f4419f8c42084c4e3841f0aca067c5358aa30fca08fc7a983a314822ed41ec8c2c94833da42c8864a938f2f040e98c271ed216440f68c74894f129c17148ab83be2f320e1c18f0385083e10789c717d9083e1078213183108461898325046a13cc2708211189e2f6c520843d181e0854455841d188d29061898325046a267a4e6c4e90726112a4cfc15b02ba2902108c99f06260c9411a821109e6138421e89cd17ae07240ea8bd51bea2fa24e6c15b02ba084c45589cd083a3d5c61681c903891bf61e486fc948306ac0c68549004d22ae0ad815d115622bc01349cd939a107420c8bde939b2f9c20f8c709397272c0e481df1769272e60681d3176527264e481e103aa30324e4cc15039230c24cfc313064a08d4108815b02ba30d44cf8027031a27224cfc313064a08d41088c35133e27260e48c18842313cc0ad84e102ba063c01383910a9210fc1088bed139206ac60c49c9872231e410788af08363232108c4e109e60e4421f89c909c213cc1c8843f042222bc4e58bdf08322f9a4e5c391083e107463849c98a920e444e48213115e107c0d58c12939306ac5ea49c784222f524cfc5490355174e2e985d90abd25ee100825c86070e441ca8436844302940b7421b84420c0c10d48579db634441e78eec89cb05fc42b434d87b20f5c68e42ad9dc634141ee8ee6808f0d34023849104be12fc023834d1f16124412f850f1fba011c272817b069a3e2c4e5849104be1fac04f89c7055a25ec19889c90a1e3c2c1a4899f0cc2425c4098779101e1d1c2e7808306a61b4c3798f8d0a8a09cc1bd82210d460a7c6c349cb89ca05ec02389c9069a3e2c248825f01ba29043698aff138e027c7c083490a02267c33086f9101a1ec425c89cd13952bfe272817b008e272458784690a46290457f84ff08161b4c06e82ad12f60cc41a6849104be1bcc7c685450d7209cc544880d0f6210347494b0f89ca05ec023834d0922097c25c89ca95ff011c15684e502f6173c4bd4adf8bd2192a54cc34901063e02544c6e1218d13961a680471f16124412f850f15322d4404f87eb151214ec27284bf087a10e4021906095130d34023849104be3e2c54c8b51055a2a2425c8b55013e3e041a48aff0fd6037419686f31f1a172455d84bf16a52aee28086610d763e7c4e64a99869a011c248825f1f16143c7ee834d008e124412f86f3069a011c4dc849104be0ab45448a991f1a1b4c5ad85250a0a3df44038f110f6e29a42f685f3159e02ec25c844d097e2d541db8b53022e11a424e4a99869a011c248825f0dd229061a680470922097c8548f8a939b11a4240449182fa05fc4dc425f96ae05ec4e64047869a0ab42658abb04be0d4c0bf8a99008e290456f8b0f0922025c86d8b3584de0bdc0cb8e008923435c5c085010cb60cc485382f7032e2dec28a816901ba03e424882af08761d542e0880d0d752b7e32d8331069203ec8518f0b0106027c26c84dd16f6173c84b880f0e8e245c8448ade9483196c54c8331171209cc5208083013e2dec2e58b8b161e0d2407d86e1212e203c40987470ef208841bd8195056a0a141788b3497172a645c48b7b0cb6172c1398331212e203c3a381970441290654c8b8904e6196c19890d717021b842e486b5101a204c3aa877921464244587404784be05fc54c8abb1482011c5c590cd17121b8419882730b92435c5c085010d72204c3bc880d0eaa4242839c68706d6387e29786cc97172a645c4809f16f6172c04182730662141437086b9101e1d1c11081950e3e065c587471f81f60aea023c17f15320cc470f8083013e2dec02385cf212e203c3a3891715be1c7c5c3c4d909ba422238fc17f013e2dec38f817f0106)) (q (ReplayFast.packedGroup 6 0x179e00785e6979319ac5e44bef86be41b25d9c40117652fb628d8f30833f0ce40cf47e18692413a141c1e50fc1062e0c5828287ff0e341ff4769871a1da25e0c52517812ef61ad8bbc97d3149c7fc4b0f8a5e2c3a37cc50d199115a628086f8806300c42b447fb80a61fea5f3c33d212d2f8e1a5901487cb144c816404380860f925efcf351f092f6e1a2816a97af01146a14bd587e640123e3c0630f8d2f4e0228f6e886338cc218822e979b041c0b74bc9850a042415c4bc186c21b0a5dec52120452ee634086890ba52ed6294836b0d992ece78f8438976302748514baf813e435a5bdc68705c51b0678886c105961d9a587c6110d061b224fcc6850d911226021848920c1273628a816c933f18342af48ab86da182436542d78d063fc216ac2d7060a0b52235c511080211aa0c1c77f03051f7e05085e08e33030422547098ad61f7a279c0a10bc513a60bc89648307158c1d14029800e060c27984e90e12061c01489f91f0e1c645878c1e8e33074c0eb8c3a830f00f40c3470983061c245dc8bb303ba2ef2384c7090e32303a384c1e303be30ea233c46717662ed40e58bbc8cc71c24331446788ce078c0eb8c0c88cf308c0e68c10845701444e641839156060a0c3c577045606aa0c1c31b06260df40148033030e01e41e484c902b22e2c0c14187805200cc38b8187133e13cc0ad84e902ba2ebc013818f16f6119a5d7c4f309d20e4c4e6844a97172e2c0bb817f11212e2e43d817912052e060be817b12052dee03b85af139a190422749cd818200a24cfc22b133d27262a185e08e2f056c0ae8716915713cc2748f8888cf27242338c4a8fbf16bc270c54d0bc5001e27984e91156112c0038bed09c200fc1c887df1832273461a81c9189d27360ad815d031e018c01344e18fbe13842798437000e2fb45bd89cd17992dee192831302b205740198231015127363ef8c1903be313a455cc4f0fbe30640038bed018222aa3efc00717da1f7c61a8c4f139a03045c049cd800e2fb40ae803d09e6056c5bd818d139a009a5bdcb7b09e613a42258c4f00a22f343ef81d318692e060e98bcc96ff02ac2254b7b80ae2f345bf87df89e613a47c3800717da00f40c684f302b613a40ae80270726112c0038bed02ba00f4279815b031a009c1c984e9044e1122003c08317022fd43ef800718691f7e3ef8b7b1799001e02d80068fbf2e045fa80830fbd2e06279808317022f3427480ab0896015c0034b81815613cc04184e916fe3e0c0144b7f986a2dee0eb8c688fbf014400345a58b4a1f7c69d44e58a120cfc35c418382b60574023807300ee009c0ac84e510ee20940c1888c89cb13945aac175107d13960c084e496a7018c7b34b0f83d2308a4fcc02913f202e45d84acf8ad6162c6fb49f98156030a4e5c56b0b5d271e0bc886c8fbb189c48f47178a92152c013402980521c5c11380c88e2f00a4192831b0fba1c5a3f3c3930891067e0728aba805303340148007064a0c4c0ac831b138e272c11787e713f2096438b89c90ad6067c78b83ed0b5e12e43238383159e09bc0bb89ee959f13cc27088bf159e2b5457f845508722b424fcc029139627e23f3c9cb005227243f38007005203344e58313064a08bc4e4819f0ad6056418d87171e2e0fb413482630b5e12e432383830e392bfe0ad815d072200e401349f993921f9e00385b706260c944e5822f0ad61f9a4e5c9c702ba056c7ab84f309c210e40c680cd006e009c4e5802913f22f7c5eb83cb008e0fd40ea8be89483216c0ba889093f305740ad818d006e009c7ab89f9184e074462e49f982b2106c1e58881122201dc0ba884a93970e4c189815906362f8c636841b110205dc1be88ee938f30b401481d118c5267e01b899e902f15ac2db87e78c82178a3eecf670fba09723f2c6410bc11e162b5878f0b5d1c76548817913e91c660ef81e918211c5e27984e9089113be025871c854b16dc7d640298052312c1528717177200dc277471783de30ea2d8c1a1045d13be60781e518750a960148c4b02b605741528027031a063c233cc0f039e307a152cc470052312c5ed800709e6056427083910a92155c61f843908362204152861b0bc10a9669d87810f56106c1eb817908cd00a65ed84f302b613840ae8029054a009c1c88393187e310c623843908360f2c48883f501990af60bb88fe854b063c60f818d181e072c61d418782b605747fa4029830e2ee40148c3f002600545ed800709e613a462383d9054a0fa46218049057a162c22442bd8ad60c8427782bd18a616dc40b42bd805e18a43538c58854b061c5dc8029187e001c62383d917b6106c7c7856b09d20c6c0cf85af1c2e191c34f8c5318b21b3c62b82118d7e2dfa0cfc4f309d2162c2c78448830f00a41fa8c3f006e303c01a8313064a08bc5ed8c471f1e106c0cf8197030e310c107c3cb008d061e189831b064212ac7b18c0705c6315c61d82b505922be2045c54d0bd1001e1088187000e30fc014c039177201141074007830e2f6c627821106260c9411a84f309c20e642b2841f087e0a9410a8c0f00822fec01b8bb9073200a40ac84e109de022c15e83a30f021e1438c8717035215ec62a849308f62c5452480e1000d0af61ed8fc31895022e01b8bb900820c4c190808b07b6312c35282b8811701045fd8037177200a41d187810f0a) (ReplayFast.packedGroup 6 0x456e5f78f3d17f5456679e86b8988f09e48a14c3b988e30ea8abc51302d9311e08a8c46a2ab028c07c81669f77044c0b946c786b619d43638fbb05a1407e19b8503203d454e0df8c0d00be055a6f7c6751bdd45462b9866ca293145407c91489e3b3c745de514f86660bac2b48f279e4e3e5a126cf190499410e33590429f7b41ec7964727823e3ef210bc727042e058a347c34b0d1d45360ed8e54979b144c1a580a31799452e1ad86c6a26b038489a5119832e2ac2736ce4321623f6c5e98fe32231082e19a820b05420a547365149814a05a28a3c3330d71195623884f48b33166432a514586b20d845a6514383e60cd4382508186721aea007c00f003e043a80bc8090d6a0a763a18705053a086239ac7330e6a1c143a882772102092261ad0170b8e30d280bd0171561450611785b7227f15dc2f0468d86d614bc346860d0da144f634386d0991b0dac646513b8dd61e32346c52f0abe1a3430886d0a2730a341704e3189b238c289bc4750cb1259e1ad896705b10aae330850101ca0aaa363c5210d8d44d60728a52a2670ce45fd512d861209dc89651318a86186208cc1191f791d4e14582e285530aa43a94ba98a462ea27b3c36b1ecd1e262c7855e852f0c3c1714217853e0a5c3c482168e4f0cd4393512f8dd61b320d8c1b10156095a895c6d3017d1cae1ab85f30a422082393c7270e561d9c3a3912aa25b0b840d8824aa2570c2414a82169f7b0d6c33a8fbd177944a611791278aee0942892c1bb04ad00f6118803d0ccb15c40d644a3851a0c1e33284a284a300dc0d6424d84a20c1c1264c158b223052846c50901d24232891c0350215356e0228d5aa243448457d82f71659448617682f1160d365611a8231007a365288fc03d00760ad288ec3c30b3d446e2dc8452a233144421f84eb0925445e1a49114a20b441401b82b4a22b03ec75290a29ee73dcc59682f51381444e0ec8cdca02f173c5cc40958402025480b51118ae215b415d510f8db22aca720ce4104b5069608281a50575443602f825aa217240c36c895692a723fc36c8952a1fb06440c78258a10706ec841805904b502f605e90fca2133f5c35a51079cee380410a8d2ea20b0ad487981aaa2073f5c10f46c78cea1b1a880c2850cd2199c5fc4feb8d5e3faa307c60f0c2a157a87fc0f1057143f612d897b0376009a87dc03b007a0aea863d0c704b943e62cb8782844314541a48220a1ef11cc27a504b889e1134203904a925324a44968026881f148433a8bbd08d2046420750f582b23ccc28a892c9d4b43cc75282b49e53196c79450af86d642ba879c2b50af60ae2878c33d043a43be7eb86ba86171cdc18550ed856e15dc61c50eb8fc20c5c4c750e9873611f426ac4d50841439e01a810ca1cb39cc73c86251ce942060d882e08d8315dc79f41b786be1d2c36041b5836e06d484050cd86ce4332871c1f3042d093e1af85f3049d43861b380bea1bb079472550cd8dde02fa864c4730959431e30a878304ad3fb609390829c7b0ed471e803f045d06861a381a11fd942e60f481ed03a6396a669c1d119a519fe238867f0cce198a2dfd07f0b7e157a683c3cd1a0d429e66e8ced03aa347284fc28505bd425e1a381050146059a848c03502cd41ee403906d9e222ef25dfd04f177e07ac5e5506589b21374229504f977630f40f78c4ca05b30f461081d71775408e1df90158a561122802c31f045d267e23b84f48d9f14bc587899f0d9d0ac6158832a9feb398466e81e31bfd3fc6142868705c13fb6019822e9f1b0d9c1c04f8b80aa11927c4c0550f053e1e2908bee9f0b181c32741098a26042263ac60718e91a46295836b0d223d8a0e3d055038d1076282841d0d713e0e0538cc98a2a33220e3c1c7214211327c0c6e7017d3d5e14281a31b261ab47ab4f7d8dc2252a7b9c2fd05e226ca7b7c3330d6d3d9e34886d09ec7181c3684f57850a364c1b486af17f13d4e2ee82329e53065415b4f1f9c8a407473a4f058cde3d1205fc607017d3b9e08981569db714bc7fc4e1f877e113270bc39b084937de0c98c2c8b3707ec1b686091156306c2cd87f09a8706f43f84d1189b2419264ac6af03fe0caa0d1c347034619a415b46c18d82092a646c6d30d0e387a63ec5c903e60862347c0a70d1d31e60d18669057531d63738f64817f14bc36740bd817e02f2638c15b050e3ca2110c105044131b6369909498d3065415a4c6381ea04140134c5d8366391262bc2e118ab165c629c05f1ed1313e0d982f11c89312e18f8311064a117a623c11f13c5310e18f8311056d30fe0788026987726cc08b8b468cc70a2432c40318cc600c261cc2b7057201040d5494b9296253c2af4c358b922a82618c2890cce3dca402c685100916fe20385be985b0a1c0134c2785e2238a611c6690d51307e2d686488d1f14540b7468d8d1e1a3260dc259182a097222fcf3908be0caa60cc03d1be9305602d8782982716b4373864e8fcf0e543f34c11834608ca607c03f0769303602a81be821304240b7468d8d1a157a603c6e702693016343867a98071d1c48b43e586920f925ffc4eb086d2fee2e390b897f3157c5fb81bd05c12fde34086890abd180e2fe86030abd2fd61a48f0a8c0b14ac22745ff8bfe18142af44d1976241ea017c3cb005d097e248825e881b13442064209866a08225f8c56f1e09)))) (q (q (ReplayFast.packedGroup 6 0x139c6004c098b5a24425e1c6af227d15ee5f083b70d5e302463b8571178615ec63d4bc3978630a61db859e978730bc2e08c0918ee15c435783270d5a0c540c6858b0abe00540d58235044e30a462081d301822f0a617c3b7181f13c47e44c09988207ac62f4c01844e112a5fec69d0ca12f1e2c5859e8b2b3eb42cf457b8bc219042cf44ed879213b42ca8e330af62f1c1e983cf18e52f1e5e383cb178515ee27683c90b2a38cc2bd8bc518de0f6463f45958b2a2f846ad83c91c7235142cc4be189e2137c21c8187086d166618a83230cd60ae22cac59509da15ec5e58c8107a6322a2cac57b09da3e945e383d518fd13b6276805109ce15ec278844a89db00dc2bd84ed072215240d683c9062a0c8c8e585990d4a320463b83cb191513b61e48315064616541e4803709da007c18a8323031a401c5f0906b1d4a069a5f0c037079215ec278832709da401c7f3831d010202cc607919b213e30045f083cb185631840e88c4497c30c5418e837d09be3c2c5f08c2918822ff462f8c0902c20dcc1628a249803312463281d1185d13b601b83c9064613b40c68c01004d303e1938315034e06b42bb823498033f9c80380da8af70f242bd8c9b193208fc01b831d064630047f384a718be07646144c018792326c64c8057062a0c8c2cacd5b1fd2166211fc03700ae01e48e78327062a0c740c68c7717ae15f46ad91c7077638cc5d88c0f0b2a040c050903d1866325c6008beb189a096411f8c8b0c5a058450a4c9b8af6473c64d8c772393473c0c6857d181e30cc0eb8c66993715ec1ee81db18e606342be8c0f185d32660c6857b178615f457ccc0f176e473c57c8bca98172edc57cc1d51775166680382b88af715ec1eb83db07920c741918bc7006e3f9c2538c6503b230ba2bdd1cf239a2f2c01b85990aee15ec64c8c930792015c1cc84f1062a0c7426f8323191610dc20c8fe7200e381c60582e3180243cc6338c9b05920a8c57c4599a39e47345e583c9006e0e4c35784f10d5a0ca4273831d09be0c8c0c68c0f0b32157c64d85951fce302c1718c67059247228e7c18d0ae21e228e6c3d91915129e3de84a70f8d303e35786ad0726303a3c4c6af0d5a0e4c3c447c989d21f240bd81751475472e8e583d107ae31ba8e5cc7f079a31ca8e4cc4d18660c9c18e8259192e08fc6268c67062a0c741be8373158d471e35786ad031a0e442be855ea25f263c08843bd868a059a026c04d09320ef21d1c3cb083215941dc8001074540261b3912e8ff310043fc4ff580a600d48044ccd9fea075c66651c583ba0712666c1cb1999470e0e58e54a233446458f51c1868a455a8dfc1e903c6382a8dec0551ed12f7e19782730b922f7a08cc279023146ee139837aa3730bac1bd51b786da1b2a8b9c19703892b6e2b4866115b5016e02d8f609d0b0d840b946058c0a1132740ce8507b60f5474041a9834e06a400685430f05179e0ac85e6a26f0d648b94bc986922f2287dc28f226d0c9619280290b820c4c11a4fd38a4a3f4a84dc26b21352a261998a8890430d6c41046b386961aca29ec3cb0a792c4e0308b1282a343ec8be8150a36305e40be8828a1f743ec32291b7019546ae25491aa82a31bd40a884e8a33315242ab85e8a1f746c432380cb017643ec5a9899ea1f71bd48d88647019602d405c81510a621a8c8dc80cd086643ec1fb84cf0a561f9c2249199080202a28dcc3e509d145fe0bf917ea36f089c4cf51b58a622e2a8d9c30d05c505460658151044e19144cf518f82fe463a0a8c6a30d4e192c06580bb017203340c382bb234205448cd899ea01b13348064017802e003405451b18d4e192a64fc0f1193d334e6698e5703a633ba669c1e919a533866708e4703ae39ba8d7c0dd02ad46b63e3844ca35701841e34c0f8b3a157a302c605078d10ce2198c0e99e333bc1e68cf09d0b3a141e78e8ca3533ac41e78eba8b7f157c0ff85bea34f1ddc1bd51a599ce33841e68ce2a347150c1e351a1862e0c3415b504f831a46825dfcbbf209d461e02d919a8b3f139c278844882130d2408443c18782167a5dfcbbf03d207b4633499f933e461a8d0c1910461467e27d84f915c5467671c843a993f11cc64f519ba142119469045799c660eb438085790575339667281d71c9115b62b68571056d335e66b83aea17315bc7ff505986b6416416c4cd78692041401f8166933f42e44cf81d503d633424cfd0b919ae074467a4287850e0c8c144899ea3330d246fb82b9056e063463151978a2a10da8cac5c10c95464e04d8026a32315dc7914c9f850e327a045c5430115463e0bc8876a31b0c34368518b82fe05e451a44e982fe05f427451898aea0eb2607c575181d30fe01a8c3f00f134fe35582851a7d461e8c38e451c9607bc6675187a30e339c0ec8cdea30f076c0eb8e74a30b0a1c07880daa307016402d909ea303115454b4f3986920564616cf39185a0caa7c1c5dd1f05273604f89cca2ff05f441f42d186ae0b428bec09d019945ee28d849aa2f325e484a89baa2ef144c5f151758032003408851738a46047c0b95171880202847ae516f861a1b328b6c1b31b3145ae1a18382a2cf098c8b35165832e0cd40f99164a2d31b545f7508584e217cc842516783e6092a8b2c5c9135d458e5eb90b11fb610ea8b0c19704e2384a8afc175130545760de861504b5) (q (ReplayFast.packedGroup 6 0x155c2a48025003a00542ad8021129624e433686610e26043c43d89270bd224a43f38d868e27252c49c86610a020cbc2cc8025003a005401084bd128211a456d848106ee1ed43d88713101a24b41579081125206542e087e7013a08ca4a5c17b098e216a2cdd08b0b3522be45791a919e921ee0128015069621ea496c3950722145404f843890f702748bb810f02cd1cbe2ab8549072a0e4428a809f087e2f8c2f14719813e04220d7c87b11861c6439787d50a9200540d788b711b2155c2a8855b1296178c13385c9032e382a397c5090e32236419b85990aae15442a4855b0686256c04181630e5e204c3ea894b014224b45fd86d31f1a15f24adc7d50aae15442a4855b12960e1443d88c30da61bac4ab85f31a9a17042728f3d14d12516304825c9223329c65481c9194921ee1c28549002a1c640d688d90aae15442ad86f512963d3445b85e3032e09c42e48e0a8e330e1437589570ab615242a885570dea252c1a0801d1f62230c7b4861904d617cc71d8e4f0366238a2ccc87b0b32037443d885b122224e407288d917ea137c26c90f50a2a0d240b38149028e155c2a4809d0bd21f9c67b80dd10f6216c38c891181ba21ec42d85131e160d145c047199272039446c834907260e545fa816709b21c62445c34120cd21ee43d890301ba15242ad8391097a13342638941123a24e4234888b1222249c49685010736251446c866d0cc23ad423e83770f6220347b74945898e24e4266891d124e24b41cd85570a920e441428bf517621f8426c87e70bd21a8c857910b1dd5244643d8b8a9117131c49c84cd123a21ec48180dd11c6244446c80e91122222c1cd892d124f14544e7488b898e222a48fcbfb0b8e203c3d184249223131c49c84cd123a21ec48185570a920e446138911112234e45d8892d0bd222dc1cd85cf1d65244643d815f171522ee142836b16f522be67883d507b63ab2445c5490ab60e4414982eb0cc219b475a487b8faa21ec44880dd098e24e407488d906820e1435182b9062e0df243dc55b0a9215442ab894b01ba00741c88bdb068a0ef449c8f0b010613dc28a85e10b2a21ec3c688e3013a40a445b8783118609c40f981b321e211ec731487b81ba0d1478585150b2a155c2a484d909be43d41de808317b624e42ad855112961b4c266891d0736115c21287a3013a203c84a88b690eb0ccc822482986723cd42b447e78b9e22da3f2c5ad0ca11f8e4888459123d1eae1b58ff08f033dc429a477f8efe210c0ba887a8eff05ec0bb88288e372274445874f10e919160ac850f091917462e889310b9e22ea2e8c5c70b9222ba2d4c31906f91696477839b11e916668d88a40809b161c026457d8aae15442a4855b0afa252c36a89568b2b155c2a885490ab6252c2e3892c8b1b0f242a485510b5d15f636f86d712b515ee49385c712890c0e28683028acb149c3f345638a4e13d229fc3db1a0d14f629c85371e6513b63038448891b1aac2948f3288c3334c670444b82fa05e44b84419868a40a21d1ce8123490dfe19e85c909fa1ae211fc1e1047d0dd622a918a847f08440f28e7284233af40ee8e90808b16dc89885e0805f09ac81c40038006356c18a8323005e01147f4848d0571075605080c8808b00bc001857d07221abc35683bb0b2a0114058c0b1187a076461040b183aa07ac6124045805e000c02283f3189a02c42be83910d5e1ab463381d10b2a30ca022c02f0162000c6ad80451c7213c4273859902063e8c03c40b180060e641f3823e805f00bc001857d031a02c457c8bc4805f0edc357800307221ab42be8595205a000c8e3802f0422074c0f48c2484230edc5e38bca805f16840178c0a8163000c8e380b123922f1c5df40b180ca0dfa017c065177d000e0588be1000613b40c683750ae2473c63783a3005e320c20c859f0d5e1ab42c5855f181224c2017c003239e31bc2b880b117c213b435786ad0d5606340c38bc3005e2f943238c8508363224604855f0b1a16a41088c868747000c1ba91cf188a02c45f0861b0c662f0c64143758746000c6408c4506ea30042cf43a389da2efc1f5804686ff16845df437583aa30aa058c00318fe473c1ba4003800602c41bacc8b189207ac63240b1876e167c0018571076e13b435786ad062a0c740c6858b0abe02c43228c49192231941bf83750b5a23a2058c6af0b1613c427386ab0745000e2bd8be1076e13b435784f10d5a139c355818d1852000c2b8858b0abe00546fa802f01620e8e30c81ed8176112a058c327062a08d40588419181102c66288c2f044e30dc0e980c1179d00be35787e4800715ec0018419083600bc649818717d500be614857b0006106c5bf400398520edc0018c0f189a089c2d28c3280072f840018bc3185215ec1db84ed181e089c0f68d3b0efa1e047c887ab1eaa11843178c36800730a40178003030e2fac2b181ed17a1000e017861b185215ec2768bb7192631345f5800317e6089c61981d301822f2a001c5650096118429e87a90f4e000c3f1877f1f221c6c1d180b10a7e098c2e84bb7985200bc5bfc3b709e2139c22581ed844e2dfc5dd8c2103da03045db4bbb83b607540608bba96ff2f740ea8bd88ac70edc27884e716fd00be2bd861b005e30a42768563189a16945f98227186516960e88c668ac716042b185a4805f012c0174c0189e2) (ReplayFast.packedGroup 6 0x147c1c94021886e04bc010871a872707b41c983950aca04443f887d50f6a20d43f187cd1e222fbc0bc889c872b159408887f10faa1ed421b8343207e04bc1ca845b008e408c0bc85508fc7159408887e30a690e4e055812f072611323f8c7d5086e155c2a487f0906b1f5421b85650222155c2a489c70fe302747a185e11a9a10da3f1c56509fa04423eec52f08a51f2e1b18d20838714745f74021886e3d34012801d002a00840e1471b86ca1fc2322c09d045d179636b90948ba317447058e1d03d2332a2e8c5d119ee077c73b45d1a37e077467444c59c4e13140ee81e10392396a262c4c5039643722d2c0bb04b515f680d837e8aa3227443685f30e3511e62d6864e886f1f542a885570a920e541c88479086d15ee1a2903e8aa3155c2a485e90aca04442bd85510b4a04bc2be45a591861f8a2a8c57b025e15442a485a5233215f42d745a58aae15242f485d10af604bc1c983911dde3bfc76e8ef7079a16943ee8e928ba3170409785d10afb1bd4326457b8a9200542bd86450afa155c2a487cb0bca15ec2e88ef703ca3afa2bec6a70aae15243e585e50af6159408885d11e020e042be47cb825e155c2a485e90dea307a2bdc393072204bc2268fbf0af61d5c06083f70b5a1594088817d099a212c22c88608af715942bd81108b4b04bc2ab854915bd1596097856488f304bc1ca83930f9505861e883dd19f504be097811108f2143c2d281610de614ea2d2c12f0a4e04422c6c50108d2039456d447988f204bc2c6811089e737cc70081d3198d131672281cf1ce9061e2658110825f04bc36b84fd030e04bc28e85ed0f0229a211fc5a511d1061e0c38455008e13cc09785ed14d205f440c8809106a13148d89177047d20d6279812f0bda29a440f8737103220240be818708aa011c44088912362214484a8569105e20d404e8e3b019220ec055913709762152440c18710d3115442dc4cd008d061e0c381610faa216a279c6d7025f05fc0b0812f121e11e63ea8160830f05840978187060607b63698384830f07b40b08395072213cc23c8515232e10e43218e971dfa07840c381c48c8b06ac0e241ed872a0e440f6919709e705843ea91b483db14cc0f681610bba170409785ed125a227443484fd09db0cf4246d15914d10c0e36b86e3121d07b60b0864302be0e148da416182c207b4276848d0606191426584f3110e1cbc4404887860605d4425872f88ae240a279c89702ea2182246c5570a9217042f0850d005212320b0c1ed02c21cbc322858c82c307b439788f511c623340f6836709e6155c2a48025002a0e44010912f0bc63f7428680a90ba234d46c08edd02c22204443839b1207132402348f58dd607b2471c1ed070212fc08848cd919a07b2279c1ed09e62336322872e89e707b439781ed09e61636265877e89e70d0c81744ed82220e040f644378bc610da0f6c1ed0aa2155c30c854907260e541c880bb1bf210e4279843683db15442ab861907260e54276852703d913b627681110aa2155c30c80bb0b1a23341b28f41008e46c446cc077019523360888047099a22422c6c5570aa2186427681110df60d9402388b70af713348d844ed8afa0444461858d119a1bec27683c90aae15242f08393003a00541c8869d11b23b747688ee100f23f9c25e857b1b85236627683c90aae154430c88d907263ae42a4801d002a01e405d90bb097a3a2c0d681dd0371236627683c90aae15242f0801d002a0f3477d8ef700f23f9c25e8ddd0af712642bd48cd87260e447718ef3079a3bf2461c45b08aa24c21a6c34d055922de1a2837c8e5f04441c0c3810e5e22460be817f10851cbe1c086eb06ce3d048d843818e5e04bc26684c7008e0e043f3885b112205fc484489188b61b7c43dc4fb0a3e05fc29a8a9711ea1f3c4538809176215a4466485b82fe23ba3f3c3670b290e0639784c70d5614c45c583670dd60e04189851720011ed60bc88968e5f04bc298872f213a2e2a276c393072213b442b83cd0b330f5467e45958dd63d02276c39307223b4429f8eec88f30e541c88641232d08fe84a882e84230db44a241af847e0842097c393072a14bc27641118222240c0d78891068a04bc4038f1108f21b4c37a86eb1f62253c4ab8a9d118504be00a8025004200740888903035e22441a289cd125204bc5ed89390b2a22dc84a8be70da6196c33090eb11b116560888903035e22440978bdb12722ec41c288d90da615a2097c59511b2216c0888903035e22441a2903f11c609e4177812f0da61bac4ab82ab023224e42598940825f044448181af11220d1481f88e30b2a216c2a88025003a0e0c09783650f06045446181b31b3221ec13188b68b2b216c088890308f21bac4ab86f5129e06bc44883e512720d142cc85570aa21524012801d002a0e4401089cd1f6224a42f08595118618642f98ee91d9636141cd8143029a24746f58d1f09761fea23cc111070a240a088c11111b20dc42cc85570a92009400e801500422e2c1a48b81139a216c49490a31e4a03ec5d887e70bd235c41b984788e270274064455b8b4618fa23cc015004a008400e89290b32155c2a48165013a17a43f38d6682231c4c448818110b60444330847882231c4c448818110b6044423cc4c71271044638982930b32152401280150ab611e4336811105ee35ca389c2930b32))) (q (q (ReplayFast.packedGroup 6 0x41da415c193031e0b823efc28b02463f42323c82b031a191c0c886450fbe0af242ec0a11ea51f7e0c681911056191432384cb10ed191e1a1904f0fbe0e14323885c8fbf0d0c3ef464586961912415c847114620ac265817f116520ae42388a302f620aa48ec3671f6d244e49c89408fbf15642a58191031a08bc3ef904e92230f1c226490984f21c9a464cff70bd521de4128b5510ed077e0c7818d09e607240ef8cd0859b063c0c882cc918b24b446288c8859b0db4166488d8dae2ef2294c457008d04363748529099604348b7866a821b004c011818d099612fc0868699057520960bb882490c7063c43182e4904b22340bd882491e338840e48e60911b132c0bf888c855709e415542cd8c120962162c51d0d8901d647882c500ea368a162c2cd058a3912478ce7d058a36ba469c18f031a384c8e18e7e919f065c1318e12910707cc7cc486f83660b3a42ec18f031a1312426ce1d1cba072473b4847831e06347f984c4908b13cc418ccdf039a391215ed18f057a2232336c54b031e004c011855d031a132c42e86f7097e19b408788f1099220c48128847108a21bc46780671221211e42e80130046132c25f810f204a1bdc2a588f1099220c47ff88d31226220c03380e10992211a422c0e51089211e2a9801b031a12e41e38930908b063c0c68661121232d2418c54b00263ffc2ae866d031e0634418884d108a198448788470736340c73281cd1c51243e2868fdc921335740e68d5e91e3004c00d891c90c7006c011813090bb21740bd886310ba232456488a3121224142e484bf097223c40cf88f69213415c431c85d02ea24a242ec4cb107e251436986e90de6218c48783550996217441885590a96004c011855d031a2b2441585e3121209cc25f866d021e213433088291486361a4a2d0a90996243a4a0c9050daa242a462c2f1118924e636c86e112b121be07180e510dd24c66578cad194a0f3465886a519560a8465a492d85da0bdc46d492982f621da48ec4c900f1243e0bb88248cd7004c0118193031a0adc15a866b021924262e4885c80c301640308df891f714ac1df85ea8fef14043b54437886e2d2c3fb817f165d184e3418613236d23d627f90e891df09947cb4437886e23bc49389cd01ba0d2457e84b9097e2d242ab8b4291df2cf42648b3711de12fc5a148ef886e2b245439095101a1ec42e78505099626d4287839b09722d240cf846915fa11fc06e8bf491d313fc1cd84288fef0e1447a8f43167a23bc3fb8455099a2cda3fbc8ef17b62d0c7a18b3d09fe1fdc47488fb21462bf4481d01b0ad123ee7a18b3d0fee23a404e8a97150d23d637b8b4a91df26d43f9817d169523a636988e921522d2a474c6d70fce2d3a152c29d2101095e0fd82571e6e0a9411746f18a521bc41b386cc91c70e6c21047f78a3e2d2c29184b9169108a6308860d0abd0896112822906550b1616482c51ca501d66d782c71b3101be03a806f004d01f61e8845d1f4e1fda01dc07d0076005241ac54d050a153c2a18834919b2f5c8c8843a91871a1c5da43a988762f4c0e240a58752029421c48a788d2146c24e432386460c5400182b50cd92276286853a912f048c0938390852314bc203860d089d005600a82908b7f00542df4891802a37da443c0151859220600a8f3890f7005461f486d802a318a346c0150d1902f600a80bc90c30054880460f802a183a42ac0152095180e00a86028d9f0054367445f802a117a428c0151895212e00a8f5685af005416b4843802a2ee241dc01520fd20d600a8bf88bff00542ff482f802a2fda080c0150201174e00a85d28fff00547a347f1802a41aa268c01509a11e8600a8fb28abf00542af4027802a009a18ec52d13f102c63d0831d0161167e02b84c7201a150c1dd457f80aa054c23242db802a2c3401c82da863b1e842d0831d177d155e23484a78a022b6a18ec31d062a0df400183230aae1e842d086af0d5a1aac25380150d461a747d685971f120b8c0a98b0d1fce15fc181864309721bea253c4a70b3d1f8e01c83ae894f0c8c18e859d2356129a232c46505c606fa3e1cf3d17811c2e3e1870b14f11f0e2e785c916311e863d086a70aad1ed62c88f888f43000c60b8c6703ba31323bfc11122be27fa38ec0550a863da238dc3d7008d15961e880468aaf31ac0018c1d03ba316a2a8c3d9008d122621e84891e9d152600a836903f60a146c98c7102ba0c9488f80272306449229ec31f06220ad2273c1870e3a05dc4ff43939c46071210dc19704350e4600a809123250e0600a80970ffd0a9600a857705490c0e0088fde830f05e40bf89f4822305e40be895c80430cbc83840158aca04440bf8015099a00844748187002a132c2638111060624b4477845510f50c0e010801509962e2a11fc7b10f41061e00a8021047e243c1c08186847f008435e801509960c0c088402588b600763c08bee802b0054088802111210056010877f0042139c4218393097223ec08b8025003a04c425f83c90aae152400a83910a1e2b243e188a7013e23bc11f85e90b9e371a273c393097e00842ab8549004a00543bf81590a1e2b243e1809f0bd2139c0bd839110962144417839b0b9e31ec29e8eea89cf00843bf84378a1e2e0a1cac5290d910e4e010890311220442097c4df09ce14ea010c56502220e0401085650222) (ReplayFast.packedGroup 6 0x222e1c4838f071a135c41f87b10cea11fc0718838908f222c423492d90622214413883901d21f2c41948bf8cde20fa423c50d125a22144ac8847117d256641886f10cde148c41f492d906212e44a3892508ae43344a1488b8a1e149444284b907120e3c1c684d70f6211fc496888b1112132c08b8826911722141c78389071a135c3d8847d0cb611fc06e883101c603a44ac883f0cea132c419888b1071256625c84cb10a524b644284b911fe222426580e310a520c6418892d099621024a7c38f071a14843b7494b8a0211fa496c885097220c442388f89217045c4514905921e24ca41fc38f071620fa442c831120a242c37b892d0a162212496c6f72151244e28288a29217132c25f8175109d241625f88f291ff1484451423f89fe108c11f847e888b0e241c7838d0a0a1112424c92317b62122222c5c70889228e1c7838b114523c6369890e91b71b4c0584831899623fc418838f02be05ec4248927139a03741a48833097e213c25386e10db223c442f48d387120e3c2b486611f4120c646d883102f622fa418c4cb106223fa41fc83f1c7d20c641888d3099605ec42f48f190ca20c441348db897e132c46d88f111ff05dc0bd882691e313fc1c7838d11e21eb447bc5250edd23c628784ff07120e3c23f80dd1e160d2c1c7838d0a4a05ec3b7882d100e1b6484a48e7875e0eb400691a291c3365c23f48db82f6132c42748d38e5e22e2462c389071e0e3427f8421047e11f245cc389071a22e245fc4cb10c922e619985050b8e1b8480c8bfa914720fc3dc849c912f203c3d1842890f7123c23f48478a460e3c1c687f7108d21b602b8026908f1ee4423486387120e3c1c685050ede1e744038429212a171c45c486180ee031242ac5c709c9212e81584d6908f0e3c1c581170939210e2978f6283af3b2468e81d71cd520fe1c6838f0ed520ee02e87c4906f468484f437586ea011a41ac331237520c6287900e905f33b40eb8e54905709d436e8e7e8fff080404047f1804e042c087809322ad1e2628082ed211d1b3e37483948d1b149c3d7466d8b6e446a009c01312590576009815c8077004c01d406f802601ba335c013112d08a600982288c8f004c41a42db80260b6a2a4c0130a910e0600983808723004c1c8401580260052307c0130f1116fe00985be8c07004c43d45ff802621b22e9c0130d19157e00988608abb004c3074553802621522a0c0130c0513ce00986ce869b004c42542d780260b5a166c01310850af6009883a83bf004c2ff41cf802620ba0c9c01315fd040600981008323004c2e9418f80261ffa0c6c0130fe10436009855e804f004c013402386da0dac0e0401b935a25dc132898a802706340c784c50d4e211c0c7818d0046004c00d81d103ba37fa00dc18f031a23c2009c013031e0634262802306f2006c41f810d122616b441b88e709e6019c0e881dd19850436011801306f2006c0c7818d098a073c415810d03be228c41b82710b5a2412086c66d0322063432283470cd5006e26580138046004c137864680270634011819300260af445f826311460644086401391b6063c0c684c50c8e09c41318905117e0b3448585ad0d3e0d340098def11ed004e0c7818d098a16b400d8957002612f403c434d831e06344ab80131fcd064e011818f03260d343238263117e3f444ac818f031a054c4ab434d839e20c215ec5411061043632282bc8047008c469810d097220c2086c8d30046434c086402391c204e4011801b10c604dc0c7818d11a613142a9855d09e623148d084cb106202fc1a6455d91c205542ae48e190c6063c009801b031a234c262882b09e601e42d684c9069920ae4a5882b11b5218e00d8023039e238409888630cda20c44694863831e063443184c5213e1a5c8d048e1839e234c2658830906f004c00d84cb00f120ae17a883e8abb234c2ae882b069a20c40e7801b0046434c09b482b8cda063c0c684c5104b1a9415d455d831a063c26288d3031e0634352869f05760b9403a866d0aba236a2a9c18f0d2e0b9403a883711b6154c2aec6e311c1152e1af8f1a8a830b341a641cf86d6152a0e6c541039e399c0e68d18839f079c0e78cd88ab30d244e645538cda2b84412424f83e6093a2a5c687105504361a690a902190d362ac85530a9615744a78f7d11fd0ab6156834d1dfa0f6c68b495b813e33224acd17f11fd255e6668e611c42073467c4953867a42542e79034929f1b8c36f890492970bc417e8836906320c44a9466b8cd619b24a2c6071db5240e27e890290631b8c36b890a89e7063c0c684f303be20c24a0d05521821b2249cc0bb00b524c6340828d05c5120628180e9090111b623687f8925b056c3f883248d67356c21d41af835e071205ec369017914fe5d886b2821b043433643238d5a0c8a112c0030449029628a80a487af0f5c29f411985de04621e2c2670789070e36d81c292530d8c7ad48c38a4a3a1211ec319047915c60018d8c86ff10dc517429d8dd2230a128c57104a1085e36f837e842b0cd414e420b842a082a0dac33b042d06260c481b4860b0c1489640bda1fa02f2430c36910c1215629588549043148441045bf8c0616fa143c321050d21461ab9084878b0cf463e432787ca335a11ec32710a10576235823d02ba056c1e28391004e0eac7c748b3851a196243bc3670dd6)) (q (ReplayFast.packedGroup 6 0x5fc3b78807030a0cb41a583450d7222942e788ec830b1b5c27e838d071e14743b5881914d217b43b787cd0a6a201c3ce817f124e3c2c0b384dd010602743c88185115a085c3ea892e830b179422a9023115103b628e80dd01da0e2441c8184871303f4281418582fe23ca076c0dd09fa1b5c28e838f071a3d0c3b788390f9a201c42485350bca116407687d5127503b625a91771059002636b800911aa108c49a817f02fa23e45ed885280131474004892509fa0e3c1c6817d0ede214c4038bb10bca22c2004c17f1e8623e2002c4d70f26057c1c48859000a24040af86d9106624ac1ef800901da1bc486b893681db057c041809d0f3218e2004c15f01f603f4413400582be1e4c26b838910b20024002837117b624dc29281851e861cec27c872307c203b21c4c15f02f6240441f88b502be0e241c7838d0a4a3d0c49583df0b9e1dbc3ce842901061d5c1de851301ba13e241fc15f02f62404396852522ee027485284f982be0e241c7838d126e13e44704839871e0e342808d9707120e3c4a547998b9e22d2377c3670dde3d0226bc7930716057c26b8799107224fc43b8900907320e43f388f8907321dc41c90d3120d20e643b84fd071e0e3436f851f0ede1f344038535042e1164452872d11d91e660af817f127e1e6449590d3129a22e422b84bb12351e660af8839129a1b9c3cc90769073057c370883302f62162419c15f175e34e4413c9370846235a3ccc30d1399135e3c988271266057c4aa84fd07120e3c1c68833121a147c3cc84d70f461ec441c8757077a144c06e847f127920e60af895509fa0e241c68083013a10a42e788bc9067057c0bf8954906342541328f26904f057c4aa87931e8605fc48647938f261b4c0af888f0dc61b5c36f88791136438444a479382be223c27e87928f9717b405d8d3c8f27057c44787930a3a0e3c1c687cb10f20d843b6876f103e20443e686c50a6a209c43590bb10e20ce435c87d50c3e2252413c15f111e14748b487d511291e4e1c5888911361f2c43b887887170e2c41388790f26057c447851b1062226c47f883f0226047c337887306c60b8c187903e90630e2c413887906ce1e4c0af888f0a3620c4089811f10e620fc33782e3061e44ea418c38b0f26057c447851b1145209e1c587cb82be05fc44747938716057c27e888e8c730e241c68897228d11161a58166871718e41c5844517b63d2486b879307bf057c27e83de8f27020c0af8389071e0e343c9892b116a148c2e7876f0f3a10a23c9c083071e0e3428d817f0ede1e743c844f982be13e449b84ff12551bc60af8389071e428c0b388d70696198445a851988fa3e7c5f34445871618e422244f989f213ec49144458a46057c1c4838f071a146479290a3176213dc041876f107e228c3ce88070cde044c08f86f10f2205fc45a844512551e461c4838d114a111447646f18f960e1446e8c6d113d14662918389071e0e3437884fd0a321dbc45183450f5a047c3c8847f07c2037446388d102ce1e343ea8083013a1b4c43147918af6237a378c15f0de118e61c5815f0a2a2ebc7a18f250c72148c378c93707c2235a31cc51b0a3305fc47983e11195108e28088d287c30e241c7838d0a021984425438b82be0f8442c882709fa057c42c851b071e0e2c1c684230cde14648bd442382be21641c5838f084645ec3dc851b071a1daa211c15f10b2108c36986d70dbe21947a2885e8847108c41c815f10b2146c1c7838b0c72047c24e4423884621940af885902fe21041a2913a8c730e3c1c685198ed61ee2211c15f10b20e241c7838b0cea20e4211884f11a620cc1a485190226229c3dc848f08fe11f406e865b20cd14660af88590f96140a211c15f10b2108c281c17f1081108e0af8859179220cc19c851b071e0e341a283610eda253c40f88110f9a1e3436286b90a6a1bd430f885e87c3045c21183e0888b173c21444238a3613f445143e182be223c0bd8523022e24041a2815f139a244c49543df8a0a24aa1ddc05723460eea14bc0571fed08fe0d982d482bf0f7c0af8847052e20c444283e11136143c7da8d8f010603744828389071e0e3411f43e1908e20c41b38f4110620a5c1ef8847110a243c866887f112a171c46286610c7221c21efc3e102be12e44a38423110a140c1c4838f10f60f7a211c831110a12e4074863911a90f7e1f084b91062057c4a384c9122a0a5c1c4838b0f260f7c86685a312850f86418815f07c2148c211811f11ca0d8c08988850a06211c3c6830f117e0b8a211c8850a06228a1f0c523110a140c41888bf0de1057e26480470846111429088850a0605d44a787ad0f22057c14b8389071e0e2c1f088ff107e11fc0328113023e19bc06e81571259108e423890f0a321114211887f0a1e222a211c519088a211c14b883107120e344a7879d0842108c2e085cf01063ed443383431a8e45aa28cc8470a3111162928847052e20c425c890f124a11143ea8942908f1bdc418429790621bdc14b851989ee3f7214bc8310dee12e42648847122a242c49085190972132448a85210a1e21f42658296921712e4264884712b22452423c8471fb9222e418888507120e3c48545198a761464418888507120e3c26582971116242e6c780dd08fe253c3d6488b9216209a14bc831110a222c41f88a306c61e343378113052d) (ReplayFast.packedGroup 6 0x17a2490c34b013a3cdc2f0891b869607ec04e8866922b07ec32247f186d205641a581fb013a0d34322825702ce000c02080b70e7a1fc23ccc36902b20d2c0fd809d1e6e219c3cc82bd03be350a474c8e9008d244e05d825786d205641a581fb013a095c215490d8dae28fa26ac36909a9242e05d8e1e91f302ec3058e40914b09c475340a98192032c01980a8913f0d9426ac1fb21a9049626a88770249226e0be817912d113c61ab889a824b049444f84f102fa264244fc1251149226e0d9916689e31b5c0be812502f225a426a88f913b2070c40c8809042e25f48bb89d30ad210c44d04125824a13c40be899a89e304940be88f909e21b6c22c851d11362a5c4ba489b82fa049426a817912be23e427886db08b214748bb89930862240c4c444f182fa2662092c17d11f2210447c817d024a27b422c851f09e22a5c4c344f182fa049447c89ed08b2147c26a890d22ee278421889031355049636b851d12160d7c28e817d121a056447c84d512261154023889b11ba201c3988f110d8a1b0c2f6866f09e2049244dc3bf068a2f8c04e80cd11363efc1de806d006a02d47e685ff035a227a489c8f902fa14744898a971309244e47c817d0a3a1354486917713be10c448189a8886302741de8be309ba425c6a680f5116e011418c90690862009a213c4fb0f661dcc213490d91f205f442088f30a3a05e44b8890b88b2241e2e3802e920b0cfc45f4901867222fa47fc17912c123e63ea84d4824b14ac1df90231c3e3efc09248f784c6065c4a948f382f225ca092c4eb01563eec09248ef88aa14d2476c6d70dbe2bda472c6df173923861a1903e91470cfc45148df8bb6304246ed0951309235e22a8459171923564e8839b13c122fe36a915a8c431b8445f42b38c661882158c2b30561093e133824e88db1ab423643e790fe3dda1ddc3e70775234e1a090408c8f0da4323402f86be00ba468c6e117bd15261a3854889ab05fc26a48cb8132033226ac4d502fa26ea26ac4d50976115402348c9816a009a2bac5750ca1231e4dd84591385231636b8b5a91831b5c5b648bf8b8e451a1d0d0690bfd042604e8108873f0e841cf8706917b425454148b984ca261245ac0e3160513560bf84d491630cc44774831866620c226ac17d09a9225e1a5809d02ce0324424c0b5017217fa26ac4e9137613544e284b309d2225c28f89bd1092267454b8979013a12ec84b80c91672033226ac51f112e13ec86984b3138626f42e38a9712f20d2c04e816701ba14d43e7879f091e12ec4dc839b09aa11fa456c33d04ce3c5244bc6d70dbe271486989c2905f17b429ec3f9089d10c605c90d8820b0d240828166834300dc01a853d0341074e2188e7f1cc2074c67c4431905e07a444b42319c6610c411846198b6e162c3208618915314b47b348a582fa276a44dc3bf1bf100f601e823490cb219467281e911351e7636b8ba483af075c3ce8cf903b63982451c33914411e3e2a1878e8c633a543108ef70c4e3bfa310c6210c623be239ec15b0e79227e7fe82329137074466a489783a23372433c2350aee08ba392c7250c32177c4334895837604b480544f189e2408c058488f8d3a12b2445d0ab2101222636b8b64910b1b5c585487f8dc61b5c36f8b7890fb2ca4593839b164921ee2968b7c90f3193c32685a7057921ce26d8bfe90e315041e187ae90d7056c87b486783fe08d2053c0a70d1d21966798e5903a639ca431c0591e95029e0ac8515014e1004244485f825a04ac013485983d207ac1f145df8bbe175c086443fa0a610fa3cec79d03ad215e35182b88b331a5415c42b180060ac2238c85707ae1664768412988e21962092c4430959028e09481248127024c051485396ba15a4580484f808e116c7bd484b88aa3dea402c609100904960928026909314744814847845e08cc2b58fee90831b5c36f89ec85570bbc155483f85ee20aa126c26b0be609340e1483980320034087419d80320f1a051c0a3004d066e0cd819d0e0d20ce2a38fa8836f17cc0f981b7100d20b613c908c904f0d2c8aa47f99fae1dea3e0c5f30a951e460e18f3d0ad11da63b487908e0f1c1c3c8443f9ab610fa3cec1ef22251e6e50881b3145503e607c80a30779035e06b8f588f331ab47af442991922fa20c4c4291ffd001600281888e070014381400b800a002a3c9c0050f351e4600287c08e0f001438346ff800a1bfa3b5c83b0c9d1d5e24387f88e77140433090808e47199c33485408e033564378c7010fd51b3640482151f2918e636f85038dc62dc2168c27905a113e61af8c4689e71b5c36f8baa871b1b9c1c644d78dae1b8c5b942579e6e08bc12b828d044911ce28e86df21890e563418394884714bc2114429802211da211c6cd0cfa13ca1f0c6f7121d0e3e2d687c4871b3d14303867d161e0af42df85ab0c910e2e374813482bf0c443c64005800a05e40af8005071605dc480438b800a14240af842312aa1494002838f071a0e2c3b68807103e1f544a686d517de3cb41f0438b82be108c1c589548847057c84e890102ee00121f0c8b51e9a23021efc3bf08024052052c51502b2100429588fb014a13d405a80b908e6009a1c5c38f071a23da1c4c34b013a05ba0c2cf9f090503b603b80cc801307cc2a5400587161e4c26b8005001205f4076892709fa1b5c28e838f071a))))) (q (q (q (ReplayFast.packedGroup 6 0xade2f985c70a0a0e1a12fc16d0a8a097c4f690870209097e28285c704be25e44e2833d03e6421c4b28089213243c43a487110ee6058c25f89bd099211ec02384570849097e2e383330dc2097c0bb89730dd21cbc780425f8b8e097628784c9200612fc02388d508ae247c76e80830de1095e08f8dec842b08543bb416d82da22e44e1416d84da099c4bc4105938605dc4b84045820a1f5402241658c1222ac3418c1a820b04144eb850513821f241a5809d22ee2f8c0b389dd01ba05b41bc837304ae26cc84789a704d2265c0b280b70e25095e4e0816d020a1f24022879904d2265a0b6c1050f9227041a9809d06960ccc4eb8505008a05b479b87990b3617044f586d90d723dcc79a416d820a1f248bb89dd013a0d2c0b389c106a62f8c199899702da27ac29286d904ae26cc7b9914f06f6269c3ba825d206d095e0b689eb13821b644cb89d70a0a04143e48353013a0d2c0b38be30666011412b82f7134e149404e834b11be097424686c50b82206440e82350ea207c418c81ff0e0a073c182425d8bda2124718425793ae141408287c913820d4c8bb89dd013a0114199837b10521ddc4d38809212e237c8a38d2f076a107c737416d820a0e3402241059382011408286d913d6301c4eb80451306270408286d306f21b644f5907313660ddc3e48333132e07cc0d9872104ee09e44d386070692265c83989b303e6173c199831d187605b43a0880704323ca45f3416d83661d6478282d4820b27044c1826f02da275c4c185cf0a0a270419986b910261de41a987c9008a0dec12b89eb091a17b408289b305d611e44d3825f064e0f9415f8e88820b04144e0425793ae260c2e7850513820ccc35c88130ef20d4c1bd816d20e63dca0d2c1331b6105b64eb898313821f2412b89eb020a09bc0b6416589ba05942ff80b30ffd05b62e7850513820ccc35c88130ef20d4c7b9837a820b09bc2e7850506661ae44038f11178219bc24685ed10261de41a9815906f604144cb836905ee269c1a48285034a36447f590831f9e157c15c41058b9e141419986b910261de41bd880f0e8e201c0f9891712a61d9c0418295134e0d24082816702da03d471880b91191095e373804584ae09747a6899704ae09744f489d7056e27ac2f98525117e0ce419f89a712de38ec04e8d4d008a10c40998c3b04d636b215bc2571a6609764c189d70d2a25bc19d85070ba627ac15b825706ca27a42e580bb0daa12342f6825c8d2b095c85b82b68ba70adc26982568b6f1bac20c42bf8736277215bc98313d2265c4eb85cb04ae42744f585f30a0a0cf436a848c84af1f2415f82b70696027479b89210a9a16dc05d825710f50afe4e089e9132e0adc4eb82bf13d61f242f986dd17c613dc2e383878666123215fc9970f92270419989e904da3dd44eb894310261de47cb88070e960adc0ac834b17c613647b9833306a209b41b586870da217b4182877103e234fc17b89a6856f27044f489d71306172c13982b713d61b742a286fb1d4d0ade15b898313d2275c2e590cf0cf60afc343854518763dcc6dd42b7932e27044c1833113d2275c3e482b712ee27aa15bc983132e07cc4e08351066227a413989d70b963dd44a1854512a620c44038767032a0a5413b89a706920adc33486670ba626cc1618c9d0d2a0e1c16b45d38d0e174a4bbc525117d25664b1867512d9135626a88f88bb716ac2ed865092ab150443c46eda3123c84328460186922fd407a8381870205b21cac6ed0c020e524a7c965137a03a44ce494d9d6e34c420d8ec29297251c4e286e113d9251e36a86d91385250e4f489c1127f1414310493d8b56043249dc6e30dbe2d8a3afc75f09e1086e2e482171fae086a49bc937143a0394524493781c2038c58a49358dbe28f2499cf650f56315445d492f84f20e7a496c92d0b5a02fc3038f45071a0c5c324869921d924b61f284ce92173d14303852f1e120b5c2d5864e918f098c87140bd8c1602f2443c3b71bf121be2e090808b6309b4500459b8dce166a1cfc357073d0846355836d18e207ec1a38211209202cc009818d0b62221a39ec343227505be289809d069605ba087c73d021d0e7e17a886e81a303441cf489fa0da1f3210dc2710435226e05d81b9019505be5e6816f01ee22540c787a120d1225605c806d018d201605c889e880f42544fa4125880e04940be817f13750d361a683290a910696345836902b20d2432382850cfe364444a8feb021a04ac2af90f3034a009c15b820105611fc622d8b50824b1fc485b81248fe3101c44d415f8dea0d9486a815f11f1101e0be812502fe101c3f886d3100a270c36d90d11389201609283650da641dc42047f1824a433c203817f02fa0494298880509d2231c4e186fb0b8e1fc4479c5451e011fc604e834b0fe2248479b854d0b6e02ec43dc25b1f12030a402c12506ca101c0be88b706ca05e429888f312e23d343bf8217100e3c4453485ed0176097612e83111f61101e0bf817d024a101c369887b0da6201420c86d71389201636b88f2880f04944028406913f01b40654407913e05fc28f817d024a101c4e289790bca201c7888a690bda2a5c22a890b0921227e092889f09d22e1c5f1492b8dc62712492c5ab0479101e09286f5113e101a486c6e31219248e36b86e31529101e295860b2112193c32684070b56) (q (ReplayFast.packedGroup 6 0x30e245ec7cd0f9e3c444048bbd117a2c9a235c46b096202c23f6c51d0be6172c3f6485d814217748ce885c91bf2ef44c545b184ca16c246ac1c306fe2ef452d48c9a0ca180245cc675177a1eee3dd8bec8bcb179479e888c89471a0425142bf8d0e0afa359c0a10bba1acc42e487b936627ac33a89e284170cd41ae820a90df081c75390b122c102568a48927139a03bc1878fed0129212610381970b690a6e292811f0cea4162044c509066a02244249095100e20443b3871105350b4e13c835722860b4a428c09f0191096611e82589093173c0449103212916d62da8e010b4235047d7899e905f384c7e18d411f5e3a848a690a6902b43bc10c47ff8ad2198407488148f4b0cdc0f98f2d032e172481a43a9838a42c41d4446da2e211b42ef47738672405a3b5c4010a223d747e38f4e8ea70dac343874982461d4a3a2c33915750a9619c88090549170e834829589020312105c1f30b920a6414a820b0b851cbe1cc8f4e812b009c059809488472ecc21147218d1e1c1e28a80a48e0705dc50f4299935e0a6488482188d9b1b343bb46f1867225da376c30f202504de008800d026d1ba609c87c88dbb02743e442918dce0a4416b8f4488cb09e44d7407380e601b401342df88ca0b7a368c6d104ea09a457946d195aa09ac5ba46c58176157412d44ad8a56028c256447b84d606cc23d469587fe1c0a341d10502ad169630585a48cdb02cc4bd4659851603cc5c24621815e02b438345fd90d60e422f7cfdb1a82030a2e9c8511e322a720fec1fd1185170e1338f128b6b39d47e18e008b3b0eac21c459b8a4a2ea2244c52f0176166a034c3c900d10296295809f02b2100405284888b37185c7fc455b88ae238a29ec45711e9141e05c80c689ef07ec29f44ed86660bac36691a6890302e4013447b8a4a0d7c08f86752296259c40e83092065111e22b80ab11b22d5a218c3551e3910be8508b53038219b44e44305860a1d9a215c17714c110860bb8a5e883f0dac89e441d86f21072208c4111d4d10761bb8e7688230dcc767439580d6009a1c5c285222d0afe1b58f5b1a423154368429f88ae385a12bc94118b907f677381f981e203fc013418b83fa41a208dc3fb0bde170c0fc85b4820b2a440448a3a81cf407c56e8480808b0e3c327400b80161fcc022401786720cfc4b0400b808a12e412b8045020a26ec82b89650a0e1bcc26484bf137226f41cd829f138a002c2ed89bf097e26f423484c90de63f7426d80171bf23efc05585ed0bfa15043a789ad039e0a3432c865b0d4a1c8c23e8651133a1e94408886e802f005c223876a802f38c414b80ca801726fc25f89bd20ae25944dd897906c213244dc839b0de620f47ee8017015602ec4c681f304c640842e7808908d2148c19f850721e20874766865d0e821d14398876f0f6244dc0b983fd08fe046c08e80e70316002a14fc38d20ae403c264829f0172005a14ec41d0822417a12bc105008a095c0bb905712d1095e022810504ae2b2437984c9097e1bb414e86d9071a0e1a14ecac9097e0a74264804707361bcc74483731d6d0a760bb896a84af011412b810484bb173c12e909484af149c37984c9097e3f7485484b909ba13dc844833b002e02e414e82bf02660a7c1c386d904ae011a16ad07b2129095e0bb82d512ba25b48c485cf04ad0a7e1ca8607078e3efa14ec047053a0e1c36c829f0af20b5636c81770a4a25744b6896b0b9e4254234839b100e203c771876f0e8e104448b429f82ee2574132896112ba25b44b581f3106211a44a9829f094d005e7188df91fee005c02b80c484bb300c4074105808a0974564810515920b544dd89650a0a171c19f838b138a252c292848d09ca22fc2f68811131a1c4405d80c9019610ac17f844d04b6020c04c808f062e015c2ce83eb02c6009c8d580dd01b50e2e16a89bb0b8e1ba425f89bd053a26b44dd8fdd097213244df8133008e047c22b839b1bbe10bc6e142d595920e2c3708333159214142e38bfb100e3c4420f86e102ee25cc16a8a9d0675107e19986e117f6204c3bc8ac9053a0afc83a833b04da0bc47cb438b82ee25a21c3c17712e50cee0bb895e857f05dc4b1425d808a09744ec89bb12fa0ccc2e486e102ee25a428782bf13221b84293838b017612fc25c89db13a62754292850108d212344178a88857f172425f900313a6276c280825f8be6123212ec04504be09744e18985020a26642878b830b9e0ccc2829095100e149c1c580bb097e12e44f689df13ca149424684690bda14f43b7425d808a097c2e382bf12f2263412e896501120cf42828527071602ec25f89c5129626f424690950bda203c22787a309920fe4474425d84be26344bc85c70a8a143c5c1833d212a203c3d185050a4e097405d84c9097e123402389bd0bda115c1cd844f07f2108215fc04504be0afc28285c702ee257c16ac6e10666149c1c580bb097e25cc4b58525091a17b422784b907f20cec4b642bf808a097c15f85050dc20ccc2e38525091a17b416a89750176149c22784bf09720fe44bf8981067711a454442d58a0a18843708273101e1c3c264804708ae156a15fc6e10666171c2a2825c856f0bdc4d5425f82da097c1af8947056e270c4c2810511ba0ccc2e781f312a620c4403880f0ece0a543a389a91532245a15bc5050b8e17cc15b84ed12f1) (ReplayFast.packedGroup 6 0x2ac2a588c30bda1cd43d782cd1a21049e14284c705720ad434187231c7219ac09387db119a0e3c0a882ac8ae314c426687c883bf05fc0bc87250a621f242638a37147e235420380b702b603c464f8a39117228941b4874903be048c3ef82cd0576055c2b88bfc816f02041df80b7072241f401344078a621f240bf81790a3e462c20388110f66212c42d48d582fe05e439285310f922306273851f113e28f2392c293068223044a1834105261c94460cfb100351c963ea8179052642ec263857d0e4a29544fd825f14ad1c9614990bb0afa093471d849502f2255c39288c11462201c78888d48e4b05e428f88b90e4a298c3c5c047042e1e2c40380830e6225ae43080ab226d255e50188b913e524ae0ad846f08a122e608f88b8918b085c51e44538f8e114a460c21706fd1b6e3738b7c8abf1824373864c880b016488642019122036a0edce5119d6076c74e40b38dc62302040c20101661014048808088f739c467181ef1d1910be37188c488071b5c49541df8c8e19a4333855f047a06440ef8402874315b461c41d783ae37d44ab401b849a235c00d87d5003605e4469817d074225cc4b886db0be63e1c40c8809042e2574470847b12c50e8600d817d09fa234c42083e506ba146c4b5842f0a6a11644ef851b09fa14d422c834108d2212c0238981116e027440283190742059a4c0c8dd130a201c40681f3067a173c3b787b1053a103406e89c8885f234c42087cd0f9e3c44404842f1f0e2ef446e88e1136910be7a188d3092a27b43f688e117c6027409989b709b2353408f842f04d645b24b5cf4309fa21041a0851b13b627647c38819103e20243d982170a6a25f422d809d008e062c402892d8bfe059a10ec0a10b82353200dc17d0a36125429884e9122e0d241f284fd02fe26ec4de846912d6006c36986d7125a271200dc51b02fa13a4298891709fa05fc4dd83e5137a11a44b583491302271444b897903e60cf484a8a970b9e201c406880f053a3c443b787b10e8e087410f8bbd081a006c0ca80dd0ac1260627484950a620d24373892c92d705fc1f289bd069213cc4e18459074a14d44bc87cf013a123c0b380dd01ea11fc0c5839b0bfe124405c807301891a4e2a385430d251fb628d89db074a261a2cec511080202e405a83910b3a009a228c6ab0a5e11423cdc6a90b5a133a279c6e30dbe270a239c17d02f225b2126c71f0faa093c38f88d70a3e0d740be817909e638ec3f68bb11e1a296c1b38a5d0be61e6c135824d08e602ac0ea8a4a8fdb27944b68f4313aa11642e386df11a600bc4f344f382f205f41ae83410fda13cc4b58aaf14b634e407d90a3172a020c472496b82fa05e43f684f3128627f427e88d312d51fb61ae898113ca25b47a189d50dbe1fb446989e689e71b4c4c7836709e525ae12f8a5c91f71dac22748e583e6213e84a833d0b9e2722127c4bd049d1c964a38a6289631b5c47243bf819603240358390849f1c7c46b824f0faa05f443b8840849f1f540be81251e8605e443b8973089617cc54e881d0e1e093c4b584b1008e116c28b424f82fa04947a1817910ee25cc2258a9d103e1ecc39b881d0ea2147c1a0884f024a14ac7a1844b02fa05e44b988fb07be0efc05580b5049e230c088811301421c940668593219201ca4e8c5410ff11e7636f879c939f0284066818b072b01c41ca4999862e30e24bdc39120d11fe6326864f0b4e06423f0c0830f1707cc13387f9042d1c7e46b899912f605fc5af88ed06ba05e451c834901f62ec48518a8f010607cc19e85cf13922f9c32d871f0fc2065413b878a9393201c40787670e8e09dc634821e938f05f44ea497b933225ea324c6e708022514303852f1e8a2c3c05c84490cfa0e3c32449b983e6098c8564649832219224bfc51512b6027c86f4967814203b442e450392ce1b7c281897b0dc625fa4b3c967137205fc5b849b992ce26644dc898982fe26224dcc51f02fe2d7c476845917622a5c547499992ce05fc2ac898982f228e24bfc55902f228f24b3c96712f712f409249678a6212f448b425f8b920cf412f494b814208ca476c17d137d1fc622c87f091bf14ac85e48d78afa05fc55c88d70faa2b0a46bc57d02fe2ae446f8179140a2f6c46b8abf1e862af48cf83450a3e11643f38ac50db614d43e68f11177a40fc55b48d7897a237a3ddc0a101d915f646f894b0682234c0bc857d1762238450b8a071e1a0c5c8218a0f097a28444468675023e1eea2bec94b11a61f5447681790a3e15f44f78a15113f251c42d457d9296234c3ea88ed0a3e13f469c84bd0716133402389670afa227c539918115d1227e27e845b128e14d444f8a648afb23b457b8aeb11ae15f24b3ca6f128e2bc24a5c94b02fe05e456c8a09176234e425e838b14ce2b4456985e5158d252e28f817f02f228241a48bb11a72299c56883a515ae3e0418b9114928f13f410b845b2035250e78683170682445246fc8df02fa2622052c0a50d1d237e4a188df02fa1b5c4a548df92861f540be89990a3e251c0928991132a13ec22c817911a6257c4cd85350f9a15ec78888de9297234c4cd494782fa05e47a1895e928705f40bf898c923f17048b849178ab21f2247ac27312e923a64f78273142915f628d857d14e918f62628d41133d145e13585a30c790a1e28b82868fdb099c3f648e38e46))) (q (q (ReplayFast.packedGroup 6 0xe761ab89b887271acc8b1438b8a2224aa1bacbb10715093e24a824e858b02e446f42998a3e166a126c4fd0015086e46b8ac080370a4c00d418b85260932047c08f031507de05580ca8097131c02541658b3a0efa093c4010a2224ac2ce88fa80f7099c3d2404b80961f5403d81270a3e005453d804b15520ce40b28f43153e0d143f38fb1155622fc536416580f6049c0bc89fa824f049c03d816503ee012c28f8f4304362a8c2b488110f66212c2668a9a843701ec28f816500960d147d88f4303ee0a6410d879114d50a6603d851f02ca012c7a181f70fce2a9410dc459120507de00a804b0fce2a0453f83450a3e3d0c7d8870b14f2235c22c802e82cb05e403d81650a3e2804481845b099a27da07ec0fd1f6107d6188902682cb00540bc89f0824f1f5402541138cc2173c0cb888a81fb0c4407e407b897a01ea07ec0bb204d009628e8025008d01ee28f807b10d22a5a07dc37f1172298a03dc04b0faa012c03d8f4309fa03ec5ca83451e861f9c5cb8fb104be2b9207dc04b1e8613f41a280fb17221f9c5c98fb104be2b8a07dc04b0fce012c2bd804b068a3d0c7d880fb086e2b2c12f8b3e81f722e45ce812715d501ee02587d5009603f484e84fd02f2147c03d889f14a901ee266851f0ad2203c3a3880d0f62201c7888661066a03ec0238a631126296c1b082c50d8611a433886730ede11f42d9839d0f261fa41ff81970bf201ec46340fd802a05e428f8a21128e133450d404b899a012c0bf851f07f62a2c00a8a77008e115448184c7151903ae80d91328097012c266804708aa147c54b40df83e60dd2025c4bd02fe0fec27e851f002a2c045af804b164e131c5ae88530aae19842348807101a240c06e87b70f6211f41cc84cd008e0f2c453849b022619bc0ab82e50f8e065c6a081b912720e4a025c17f07f62d7c14c801516020cd41608279009603f40b58f9b061a0c4404182ed0e4e2d9410d8b6302ca1f5c568404b96be047c580827906b213f419a851f11d62d74429855708d2201c40880eb01be1db439887b70ece05cc45381f503ee012c34a41658dce0592242c34f237110961379046881b16b471543fb80de0a621efc6610ad23e7c242406f939a0c4449380ef2292027c5d790690b8601bc4bf429982f20a621bac26321850a660bf89f506ea02ec50481f3053228d400a88f714310a661ef843102fe005450c89f5066a0dd405d8a0903e628fc13180ab0a3e152c2f683df032e0d7441788490d4e465414c43df82fe0dd4055851f017628244fa8a3d04ce07cc3e08a3f0a5e0d741fd845b008e1034399874d1faa17b41ef8989226e109221ec1230cb110c68698648880f1b9c30488ab0cfa1fe21bac375080e005429884e7074a458c0cb80cb096a06e2213c5ed0cd9109620f8a24880f101c1bac015074a14c427388d906ea065c2f781c4880f101c4a281790a62139c0bf8407147a122450487e10191103640488c4880f05fc00a853109ce0e948b1819702f228fc51b8179097a26240dc846911720314512866b235e129a1fdc015074a14c4273916322e50e960bf817914310ab62e38a8a811307cc044429f85da1b1a0efc26505d610c20ebc279110505462d888e8802b13f400a40fb928e011a068cfbf0a8615342f1843c802b0a4c28f817902fa05fc00a815101a2006c4bc896506da15644dd83a51f02270a068c15102fe147c156855907ca03445468b5d212a133440880470f6623ba068c2ad21463c9426c80fb02a215641a4801502fe147c0eb838b012e023425e84cd008e251c068851f03be2d8c234851f212a0e9440384370e621edc89b811f0156221c24e41d7855a428c0418f2509b203ec0a88559069200540bf829311422a2c1c58097011a12f45418a8f00622a4c068c6e70db6454c0eb91148063047c234851f08b2171c29a84271c361f343e7881107fa0fec39887b70f3e2fec7c9913717da127414f8425060219740188677009603420ebc89100d6075a156c151002a147c29884e7080e12f426686490559101e0bf817902a214c446042ada3160dd454b415191a60052093c51f128e1e2a00ac17f02fa147c1498725002a0d242ac83e5024e006c4bc89bb138a26f4092917911da201c406846911722a5c3b787b1135a103414280bb01ba3a9488280c4824f00541f287250ab205fc093838b097a05445468b5d165217945b34151802a1c9409384bd07160d8485180831e4a137426c80fb0ab20d240bf829302a20ab420388b9164e2394844857c880f0a4c844871e855b054428f81df117a22e429a8b2f08b22c9a0efcb5f074a2dc20a8ca8311722a3a093d0a3010603ec1f28559069205fc28f8a9516ca2db41c584bd212a2cc45b9880710220d6408f84690e621edc3d988e5109e05cc453849f109607d42c384ee802b1c940bf8179052614c43e484e7147e0cf42638a3703be15f412f8a3d080e15c409380f1002a0e4407fc06b0f0d005629887c901fe03c400a806b119a180c05a9069188610043918e2d1c6210e200ac151018a170c0eb80b5002a0c648c341278a621f240bf8179098e28dc149824d117228942b88047050a12542be8127061a0ab4335909f0afe055a156c5310f92011c0938311061a0a1427381f30a3e41a413182ad00d601c4466802705761a643a442ad86c2055c06281131626) (ReplayFast.packedGroup 6 0x44cc19c8807101e1bac387828704210076056851f004a04940be801d07f611cc4f387d513ca42dc00d89951202269200ec0ad048242dc10f802502fa093428f801b006226844d589a911ae116400e4031843e00940be824d015a02bc4c889db13b20ce412f803112fa23844d840af8482087c0be8025015e066c3f689ec8337147c0be802506c20ce40cd827b117e26d44c281d711b909ee4ba82d51315066e2bd80ac815f090410f80ad02fa00944709177013a02bc1de80dd0336155c4f0419b82fa093428f819b1f0e11643c04241843e05e4012817d049a02b428f844b12e625a4120827b2176258213dc5c722660ce4403848d1e2217b45de8963017607d60fa903e8483006c4af8017117d087e3ea80ac842341cc4b1419b936a22e44ef40af9336262c45c8992815b02b4012812502fa14c40bf87c91376129c05789c308b2066c1b6821112f2172c2a28c05026626b408f8dde8423056401281fb013a0d2c48a843f02ce0ac44ce419b804a05f40bf89bb015e270c22c84fb094e14c43e480ad003626344ce835d087e05b44bc833503e6172c2978bfb115a0a9440385ed0fde107c14389ac815f00940be817f1376129c29887c9015a02bc304819b12f213bc609849083370094108843f133902be012817f094e05f429887c9015a006c4c6899d06ba10fc4bc833503e645e4403876704f231d44d640ad82fa0094298817f0f9226ec4e280ad0336270c22c86fb0b8e23cc01284a702fa45dc48980ae833702b4012817d02fe26ec27d89c5094e14c43e48125033600544bc899d066a13bc2e78491091a16b42f6864b2162065c44d419b804a129c0be879922ee02be4d688b9137902b6012817d02fe271429887c9004a05f400d899d131a0d844dd84fb094e20f428f8339087e25e48bc81f30b9e201c407848d0e623c443b387470bee17d45e0827d04f602b40b9811d092e2a5c3b7829d07fa066c10f40ad83e602b405782410336254a21fc025013a0d2c8bb8167137a03742ab43218b56194218dc5451d250c1e274802582f2009214fc51106860df418b80fb0632028411789cf0802004421f42958fe22d8c22a8b58849f14bc050851122e20e2c5d985d70b3a0b5c7fc8611045211b4190830681f70d1c82140258096009407cc4d122f903be2ee917110b900960258025071a133402580250faa03ac27e80ef0a3a05fc51a8a3308aa03e471981af0b562f5446583b081f3009402580eb004a1f5451a8a3308aa131c51b853507361f447418eaf0f2e2162077c17f147d03ae2638966804b012c075834301de012c07588e1004a0dfc1a1909d1f620df418b80f9144209e453182ed0e4e12f452d40f98316410c07d8a54804b03ac0258343004a03be268809d02ce03e406180ef005d090e7a083190a7d00be0478480804b00bc012804b01d6238484e82430a3e093c4808a30849f0094075909d0486147c22c83390b8e44cc45f8807101e1c3c14384bd14b9090e075909d08b213ec012824f142e44cc28e901a805f009402580eb11c242740178243146228a42f980a109fa0ce46a685c10919090e02580eb004a00bc12788e104d60bb40d981c71c8900c62f982790e560a6c121874e805f012c075834306fa0c6c84e8025049e23845038a17141a13f419c851d014203b46a68a0b0b82116c35c8a0f100e3c44235888d142100960128459049e235c075909d005e171c28f8294805f012c075909d004a116412788d711c2062c28d802f120e28c2017c04b01d60d0c1be83172086093c0c5909d004a235c2e3851b08b200bc2e3851b08b213ec44c8a5704d614d401887d101061c3c076863f0b46291a012c24f11ae012c07588e1213a0a7c5188a29014213f40768024853f093c075804b068642741be8317053e294450e818b208622e4524429f809603ac1a1837d06320c5c04780a1139e08d411780cd019200642e09127015607e40c5913705721ccc32d8b32852b00bc511424f80963d34075c04b01d61344413809d0696059c077804b011e0a520e1c0ed100a0632075c17f049e147c0e1918b147a116427d80ea850f1cc41ae8279226e1d9c11d82450c75093e025817f1432070c51e829f20ea140c127852f050e0afc5124287a316171c02583470a3e116427d85310a6a1f343e787310f3e123c40491371f2602ac32d88d9008e131c51b846909360e6c1fc847f050e40ea14fc17f0386462c51e851f0ae228fc22c84fb053e0074504429f88b213ec51f829f01d60e9214fc04b069a289445c854a83fb09e414f41c380961cb40e1817f147a145c0fe4571897a28e222dc45b1205145e025872d0ae228dc28f857d120507f6025872d02fe28f40e181fd09fa2864281804b0e5a145c2bec45b099a28ca28bc04b0e5a147c504852f014214d43e687d10e621c3c2be85ed057e145c512896b146515f62978ff9083e02ac89b8a248ae30e2c0b2455b817207e20fec1c320ea012a0e1c04b0e5a13f40508e1902fe282451e8a3f038617cc40c880903fa0ce42b4848d123e28da0fec04b0e5a28fc51e80a11c3228240fe8a188a97131c51b41fd8386207c39b804b011e009403b8861015602e40fe43df8a020f7a277c51b2301097e36a825e894f0494476449b89fe156a242c3370ffd11f6373890a87ff1404847432f865e12121fdc125138d)) (q (ReplayFast.packedGroup 6 0x5dc41f8a6082d3003c2658421001e132c381800f02f2132c0bb8a59001e1b9c1c69073026a3d144ff8a2d142619bc175816882f3003c2658703001e132c210800f099610ac2658353098e1b640bb800f14a60bdc414826f04d227fc26a8a1282d3047c169401d81d211a42b4880710221dbc388801d203d05760078a7d0ad22a9a088c00f221d041e0078b0716d20ffc59640d7801e29f44148aa6818b003c5488197160d024e1a587a1012608ba059ca271a9902be34088b2808b003c19c8a85154e2acc3308501008902b689b804b83620b3a022d07b0d6d00c619c8279061644da00ac00f002900762808661082a105c00e40258a0211a405984170e8900760c2873a80371404330848f10121fdc24184130e75005e2e482ac802b065c542400f82fe05e401280310096005c0078169008a3d3400a400f82fa005c007815f0895003e00789730672011400e801709fa006c23980ad12ba17243e5848c815b3d3400b401b801e25cc1b0851d0672005c27e8045092a3d344ae85c9042e123440385ed1e221b0c05d81f512b1005e0be801b12be041c022801d002e02b422586b312ba1bd41c988ce815b011400e800f12e613f42f9825f091a0874088404b83ae00c6025817d008a00744e68311061a02b486a8045004a007439680310ab2267449380dd139a0c54188832d061a145404f821f015a13f44e185c9091a17b405d870708023d3c0628261015e0e9c1d58802815b012c012801b01ae0114012801d0e5a0904056892701ba145404f8159048605f40ae4243808a007439783de8483009410f84fd02fa26344bc825f1385087e007817d138900960228024842302ec29582c5080217f4064415d937e11ac4de415b88d6056c194859d02b902963738932801f029400780450a62009448b801c814b05fc0228025014a003c06bc17d1339029e28a868f02b20284355852f0802035c1d380a6814b029400781d7808a0c1a052c17f03ae12cc05242058e0e249a052c045003a10c40eb86850a5a011400e80250526029428a809f02b2256c06b8f4f08823f1c8c640a583ae011400e85150d5602920ebc045003a027c0eb81278a5e093c218812683af011400e8025001e249c06e817d015f01140578557137d035e7a780d708a105a60be88fe801f134c0be8d330dd6003a025c04503ad003e022804b002a0d9c355852f1e5641cc80485ed0c1a19bc0b48159068a003c1958657088200720b4c0450096005447f817902d1003e1a285bd040a4704007816683af3d0c00e418b80a604c20b4c95d12c6257c3af82ed05a102367ed8fe302d101160f6804480ff0cd40cb82fb055d011603f80450c7212f4046407f831601fc25e81d681bf0cd406f41d7808a135c0c5c6d3026a062a0cdc9cd0f91062e0cd80450316434c3718b0483371b8c86980450da641cc595838d15a62a3c19c8263032e07cc1ab827905da26bc35882a8808b1b4c1c28044831f0c3c8d94113848e0b62022c113008a05fc0bc8934830f06440c3411383da044a0c3c64d0ca217ec49e4171929e038445a416b8c16169405d91ac8227044c02281791219038607080e5146d044e089804509d1044e21884c7071a1b8c0228187099a01140bc8a3708d2462c27e86d3008e0e6c0eb83a5191a14bc30380bf1e8a05c42248317061a113420486990ab60ae2030c05d018501160228061022605f4420411380c2011404683450da63e32046c17d09e5011603086d3008a21fc7a183451e822f6c3c6824309620c5c27e879d222e1b7c36b843716462ad413c82ed066a044a022c06f0fce018402283e5176213342bc86e30a8a24ec0c7808d052a05ac2e7839b1db9011626384cd008902ce3308dfa808b1b8c030893b09f60114369819b031e11a4646852f02d60e6c059808d013a0d2c4138167075e037423f87ad12820e6c23484fb0a361b7c3a2876f15ae10dc20b81b31a5905ae36f8b58816724ec0c7846909f60e6c0eb408d8dbe2a4a03fc17d080501860b5817d00c21b4c1c2840280c31b8c03784cd0faa05ac4448045085e115410890a31e4a0f941ba8bb10af2023404b80b306de248c1cd84df0dae173c5988edd023e01fc6e180611101084626380f90faa05ac444842f01660e6c234888509fa248c0ebc6610a3105ae21886e302d61bbc0be804500361b4c4c6899d191a0e347a289ad12f219bc08f8fd905a505ae37186ef0da6323405f847d061a05ac26681718da62c3c7a28533092a011c1d982e7078e003405c83af052216ac0b88cbd1bba0f6c6e1417182e2047c43e8d4a808b1b4c09a804483371b7c584418f8dbe2daa092c5a50176182c22688d90f8d01163698419092a21fc2d280bb0c1623e40dd8045089902b60be80ac81ef1f543e440ad803a009405680f71e86041c85d88fe820f006c47f40f7803a0094298891702fe2672056c7d5003a0c1c4e68311124e03741498495004a155c057810701ee02b41c98025003a1cb401889cd0622027c0cb80b90372170a057c17f137902b604f9069031d00c60bf8978803b00940928031015a00741b3859508e500c600e80ad006216dc10f8031004a05e40be89690896171c056801d0dd641342a288a5022100c60bc80ad003a0d9c012817d003600c42ca8960806302b4012801d043e1f9c0bc817d0896257c4b484590b8e) (ReplayFast.packedGroup 6 0x6b605d84e309d611d40d6854303d30f1c40541ad81761b142ae845281f703cc03884d100d601dc25e80b3011e00c42698c0d068e180c44882b902a61a6403a844702ee1152079c08f00e213440358077097a02cc0928031068e180c44882b909e61c8c42b8878816712f43ea834306fa0d9c07c8fb111c2028c14c80b3042e112c2208455120a1162059c0a306860df418c84cd04621f541b3831701f20e147d888e1011e07a407980b3038619d412640b3811e028c47083431f620e1407c837d062e0d9c3ea84cd063208c40f480f30da602cc5a98c0d0382164402381b3074622bc13582c301f502ce1c280b30d4e267a059c4cd0faa0d0c1be8319062e0e14051808f072a02cc350878521fe00f2059c08f072a01c403583431f620e141be831706ce1f542668319098a08bc05981ad0182150c7e68910845f03c442b40fb88120a6c0fa40f38da603cc07d41e9a1821a4c34d899f098a01ac03881ad03f21662079c04701e62d4c60681c10b2222bc1d181e903d6346a07dc24f048e095c0e187c310a903ce0d98e5f1ca60bb40f481eb04d6336c734817f00d6180c35082b881df090c0d9844681db0acc318862d0c6a3c0a073c2ed0909028e04787bb01ce01ac038839501f60a3c07680a3200e42fa076c401011e039c1ca80fb08ea1ab405083250f7603bc07680f309ea01ac2aa854f00de0f1c2f58fbf017600c41a1891d06f903ce1ca847500d60a3c2a3807109b23d3c7ff80f305b503ee3dd80a1045e177c68880fa845f039c03887bb01da02840378543045e3d3c7ff84b51c320a7c0184439861e4012117c0e700e203b42a181ad0f7602840378401011e136c21c843b0f8e1b14117443b811e1004073807109b610e426c80a101da150c0d6806f0bd602ec117c031068616a41174439878612b42c9901481f70284192846d0bbe028427e843a81db0284066808f0142100403b8071072a03b407d9061087103ee04780a1019202e4038889101f510e621c84db02a64612281c33320b503b6050843b22e203b427ece39129513ee1a38c79045213ce144856689df01ac7b444ed854a1b6414a43f38cfa199c61882890d520c341d0418587e600e47ff417f830a28840ba817e89d30c648948150801f003c43d44d7801e44d2269c00f0da1002e007800a80fb003c03e44b1801e4462253c00f1875126e0079120892f003c8a24495801e30d2248c00f1ee5123e0078b468907003c4c14481801e29c2239c00f132d11ae007895088c7003c4a4445d801e1b9222dc00f173d11660078acc88ab003c5164451801e2bea225c00f1675111e0078b2c8883003c5a6443f801e2e3a21bc00f13b910be0078b408857003c5b44421801e2bb220cc00f1745105e0078aac882b003c52c4413801e2dba204c00f174d100e00789c087fb003c5b043fb801e2dd21efc00f14f90ece0078b168757003c4d343a9801e2c6a1d3c00f16390e960078b06866f003c5904329801e278a185c00f13650c1e00789ea85b3003c4f442d3801e25ba168c00f15090b3e0078aa08563003c54842af801e2ac2156c00f154d0aa600789fe854b003c51d4295801e2982148c00f14990a1e0078a1e84fb003c529427b801e118a130c00f08b9095e0078ae6849f003c509424d801e2bba123c00f15e5090e0078ad48483003c5cc421f801e297a10ec00f1741085e0078b4a842b003c5bb41f5801e2eb20ebc00f1735070e0078af4836b003c55941b1801e2e220c2c18502ff05fc4d44185801e2c7c2878fdd001e2c7c0bd86f7161105fe00784cb163d05f60bd8a3c82f307ec8a08f3682d31ab4357810c82a30c346a3411d80ae0f1a089c4c722e904162878bf48063003c0108b0714762b5401280311522041406f8b2c820b003c54881f306ba0cdc343836b0a5e3234421841f16ea17b413385c91e5a1dcc403874d060900c60078ad516de2c1c1c68b7500622cb413c81050da6044c5b0824f16d244848464113801e0cdc42a85c7100e203c398870f226e111c1434105801e2c1c018838d01d714bc0078b2d15aa448436882568063003c1c68b75011e14bc19b8753191a107c1ca85ed03862d5c368803116c2039e05080cc8063115c78a4025801e008456a8b6f0a4628ec2848b07066e2ddc01285f30daa45a445f825f091a20645b08a910b8220242b4917116d10096007802114762dbc5ba80310a4603ac263800f16c22c1c5b484690cc203a401280e6803b142400e4031801e00845bb8ad506ba2c1c51d833716de2a440f98105165a09e408f867509f200c4410875b02250416007802116de003c56a8a9103e60d7451d8509160e23f406282630b6a06d40418105010e021406480cd16c202e405a80711a820ea40138463019e048c3d486ff023a362a010c00f09961c0c0bf84cb02f205a40a8836d02ee003c1a986e114b228b4175827902fa139c0fd80ad0eea0082056c11f015905f608f827905d61b8413985c909da20d40f88775015b1cc43ac80ac82a3003c265817f06a605e40b4815102ee28b450982eb04da05f20bfc00f09961c0c007817902d2132c602835302a205dc509826d05ee05f600786e106660dec414877714a62024127893f1499054600783530dc2186c0bb8a1313fe05442e4820b03e620d410a88d082f3003c2658703099605a4007861b0df6)))) (q (q (q (ReplayFast.packedGroup 6 0x21e00282d908ae05fc0688005810e0404002817f010e0fec5d883e50ab2428c10e8241092a151404b84cd03620ebc1cd8e8706e63aca002c08707f60ccc0448217069e001413c82eb01f6087c08186d3026e0abc1618807101a204c3aa8779065e22c4123836d0ece07c410480ad0cc2102425a821c8207021c1fd8089042e0bac07d821f020604dc1578e7f020a001209bc089042e02748bb834b02ce052c10e41058112085c175827906660d3c13282c3048e201c1b690d10ece10240f880ac8207021c1fd83790112085c002808707f603ec10f810321a2102408f84f7055e0bac1498da3026e041414f86b1092a39ec04f90db220d041604380fb043e0fec044821705d60a4c2a28833175e08748a886611cf5040e04383fb01f6087c044821705d6091c001806f055e12542a282651ced021e84e800584da0012042c8090e860cf435d8f29043100160ef84bd0812022410b81f506b62ef440c87291012001412390bb216e3d340bf88a3043e0abc13c850909ca38d4382820d02c60a8c4844005820a022410b81f5097a10245de881d0ea22064404872903be14841ad846303e60cf416a82411e86087c28484e51c6a1c1427c85cd0b8a196c13b828104fe05fc1a082b901ba040c0b1821d010a084c0438469000a1fdc12585f70ed1077e0fa84bd0812022410b83fb07ce0ccc182824700060abc0ef82d502fe0a6c69c8100860b0f9c0fa84bd08120fec1828177043d0c162908089042e19d48378819101213dc15782c305aa05fc2ac829a858742542b4829b175e0872136c6d3070a0f9a082c003055d022604482d908ae022416c8363116e0952068c2d902ea04147a1821e811302241ba8e3b020102260bf800306720abc136821f02020e1484e84bd01b2133436981f5048e0d8404482410d3a100481f830f06c61d2417182e1077e314c3358b13044e0342136c2af00de15ec13684950a8a0fec1619095053e0d4c40386fb0e960dac602852f0d0e107c12385ed04ca07cc182445782f60fea21dc17b05b1107608c844687ff05a422f431387be42541d9425582ea087a0f5c1eb07bd02de21e80b681b30e1434e80d884a70b4c24183070f863cb20d3ce990c3e3a6a07ec1a71fb600dc06640d981b203f2098c6d30d51036606c8384825304a487d813083d717240bf40d984a60ffc1b488b71c763ec41878313062a0d0c17082e304aa07ac04080d9083a10ea229c175050d10ee2f780cb019200cc42f81b90efe065c1438175075510763358749072a030a06cc0c907220364208c50d0802158a0f5c6f71f620d0c39f86f5092a38ec1b4830f05c209542f786a703c307842088e0b03d638da208c1e503ba3a620f0ce771d8a078470e43ff86d22c42129c253046d05c610d82f7048503860b880e114310f6673981491ac90bce17982f908a10f5e1d2842b0556111a1afc3d704860d7c10a43d786aa0d440e143cb855611521d1c47301b610821c5c5d910e20642071c0e3075106de2e486d5036e1ae21bfc3fd04ae313c225411182220ac2195c30d1b290c962ed895486370d440f986cd11610bd617b83aa85db14948b442db8df60afe29782be844308844bf42b39fce0b920b0c047056611c41eb81608597225c3e442c3991a0f9a160c04708ae05f60ba817c856b05ec0ba8a34856711c415983d907963422159ccff07a63b4a154c4dd1a910a7e20e8410820b0a7c0bd8105070a0fec25c8b70853f04140bd829f16e205ec25c83fa853f04140ba86f70da6102410f83e5043a0d0409c82411f62091c14f88e1116e02741bf8317063205441de8115034638f43c781c105ea06cc72b8d9b07363d2c44a81b0853f21dc0fa852506c20d047d882470482141410f8495055e151419e909503e6123440388130ee217b43988f1104ee1b0c14f837f022a0b2c16190b4853f0d8429286c30cde0d047d8836305c624a47e9812d16a602ac464410582f605d4120829f0da60414154821f07ca087446981f5081e38ec10b42a98dee04163698a3d07f60f940828ac916d60374549846909fe425440687b108fe0e6c2648b58853f05ec0ba8385147a42a41fd424185362d8c12086f7053e3f74120429f84da002c120850f02ea293a14dc26d051705ec005426d89960902118cae10ab2002a117c27504e20ac2111c223056209b4240422384ce09cc12141ad8d4246820abc2a902ae132c4ae415782f627d43f982a8829703741ff41218a861382083c50d212503d66ee8ebd027e35fa079c0f31aa236ec0a58cc081e703cc6b8813d19ed03ce0a2813f1965036e22c82ab0435033e1c5859d128902ce84a83fc814703d4400401d892a0c6a009c56f0ae9000e05980a3097a03e4001802100620a9420983a507fa135483a829907ce0074263842a80070d1c06780b3011e032c06680bb017202640c681f9002622440ab82b9056a048c001822306560dbc29788570d3213ec36440cf81e6023c1ca80cf00e213440358077097a02cc05180db0ea60a2c091843d0df60f9c1d7810700420a9420983a507fa10ac14c801c820f02c41608139068e180c15c854909a61a9434c8db11d123a841728eab02422d4c7474101843e03ee0bb83fa81b703cc268808f072a01ac03b84bd016603ec0fd90750176431c1f38317035a054c8c280db0042126c06e8101020d) (ReplayFast.packedGroup 6 0x33208dc0b110d5044e10c830682170c347fd40d384e202b60cb800080d3082422382ef0749019614486670741013e1c281ad1e1900ee686820f1a2900ae7038064800300ec0008e0507d6331401580691c1100060568e03038a00ac1db816101a606e400080c11a5500060158e090836013c11387650001013e0158e091a761df47c88581007637c402782dc81a712ec01d40ad807600ac70483f1198a01a60f78e00807700ac704803b00d2380c0e28565042638142cf8cc480d300ec25e802b1c120a7c7028e010f8e0a0a032c7c705c9012625e88e6807700ac704803b198a084c0e2403b805638240e2871b0aca380c69b8e04805702b4702802b198a0fd401d81c5041e380c0c28039098212bc59c81b8807700ac66283f5015a38140e2820f1c063fa47078d451aa6061401d8e0105760a8c26383aa807700ac66283f5015a381470081c5041e380c6a28b0d1aa604fc6c5402b838a02b470282af07de380c015804900ca032c01d80d300d21bf438a40d38b0a162470682271be102b61f480d30216331405681c50aa2380c2b784b9097e0e3c0068ffe815b0fa42c786a513961a9c0568e128217034c25c8f1681a712ac6c5858f0d4e1a7c3528e131c023844707821d0592194c0698e0d0c8202b2069c07d043a160c35f8f450cf211043fe82e51046018c5a9845d201a364417e82b68077331406580cd028e05046a9803b1b15024e35283a080a700d40698053029e024c08540d1837e044c8a9402d867a07cc1ae84ff0502097c84a89530ef611ac22080d1100e426c016874b02361d9c2f8827e85031d1c407909484ff0e7413f82810c410c462e4877e860b0cfc19e815685f70ab420c833d12ee097c21f8f4302690bd60778177012d0bce0bd8482847f1d2c3ac84f10d7e08fa175c4190db210aa10fc6d902f60c1a042c50100160854158824307fa104c0f985250b9e045c23480850e661ee44618f31093a02ac33783b7043e238c22642e18f1e03b2080c319061a040216ec3c90771011e1f1804685b3168c02342d787b6011a161c3d5008d0abe1e98046854f0f3c023429f879a011a109c3dd008d061e373818683db07b4109400187a2000214ec6e707e50386070894e853714ac1c54277869224b2110c719044100861b88020845b190411641858ade0612136c29310dd0986282829c84ab04ec0a48db68497006489140a78972029a114c3a5088e10ac41682a484130bcc10441b387ae100a053d0cf0366000c05341358a02142413e40a7826a06cc11488770516029c3e44135836608a443b83a521a6001410e8003080612cc21586610ad2203440787b10f4605d415280a707fa171c29e81348417001410e820a836712f443b81b30d22134c114824b0806031407485b4849708a4125817b0755092e11481b30d22087443b810506a6134c00282f701ca12cc06b4105820a086a0d9c22910ee126c8698005043a134c2da8195002a03140d984b3074506ce62781b320aa07046068f1f1cf2048430e85d0848f09bc13484808453433c12582550cfe08a412384bd09721b9c43b826105b641542624261800a15dc16d84d3092239cc73b862f1ce9095612584bd0972091c373800510ee22a4269849121c9092e35382478cfe1a1418e9077062e0c34114821f8ada308a01ec2371eb60b84187803c843b01f4002421987c2002a0d3c16d11e903b60768631034e18c4312862f1d45085e02990108033004400c807884273b1c75e862d1ce907b610981ed1ce5084e31a86271d81080e237886d101507b63128e78826f03bc6cc41358976011a075c133094e36aa03ec1ed0c361b4c1f39073026a07b437080eb0562186c13885c900fa03bc82a8e4d102e1b04262413583da186c36986e107ce0c742098f65088e047c1ac80eb056209c42e48089026a04dc077852f1282393c3148e48826f3d9422382b106da184c60d866d236e07c418f831104060b5c09b83a5018a119209bd0f30cd207e487684051b5504d60f6861b0da61b841f3831d08263d94223811f092204da075c61b0da607b41f386e101d604d412140eb8c3607b437080eb042504de369831d0266368c3158dbc81d708e409b86d307ce41cc11c80ea826f1b4c1f390731762111c20181150922134c6d180ef026e3912109c1ed0307000c3e4407d8c361b4c0f6813507cd0006130807d0f5200040c140e182720382009c013076905a62ec819102d21952033c067008d083607482f50805082618582eb075508160098ffe83eb0e94209841d042905861fb816083bf0e6c02340e58b920c6a03fc80d01ca1d5403f41b1890e21ca0ccc9cd062a08120b8c4310015058e7398e71041e39ba074c2fd05f60e92071c0e305a60eac074843681c7135c0718286829705d451c413780be43e416e91b7216504160bd8473098e1084149835306e205c4414826f00061202081c26b22c90406513815081f70c844e840d18332197c2e68814815b382c3588e0e812f11540d9824e81130ccc19e82b0802b00542284087847209a40df8c4e800b025c1c2808701a20abc19a8089042e025c00282d905de09e414986d3055608740ba821f1e860d142898f0b0482037484a880d0eaa02b2068c00505b2095406886d30112085c00282d9010e0bbc09b40d1870a025a056c4b1054d025e1fd80050875)) (q (ReplayFast.packedGroup 6 0x98c1d280c500023f0c0468e431a823ebc28981db0cc210aa11cc6d9010e070a118c4470db21102117c1b3074609a4043887508a21984217422783a207746fe41fd8c9603b400241fb845e00120f8c1f103f63bd41078ef683f71c6c14f8eee83e33b9476a85651db905fe0bf8ee283d30c3481841d59dba3bbc1538d128283377c0a08d12837306e410782af1a0106e676a85511a1506b619e8976834f027c0d3414b82f6052a0c3c1ad030e154438d8cf4835b3abc67982d71d79061e67782131d6106066ee85511b89053e1538dd08247048c10782af1a09048e68785511db100ee01d8ef11a2a0a9c76f41039dee154468c40df8e360b5c68940cf9d7e33dc2a88eb2807700ec76b82af1a0500ee2a8803a817b1b644184017802e2a4c2e485cf048102de0ba817b146d02d66ac87e3019902a63458f5a812f087404b8004814b091c12182630561025e24a854504463a9a03ec07d180a0afa03ec68700fa029c33d803080fb1af40b8801d0302012e0ba8402803b00740ab8003016d007e2a284951d4d007605b80a50176236404b845522ba01f414382851fda081c06480cb0066007405483950cd6327c0f49184803b012c152809708aa09bc103801f010202f414880050a520072052c07d050e025c22a80b7040e093c052829101fe033c00f80b5077d033e0fc80cf024619ac1ca80cc819f0a14341830d05bd029602580a509da0a54152826503e60d5484a883104ba254c40380830e96032405581cb049102de02587c8814b025c22a80a5180a093a052c0a5047201f4143809708aa012c16d9072814b08e404b845500fa0294143407d80fa001404b8455016e0dac89580b700fa001404b8455019e422c12740cf816e01f4002804b054a0d4413280df05a60be441888290522033c13e40df816e0a4c02582a5014e008205bc293016e053c12740b7809613b4152829506aa0cc405b88130ef2109205bc04b0f9213b404b84550ad2425413e80b7052101f602582a504e601f430d85c901be029c37d826c81bf0a4c02582a50042037a04bc04b054a025c0bd84bd05a5025e02582a5012e00843e4409780960a9404b80df82f60b4a04bc097000a037c10384c7053a09f409a8097000a037c3738415023e148c02582a502061ee43df88090e7244dc055818706f20ddc6d181530195061e373804b054a0cc484a86b9052217040c385a70ca1040e2348f05093d037e20a811f0a46012c15284ed052a05ec33a8bbd05a6206c263870d1e6209f204bc04b054a0bc42e4804b054a09cc03e834f0a0604d402582a502f60a8a025c097219a025c002804b1a66055a025c0df050e089c22a82790096093c1ab810281bf234c04bc295044e1154025824f06ae037c18487d5000a0bb42f9881d0ea2025c82840df81be0a1c025824f035a000c13f41ad81be0a1c14a822708aa012c127835705a607ec19c8097125e1d6c3b087050e6e230c0558245047607f40e380cb019210546cc803302bf12ec7f240df81be0a5411384550096093c3ea8005043a0bb440d8f110eba057c00182d303f60e7a0afc30d062e055c182825281bf037c786828681bf057c16982950096093c113845505260ce406f815706860e0c37a800501c607544bb829081bf089c22a804b01be093a0afc04b049e000c786815704620a1a025c22708aa0d940d6815f100e204c398875921760a1c13c83590ee207c484e829503720b4c17781fb0096230a0dcc1ad044e11540af88071e221f5410e8bbd097a10520d6c33921760a1a0afc22708aa057c0ab8003209a0b4c36990bb0dea1bac14380e3000a0a5489981ad0521057e0af8005043a17245fd86b9052204d485d82870372089c22a81ad0547131c16940fb853603ea141cebd1d5e0a7c75c4227844e03641274227844e238413fc15704631f540f9800504ce17241ae823084a717243a08807078a3ca435a4231843a1dcc40c8a9d0371089e71d82868433065c13185b4829f0a1c10380fd029d082e1b680be841308240348402836f099c0db41fb822a11520eac7c902ea06b40dcd09d052906b610e811902b61052071c21d01c6114c0d6817504f906b610e81750795038e071830b086e1e241d540d58aaa035464a41859d123a3c1538cec82ff345c1538ef2801f08640bf800f04320ca400580e5030a0c2c5de881f0e6e44dc05581d4830b2384007c2190016120c7a182d30a12039400780d908e6097c3ea8004801f061410c80e50d7a002c7a18483094e04cc0078253000a057c37a847304c636c20c2c21902ff1f5410e4147800a002c47880050a4e05fc0a3800482ff0014005818512e2249c11880dd02fe12e44f284bf0aae277a0d3c50d097e04fa0c2c177138505b60b681a71319043e0fd83691b26043a0b8c0ad022603960568185090606b484e8473080609940dc83ab02e2001410e820b01c906e600581770ab20b4a0d6c00b213a100c0bb82d30ab2120c0058407000a09cc1a9821d0756034c17b8e6d105210da0c2c0ad0016061418683670335061600581850dd6100c0bb82d30696066a0c2c00b01420e14201817705a6145421141138016143480140ad8226271418380ad130e2b241c340ad822627141c38113138a09bc103800b060e1434118808d015a26aa0a7c2630159051e00586f7113904fe7a78bb31f3a) (ReplayFast.packedGroup 6 0x3a348de8f8b0b2e3a7c32781fd0116102c13d87a71f2201346d487fb0d460aea042c07f011a021402d80ca811b1f5403f80a5000201c40e581e3098a333c042c7d500fe011c05f80130b4e46f435282bb0ff620da038c0710d4e011c3ea807f014a0004038808519be023405e84cf0d46055415d40bd808e1f5403f80bf002602940008071010a337c046807700da1f242628349237a1f642b085430a9a07f42ff85e70bd102163ea807f014a1a9c0f38e7480e31f5403f80a51ce60004038884519be2d4c0f38e711cea16b41574071811a011c3ea807f014a39cc042807700e20814737871b04ca39d2042c0470faa01fc05f8013014a39fc04682eb050a1f2410f834903360212046c0470faa02fc00984c717921f22023c0bf0faa01fc052835f011203ec25e8031098e023407e81970002041406280d70a4a0e9c1ef83a908d201bc2668313017a0ecc40681e503c609740ef879504c2011a07dc7d500fe029410680fb022200040bd823a82231f5410680fb00fe065410d40fb8faa01fc12182b104320e92059c30f18ae063a03fc0fb00fe157c3ea8013022216ac30580bb05fe02cc0578552822301fc71540fb80fe10340b540b38c9a1a840fe407f91f201fc25e812500ff16940de807f0166128c0c8828a8167036403f833306a604442e080fb0252451c09b80b28253140409a8799055903ee03f833306a604442d281bb037a0da42e082070166451c7ca90950a02196c21f82cd03220a34094893081670364409877901f6083406c80b280ff04442d281bb01b2422c1b485c1042a05a4215850102ca0224158848d084e081c03f82850f9209dc2ff83491d4905a606c85a503760da43e4891903b504462d281bd06d21b4c08882791c4a16ac11e90d48223422c06c86d302ca04442d281bd0b8208248588b3500fe38941b4824721a9059606c81378f321f2207dc37b04de0bca03fc40305620e94215873b0cc201fa078c681227103be3e4817b12b6002a059c7c9069202460bd819b0015009610a8403082629a408b80250f91021e20180e5082501ce21e8164807318043e440259032207c4048737118602ac389885101660ac2009c0250f9201cc01c8091004a124404384bb002601cc47c81c70072024401284910d4e39cc73a84c50e362f5c7374087894e04cc6d1401380e623e40e38039012200940438013094e04cc10f813680270564039801312b6145407d854f02d1004e04384b3004a002c01c8111046201cc47c81c701220224248817b042a03bc12183fd022a3664724823f0b9e3f843a090cb0836004c723408780e600e40488025092239fa039c039004a124410e86fb03f639fa01cc0250072001410e86fb00e6100c005827518b6058c39087c880e700e437d821d000a009424880731cfe134c13a80bb1236111c07881151b7e04cc33f855d0aa501ce01287c8807300943e48087046200947c1800b00e6019c04e88f9038e124401c850719a208e40774039804a01cc00c8039005e1c4a01cc087046200947c1807311f2071c248800d00722f341054087804a021c7c1800b00e60c940b7817b01e105be084867f099d01ce04e80cd010e23e41b7808f00e6056447c81c7064a16b43f2828f044a1312043c0251f06002c04e88f90922125c36981a502de225444b80f1045e0e8c28280870895069604e80cd0696027401280190e2642440174169880214ac0b44163894e0692078c025036612cc0fa409191f2029203ac7c5001a3622012c003004a001410e86fb00ea01dc0fd82d91cfe3a8424d8f790f6a09a203ac0250df60874001807503f61ef46768e971d1e13341574075804a1bec10e81d2804b009400188f9014a071c03a800103aa078c422407591f2071c0018025099a01d44cf839317ae16ac353869f0d4a30644e8866309b63d3a03acbd7014a1184432837f133e154420d8c191941009625e800311f202940e3802500ea3de48c881fc80eb01ac03b84c502aa1d8c3e28090804b000c25e802511f2071c052806b00ee01c47fb8075098a05545f88091904a126c0b1407580ee01c47bc8bd7232206ac0a981f10d2601d416885cf0895009647c806b00ee01c425e800300de0094263827d0e4603c44668bd7232205540a98091072221cc10040f18576310c078897b03f109f647c81c704fa150c2d38f23098909f620083c70c0a3efc060906284f31a04333867f09461e6a134c4c504cb05544124263a172092601c824884a7414c3328650849f083c65d417f877a47047e2411b8a1a3f7436984010a4e0b1425b811b0721007e10e86fb03f6007a091c12302fd05360a68cb8849300fc0664197822209bc00081970411091e25189248417082c11c83fc83ff07fc0e7823684170bac11881df047203bc72b4209866e1b641d240ff84ae077c21040e5885616341d240c7818e058421981fc817f03941c686e71e8a02fc7c29079062e0c3434b90ec81cb039405386e7099a11f407f8b0f078d039663a820b0dde0824072420b841643343e4420b814e1b9c3ea820b006103960538133094e1af437380e50c0e11f47a2847905ce019c65b4245839e0ba211dc3ab032e120a0eacccf0002072c66f41b98372075210dc2470b69035e17b819701ad076e2898fb9070102f60cb83b3017a086a062c1b5032e0cda046c2b10486))) (q (q (ReplayFast.packedGroup 6 0x40fc196830f1c76000c06c8363004a0874002804509023cb42e48807091a1cc478885ed17823f4c266866f015646b400a4045804a0874002825f05da25dc40c82cf101201cc0ae403980460074012800502e214243e4836301b211cc12f8f3b090500c6313848c8047008c0188171001e1af40094031803a0134018909d000642ec02380390002009400282d108a218f40d480d28073131c01c8044808f000402381a90c7900e6012821d000a3ef401c4045804a0874062833701ce106201cc025043a01141ef4031809a0074012821d000a004c284804f00a2131c018842b088e104c158846906b2047c2918f2d0b92201c01c87310ede1ef40b983f90156185c3ee404f804a0874010849b098e08a2026c0030002009402684d3098e0bd402787bd181a428482a80c6809f00040128005133e392c03b82d8809b00041c2804d0c7a267c1a08f0d00ee01ac18b900710ad01360e080d10a860d0478686a31331012e0008025007207040df8543024200340d581e08073000401280390009008e25e8022807313144cf807723220b647338e9903a23b12011c01d02e20c2c01c8023090500e6284833f0016009410e80050b9206dc24687cb08e5008e284833f02e200940538013043a001401185c1091a17b42f98fc108e5008e00580a1014e353400940019fe6012c0268039041a00042c88025043a1a7c0278e7f03f61f241a5809d00a61cb40bc80230d95014e01c804b004a0134106821d1cfe07ec3e489130025013e012869f009619ec37d404b809a00e41068025043a134c0254039800216440128039203a46f47b48b5318a622ec37d8805009d00e6026802500a207ec02986a10df6029c01c8285007a0d241d04053804a01440fd804d0002164410e87c918b239fc1a4849100ca0a141b4856d07fd01461a690750025013e0008591004a087426985af0ade0612026c04d0176013402d8000809b00042c8804d09de032a026c04d000203642c88025043a00140018c0511b207ec37d801f13963a9c2e4809509cd013600087b5182a032a018c177003900067f980010062013412882cb00060002026c04f00a200040268343006200947a68f3b09d207a406080a10c321e141f6844c809f013c0264051800234cc026c001030600941a5809d0e5a211a023c025000a105c06983a6807b009403e86fa80031a9c000401586c63c3c81f4001802a009410e80011cfd0056012800504d6000402380311ef200540288e1d0ad6205c2f182710b7629142404015804a001400a86330392396200ac025000a09ac13881c9090239741b2856b0079000600a800103ba00c47bc8025009a01dc0298709044d014e0188f7900a30094002863303890136012800504e21dfa000c025000215ac09085af07ea00c2000c0311ef200040238025043a01340e58e550d42394415081eb068246841be404d80623de400081cb1c99005602380311ef200947a18345092a151481f804d070a22dc350869b2342327411380011c9a0b1c00a404d804a011c7a18545092a00c47bc884c80971a9c73f404780623de401281fb0002087402381cb0d4e3952023c02503f61a9c012821d1cfd00f609088171066096201cc025043a1a9c0b14031804a087435381d2804f05d400e40258faa009401380310dba0332018c0030049009e0128047064a009c01c803d003a05dc01887d5009500f60138039006200943ea86d3007a45dc043403d804a009c3598039051600c601287d500fe00c201cc039004a01fc345803d0c863db41728237025a04ac0c6823502a202ca01ec02700fe00e43458025007a01547b081fd224e01341a5809d09d210e4171805302cd013625e80f6807b00e43458047004a0b94096812b031a013415e81fd02a200f2026c0390d16169c88e403181f200c2023c047004e449c3ea803900fe153c8de8547004a07fc3228182808f011c03f854f237a00e43408027004a07f401e825103d1011e3ea803900fe153c8de8025004e011c321804d015e136c5f18182809b151c07881ff0655011e012807f0006153c8de8047009a12ec03c8099006e08cc32084c4809b0094001807f0a9e46f401c8681051a15542a38027009a026418186ed09d20912026c02500fe153c8de8039051a15542a3802704a6013404e8101048a014c222404d804a1f540c14047804a000c3ea80390946009c0288057107237e41c48182807300943ea838d0025009e3ea8027017e004a013c0250342011c026807700da00e401282850346023c01380710a821c8c34090fa80e316b4012828503460d1c0fe85d5039e0b941e08fcf0ace043201cc04d00da01dc3ea807f16a61f647df8038809b011c01281a1050a068c0018025042e01e402a82e50d121a042df4047804a068425e84bb00f23f9402a900a804b1f5403f80a5008e02fc00980250cfe01340388b53010a06bc04691bd0b2e07f414d808a811b11ec25d8565055e339a042c5a700b646f40654071850a1314054830d0125013625e8071201602144cf803702bd009602387d500fe02fc009804d00e202144cf9191006e07f432885ed0da6023403b80ef004902364cf869d0565021614280930d3e0c347ad407197ae2d4c03881611bea00347b040718e3a3c8a026c0470faa01fc052861b000201c40f281e3011a2d4c0428ce7035e) (ReplayFast.packedGroup 6 0x14ec00040298a720002013c50f0001009628680008047132c00040098012051a00fc01f00ae00a200fc001002a009c7a880290182007a010c001002a149c28680bb042210a200fcff717d1003e0d3800080130004005850d0012273404f8315019a003c0138f4e801f066400540098002002c01280cd02360004007800b004a033405080cb0156243c05d80230da6008400f802d015a17cc004402d82260002004c0ad0a4200244bc817702ad0096012800b07e20fac014c0010a1a3d3c06087d2804b0004005850d004a12bc08d813e804b002c0128015004f00042868527004e1f4c060822b0eae04fa013c0010a4e015c1dd81930ead0096000800b0a1a00942938f4f0802030422782970bd5009600580010a1a046c7a74023801e25b40bb89be80430cec4c6401f8c36002c050816c803b12fc000401b8df2000200ac00101621b4c09740139fba0002002cdc31ba20a7c6ee40038992000600980011e9a0052000c0010026001400a80030272009410e817511c200748bb83a2800b00540098001000604e401280051e86006c47080e28037006c012821d02b50016009801f002a000c012821d000a009c00e857b22ee008419c802312ee110415584188047000c012821d08960aac21f40218026009c00e801f004a15ec0018001000a11441d98337022a0082009c00302f6004c00a80030272009400287c90e5a007c0008215074a0ff437882428027005400181390f920d2c04e816717c6137c0ac9177003e004c48a8041021d006e001817b000200540018139004a08740ba801d02b20d2c04e9177139a059c04380dd0af600a4011801b01b60d9406a8920805300040018025043a0e9c24782ab08b5006e00f82990002000c012821d000a008c2348029153a103c40c84510036112a014c01f0002000c012821d0b1a0cda011c01f0002000c012821d08320ea408c842e803f000400a80030272009410e801f0e7a01f4053834b22ee0244043401f802a34cc00a9075014e000c09c800100d204cc253802509a6368a000c0030272009400f802909a6000401184910062029c2538da28047000401188bb00be1eaa000c023002a00b404e8029004a007c2698001043a001437d8ea1112a0b62011c015005a02740118276806300a400181390026029c099402d80521ba40014029805a008c00a800302720e140148175003a042413b8be309b61364018888f100a133a018c05700c100b600a80251e1a00a40a8802d06320d1c43385e10b721fd418b8e3b000604e41c280310186218c42b4031800604e47f0813320463f92014c015013a00a2016c02d002a0284011800302721f244008221112a17fa016cf4300530074013c1750005008e0478014803f42ec0288015800604e40128005002a170424a895b0621005600a80bb0192007c0118015013e009c01490bb002500a6001813901b21f22013c025004e048400a80bb00060004002802904b607b4226806301d203643c14029803e009404f802d0136009c7e58435002a020405d800302723cfc01485730406130c1258492804f007c001895b004d00b600a8003027200943e480d901c500a605d80ca803f00540008025000a151407686150046007c05d8029002a3ec400f4029802a03640858f890195007e0128545003e000410e800507fa1bec10a80890a0a3a9c0188f068047005400080250c2e12242a281fc802b008c00f800302720094002802d0446090c2e48029002a00f401c87c8807b007c01280050006029c297835d0b92022409c821d0a8a0ff40758bfb083e17b484d40398a5e007c05384130d56000c012821d0a2a027c4ad8401024e13d441980e5014611da00ac025000a088c00181390df60052016c003004e008c0128f43068a12542a2903f005a00e43f381c28073009410e8257212a201c398800308b20454282833d02720004002848d05aa230c2f6824d0156387c25980ff07460c9c74386271dc900b61a2903f004a3d0c2a284950046087400282671d4e1bac016844b0ba6075a016c0251e86125410e8545000a008c1338ea70dd60d1481f802d035a1102016c0251e86125410e8545000a008c1338ea70dd60d1481f800302720a0408a8dab1fc200e41f2802d05f500e6012800504ce07cc001813902fe020c3bd4023800604e4240877f0006007c1588345207e0b4408a8f43059e0094002909d036a00864bb82ed0602206c3ae839e802b1f2400a8096803f05ec0014015813e14540008025043a3a84002895b1e9e3a5c7e386251d51000e0008025043a001400f80030806008400a848304e605c435e86fb1d523a843128e96802b000c005872d00290086001800b002a1cb42f68003003e100c19980150016027c012821d000a120c2e48171091a14043b58436800700540378003003e00040128005092a15140fd8e9905b201dc67481ef1ced007e00a8f4300160d147d880251e86000c24a903f0095005600e80230072005401e807d097a01140018021003e0004012821d000a07ec4158ea105b207bc03b8cec803f0a14284833f004a087400282b10b92097c24682430bda191c7f6801f0176100446c8604804300f4012821d000a00841d282b103f61724136404580fa00740bb8214802b0074012821d000a036425e909d000638ec00a8337038601ec0da40158a12)) (q (ReplayFast.packedGroup 6 0xc35380548007000c0208007000a01ec0b040058002001c0018041003d000600380030082008c0058001001a001400780290012004c02b802b200e050c0058013027600446b7871b1ad1004602b8ff700163b047618ebd0c46006c00840138286061a007c00f0d3a004a007c0670006010400087c7133e000c02080010f8e0034172800f00ce0014011800b0022015c7fb82e10239004608b81151691003e01c8012801b000c00084ab0029001600280098006010403b8000800b001c00180310006000402080571fee00ac70380050f8e01440048db70e3636e2004c06900060074004800f001a1c6c6d08de71bca0b1c35f8b4503be2cfa007cde10e3637a2004c0230016000c01c8011001200366ee81d91b3d002638d800f1bc50016001804100021f1c0038db31b3a00140ec8dc4800b0104011800b1e2e0532000c003000e00040048019000a1a946e580230d4e012c00b8377001600343c286b11b8d003634f80071b9a1a946e580510006010400e86b11b8e19040348dc90d7e2db4006803f006d006600180050002001c00480590d4e012c00b83770d3e1a94028801d0042006410786371bae376403986b11ba619040348dd50d7e2db40ef8b648033008c00180190d4e007403290e71a9e00bc07040219b4e083c6d240179b6e36d41078db28013001435380650046002c08b802300160144020814a800b001c0118001000601140058143000a01440048039002207c4007c017009e01fa004c03d02c2002c036802d00e2009c060803500f20ad2000c00100821fec00080230016001c0288003003a003c02286a71c2a0024412804d0042038449b905d129900866b68d69041e35aa007c0010046002c0038003001e0f640a480751c2a4712007c0010046002c0038003029201d40408e15001e07746aa400f841e07746ab400d9616067c5b940098d4e01b401040018002001c0b086a700da08b401940018006001c0b086a702461a9401d86b10001001e001801d000e003c03540078006007405a80250026000c00e80b5004a018c1249061008e098c0068051004600e4004800701da05f2003cfcd000e017a006c05d00b6010400e800311ce010c006848b2172418435488db0091010e02d8041003a000c47380250f8a0f1c7fb854f0a86014c0c48043088602c4191813080bb000c00e8e3900820eec3e3846680b7010400e800311ce1a7402a405980b2370c0a78cbc80b3016c15785511b81012e03e8dda807f1a9c0324037807a00dc0b086a50d3e1a9c01d81230d6200042b589a3159e018422487850bd213ac3318324806f04e400e801921ce00bc00a8075006e04ec6e0403782760174002402f8d4a1a9c4129111009600dc7918289005e0c94226858b1ed500ce01e8448802b00cc586801d019a00fc7ff8547072e3564065801500b21c5c037403380660584254807b8f8e267a019c15300663fd410b84a900ea002c0a480448067054c7f28033004a3d3a03ac08300f500c6018818105ae084c6e1405b849e32e2022c0450505006e02b801a808b0114107871b1d75012e15c82bb068e3de2023c2491ffd011675885651d590086060807080373c5c7fb864e800f02e40104001808a00040dc80071e4242e401f801a800f00040dc8045000e011c641804a808f011400081b9008e001c1578c8f0097016c0258263019a0924243842d1b11011e02280470d4e348a023c04700022f3c02281b9000e01d43698047004a34440164075807e42e40d8806e808f00040dc8045003a3c82022c001008a342c68985651a3101160228213055e3bd2022cef705863bba000c001008a037c0814001800207dc6518041107500060228399000215442558141008d019e3538012808b001c0338075008a0004200803d004a1d5c252804880eb324c63d856f0c1d011e011800a808b011404280671dca12ac6e380230016051406740459c6601143e38075039901160428067078646ac0238e2f008a3c846c1813d1bc502160338d011a3215bc04283ad0762003402387c4810b15bc5e78007003601bc01f84871ffd019e0338d01010a12a40438e2f01e60112043c08509422f3c003806e810b2f3c2d08007010e1f1c71981cc80cf02140338213000e01146478089094201ba044c007008a323c043c049090e01ba024c01b00de00fc7ff85470a86067423b404580160114024408584263b72041c0830aca1c6c6ba40839afa083c6bc40819ac2083c6b1407d9b9e083c6f0407b80f635fa03cc0050836370402ec5651b8900d66928d29041e349a018ccbd19721c6c65f401180721e3c0088041078e015c02e80ca802301e42a2804f0062010401186a7001605840408011006a062c03f807c810301e434e801d004601042a2804f0062002c15a814b016e01fc0ef8ee11da23abc24c81491b863dfc6bb407f85820ad203ec0f504aa01ee6bd829f1aed01e61248f2e80ef3c5c41d80ca802f05ec00b407396d6077c1204001820e0002038cfab000101be208800080db0aa4000406b8e020002034c6cf00010196854800080c7400c00040618d1a000202fc7d30001016e285800080ab243c000405397d20002028c7f30001013e5648000809b1fac000404b8a6e0002023c4af000101162608000808312e4000403d8a4e000201cc6f3000100c637b8000805b) (ReplayFast.packedGroup 0 0x2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27800 : (runProg 6 (evenMask 217) (s27800,get4 s27800 0) p27800).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H3_R1_H1_R1_H3_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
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
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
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
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4185 := (m.poolC true [13, 62] [16] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4569 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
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
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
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
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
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
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h15 h16 h20 h62 h72 h79 h80 h84 h88 h92 h103 h104 h108 h124 h126
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have good : Claims4 f s27800 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3861,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u93 Z1082 93),Z5098,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6212,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2818,(R (R Z7501 u88 88) u92 92),Z2818,Z2818⟩⟩,⟨⟨Z244,Z4156,Z244,Z244⟩,⟨(R u29 Z1267 29),Z5442,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R Z2159 u44 44),Z6580,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u124 Z3029 124),(R Z7643 u88 88),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z500,Z4535,Z500,Z500⟩,⟨(R u29 Z1469 29),Z5599,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u62 (R u45 Z2335 45) 62),Z6843,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3320,(R Z7811 u104 104),Z3320,Z3320⟩⟩,⟨⟨(R u16 Z789 16),Z4960,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R (R Z1655 u80 80) u92 92),Z5769,(R (R Z1655 u80 80) u92 92),(R (R Z1655 u80 80) u92 92)⟩,⟨(R u49 Z2578 49),(R Z7267 u104 104),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3886,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1121,Z5123,Z1121,Z1121⟩,⟨Z1945,(R Z6404 u88 88),Z1945,Z1945⟩,⟨Z2844,(R Z7521 u92 92),Z2844,Z2844⟩⟩,⟨⟨(R u72 Z289 72),Z4325,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1322,Z5476,Z1322,Z1322⟩,⟨(R u108 Z2217 108),(R Z6719 u88 88),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u124 Z3089 124),(R Z7677 u88 88),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z536,Z4587,Z536,Z536⟩,⟨(R u93 Z1494 93),Z5646,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2394 45),Z6876,(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3403⟩,⟨⟨Z926,Z4982,Z926,Z926⟩,⟨Z1730,Z5843,Z1730,Z1730⟩,⟨Z2628,Z7326,Z2628,Z2628⟩,Z3674⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4079,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1158,Z5148,Z1158,Z1158⟩,⟨(R Z1976 u104 104),(R Z6456 u88 88),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2867,Z7558,Z2867,Z2867⟩⟩,⟨⟨(R u72 Z380 72),Z4403,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1360,Z5516,Z1360,Z1360⟩,⟨(R u108 Z2281 108),Z6774,(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨(R Z3233 u61 61),(R (R Z7708 u92 92) u104 104),(R Z3233 u61 61),(R Z3233 u61 61)⟩⟩,⟨⟨(R u16 Z570 16),Z4676,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u93 Z1527 93),Z5688,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2505 49),Z7085,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3527⟩,⟨⟨(R Z984 u84 84),Z5007,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u103 Z1797 103),Z5990,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2734,Z7353,Z2734,Z2734⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4108,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1200,Z5186,Z1200,Z1200⟩,⟨(R (R Z2053 u8 8) u39 39),(R Z6500 u92 92),(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨(R u62 Z2965 62),(R Z7587 u92 92),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z471,Z4494,Z471,Z471⟩,⟨(R Z1408 u92 92),Z5547,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u109 Z2317 109),(R Z6819 u88 88),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u62 Z3279 62),(R Z7746 u104 104),(R u62 Z3279 62),(R u62 Z3279 62)⟩⟩,⟨⟨(R u16 Z682 16),Z4908,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u29 (R u15 Z1569 15) 29),Z5720,(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨(R u49 Z2523 49),(R Z7228 u88 88),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3578⟩,⟨⟨(R u20 Z1002 20),Z5041,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨(R Z1840 u44 44),Z6064,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R Z2781 u126 126),(R Z7376 u104 104),(R Z2781 u126 126),(R Z2781 u126 126)⟩,Z3801⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3874,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1096,Z5104,Z1096,Z1096⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6256,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2822,(R Z7506 u88 88),Z2822,Z2822⟩⟩,⟨⟨Z267,Z4167,Z267,Z267⟩,⟨(R u93 Z1287 93),Z5454,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2171,Z6600,Z2171,Z2171⟩,⟨(R u124 Z3034 124),(R Z7651 u88 88),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z504,Z4540,Z504,Z504⟩,⟨(R u29 Z1477 29),Z5604,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u62 (R u45 Z2339 45) 62),Z6850,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,Z3326⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4966,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5779,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2591 49),Z7307,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3644⟩⟩,⟨⟨⟨Z35,Z4052,Z35,Z35⟩,⟨Z1139,Z5129,Z1139,Z1139⟩,⟨Z1949,Z6412,Z1949,Z1949⟩,⟨Z2848,Z7528,Z2848,Z2848⟩⟩,⟨⟨Z298,Z4331,Z298,Z298⟩,⟨Z1329,Z5490,Z1329,Z1329⟩,⟨(R u108 Z2224 108),(R Z6752 u88 88),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u124 (R Z3100 u92 92) 124),(R Z7684 u88 88),(R u124 (R Z3100 u92 92) 124),(R u124 (R Z3100 u92 92) 124)⟩⟩,⟨⟨Z547,Z4602,Z547,Z547⟩,⟨(R u93 Z1498 93),Z5656,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2411 109),(R Z6924 u104 104),(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3452⟩,⟨⟨(R Z931 u84 84),Z4987,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1751,Z5856,Z1751,Z1751⟩,⟨Z2660,(R Z7337 u88 88),Z2660,Z2660⟩,Z3690⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4087,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1169,Z5158,Z1169,Z1169⟩,⟨(R (R u103 Z2024 103) u104 104),(R (R Z6464 u88 88) u104 104),(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨(R Z2887 u104 104),(R (R Z7570 u88 88) u104 104),(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨(R (R (R (R u72 Z403 72) u80 80) u88 88) u104 104),Z4426,(R (R (R (R u72 Z403 72) u80 80) u88 88) u104 104),(R (R (R (R u72 Z403 72) u80 80) u88 88) u104 104)⟩,⟨Z1370,Z5522,Z1370,Z1370⟩,⟨(R u124 (R u108 Z2285 108) 124),(R Z6798 u104 104),(R u124 (R u108 Z2285 108) 124),(R u124 (R u108 Z2285 108) 124)⟩,⟨Z3258,(R Z7722 u92 92),Z3258,Z3258⟩⟩,⟨⟨(R u16 Z577 16),Z4693,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u93 Z1532 93),Z5694,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2509 113),Z7092,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3533⟩,⟨⟨(R u20 Z990 20),Z5014,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1818,Z6006,Z1818,Z1818⟩,⟨(R u62 Z2749 62),Z7358,(R u62 Z2749 62),(R u62 Z2749 62)⟩,Z3739⟩⟩,⟨⟨⟨(R Z163 u8 8),Z4132,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u20 Z1206 20),Z5421,(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨(R u45 Z2084 45),(R Z6514 u92 92),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u124 Z2987 124),Z7621,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z478,Z4516,Z478,Z478⟩,⟨Z1412,Z5555,Z1412,Z1412⟩,⟨(R u109 Z2321 109),(R Z6824 u88 88),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u124 Z3296 124),Z7759,(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨(R Z719 u80 80),Z4912,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1590 93),Z5733,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2530 49),(R Z7238 u92 92),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3591⟩,⟨⟨(R u20 Z1006 20),Z5047,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨(R u108 Z1852 108),Z6078,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R Z2785 u126 126),Z7387,(R Z2785 u126 126),(R Z2785 u126 126)⟩,Z3821⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3878,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1108,Z5109,Z1108,Z1108⟩,⟨Z1928,(R Z6358 u92 92),Z1928,Z1928⟩,⟨(R u103 Z2830 103),(R Z7510 u88 88),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u72 Z277 72),Z4172,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1304,Z5459,Z1304,Z1304⟩,⟨Z2182,(R Z6628 u104 104),Z2182,Z2182⟩,⟨Z3044,(R (R Z7661 u88 88) u104 104),Z3044,Z3044⟩⟩,⟨⟨Z510,Z4556,Z510,Z510⟩,⟨(R u93 Z1486 93),Z5613,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2360 109),(R Z6857 u104 104),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3337⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4970,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5798,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2605 113),Z7311,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3652⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4070,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1143 u88 88),Z5137,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1968,Z6426,Z1968,Z1968⟩,⟨Z2853,(R Z7543 u104 104),Z2853,Z2853⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z4347,(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨Z1341,Z5499,Z1341,Z1341⟩,⟨(R u108 Z2270 108),Z6758,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u62 Z3169 62),(R Z7691 u92 92),(R u62 Z3169 62),(R u62 Z3169 62)⟩⟩,⟨⟨(R Z560 u79 79),Z4608,(R Z560 u79 79),(R Z560 u79 79)⟩,⟨(R u29 Z1502 29),Z5662,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2435,(R Z6991 u92 92),Z2435,Z2435⟩,Z3460⟩,⟨⟨Z936,Z4993,Z936,Z936⟩,⟨Z1761,Z5958,Z1761,Z1761⟩,⟨(R u49 Z2682 49),(R Z7342 u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4096,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1173,Z5164,Z1173,Z1173⟩,⟨(R (R u103 Z2028 103) u104 104),(R Z6476 u88 88),(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨(R (R Z2892 u88 88) u104 104),(R Z7575 u88 88),(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨(R Z429 u13 13),Z4435,(R Z429 u13 13),(R Z429 u13 13)⟩,⟨Z1382,Z5533,Z1382,Z1382⟩,⟨(R u45 Z2299 45),(R Z6807 u92 92),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3263,(R Z7733 u104 104),Z3263,Z3263⟩⟩,⟨⟨(R u108 Z595 108),Z4705,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u29 Z1555 29),Z5708,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2513 113),Z7183,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3540⟩,⟨⟨(R u20 Z994 20),Z5020,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1824,Z6032,Z1824,Z1824⟩,⟨Z2757,(R Z7362 u104 104),Z2757,Z2757⟩,Z3761⟩⟩,⟨⟨⟨(R u72 Z178 72),Z4139,(R u72 Z178 72),(R u72 Z178 72)⟩,⟨(R u20 Z1214 20),Z5426,(R u20 Z1214 20),(R u20 Z1214 20)⟩,⟨(R u109 Z2121 109),(R Z6538 u104 104),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z3011,(R (R Z7634 u88 88) u92 92),Z3011,Z3011⟩⟩,⟨⟨Z488,Z4526,Z488,Z488⟩,⟨(R u20 Z1418 20),Z5573,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R u109 Z2325 109),(R Z6830 u92 92),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3300,(R Z7773 u104 104),Z3300,Z3300⟩⟩,⟨⟨(R u16 (R u15 Z729 15) 16),Z4917,(R u16 (R u15 Z729 15) 16),(R u16 (R u15 Z729 15) 16)⟩,⟨Z1606,Z5739,Z1606,Z1606⟩,⟨(R u113 Z2552 113),(R Z7243 u92 92),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3596⟩,⟨⟨Z1042,Z5089,Z1042,Z1042⟩,⟨(R u108 Z1859 108),Z6090,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2794,(R Z7489 u88 88),Z2794,Z2794⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3882,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1117,Z5116,Z1117,Z1117⟩,⟨Z1936,Z6382,Z1936,Z1936⟩,⟨Z2835,(R (R Z7514 u92 92) u104 104),Z2835,Z2835⟩⟩,⟨⟨(R u72 Z285 72),Z4185,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1311,Z5468,Z1311,Z1311⟩,⟨Z2209,Z6664,Z2209,Z2209⟩,⟨(R u124 (R u108 Z3081 108) 124),(R Z7673 u88 88),(R u124 (R u108 Z3081 108) 124),(R u124 (R u108 Z3081 108) 124)⟩⟩,⟨⟨Z522,Z4570,Z522,Z522⟩,⟨(R u93 Z1490 93),Z5621,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2382,Z6869,Z2382,Z2382⟩,Z3375⟩,⟨⟨(R u20 Z896 20),Z4975,(R u20 Z896 20),(R u20 Z896 20)⟩,⟨Z1712,Z5807,Z1712,Z1712⟩,⟨(R u113 Z2615 113),(R Z7320 u88 88),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4075,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1148,Z5142,Z1148,Z1148⟩,⟨(R Z1972 u104 104),Z6434,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2862,Z7553,Z2862,Z2862⟩⟩,⟨⟨(R u103 (R u72 Z333 72) 103),Z4355,(R u103 (R u72 Z333 72) 103),(R u103 (R u72 Z333 72) 103)⟩,⟨(R Z1356 u92 92),Z5510,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u124 (R u108 Z2274 108) 124),Z6769,(R u124 (R u108 Z2274 108) 124),(R u124 (R u108 Z2274 108) 124)⟩,⟨(R u62 (R Z3182 u61 61) 62),(R (R Z7697 u92 92) u104 104),(R u62 (R Z3182 u61 61) 62),(R u62 (R Z3182 u61 61) 62)⟩⟩,⟨⟨Z565,Z4656,Z565,Z565⟩,⟨(R u62 (R u29 Z1507 29) 62),Z5671,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u108 Z2473 108),Z7054,(R u108 Z2473 108),(R u108 Z2473 108)⟩,Z3467⟩,⟨⟨Z962,Z5002,Z962,Z962⟩,⟨(R Z1788 u39 39),(R Z5982 u88 88),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2713 113),(R Z7347 u92 92),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3718⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4103,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1196 u88 88),Z5178,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2044,(R Z6490 u88 88),Z2044,Z2044⟩,⟨Z2942,(R (R Z7580 u92 92) u104 104),Z2942,Z2942⟩⟩,⟨⟨(R u65 Z447 65),Z4452,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1386,Z5541,Z1386,Z1386⟩,⟨(R u109 Z2313 109),Z6813,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u62 Z3268 62),Z7740,(R u62 Z3268 62),(R u62 Z3268 62)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4718,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 (R u15 Z1565 15) 29),Z5713,(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨(R u113 Z2517 113),(R Z7207 u104 104),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3572⟩,⟨⟨(R u20 Z998 20),Z5025,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1831,Z6052,Z1831,Z1831⟩,⟨Z2772,Z7368,Z2772,Z2772⟩,Z3773⟩⟩,⟨⟨⟨(R Z191 u84 84),Z4147,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u29 Z1255 29),Z5434,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2136,Z6550,Z2136,Z2136⟩,⟨(R Z3021 u60 60),(R (R Z7639 u88 88) u92 92),(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨Z496,Z4531,Z496,Z496⟩,⟨Z1425,Z5589,Z1425,Z1425⟩,⟨(R u45 Z2330 45),(R Z6838 u92 92),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3310,(R Z7804 u104 104),Z3310,Z3310⟩⟩,⟨⟨(R u16 (R u15 Z781 15) 16),Z4955,(R u16 (R u15 Z781 15) 16),(R u16 (R u15 Z781 15) 16)⟩,⟨(R u16 Z1626 16),Z5749,(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R u113 Z2556 113),Z7251,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3619⟩,⟨⟨(R u29 Z1057 29),Z5093,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1871,Z6182,Z1871,Z1871⟩,⟨(R Z2810 u39 39),(R Z7493 u104 104),(R Z2810 u39 39),(R Z2810 u39 39)⟩,Z3848⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3866,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u93 Z1083 93),Z5101,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u109 Z1905 109),Z6214,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u103 Z2819 103),(R Z7502 u88 88),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z247,Z4162,Z247,Z247⟩,⟨Z1278,Z5443,Z1278,Z1278⟩,⟨Z2161,Z6584,Z2161,Z2161⟩,⟨(R u124 Z3030 124),(R (R Z7644 u88 88) u104 104),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z501,Z4536,Z501,Z501⟩,⟨(R u29 Z1470 29),Z5601,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2336 45),Z6845,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3321,Z7833,Z3321,Z3321⟩⟩,⟨⟨(R u16 Z796 16),Z4961,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R (R Z1656 u80 80) u88 88),Z5770,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u49 Z2586 49),Z7278,(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3889,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1127,Z5126,Z1127,Z1127⟩,⟨Z1946,(R Z6406 u92 92),Z1946,Z1946⟩,⟨Z2845,Z7522,Z2845,Z2845⟩⟩,⟨⟨Z290,Z4326,Z290,Z290⟩,⟨Z1323,Z5477,Z1323,Z1323⟩,⟨(R u108 Z2219 108),Z6743,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u124 (R u108 Z3090 108) 124),(R Z7678 u88 88),(R u124 (R u108 Z3090 108) 124),(R u124 (R u108 Z3090 108) 124)⟩⟩,⟨⟨Z541,Z4595,Z541,Z541⟩,⟨(R u93 Z1495 93),Z5649,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 (R u15 Z2395 15) 45),Z6877,(R u45 (R u15 Z2395 15) 45),(R u45 (R u15 Z2395 15) 45)⟩,Z3413⟩,⟨⟨Z927,Z4984,Z927,Z927⟩,⟨Z1735,Z5846,Z1735,Z1735⟩,⟨(R u20 Z2647 20),(R (R Z7332 u88 88) u92 92),(R u20 Z2647 20),(R u20 Z2647 20)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4080,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1160,Z5152,Z1160,Z1160⟩,⟨(R u103 Z2016 103),(R Z6458 u88 88),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2868,Z7559,Z2868,Z2868⟩⟩,⟨⟨(R (R (R u72 Z400 72) u80 80) u88 88),Z4404,(R (R (R u72 Z400 72) u80 80) u88 88),(R (R (R u72 Z400 72) u80 80) u88 88)⟩,⟨Z1364,Z5517,Z1364,Z1364⟩,⟨(R u124 (R u108 Z2282 108) 124),Z6793,(R u124 (R u108 Z2282 108) 124),(R u124 (R u108 Z2282 108) 124)⟩,⟨(R Z3234 u61 61),(R (R Z7711 u92 92) u104 104),(R Z3234 u61 61),(R Z3234 u61 61)⟩⟩,⟨⟨(R u16 Z571 16),Z4679,(R u16 Z571 16),(R u16 Z571 16)⟩,⟨(R u93 Z1528 93),Z5689,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2506 113),Z7086,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3528⟩,⟨⟨(R Z985 u84 84),Z5008,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u103 Z1808 103),Z5992,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2737,(R Z7354 u104 104),Z2737,Z2737⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4118,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u20 Z1202 20),Z5189,(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨(R (R Z2054 u8 8) u39 39),(R (R Z6502 u92 92) u104 104),(R (R Z2054 u8 8) u39 39),(R (R Z2054 u8 8) u39 39)⟩,⟨(R Z2970 u60 60),Z7592,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z472,Z4496,Z472,Z472⟩,⟨(R Z1409 u92 92),Z5552,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u109 Z2318 109),(R Z6820 u88 88),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u62 Z3280 62),(R Z7747 u104 104),(R u62 Z3280 62),(R u62 Z3280 62)⟩⟩,⟨⟨(R Z696 u13 13),Z4909,(R Z696 u13 13),(R Z696 u13 13)⟩,⟨(R u93 Z1580 93),Z5721,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2525 49),(R Z7229 u88 88),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3582⟩,⟨⟨(R u20 Z1003 20),Z5042,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨(R Z1844 u44 44),Z6066,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R Z2782 u126 126),Z7383,(R Z2782 u126 126),(R Z2782 u126 126)⟩,Z3811⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3875,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1101,Z5105,Z1101,Z1101⟩,⟨Z1924,Z6272,Z1924,Z1924⟩,⟨(R u103 Z2823 103),(R Z7507 u88 88),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R Z269 u8 8),Z4168,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R u93 Z1292 93),Z5455,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u108 Z2176 108),(R Z6608 u104 104),(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u124 Z3035 124),(R (R Z7652 u88 88) u104 104),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z506,Z4550,Z506,Z506⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z5607,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R u109 Z2356 109),Z6851,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3328⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4967,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5782,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2602 113),(R Z7308 u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3645⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4062,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1140,Z5132,Z1140,Z1140⟩,⟨Z1950,Z6416,Z1950,Z1950⟩,⟨Z2849,(R Z7531 u104 104),Z2849,Z2849⟩⟩,⟨⟨Z300,Z4334,Z300,Z300⟩,⟨Z1330,Z5493,Z1330,Z1330⟩,⟨Z2235,(R Z6753 u92 92),Z2235,Z2235⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7687 u88 88),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z554,Z4603,Z554,Z554⟩,⟨(R u93 Z1499 93),Z5657,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z6947 u88 88),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3455⟩,⟨⟨(R Z932 u84 84),Z4990,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1756,Z5859,Z1756,Z1756⟩,⟨(R u124 Z2665 124),(R Z7338 u88 88),(R u124 Z2665 124),(R u124 Z2665 124)⟩,Z3691⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4088,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1170,Z5159,Z1170,Z1170⟩,⟨(R (R u103 Z2025 103) u104 104),(R Z6470 u88 88),(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨(R (R Z2889 u88 88) u104 104),(R Z7572 u88 88),(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨(R (R (R (R u72 Z404 72) u80 80) u88 88) u104 104),Z4427,(R (R (R (R u72 Z404 72) u80 80) u88 88) u104 104),(R (R (R (R u72 Z404 72) u80 80) u88 88) u104 104)⟩,⟨Z1375,Z5523,Z1375,Z1375⟩,⟨(R u124 (R u108 Z2287 108) 124),Z6801,(R u124 (R u108 Z2287 108) 124),(R u124 (R u108 Z2287 108) 124)⟩,⟨Z3259,(R Z7723 u92 92),Z3259,Z3259⟩⟩,⟨⟨Z579,Z4694,Z579,Z579⟩,⟨(R u93 Z1534 93),Z5698,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2510 113),(R Z7129 u104 104),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3536⟩,⟨⟨(R u20 Z991 20),Z5015,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1819,Z6008,Z1819,Z1819⟩,⟨Z2750,Z7359,Z2750,Z2750⟩,Z3756⟩⟩,⟨⟨⟨(R u72 Z172 72),Z4135,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨(R u20 Z1208 20),Z5422,(R u20 Z1208 20),(R u20 Z1208 20)⟩,⟨(R u109 Z2110 109),(R Z6532 u92 92),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u124 Z2988 124),Z7622,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z479,Z4517,Z479,Z479⟩,⟨Z1414,Z5558,Z1414,Z1414⟩,⟨(R u109 Z2322 109),(R Z6826 u88 88),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u124 Z3297 124),Z7762,(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩,⟨⟨(R Z720 u80 80),Z4914,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1592 93),Z5734,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2549 113),(R Z7239 u92 92),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3593⟩,⟨⟨(R u20 Z1007 20),Z5050,(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨(R u108 Z1853 108),Z6080,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R Z2786 u126 126),Z7388,(R Z2786 u126 126),(R Z2786 u126 126)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3879,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1111,Z5110,Z1111,Z1111⟩,⟨Z1930,Z6362,Z1930,Z1930⟩,⟨Z2831,(R Z7511 u88 88),Z2831,Z2831⟩⟩,⟨⟨Z281,Z4173,Z281,Z281⟩,⟨Z1307,Z5460,Z1307,Z1307⟩,⟨Z2187,Z6656,Z2187,Z2187⟩,⟨Z3051,(R (R Z7662 u88 88) u104 104),Z3051,Z3051⟩⟩,⟨⟨Z512,Z4562,Z512,Z512⟩,⟨(R u93 Z1487 93),Z5616,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2362 109),(R Z6858 u104 104),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3339⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4972,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5801,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2612 113),(R Z7312 u104 104),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3653⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4071,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1144 u88 88),Z5138,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1969,Z6428,Z1969,Z1969⟩,⟨Z2856,(R Z7544 u104 104),Z2856,Z2856⟩⟩,⟨⟨(R u72 Z329 72),Z4350,(R u72 Z329 72),(R u72 Z329 72)⟩,⟨Z1350,Z5502,Z1350,Z1350⟩,⟨(R u124 (R u108 Z2271 108) 124),Z6759,(R u124 (R u108 Z2271 108) 124),(R u124 (R u108 Z2271 108) 124)⟩,⟨(R u62 (R Z3179 u61 61) 62),(R Z7692 u92 92),(R u62 (R Z3179 u61 61) 62),(R u62 (R Z3179 u61 61) 62)⟩⟩,⟨⟨(R Z561 u79 79),Z4619,(R Z561 u79 79),(R Z561 u79 79)⟩,⟨(R u62 (R u29 Z1504 29) 62),Z5666,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u16 Z2455 16),(R Z6993 u104 104),(R u16 Z2455 16),(R u16 Z2455 16)⟩,Z3462⟩,⟨⟨(R u20 Z941 20),Z4997,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨Z1762,Z5974,Z1762,Z1762⟩,⟨(R u49 Z2693 49),(R Z7343 u92 92),(R u49 Z2693 49),(R u49 Z2693 49)⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4099,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1187,Z5173,Z1187,Z1187⟩,⟨(R u103 Z2029 103),(R Z6478 u88 88),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u49 Z2895 49),(R Z7576 u88 88),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u65 Z434 65),Z4442,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1383,Z5536,Z1383,Z1383⟩,⟨(R u45 Z2303 45),Z6808,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3264,Z7735,Z3264,Z3264⟩⟩,⟨⟨(R u108 Z600 108),Z4706,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u29 (R u15 Z1556 15) 29),Z5710,(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,⟨(R u113 Z2514 113),(R Z7203 u88 88),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3559⟩,⟨⟨(R u20 Z995 20),Z5022,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z1825,Z6034,Z1825,Z1825⟩,⟨Z2763,Z7365,Z2763,Z2763⟩,Z3762⟩⟩,⟨⟨⟨(R u72 Z180 72),Z4143,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨Z1216,Z5427,Z1216,Z1216⟩,⟨(R u109 Z2122 109),(R Z6540 u104 104),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3016,(R (R (R Z7635 u88 88) u92 92) u104 104),Z3016,Z3016⟩⟩,⟨⟨Z489,Z4527,Z489,Z489⟩,⟨Z1419,Z5577,Z1419,Z1419⟩,⟨(R u109 Z2326 109),(R (R Z6831 u92 92) u104 104),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u124 Z3307 124),(R Z7775 u104 104),(R u124 Z3307 124),(R u124 Z3307 124)⟩⟩,⟨⟨(R u15 (R Z750 u13 13) 15),Z4920,(R u15 (R Z750 u13 13) 15),(R u15 (R Z750 u13 13) 15)⟩,⟨(R u16 Z1623 16),Z5742,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u113 Z2553 113),(R Z7245 u92 92),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3613⟩,⟨⟨(R u29 Z1044 29),Z5090,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1860,Z6148,Z1860,Z1860⟩,⟨Z2796,(R Z7490 u92 92),Z2796,Z2796⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3883,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1118,Z5117,Z1118,Z1118⟩,⟨Z1937,Z6386,Z1937,Z1937⟩,⟨Z2840,(R Z7516 u92 92),Z2840,Z2840⟩⟩,⟨⟨(R u72 Z286 72),Z4187,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1315,Z5469,Z1315,Z1315⟩,⟨(R Z2210 u44 44),Z6668,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u124 Z3083 124),(R Z7674 u88 88),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R u15 Z525 15),Z4571,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u93 Z1491 93),Z5633,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2383 45),Z6872,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3382⟩,⟨⟨Z900,Z4978,Z900,Z900⟩,⟨Z1723,Z5810,Z1723,Z1723⟩,⟨(R u113 Z2616 113),(R Z7321 u92 92),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3668⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4076,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1151,Z5143,Z1151,Z1151⟩,⟨(R Z1973 u104 104),(R (R Z6450 u88 88) u92 92),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2864,Z7554,Z2864,Z2864⟩⟩,⟨⟨(R u103 (R u72 Z336 72) 103),Z4356,(R u103 (R u72 Z336 72) 103),(R u103 (R u72 Z336 72) 103)⟩,⟨(R Z1357 u92 92),Z5511,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u124 (R u108 Z2276 108) 124),Z6770,(R u124 (R u108 Z2276 108) 124),(R u124 (R u108 Z2276 108) 124)⟩,⟨(R u62 (R Z3183 u61 61) 62),(R Z7699 u92 92),(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩,⟨⟨(R u16 Z566 16),Z4659,(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R u29 Z1508 29),Z5675,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R (R Z2485 u80 80) u104 104),Z7082,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,Z3470⟩,⟨⟨Z979,Z5003,Z979,Z979⟩,⟨Z1789,(R Z5984 u88 88),Z1789,Z1789⟩,⟨(R u113 Z2714 113),(R Z7348 u92 92),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4104,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1197 u88 88),Z5179,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2047,(R Z6492 u88 88),Z2047,Z2047⟩,⟨Z2946,(R Z7582 u92 92),Z2946,Z2946⟩⟩,⟨⟨Z455,Z4470,Z455,Z455⟩,⟨Z1400,Z5542,Z1400,Z1400⟩,⟨(R u109 Z2314 109),Z6816,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3272,(R Z7742 u104 104),Z3272,Z3272⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4720,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1566 29),Z5716,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2518 113),Z7209,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3574⟩,⟨⟨(R u20 Z999 20),Z5028,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1834,(R Z6054 u88 88),Z1834,Z1834⟩,⟨Z2773,Z7369,Z2773,Z2773⟩,Z3774⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4148,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u29 Z1260 29),Z5436,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2156,Z6552,Z2156,Z2156⟩,⟨(R Z3023 u60 60),(R (R Z7640 u88 88) u92 92),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z497,Z4532,Z497,Z497⟩,⟨(R u20 Z1427 20),Z5593,(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨(R u45 Z2331 45),Z6839,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z3314 u126 126),(R Z7806 u104 104),(R Z3314 u126 126),(R Z3314 u126 126)⟩⟩,⟨⟨(R u16 (R u15 Z783 15) 16),Z4956,(R u16 (R u15 Z783 15) 16),(R u16 (R u15 Z783 15) 16)⟩,⟨Z1628,Z5756,Z1628,Z1628⟩,⟨(R u113 Z2557 113),(R Z7257 u104 104),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3620⟩,⟨⟨(R u93 Z1070 93),Z5095,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u45 Z1879 45),(R Z6186 u88 88),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2815,Z7495,Z2815,Z2815⟩,Z3850⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3868,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1091,Z5102,Z1091,Z1091⟩,⟨(R u109 Z1906 109),Z6218,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2820,(R Z7503 u88 88),Z2820,Z2820⟩⟩,⟨⟨Z255,Z4163,Z255,Z255⟩,⟨(R u93 Z1281 93),Z5449,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z2162 u44 44),Z6588,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u124 Z3031 124),(R Z7646 u88 88),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z502,Z4538,Z502,Z502⟩,⟨(R u29 Z1473 29),Z5602,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u62 (R u45 Z2337 45) 62),Z6847,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨Z3323,Z7835,Z3323,Z3323⟩⟩,⟨⟨(R u16 (R Z803 u8 8) 16),Z4962,(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,⟨(R (R (R Z1657 u80 80) u88 88) u92 92),Z5773,(R (R (R Z1657 u80 80) u88 88) u92 92),(R (R (R Z1657 u80 80) u88 88) u92 92)⟩,⟨(R u49 Z2587 49),Z7283,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4050,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1128,Z5127,Z1128,Z1128⟩,⟨Z1947,(R Z6408 u92 92),Z1947,Z1947⟩,⟨Z2846,(R Z7523 u104 104),Z2846,Z2846⟩⟩,⟨⟨Z291,Z4327,Z291,Z291⟩,⟨Z1327,Z5480,Z1327,Z1327⟩,⟨(R u108 Z2220 108),Z6750,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨(R u124 (R u108 Z3092 108) 124),(R Z7680 u88 88),(R u124 (R u108 Z3092 108) 124),(R u124 (R u108 Z3092 108) 124)⟩⟩,⟨⟨Z542,Z4599,Z542,Z542⟩,⟨(R u93 Z1496 93),Z5653,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 (R u15 Z2398 15) 45),Z6922,(R u45 (R u15 Z2398 15) 45),(R u45 (R u15 Z2398 15) 45)⟩,Z3427⟩,⟨⟨Z929,Z4985,Z929,Z929⟩,⟨Z1736,Z5849,Z1736,Z1736⟩,⟨(R Z2649 u60 60),(R Z7334 u88 88),(R Z2649 u60 60),(R Z2649 u60 60)⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4082,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1164,Z5153,Z1164,Z1164⟩,⟨(R u103 Z2021 103),(R Z6460 u88 88),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2871,(R (R Z7567 u88 88) u92 92),Z2871,Z2871⟩⟩,⟨⟨(R (R (R u72 Z401 72) u80 80) u104 104),Z4422,(R (R (R u72 Z401 72) u80 80) u104 104),(R (R (R u72 Z401 72) u80 80) u104 104)⟩,⟨Z1368,Z5520,Z1368,Z1368⟩,⟨(R u108 Z2283 108),(R Z6794 u88 88),(R u108 Z2283 108),(R u108 Z2283 108)⟩,⟨(R Z3235 u61 61),(R Z7718 u92 92),(R Z3235 u61 61),(R Z3235 u61 61)⟩⟩,⟨⟨Z573,Z4680,Z573,Z573⟩,⟨(R u93 Z1529 93),Z5692,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2507 113),(R Z7087 u104 104),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3530⟩,⟨⟨(R Z986 u84 84),Z5011,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u103 Z1809 103),Z5996,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u62 Z2743 62),Z7356,(R u62 Z2743 62),(R u62 Z2743 62)⟩,Z3737⟩⟩,⟨⟨⟨Z141,Z4119,Z141,Z141⟩,⟨Z1203,Z5419,Z1203,Z1203⟩,⟨(R (R Z2055 u8 8) u39 39),(R (R Z6504 u92 92) u104 104),(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,⟨(R u124 Z2975 124),Z7594,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z475,Z4511,Z475,Z475⟩,⟨(R Z1410 u92 92),Z5553,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u109 Z2319 109),(R (R Z6821 u88 88) u104 104),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3289 u60 60),Z7754,(R Z3289 u60 60),(R Z3289 u60 60)⟩⟩,⟨⟨Z715,Z4910,Z715,Z715⟩,⟨(R u93 Z1581 93),Z5724,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2528 49),(R (R Z7230 u88 88) u104 104),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3585⟩,⟨⟨(R u20 Z1004 20),Z5043,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨(R u108 Z1846 108),Z6068,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2783,Z7384,Z2783,Z2783⟩,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3876,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1105,Z5106,Z1105,Z1105⟩,⟨Z1925,Z6350,Z1925,Z1925⟩,⟨(R u103 Z2827 103),(R Z7508 u88 88),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u72 Z275 72),Z4170,(R u72 Z275 72),(R u72 Z275 72)⟩,⟨(R u93 Z1293 93),Z5457,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u108 Z2177 108),(R Z6610 u104 104),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3038,(R Z7654 u88 88),Z3038,Z3038⟩⟩,⟨⟨Z507,Z4551,Z507,Z507⟩,⟨(R u93 Z1484 93),Z5611,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2357 109),Z6853,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3333⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4968,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5785,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2603 113),(R Z7309 u92 92),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3647⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4063,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1141,Z5133,Z1141,Z1141⟩,⟨Z1957,(R Z6418 u104 104),Z1957,Z1957⟩,⟨Z2850,Z7533,Z2850,Z2850⟩⟩,⟨⟨(R u15 Z314 15),Z4335,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1332,Z5494,Z1332,Z1332⟩,⟨Z2241,Z6754,Z2241,Z2241⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7688 u92 92),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z558,Z4604,Z558,Z558⟩,⟨Z1500,Z5658,Z1500,Z1500⟩,⟨(R u109 Z2420 109),Z6961,(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3456⟩,⟨⟨(R Z933 u84 84),Z4991,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1759,Z5865,Z1759,Z1759⟩,⟨(R u124 Z2671 124),(R Z7339 u88 88),(R u124 Z2671 124),(R u124 Z2671 124)⟩,Z3707⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4094,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1171,Z5160,Z1171,Z1171⟩,⟨(R (R u103 Z2026 103) u104 104),(R Z6472 u88 88),(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨(R (R Z2890 u88 88) u104 104),(R Z7573 u88 88),(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨(R (R (R (R u72 Z405 72) u80 80) u88 88) u104 104),Z4428,(R (R (R (R u72 Z405 72) u80 80) u88 88) u104 104),(R (R (R (R u72 Z405 72) u80 80) u88 88) u104 104)⟩,⟨Z1380,Z5527,Z1380,Z1380⟩,⟨(R u124 (R u108 Z2288 108) 124),Z6805,(R u124 (R u108 Z2288 108) 124),(R u124 (R u108 Z2288 108) 124)⟩,⟨Z3260,(R Z7725 u92 92),Z3260,Z3260⟩⟩,⟨⟨(R u16 Z582 16),Z4695,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1553,Z5701,Z1553,Z1553⟩,⟨(R u113 Z2511 113),Z7174,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3538⟩,⟨⟨(R u20 Z992 20),Z5016,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1821,Z6010,Z1821,Z1821⟩,⟨(R u62 Z2752 62),Z7360,(R u62 Z2752 62),(R u62 Z2752 62)⟩,Z3758⟩⟩,⟨⟨⟨(R u72 Z174 72),Z4136,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z1210,Z5424,Z1210,Z1210⟩,⟨(R u109 Z2115 109),Z6534,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R Z2997 u126 126),Z7625,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z480,Z4519,Z480,Z480⟩,⟨(R u20 Z1415 20),Z5567,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R u109 Z2323 109),(R Z6828 u88 88),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3298,(R Z7770 u104 104),Z3298,Z3298⟩⟩,⟨⟨(R Z721 u80 80),Z4915,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1594 93),Z5737,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2550 113),(R (R Z7240 u92 92) u104 104),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3594⟩,⟨⟨(R u20 Z1008 20),Z5053,(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨Z1854,Z6082,Z1854,Z1854⟩,⟨Z2787,Z7391,Z2787,Z2787⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3880,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1114,Z5111,Z1114,Z1114⟩,⟨Z1931,Z6378,Z1931,Z1931⟩,⟨(R u103 Z2832 103),(R Z7512 u92 92),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z282,Z4175,Z282,Z282⟩,⟨Z1309,Z5463,Z1309,Z1309⟩,⟨Z2189,Z6658,Z2189,Z2189⟩,⟨(R u124 Z3079 124),(R (R Z7663 u88 88) u104 104),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨(R u15 Z518 15),Z4567,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u93 Z1488 93),Z5618,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2364 109),(R Z6860 u104 104),(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3351⟩,⟨⟨Z883,Z4973,Z883,Z883⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5803,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2613 113),Z7314,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3654⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4072,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1145 u88 88),Z5139,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1970,Z6430,Z1970,Z1970⟩,⟨Z2859,(R Z7545 u104 104),Z2859,Z2859⟩⟩,⟨⟨(R u103 (R u72 Z330 72) 103),Z4351,(R u103 (R u72 Z330 72) 103),(R u103 (R u72 Z330 72) 103)⟩,⟨(R Z1354 u92 92),Z5505,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u108 Z2272 108),Z6761,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u62 (R Z3180 u61 61) 62),(R Z7694 u92 92),(R u62 (R Z3180 u61 61) 62),(R u62 (R Z3180 u61 61) 62)⟩⟩,⟨⟨(R Z563 u79 79),Z4651,(R Z563 u79 79),(R Z563 u79 79)⟩,⟨(R u29 Z1505 29),Z5667,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R Z2456 u44 44),(R Z7011 u104 104),(R Z2456 u44 44),(R Z2456 u44 44)⟩,Z3464⟩,⟨⟨Z953,Z4998,Z953,Z953⟩,⟨Z1763,Z5978,Z1763,Z1763⟩,⟨(R Z2705 u61 61),(R Z7344 u92 92),(R Z2705 u61 61),(R Z2705 u61 61)⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4100,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1193,Z5174,Z1193,Z1193⟩,⟨Z2041,(R Z6482 u88 88),Z2041,Z2041⟩,⟨(R u113 Z2933 113),(R Z7577 u88 88),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4447,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1384,Z5537,Z1384,Z1384⟩,⟨(R u45 Z2306 45),(R Z6810 u104 104),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u62 Z3266 62),Z7736,(R u62 Z3266 62),(R u62 Z3266 62)⟩⟩,⟨⟨(R u108 Z606 108),Z4707,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u29 Z1557 29),Z5711,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2515 113),Z7205,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3566⟩,⟨⟨(R u20 Z996 20),Z5023,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1828,Z6046,Z1828,Z1828⟩,⟨Z2764,Z7366,Z2764,Z2764⟩,Z3763⟩⟩,⟨⟨⟨Z182,Z4144,Z182,Z182⟩,⟨(R u20 Z1219 20),Z5430,(R u20 Z1219 20),(R u20 Z1219 20)⟩,⟨(R u109 Z2128 109),Z6546,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z3018,(R (R Z7637 u88 88) u92 92),Z3018,Z3018⟩⟩,⟨⟨Z491,Z4528,Z491,Z491⟩,⟨(R u20 Z1421 20),Z5580,(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨(R u109 Z2328 109),(R Z6833 u92 92),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u124 Z3308 124),Z7782,(R u124 Z3308 124),(R u124 Z3308 124)⟩⟩,⟨⟨(R u16 (R u15 Z778 15) 16),Z4952,(R u16 (R u15 Z778 15) 16),(R u16 (R u15 Z778 15) 16)⟩,⟨Z1624,Z5743,Z1624,Z1624⟩,⟨(R u113 Z2554 113),Z7248,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3614⟩,⟨⟨(R u29 Z1050 29),Z5091,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R u108 Z1864 108),Z6150,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨Z2802,Z7491,Z2802,Z2802⟩,Z3842⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3884,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1119,Z5118,Z1119,Z1119⟩,⟨Z1940,Z6400,Z1940,Z1940⟩,⟨Z2841,(R Z7517 u92 92),Z2841,Z2841⟩⟩,⟨⟨(R u72 Z287 72),Z4188,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨Z1316,Z5472,Z1316,Z1316⟩,⟨(R Z2211 u44 44),Z6682,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u124 (R u108 Z3084 108) 124),(R Z7675 u88 88),(R u124 (R u108 Z3084 108) 124),(R u124 (R u108 Z3084 108) 124)⟩⟩,⟨⟨(R u15 Z530 15),Z4572,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R u93 Z1492 93),Z5638,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2385 45),Z6873,(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3385⟩,⟨⟨Z901,Z4980,Z901,Z901⟩,⟨Z1726,Z5813,Z1726,Z1726⟩,⟨(R u113 Z2617 113),Z7322,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3671⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4077,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1154,Z5144,Z1154,Z1154⟩,⟨(R Z1974 u104 104),(R (R Z6452 u88 88) u92 92),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2865,Z7555,Z2865,Z2865⟩⟩,⟨⟨(R u103 Z342 103),Z4367,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1358,Z5512,Z1358,Z1358⟩,⟨(R u124 (R u108 Z2278 108) 124),(R Z6771 u104 104),(R u124 (R u108 Z2278 108) 124),(R u124 (R u108 Z2278 108) 124)⟩,⟨Z3211,(R (R Z7706 u92 92) u104 104),Z3211,Z3211⟩⟩,⟨⟨Z567,Z4671,Z567,Z567⟩,⟨(R u62 (R u29 Z1509 29) 62),Z5676,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u49 Z2490 49),(R Z7083 u88 88),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3496⟩,⟨⟨Z980,Z5005,Z980,Z980⟩,⟨(R Z1791 u39 39),(R Z5986 u92 92),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2720 113),(R Z7349 u92 92),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4106,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1198 u88 88),Z5182,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R Z2051 u39 39),(R Z6494 u92 92),(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨(R u62 Z2952 62),(R Z7583 u92 92),(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨Z459,Z4479,Z459,Z459⟩,⟨Z1406,Z5544,Z1406,Z1406⟩,⟨(R u109 Z2315 109),Z6817,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3273,(R Z7743 u104 104),Z3273,Z3273⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4906,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 (R u15 Z1567 15) 29),Z5718,(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨(R u113 Z2519 113),Z7212,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3575⟩,⟨⟨(R u20 Z1000 20),Z5037,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1837,(R Z6056 u88 88),Z1837,Z1837⟩,⟨Z2776,(R Z7371 u104 104),Z2776,Z2776⟩,Z3793⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4151,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u29 Z1261 29),Z5438,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R Z2157 u44 44),Z6554,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u124 Z3026 124),(R (R Z7641 u88 88) u92 92),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z498,Z4533,Z498,Z498⟩,⟨(R u20 Z1430 20),Z5594,(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨(R u62 (R u45 Z2332 45) 62),(R Z6840 u104 104),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3318,(R Z7807 u104 104),Z3318,Z3318⟩⟩,⟨⟨(R u16 (R u15 Z784 15) 16),Z4957,(R u16 (R u15 Z784 15) 16),(R u16 (R u15 Z784 15) 16)⟩,⟨(R (R (R Z1653 u80 80) u88 88) u92 92),Z5757,(R (R (R Z1653 u80 80) u88 88) u92 92),(R (R (R Z1653 u80 80) u88 88) u92 92)⟩,⟨(R u113 Z2558 113),Z7259,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3632⟩,⟨⟨(R u93 Z1076 93),Z5096,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u45 Z1880 45),Z6196,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u103 Z2816 103),Z7496,(R u103 Z2816 103),(R u103 Z2816 103)⟩,Z3853⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3873,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1095,Z5103,Z1095,Z1095⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z6246 u88 88),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u103 Z2821 103),(R (R Z7504 u88 88) u104 104),(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨Z264,Z4164,Z264,Z264⟩,⟨(R u93 Z1286 93),Z5450,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u108 Z2164 108),Z6596,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u124 Z3032 124),(R Z7647 u88 88),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z503,Z4539,Z503,Z503⟩,⟨(R u29 Z1474 29),Z5603,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2338 45),(R Z6848 u104 104),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3325,Z7836,Z3325,Z3325⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4965,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R (R Z1658 u80 80) u88 88) u92 92),Z5774,(R (R (R Z1658 u80 80) u88 88) u92 92),(R (R (R Z1658 u80 80) u88 88) u92 92)⟩,⟨(R u49 Z2589 49),Z7284,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4051,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1131,Z5128,Z1131,Z1131⟩,⟨Z1948,Z6410,Z1948,Z1948⟩,⟨Z2847,Z7525,Z2847,Z2847⟩⟩,⟨⟨Z293,Z4328,Z293,Z293⟩,⟨Z1328,Z5489,Z1328,Z1328⟩,⟨(R u108 Z2223 108),Z6751,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u124 (R u108 Z3095 108) 124),(R Z7681 u88 88),(R u124 (R u108 Z3095 108) 124),(R u124 (R u108 Z3095 108) 124)⟩⟩,⟨⟨Z546,Z4600,Z546,Z546⟩,⟨(R u93 Z1497 93),Z5654,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6923,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3451⟩,⟨⟨(R Z930 u84 84),Z4986,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1749,Z5853,Z1749,Z1749⟩,⟨(R u124 Z2659 124),(R (R Z7335 u88 88) u104 104),(R u124 Z2659 124),(R u124 Z2659 124)⟩,Z3689⟩⟩,⟨⟨⟨Z88,Z4086,Z88,Z88⟩,⟨Z1167,Z5156,Z1167,Z1167⟩,⟨(R u103 Z2022 103),(R (R Z6462 u88 88) u104 104),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2877,(R Z7568 u88 88),Z2877,Z2877⟩⟩,⟨⟨(R (R (R u72 Z402 72) u88 88) u104 104),Z4423,(R (R (R u72 Z402 72) u88 88) u104 104),(R (R (R u72 Z402 72) u88 88) u104 104)⟩,⟨Z1369,Z5521,Z1369,Z1369⟩,⟨(R u124 (R u108 Z2284 108) 124),(R Z6795 u92 92),(R u124 (R u108 Z2284 108) 124),(R u124 (R u108 Z2284 108) 124)⟩,⟨(R Z3237 u61 61),(R Z7719 u92 92),(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨(R u16 Z576 16),Z4691,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u93 Z1531 93),Z5693,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2508 113),Z7089,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3531⟩,⟨⟨Z988,Z5012,Z988,Z988⟩,⟨Z1815,(R Z6000 u104 104),Z1815,Z1815⟩,⟨(R u62 Z2748 62),Z7357,(R u62 Z2748 62),(R u62 Z2748 62)⟩,Z3738⟩⟩,⟨⟨⟨(R u20 Z161 20),Z4131,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨Z1205,Z5420,Z1205,Z1205⟩,⟨(R Z2056 u8 8),(R Z6512 u92 92),(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨(R u124 Z2976 124),Z7618,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z477,Z4514,Z477,Z477⟩,⟨(R Z1411 u92 92),Z5554,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u109 Z2320 109),(R Z6823 u88 88),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u124 Z3295 124),Z7758,(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩,⟨⟨(R Z718 u80 80),Z4911,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1583 93),Z5732,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2529 49),(R Z7233 u88 88),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3589⟩,⟨⟨(R u20 Z1005 20),Z5046,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1848,(R Z6070 u104 104),Z1848,Z1848⟩,⟨(R Z2784 u126 126),Z7386,(R Z2784 u126 126),(R Z2784 u126 126)⟩,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3877,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1107,Z5108,Z1107,Z1107⟩,⟨Z1927,(R Z6354 u88 88),Z1927,Z1927⟩,⟨(R u103 Z2829 103),(R Z7509 u88 88),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u72 Z276 72),Z4171,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R u93 Z1299 93),Z5458,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2180,(R Z6612 u104 104),Z2180,Z2180⟩,⟨Z3043,(R Z7659 u88 88),Z3043,Z3043⟩⟩,⟨⟨Z509,Z4552,Z509,Z509⟩,⟨(R u93 Z1485 93),Z5612,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2359 109),Z6855,(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3335⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4969,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5797,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2604 113),Z7310,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4064,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1142 u88 88),Z5134,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1967,(R Z6420 u104 104),Z1967,Z1967⟩,⟨Z2852,(R Z7540 u104 104),Z2852,Z2852⟩⟩,⟨⟨(R u15 Z317 15),Z4336,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1333,Z5495,Z1333,Z1333⟩,⟨(R u108 Z2269 108),Z6755,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7689 u92 92) u104 104),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z559 u79 79),Z4607,(R Z559 u79 79),(R Z559 u79 79)⟩,⟨(R u29 Z1501 29),Z5659,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R (R Z6971 u88 88) u92 92),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,Z3458⟩,⟨⟨Z934,Z4992,Z934,Z934⟩,⟨Z1760,Z5954,Z1760,Z1760⟩,⟨(R Z2677 u84 84),(R Z7341 u88 88),(R Z2677 u84 84),(R Z2677 u84 84)⟩,Z3708⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4095,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1172,Z5161,Z1172,Z1172⟩,⟨(R (R u103 Z2027 103) u104 104),(R Z6474 u88 88),(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨(R (R Z2891 u88 88) u104 104),(R Z7574 u88 88),(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨Z406,Z4430,Z406,Z406⟩,⟨Z1381,Z5532,Z1381,Z1381⟩,⟨(R u108 Z2290 108),(R Z6806 u88 88),(R u108 Z2290 108),(R u108 Z2290 108)⟩,⟨Z3261,(R Z7726 u92 92),Z3261,Z3261⟩⟩,⟨⟨Z593,Z4696,Z593,Z593⟩,⟨(R u29 Z1554 29),Z5704,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2512 113),(R Z7180 u104 104),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3539⟩,⟨⟨(R u20 Z993 20),Z5017,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1822,Z6012,Z1822,Z1822⟩,⟨(R u62 Z2754 62),Z7361,(R u62 Z2754 62),(R u62 Z2754 62)⟩,Z3759⟩⟩,⟨⟨⟨Z176,Z4138,Z176,Z176⟩,⟨(R u20 Z1212 20),Z5425,(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨(R u109 Z2116 109),Z6536,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2999,(R (R Z7633 u88 88) u92 92),Z2999,Z2999⟩⟩,⟨⟨Z486,Z4520,Z486,Z486⟩,⟨Z1416,Z5572,Z1416,Z1416⟩,⟨(R u109 Z2324 109),(R Z6829 u92 92),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3299,(R Z7771 u104 104),Z3299,Z3299⟩⟩,⟨⟨Z722,Z4916,Z722,Z722⟩,⟨(R Z1604 u79 79),Z5738,(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨(R u113 Z2551 113),(R Z7242 u92 92),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3595⟩,⟨⟨(R u20 Z1009 20),Z5088,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨(R u108 Z1858 108),Z6086,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2791,Z7397,Z2791,Z2791⟩,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3881,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1116,Z5114,Z1116,Z1116⟩,⟨Z1934,Z6380,Z1934,Z1934⟩,⟨(R u103 Z2833 103),(R Z7513 u92 92),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u72 Z284 72),Z4176,(R u72 Z284 72),(R u72 Z284 72)⟩,⟨Z1310,Z5464,Z1310,Z1310⟩,⟨Z2205,Z6660,Z2205,Z2205⟩,⟨(R u124 Z3080 124),(R (R Z7666 u88 88) u104 104),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R u15 Z519 15),Z4569,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u93 Z1489 93),Z5620,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R Z2381 u126 126),(R Z6862 u104 104),(R Z2381 u126 126),(R Z2381 u126 126)⟩,Z3359⟩,⟨⟨(R u20 Z894 20),Z4974,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5806,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2614 113),Z7317,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3656⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4074,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1147 u88 88),Z5141,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R Z1971 u104 104),Z6432,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2860,Z7552,Z2860,Z2860⟩⟩,⟨⟨(R u72 Z332 72),Z4352,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R Z1355 u92 92),Z5509,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u108 Z2273 108),(R Z6768 u92 92),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u62 (R Z3181 u61 61) 62),(R Z7696 u92 92),(R u62 (R Z3181 u61 61) 62),(R u62 (R Z3181 u61 61) 62)⟩⟩,⟨⟨(R Z564 u79 79),Z4655,(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u29 Z1506 29),Z5668,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u108 Z2467 108),Z7039,(R u108 Z2467 108),(R u108 Z2467 108)⟩,Z3465⟩,⟨⟨Z954,Z5001,Z954,Z954⟩,⟨Z1765,Z5980,Z1765,Z1765⟩,⟨(R u113 Z2708 113),(R (R Z7345 u92 92) u104 104),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4102,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1195 u88 88),Z5177,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2042,(R Z6486 u88 88),Z2042,Z2042⟩,⟨(R u113 Z2934 113),(R Z7578 u92 92),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u65 Z441 65),Z4451,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1385,Z5538,Z1385,Z1385⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u61 61),Z6812,(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R u45 (R Z2312 u13 13) 45) u61 61)⟩,⟨(R u62 Z3267 62),Z7738,(R u62 Z3267 62),(R u62 Z3267 62)⟩⟩,⟨⟨(R (R Z612 u80 80) u92 92),Z4708,(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨(R u29 Z1564 29),Z5712,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2516 113),Z7206,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3570⟩,⟨⟨(R u20 Z997 20),Z5024,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1830,Z6050,Z1830,Z1830⟩,⟨Z2770,Z7367,Z2770,Z2770⟩,Z3769⟩⟩,⟨⟨⟨(R u72 Z185 72),Z4146,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨Z1254,Z5432,Z1254,Z1254⟩,⟨Z2133,Z6548,Z2133,Z2133⟩,⟨Z3019,(R (R Z7638 u88 88) u92 92),Z3019,Z3019⟩⟩,⟨⟨Z492,Z4530,Z492,Z492⟩,⟨(R u20 Z1424 20),Z5583,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨Z2329,(R Z6834 u92 92),Z2329,Z2329⟩,⟨(R u124 Z3309 124),(R Z7803 u104 104),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩,⟨⟨(R u16 (R u15 Z780 15) 16),Z4954,(R u16 (R u15 Z780 15) 16),(R u16 (R u15 Z780 15) 16)⟩,⟨(R u16 Z1625 16),Z5746,(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R u113 Z2555 113),(R Z7249 u104 104),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3615⟩,⟨⟨(R u29 Z1051 29),Z5092,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R Z1867 u104 104),Z6178,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2805,Z7492,Z2805,Z2805⟩,Z3843⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3885,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1120,Z5122,Z1120,Z1120⟩,⟨Z1943,(R Z6402 u88 88),Z1943,Z1943⟩,⟨Z2843,(R Z7519 u92 92),Z2843,Z2843⟩⟩,⟨⟨(R u72 Z288 72),Z4323,(R u72 Z288 72),(R u72 Z288 72)⟩,⟨Z1321,Z5474,Z1321,Z1321⟩,⟨(R Z2212 u44 44),Z6684,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u124 (R u108 Z3086 108) 124),(R Z7676 u88 88),(R u124 (R u108 Z3086 108) 124),(R u124 (R u108 Z3086 108) 124)⟩⟩,⟨⟨(R u15 Z531 15),Z4576,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u93 Z1493 93),Z5643,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 (R u15 Z2386 15) 45),Z6874,(R u45 (R u15 Z2386 15) 45),(R u45 (R u15 Z2386 15) 45)⟩,Z3390⟩,⟨⟨Z908,Z4981,Z908,Z908⟩,⟨Z1729,Z5838,Z1729,Z1729⟩,⟨Z2626,(R Z7324 u104 104),Z2626,Z2626⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4078,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1155,Z5147,Z1155,Z1155⟩,⟨Z1975,(R Z6454 u88 88),Z1975,Z1975⟩,⟨Z2866,Z7556,Z2866,Z2866⟩⟩,⟨⟨(R u103 Z345 103),Z4378,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R Z1359 u92 92),Z5515,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u124 (R u108 Z2280 108) 124),Z6773,(R u124 (R u108 Z2280 108) 124),(R u124 (R u108 Z2280 108) 124)⟩,⟨Z3216,(R (R Z7707 u92 92) u104 104),Z3216,Z3216⟩⟩,⟨⟨Z568,Z4675,Z568,Z568⟩,⟨(R u62 (R u29 Z1510 29) 62),Z5679,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u49 Z2495 49),(R Z7084 u92 92),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3506⟩,⟨⟨(R Z983 u84 84),Z5006,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u103 Z1796 103),(R Z5988 u92 92),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2731,(R Z7352 u92 92),Z2731,Z2731⟩,Z3724⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4107,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1199 u88 88),Z5183,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R (R Z2052 u8 8) u39 39),(R Z6496 u92 92),(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨(R u62 Z2963 62),(R Z7586 u92 92),(R u62 Z2963 62),(R u62 Z2963 62)⟩⟩,⟨⟨Z469,Z4487,Z469,Z469⟩,⟨(R Z1407 u92 92),Z5546,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u109 Z2316 109),(R (R Z6818 u88 88) u92 92),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u62 Z3278 62),(R Z7745 u104 104),(R u62 Z3278 62),(R u62 Z3278 62)⟩⟩,⟨⟨Z671,Z4907,Z671,Z671⟩,⟨(R u29 Z1568 29),Z5719,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2521 113),Z7224,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3577⟩,⟨⟨(R u20 Z1001 20),Z5038,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨(R Z1839 u44 44),Z6062,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨Z2779,(R Z7372 u104 104),Z2779,Z2779⟩,Z3794⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4155,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u29 Z1266 29),Z5439,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R Z2158 u44 44),(R Z6572 u104 104),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u124 Z3028 124),(R (R Z7642 u88 88) u92 92),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z499,Z4534,Z499,Z499⟩,⟨(R Z1436 u60 60),Z5598,(R Z1436 u60 60),(R Z1436 u60 60)⟩,⟨(R u45 Z2334 45),Z6842,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3319,(R Z7808 u104 104),Z3319,Z3319⟩⟩,⟨⟨(R u16 (R u15 Z787 15) 16),Z4959,(R u16 (R u15 Z787 15) 16),(R u16 (R u15 Z787 15) 16)⟩,⟨(R (R Z1654 u88 88) u92 92),Z5760,(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨Z2574,(R Z7266 u104 104),Z2574,Z2574⟩,Z3633⟩,⟨⟨(R u93 Z1077 93),Z5097,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1894 u39 39),(R Z6202 u104 104),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z2817,Z7500,Z2817,Z2817⟩,Z3854⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27800 ok27800)
