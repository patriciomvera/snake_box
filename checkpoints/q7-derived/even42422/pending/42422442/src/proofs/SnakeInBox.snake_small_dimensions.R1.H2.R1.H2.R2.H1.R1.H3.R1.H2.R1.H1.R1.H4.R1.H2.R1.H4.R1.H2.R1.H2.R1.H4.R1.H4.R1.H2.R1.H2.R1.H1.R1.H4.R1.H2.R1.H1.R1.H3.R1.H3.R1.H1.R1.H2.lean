import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s25034 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 105564794544174) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8707709976289488437388) (lf 1008916279237083180) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 130306155323533) (lf 1130538759688732742) (lf 130306155323533) (lf 130306155323533)) (node (lf 17114783959) (lf 9003056039848619868208) (lf 17114783959) (lf 17114783959))) (node (node (lf 13624254603) (lf 138553499082876) (lf 13624254603) (lf 13624254603)) (node (lf 101716973625493) (lf 1144019870683217974) (lf 101716973625493) (lf 101716973625493)) (node (lf 761939) (lf 107761266884616) (lf 761939) (lf 761939)) (node (lf 1157564759124213952) (lf 130857722298476) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 10256777044238822162438) (lf 123159530635348) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1564827) (lf 1130531058946473992) (lf 1564827) (lf 1564827)) (node (lf 7852597349) (lf 13154500676) (lf 7852597349) (lf 7852597349)) (lf 3539277)) (node (node (lf 819750800901554310) (lf 139653010391166) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 117111747322053) (lf 11007123492) (lf 117111747322053) (lf 117111747322053)) (node (lf 1067481769849749676) (lf 8707745998485074772004) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 109964250251336))) (node (node (node (lf 872488965) (lf 105565330628662) (lf 872488965) (lf 872488965)) (node (lf 131403384938639) (lf 9297969756748374245422) (lf 131403384938639) (lf 131403384938639)) (node (lf 123159329734856) (lf 2097307) (lf 123159329734856) (lf 123159329734856)) (node (lf 17248886969) (lf 135252279214136) (lf 17248886969) (lf 17248886969))) (node (node (lf 918828891447050372) (lf 15033663640) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 65424767508503) (lf 1144024269400817736) (lf 65424767508503) (lf 65424767508503)) (node (lf 2056395) (lf 9003074032256896827400) (lf 2056395) (lf 2056395)) (lf 3440927)) (node (node (lf 101715094446217) (lf 138548935098408) (lf 101715094446217) (lf 101715094446217)) (node (lf 16980123837) (lf 16845471756) (lf 16980123837) (lf 16980123837)) (node (lf 15369543845) (lf 6494001592850987663380) (lf 15369543845) (lf 15369543845)) (lf 3473755)) (node (node (lf 26940786647049) (lf 954862082686615592) (lf 26940786647049) (lf 26940786647049)) (node (lf 127008023044231) (lf 1044926383417786406) (lf 127008023044231) (lf 127008023044231)) (node (lf 139654017663150) (lf 8560081975002093977638) (lf 139654017663150) (lf 139654017663150)) (lf 98966986522676))) (node (node (node (lf 11074183301) (lf 117660629778499) (lf 11074183301) (lf 11074183301)) (node (lf 3288703017) (lf 1008923975952810030) (lf 3288703017) (lf 3288703017)) (node (lf 12544308438262509879316) (lf 1071934785767456776) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 14020088513050675216444) (lf 130855037943876) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 5570224147) (lf 900815593186852910) (lf 5570224147) (lf 5570224147)) (node (lf 9076626847213796245654) (lf 1135030264822464584) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16980353181) (lf 135249326424076) (lf 16980353181) (lf 16980353181)) (lf 3457325)) (node (node (lf 8117414155484147122316) (lf 963865988238589998) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 17114341567) (lf 138001998004294) (lf 17114341567) (lf 17114341567)) (node (lf 16040911015) (lf 91269531746326) (lf 16040911015) (lf 16040911015)) (lf 3482023)) (node (node (lf 11611234443) (lf 1144024264971190312) (lf 11611234443) (lf 11611234443)) (node (lf 114912455614601) (lf 16845766704) (lf 114912455614601) (lf 114912455614601)) (node (lf 16443662515) (lf 127554489745446) (lf 16443662515) (lf 16443662515)) (lf 138549405122684))) (node (node (node (lf 11208417415) (lf 123158993141827) (lf 11208417415) (lf 11208417415)) (node (lf 1482805) (lf 1135012671294242868) (lf 1482805) (lf 1482805)) (node (lf 65426780905495) (lf 8707610875103090622472) (lf 65426780905495) (lf 65426780905495)) (node (lf 140204310388927) (lf 8781695123058330501190) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 117108525703317) (lf 1135007171857055798) (lf 117108525703317) (lf 117108525703317)) (node (lf 12953526425) (lf 1144052858850623612) (lf 12953526425) (lf 12953526425)) (node (lf 1925349) (lf 792724803412164646) (lf 1925349) (lf 1925349)) (lf 3359035)) (node (node (lf 99517413499013) (lf 138551351279740) (lf 99517413499013) (lf 99517413499013)) (node (lf 1153027620231119024) (lf 1130504671472320532) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 9224444023324234301610) (lf 91270471270436) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3359103)) (node (node (lf 97318390292621) (lf 1008905284120641580) (lf 97318390292621) (lf 97318390292621)) (node (lf 1679437) (lf 13154607172) (lf 1679437) (lf 1679437)) (node (lf 16980549845) (lf 107763951239216) (lf 16980549845) (lf 16980549845)) (lf 15032713251)))) (node (node (node (node (lf 1335429) (lf 1135002774548742190) (lf 1335429) (lf 1335429)) (node (lf 11142328842871013457958) (lf 1008922876306948140) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 8707854109071898132676) (lf 127557308735592) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16577650871) (lf 1153051258790969392) (lf 16577650871) (lf 16577650871))) (node (node (lf 1155085) (lf 1144052852273938499) (lf 1155085) (lf 1155085)) (node (lf 134702859460773) (lf 9298077847537477845046) (lf 134702859460773) (lf 134702859460773)) (node (lf 1827037) (lf 8781541966586139164680) (lf 1827037) (lf 1827037)) (node (lf 3416479) (lf 17181818990) (lf 3416479) (lf 3416479))) (node (node (lf 118207768879239) (lf 1144031963297857622) (lf 118207768879239) (lf 118207768879239)) (node (lf 2056371) (lf 1130534357481406472) (lf 2056371) (lf 2056371)) (node (lf 7852564549) (lf 17181573262) (lf 7852564549) (lf 7852564549)) (lf 3490127)) (node (node (lf 8486322024707295297670) (lf 918828887084204072) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 117111747289221) (lf 1062939682415673380) (lf 117111747289221) (lf 117111747289221)) (node (lf 8523735147) (lf 129753378816036) (lf 8523735147) (lf 8523735147)) (lf 15033720984))) (node (node (node (lf 2483134469) (lf 1135007169977540662) (lf 2483134469) (lf 2483134469)) (node (lf 8781442908838841073806) (lf 9297978763947629002798) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 123159329734856) (lf 1071986464089030764) (lf 123159329734856) (lf 123159329734856)) (node (lf 140753999036600) (lf 8781713129760258621496) (lf 140753999036600) (lf 140753999036600))) (node (node (lf 95667109314694) (lf 109961363914792) (lf 95667109314694) (lf 95667109314694)) (node (lf 93696104703966975552176150) (lf 1135019269169315916) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 6241820749) (lf 6789140486433576091660) (lf 6241820749) (lf 6241820749)) (lf 3178789)) (node (node (lf 828746454143238280) (lf 105564660269100) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12684992669) (lf 1071941932861472780) (lf 12684992669) (lf 12684992669)) (node (lf 7047274567) (lf 936849887495389204) (lf 7047274567) (lf 7047274567)) (lf 3514795)) (node (node (lf 57727112224777) (lf 105565330522152) (lf 57727112224777) (lf 57727112224777)) (node (lf 8486466154191170060422) (lf 1071947981182058534) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7449944113) (lf 1153018272770555942) (lf 7449944113) (lf 7449944113)) (lf 12886237340))) (node (node (node (lf 2617319431) (lf 138551351337084) (lf 2617319431) (lf 2617319431)) (node (lf 11879694508) (lf 1144037462332391470) (lf 11879694508) (lf 11879694508)) (node (lf 134704470319253) (lf 6789140484234552836104) (lf 134704470319253) (lf 134704470319253)) (node (lf 139104664527037) (lf 8707908145663846449220) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 14161191059) (lf 123156980498478) (lf 14161191059) (lf 14161191059)) (node (lf 31339772813353) (lf 9371900864724097204300) (lf 31339772813353) (lf 31339772813353)) (node (lf 139653010940118) (lf 1153052355886694412) (lf 139653010940118) (lf 139653010940118)) (lf 3440943)) (node (node (lf 319523) (lf 105565197140020) (lf 319523) (lf 319523)) (node (lf 1144019871287656622) (lf 1269902) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 9076870068535266164902) (lf 9076590800270807924758) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3211639)) (node (node (lf 8633859947400709554314) (lf 1144026463994478632) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 128106595131529) (lf 1130533260654116912) (lf 128106595131529) (lf 128106595131529)) (node (lf 9224480056519836713138) (lf 8707908129171172032550) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 139648446742595))) (node (node (node (lf 4899282953) (lf 1144026463994478659) (lf 4899282953) (lf 4899282953)) (node (lf 64325255864341) (lf 9298077846437966217268) (lf 64325255864341) (lf 64325255864341)) (node (lf 12618104419007622332438) (lf 936845488643506184) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 9445881521099197104318) (lf 15839395948) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 99516339626117) (lf 117660630319190) (lf 99516339626117) (lf 99516339626117)) (node (lf 516147) (lf 738675560167014408) (lf 516147) (lf 516147)) (node (lf 1925351) (lf 140748629590054) (lf 1925351) (lf 1925351)) (lf 3350935)) (node (node (lf 1026915284114751620) (lf 123158725361736) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 581699) (lf 1130537656821645332) (lf 581699) (lf 581699)) (node (lf 8389500973) (lf 6789194542823244169252) (lf 8389500973) (lf 8389500973)) (lf 3473791)) (node (node (lf 103915728511141) (lf 7379517379178834346028) (lf 103915728511141) (lf 103915728511141)) (node (lf 12249124504285601153092) (lf 1062957274601717828) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 16443416757) (lf 13960085552) (lf 16443416757) (lf 16443416757)) (lf 783720904101576748)))) (node (node (node (node (lf 1335431) (lf 105565197197364) (lf 1335431) (lf 1335431)) (node (lf 97318524510351) (lf 1135030262943416364) (lf 97318524510351) (lf 97318524510351)) (node (lf 8707854107422429315212) (lf 15570526312) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16577896681) (lf 936857586492817464) (lf 16577896681) (lf 16577896681))) (node (node (lf 112710479093899) (lf 95667981844526) (lf 112710479093899) (lf 112710479093899)) (node (lf 9002857885867424759972) (lf 1135030263614505014) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1810587) (lf 129751499767816) (lf 1810587) (lf 1810587)) (node (lf 3383707) (lf 1153052362060709992) (lf 3383707) (lf 3383707))) (node (node (lf 963853893275631750) (lf 94568469332008) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 9224227824150015983770) (lf 1130484879725854732) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 16443580645) (lf 16509943926) (lf 16443580645) (lf 16443580645)) (lf 3424597)) (node (node (lf 57727112241189) (lf 900815587817930792) (lf 57727112241189) (lf 57727112241189)) (node (lf 8412670170696942895236) (lf 792724804284579878) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 8523735087) (lf 8707908128071660404772) (lf 8523735087) (lf 8523735087)) (lf 138548666662979))) (node (node (node (lf 4630814725) (lf 109964048269379) (lf 4630814725) (lf 4630814725)) (node (lf 1450033) (lf 1144019870146347054) (lf 1450033) (lf 1450033)) (node (lf 16309199059) (lf 936825697433911304) (lf 16309199059) (lf 16309199059)) (node (lf 1040507) (lf 108864805060676) (lf 1040507) (lf 1040507))) (node (node (lf 11678113926) (lf 138548666662952) (lf 11678113926) (lf 11678113926)) (node (lf 135802102669479) (lf 1144030866470584404) (lf 135802102669479) (lf 135802102669479)) (node (lf 15101305037) (lf 936845488911941644) (lf 15101305037) (lf 15101305037)) (lf 3162407)) (node (node (lf 1269907) (lf 963864888726962220) (lf 1269907) (lf 1269907)) (node (lf 4228309039) (lf 137998776778774) (lf 4228309039) (lf 4228309039)) (node (lf 7986798631) (lf 130851816718356) (lf 7986798631) (lf 7986798631)) (lf 3178857)) (node (node (lf 57728185999369) (lf 109964048269352) (lf 57728185999369) (lf 57728185999369)) (node (lf 40136939708425) (lf 1130504673351368752) (lf 40136939708425) (lf 40136939708425)) (node (lf 1657385143260479536) (lf 101166210285606) (lf 1657385143260479536) (lf 1657385143260479536)) (lf 112160655638595))) (node (node (node (lf 4765048839) (lf 139650862661699) (lf 4765048839) (lf 4765048839)) (node (lf 1466419) (lf 1008906384169156660) (lf 1466419) (lf 1466419)) (node (lf 1098999269653364932) (lf 8707601867903835865096) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 9445872513899808129212) (lf 13960265798) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1220629) (lf 963869286505037876) (lf 1220629) (lf 1220629)) (node (lf 101717107974297) (lf 1144037464345657420) (lf 101717107974297) (lf 101717107974297)) (node (lf 123709958095056) (lf 1044917586452348950) (lf 123709958095056) (lf 123709958095056)) (lf 3391797)) (node (node (lf 1466531) (lf 918834390011314230) (lf 1466531) (lf 1466531)) (node (lf 106115557171377) (lf 129752775114860) (lf 106115557171377) (lf 106115557171377)) (node (lf 15638257865) (lf 13959872534) (lf 15638257865) (lf 15638257865)) (lf 3219847)) (node (node (lf 59926672416805) (lf 139653010145320) (lf 59926672416805) (lf 59926672416805)) (node (lf 1044945627757707400) (lf 114361558589496) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 13724936101522781667380) (lf 7231952435987167510576) (lf 13724936101522781667380) (lf 13724936101522781667380)) (lf 95668450738216))) (node (node (node (lf 83572078723204) (lf 1135023662652096579) (lf 83572078723204) (lf 83572078723204)) (node (lf 93091568025198314593337364) (lf 1135030263480287284) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 135804653068487) (lf 9002803816279254106120) (lf 135804653068487) (lf 135804653068487)) (node (lf 141304359002305) (lf 1062977069367787624) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 7822230220957885309074) (lf 918844285347528776) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 11585104751533025017898) (lf 792718755695558664) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 1990891) (lf 1062946278613024816) (lf 1990891) (lf 1990891)) (lf 3293509)) (node (node (lf 30239724216359) (lf 123158993797196) (lf 30239724216359) (lf 30239724216359)) (node (lf 1630403) (lf 1130494776941264932) (lf 1630403) (lf 1630403)) (node (lf 139104127639725) (lf 9002803831672416895012) (lf 139104127639725) (lf 139104127639725)) (lf 10940022936)) (node (node (lf 130304812916909) (lf 900825490133680172) (lf 130304812916909) (lf 130304812916909)) (node (lf 12249124504285601103884) (lf 140750642962500) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 69826975260759) (lf 140751448440880) (lf 69826975260759) (lf 69826975260759)) (lf 918828892922937388)))) (node (node (node (node (lf 1597579) (lf 123158390014004) (lf 1597579) (lf 1597579)) (node (lf 105015240155279) (lf 864790096179003438) (lf 105015240155279) (lf 105015240155279)) (node (lf 22414966854) (lf 15973179502) (lf 22414966854) (lf 22414966854)) (node (lf 16577798329) (lf 1071971072872398904) (lf 16577798329) (lf 16577798329))) (node (node (lf 112711552835717) (lf 109961633005640) (lf 112711552835717) (lf 112711552835717)) (node (lf 9002857885867424645268) (lf 954873085050912840) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1826971) (lf 17180983304) (lf 1826971) (lf 1826971)) (lf 3358995)) (node (node (lf 963870385950048390) (lf 12886179880) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 8389107757) (lf 882790748511567884) (lf 8389107757) (lf 8389107757)) (node (lf 15906676933) (lf 140753327210604) (lf 15906676933) (lf 15906676933)) (lf 3473751)) (node (node (lf 31338833174537) (lf 1144009971319816232) (lf 31338833174537) (lf 31338833174537)) (node (lf 98531217821732469624815622) (lf 1130512369261789222) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 140203773452463) (lf 6789194543922755797030) (lf 140203773452463) (lf 140203773452463)) (lf 13087506472))) (node (node (node (lf 13221568645) (lf 112163273834572) (lf 13221568645) (lf 13221568645)) (node (lf 3288719401) (lf 1008918478394589230) (lf 3288719401) (lf 3288719401)) (node (lf 8929188018558074372242) (lf 792711608869978120) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 2056427) (lf 13960249412) (lf 2056427) (lf 2056427))) (node (node (lf 401421) (lf 900814493675225132) (lf 401421) (lf 401421)) (node (lf 135801968320663) (lf 138553499058300) (lf 135801968320663) (lf 135801968320663)) (node (lf 16980353237) (lf 108861046964236) (lf 16980353237) (lf 16980353237)) (lf 3424553)) (node (node (lf 846763051944411276) (lf 819750800162471982) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 8523341871) (lf 138000521609264) (lf 8523341871) (lf 8523341871)) (node (lf 15638257863) (lf 6493992586751244533782) (lf 15638257863) (lf 15638257863)) (lf 3285391)) (node (node (lf 3020251147) (lf 139650862661672) (lf 3020251147) (lf 3020251147)) (node (lf 114912455614661) (lf 1130512369932877872) (lf 114912455614661) (lf 114912455614661)) (node (lf 7986913395) (lf 8707745999584586399782) (lf 7986913395) (lf 7986913395)) (lf 117658213859395))) (node (node (node (lf 13355786375) (lf 1135017070347386952) (lf 13355786375) (lf 13355786375)) (node (lf 16308936883) (lf 918839889180065844) (lf 16308936883) (lf 16308936883)) (node (lf 9003002017000365523092) (lf 7231871349203642138632) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1720444884832141374) (lf 130855172161606) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 117108257235091) (lf 918834389742878774) (lf 117108257235091) (lf 117108257235091)) (node (lf 12416639129) (lf 9372081013107238862932) (lf 12416639129) (lf 12416639129)) (node (lf 140752589652176) (lf 891802895702868004) (lf 140752589652176) (lf 140752589652176)) (lf 3473719)) (node (node (lf 55528894341157) (lf 112163072213068) (lf 55528894341157) (lf 55528894341157)) (node (lf 869299194305118384) (lf 138004682358894) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15906726091) (lf 17181098006) (lf 15906726091) (lf 15906726091)) (lf 3441021)) (node (node (lf 90673421184014633310388236) (lf 9371729710346070769708) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 630859) (lf 1130534360702631992) (lf 630859) (lf 630859)) (node (lf 16443662549) (lf 8707691961886615994416) (lf 16443662549) (lf 16443662549)) (lf 12886237224))) (node (node (node (lf 109961364447366) (lf 1135024762163740739) (lf 109961364447366) (lf 109961364447366)) (node (lf 99517816152213) (lf 918839889314283574) (lf 99517816152213) (lf 99517816152213)) (node (lf 1108007568553951382) (lf 101164197019656) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 17249050849) (lf 129757942218856) (lf 17249050849) (lf 17249050849))) (node (node (lf 1237015) (lf 1144024266716463176) (lf 1237015) (lf 1237015)) (node (lf 1548443) (lf 1130512367248523272) (lf 1548443) (lf 1548443)) (node (lf 1990819) (lf 891813890819145784) (lf 1990819) (lf 1990819)) (lf 3391821)) (node (node (lf 88859811120682653817520134) (lf 123159664885846) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 46734412161093) (lf 1130504672546062372) (lf 46734412161093) (lf 46734412161093)) (node (lf 130307497500845) (lf 8560118002699601379364) (lf 130307497500845) (lf 130307497500845)) (lf 98966986489908)) (node (node (lf 8707709976289488486564) (lf 123158188621868) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 121510062301381) (lf 1062958374113345606) (lf 121510062301381) (lf 121510062301381)) (node (lf 17114783987) (lf 134152230699056) (lf 17114783987) (lf 17114783987)) (lf 123158389948460))))) (node (node (node (node (node (lf 1106053) (lf 105564793757742) (lf 1106053) (lf 1106053)) (node (lf 1433647) (lf 9371846803936382615596) (lf 1433647) (lf 1433647)) (node (lf 130306960629957) (lf 140754334302278) (lf 130306960629957) (lf 130306960629957)) (node (lf 17114783927) (lf 1153049059767681072) (lf 17114783927) (lf 17114783927))) (node (node (lf 11476787339) (lf 139653010448510) (lf 11476787339) (lf 11476787339)) (node (lf 134702591025317) (lf 7822320307239519846454) (lf 134702591025317) (lf 134702591025317)) (node (lf 761931) (lf 8707745983091911983112) (lf 761931) (lf 761931)) (node (lf 3187075) (lf 134156257230956) (lf 3187075) (lf 3187075))) (node (node (lf 100615582834835) (lf 1144030863786229844) (lf 100615582834835) (lf 100615582834835)) (node (lf 2056383) (lf 1062934733338279944) (lf 2056383) (lf 2056383)) (node (lf 7047258181) (lf 13288718406) (lf 7047258181) (lf 7047258181)) (lf 3359055)) (node (node (lf 1035927981531652258) (lf 783720896249823272) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 125907840344261) (lf 16845668388) (lf 125907840344261) (lf 125907840344261)) (node (lf 1135037413930401964) (lf 108862657576996) (lf 1135037413930401964) (lf 1135037413930401964)) (lf 112161126023244))) (node (node (node (lf 1409359877) (lf 918834384642531382) (lf 1409359877) (lf 1409359877)) (node (lf 131404458745999) (lf 9371756733043346669614) (lf 131404458745999) (lf 131404458745999)) (node (lf 14027423944) (lf 2097403) (lf 14027423944) (lf 14027423944)) (node (lf 140753999134952) (lf 17181376568) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 918828892453707914) (lf 138548935327868) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 65424633159703) (lf 954875284074168396) (lf 65424633159703) (lf 65424633159703)) (node (lf 1663131) (lf 1153052355618258952) (lf 1663131) (lf 1663131)) (lf 3473695)) (node (node (lf 828746454143238280) (lf 783720903631814700) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12685058221) (lf 1044920335097200652) (lf 12685058221) (lf 12685058221)) (node (lf 1892455) (lf 91269397528596) (lf 1892455) (lf 1892455)) (lf 3490139)) (node (node (lf 57727649128485) (lf 123157382332456) (lf 57727649128485) (lf 57727649128485)) (node (lf 1035945575462789314) (lf 1130531060959739942) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 139654017630382) (lf 8707655927592038826022) (lf 139654017630382) (lf 139654017630382)) (lf 100066498150454))) (node (node (node (lf 13221666949) (lf 15033958563) (lf 13221666949) (lf 13221666949)) (node (lf 401453) (lf 9298122879135705120814) (lf 401453) (lf 401453)) (node (lf 102762974726246480931749908) (lf 82472499068936) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 14020088513050138345532) (lf 134153572876356) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 10109185075051545919507) (lf 918829991696367662) (lf 10109185075051545919507) (lf 10109185075051545919507)) (node (lf 9076653869361651826838) (lf 1144037464077221960) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101321431) (lf 17181016076) (lf 15101321431) (lf 15101321431)) (lf 3522861)) (node (node (lf 516119) (lf 123156980531246) (lf 516119) (lf 516119)) (node (lf 12819292335) (lf 13959913614) (lf 12819292335) (lf 12819292335)) (node (lf 16577781959) (lf 6789194535126662774806) (lf 16577781959) (lf 16577781959)) (lf 3506545)) (node (node (lf 15772000427) (lf 954875276826345512) (lf 15772000427) (lf 15772000427)) (node (lf 128106595147913) (lf 1044931880975925296) (lf 128106595147913) (lf 128106595147913)) (node (lf 16577880275) (lf 129753513033766) (lf 16577880275) (lf 16577880275)) (lf 138548935098435))) (node (node (node (lf 13355901063) (lf 123158994116684) (lf 13355901063) (lf 13355901063)) (node (lf 64324987412517) (lf 1144019870549000244) (lf 64324987412517) (lf 64324987412517)) (node (lf 1540295949585891398) (lf 1153012773199069192) (lf 1540295949585891398) (lf 1540295949585891398)) (node (lf 9445881521099734106334) (lf 9003056051943247773766) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 99516071190661) (lf 1144014371111813174) (lf 99516071190661) (lf 99516071190661)) (node (lf 864792845495992472) (lf 96767426125872) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1990885) (lf 828753600431194150) (lf 1990885) (lf 1990885)) (lf 3391803)) (node (node (lf 125906229502117) (lf 139650862907518) (lf 125906229502117) (lf 125906229502117)) (node (lf 1153027620096901296) (lf 1130512368053829652) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 1941613) (lf 8560036937906308562980) (lf 1941613) (lf 1941613)) (lf 3383707)) (node (node (lf 130304007577771) (lf 9297969755648862617644) (lf 130304007577771) (lf 130304007577771)) (node (lf 59928551710789) (lf 16845930564) (lf 59928551710789) (lf 59928551710789)) (node (lf 16980549813) (lf 1153029268558086192) (lf 16980549813) (lf 16980549813)) (lf 15033720872)))) (node (node (node (node (lf 1597573) (lf 1144009973803499566) (lf 1597573) (lf 1597573)) (node (lf 11142328850567662002218) (lf 9371900847131911159852) (lf 11142328850567662002218) (lf 11142328850567662002218)) (node (lf 8117504253868195217548) (lf 129756331991148) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 140204310323415) (lf 9003083061446384140336) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 3020005387) (lf 1144052856904466556) (lf 3020005387) (lf 3020005387)) (node (lf 134702859460757) (lf 1008922876978036790) (lf 134702859460757) (lf 134702859460757)) (node (lf 1810643) (lf 13959757832) (lf 1810643) (lf 1810643)) (node (lf 3449251) (lf 17181868148) (lf 3449251) (lf 3449251))) (node (node (lf 118209782161559) (lf 138553498730620) (lf 118209782161559) (lf 118209782161559)) (node (lf 1400987) (lf 140747891343368) (lf 1400987) (lf 1400987)) (node (lf 7852564517) (lf 15570419816) (lf 7852564517) (lf 7852564517)) (lf 3539279)) (node (node (lf 26940786663461) (lf 123156845396008) (lf 26940786663461) (lf 26940786663461)) (node (lf 8412670172896167502018) (lf 1071946881670430756) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 909419) (lf 130852890460196) (lf 909419) (lf 909419)) (lf 15033630787))) (node (node (node (lf 4630618117) (lf 1144014371850010678) (lf 4630618117) (lf 4630618117)) (node (lf 8781505959783715651726) (lf 918839888777412654) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1728595) (lf 1130534364192292972) (lf 1728595) (lf 1728595)) (node (lf 140753864818872) (lf 9003074058645175894072) (lf 140753864818872) (lf 140753864818872))) (node (node (lf 9597698182) (lf 112160387203112) (lf 9597698182) (lf 9597698182)) (node (lf 93696104730988573316399126) (lf 1144026468424073292) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 8389369941) (lf 8707601870102859120652) (lf 8389369941) (lf 8389369941)) (lf 3195173)) (node (node (lf 101165338640520) (lf 900814493943660588) (lf 101165338640520) (lf 101165338640520)) (node (lf 16980091053) (lf 1098963530625744908) (lf 16980091053) (lf 16980091053)) (node (lf 7047274535) (lf 8707691946493453205524) (lf 7047274535) (lf 7047274535)) (lf 3162467)) (node (node (lf 31339370061833) (lf 900819985864507432) (lf 31339370061833) (lf 31339370061833)) (node (lf 1035945575395639430) (lf 1130538757541249062) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7315726385) (lf 7231952430489609371686) (lf 7315726385) (lf 7315726385)) (lf 12886179907))) (node (node (node (lf 4764803079) (lf 138551351017539) (lf 4764803079) (lf 4764803079)) (node (lf 105564995961004) (lf 9372080992216517935150) (lf 105564995961004) (lf 105564995961004)) (node (lf 134705007206597) (lf 7305649318299359805448) (lf 134705007206597) (lf 134705007206597)) (node (lf 9445872513900345131228) (lf 8781695121958818873412) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 12013723795) (lf 1144009973065302062) (lf 12013723795) (lf 12013723795)) (node (lf 1405154423445291048) (lf 1008923977966075980) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 141302345490641) (lf 792716007319142422) (lf 141302345490641) (lf 141302345490641)) (lf 3457327)) (node (node (lf 1351843) (lf 123157383184436) (lf 1351843) (lf 1351843)) (node (lf 106115691389105) (lf 2056334) (lf 106115691389105) (lf 106115691389105)) (node (lf 1908841) (lf 101165136543766) (lf 1908841) (lf 1908841)) (lf 3342711)) (node (node (lf 1417261) (lf 123159530078248) (lf 1417261) (lf 1417261)) (node (lf 128107132035209) (lf 1130534360165761072) (lf 128107132035209) (lf 128107132035209)) (node (lf 2007157) (lf 1153049059096592422) (lf 2007157) (lf 2007157)) (lf 139651064234110))) (node (node (node (lf 9740205152082650513412) (lf 1144026468625399884) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 64324987297813) (lf 9371864822732938641460) (lf 64324987297813) (lf 64324987297813)) (node (lf 135804116164807) (lf 96766150443016) (lf 135804116164807) (lf 135804116164807)) (node (lf 9408965512754617893054) (lf 16376266868) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 117110136348821) (lf 15033958552) (lf 117110136348821) (lf 117110136348821)) (node (lf 516139) (lf 1130493675550572552) (lf 516139) (lf 516139)) (node (lf 1990887) (lf 828759097989333040) (lf 1990887) (lf 1990887)) (lf 3547567)) (node (node (lf 1026919682161262724) (lf 1135017067730141256) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 614467) (lf 1130512368188047382) (lf 614467) (lf 614467)) (node (lf 7315497005) (lf 96768029491236) (lf 7315497005) (lf 7315497005)) (lf 3506559)) (node (node (lf 97318390243469) (lf 1008906383632285740) (lf 97318390243469) (lf 97318390243469)) (node (lf 12249052438445024641036) (lf 1130533261996294212) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 139104664461493) (lf 1044949474571255856) (lf 139104664461493) (lf 139104664461493)) (lf 878297596391964716)))) (node (node (node (node (lf 1597575) (lf 105565196410932) (lf 1597575) (lf 1597575)) (node (lf 105015240155303) (lf 1144037462198173740) (lf 105015240155303) (lf 105015240155303)) (node (lf 8707854109071898083468) (lf 16846225512) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16577896633) (lf 108863999754296) (lf 16577896633) (lf 16577896633))) (node (node (lf 112711552835723) (lf 98966516727860) (lf 112711552835723) (lf 112711552835723)) (node (lf 9002857885867424759956) (lf 1144037462869262390) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1827027) (lf 130851011411976) (lf 1827027) (lf 1827027)) (node (lf 3293449) (lf 1153052362329145452) (lf 3293449) (lf 3293449))) (node (node (lf 963870386017198226) (lf 95667980976168) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 1548349) (lf 738675560435449868) (lf 1548349) (lf 1548349)) (node (lf 15638241477) (lf 2097294) (lf 15638241477) (lf 15638241477)) (lf 3359063)) (node (node (lf 31339370061863) (lf 918829986595848232) (lf 31339370061863) (lf 31339370061863)) (node (lf 8412670172895966150788) (lf 1130500274633703462) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 909359) (lf 1153049058962374692) (lf 909359) (lf 909359)) (lf 139648916717694))) (node (node (node (lf 9463472261) (lf 109964250579016) (lf 9463472261) (lf 9463472261)) (node (lf 26941189365801) (lf 7896107279136445759534) (lf 26941189365801) (lf 26941189365801)) (node (lf 14295916691) (lf 8707493781512778776584) (lf 14295916691) (lf 14295916691)) (node (lf 2072827) (lf 8560181070686570725444) (lf 2072827) (lf 2072827))) (node (node (lf 95667109314694) (lf 139648178307112) (lf 95667109314694) (lf 95667109314694)) (node (lf 100617327796375) (lf 123159665180758) (lf 100617327796375) (lf 100617327796375)) (node (lf 16980386013) (lf 8707655913298387664908) (lf 16980386013) (lf 16980386013)) (lf 3211559)) (node (node (lf 1269899) (lf 123156846313516) (lf 1269899) (lf 1269899)) (node (lf 516151) (lf 91269868142630) (lf 516151) (lf 516151)) (node (lf 6912794663) (lf 135249863294996) (lf 6912794663) (lf 6912794663)) (lf 3211625)) (node (node (lf 89464347826477860678582280) (lf 117660629778472) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 57729259986953) (lf 882802294390292528) (lf 57729259986953) (lf 57729259986953)) (node (lf 202317522370608) (lf 8560118003799113007142) (lf 202317522370608) (lf 202317522370608)) (lf 112163273539660))) (node (node (node (lf 9597689991) (lf 139651064529022) (lf 9597689991) (lf 9597689991)) (node (lf 3691421747) (lf 9297978767246163886132) (lf 3691421747) (lf 3691421747)) (node (lf 990909030104334484) (lf 1153011673687425032) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 9335178535360133824700) (lf 1044949476047650886) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 46732801122323) (lf 123157383151668) (lf 46732801122323) (lf 46732801122323)) (node (lf 12416639157) (lf 9372081008709192351820) (lf 12416639157) (lf 12416639157)) (node (lf 140752589668572) (lf 747687707626749988) (lf 140752589668572) (lf 140752589668572)) (lf 3424565)) (node (node (lf 1351717) (lf 123157517402166) (lf 1351717) (lf 1351717)) (node (lf 141300197728441) (lf 138004548141164) (lf 141300197728441) (lf 141300197728441)) (node (lf 15638241481) (lf 127553416003606) (lf 15638241481) (lf 15638241481)) (lf 3375485)) (node (node (lf 59926672416781) (lf 864786797509853228) (lf 59926672416781) (lf 59926672416781)) (node (lf 1044949476249747592) (lf 16845832248) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 13724904574675183108148) (lf 936849889374437424) (lf 13724904574675183108148) (lf 13724904574675183108148)) (lf 98966985670696))) (node (node (node (lf 900803497552822404) (lf 1144030862041055299) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 93091568025196665124454420) (lf 1144037462735044660) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 135804116066455) (lf 1153018270757289992) (lf 135804116066455) (lf 135804116066455)) (node (lf 17249067233) (lf 1071984268622545000) (lf 17249067233) (lf 17249067233))) (node (node (lf 7822230218758660702340) (lf 963880281621315656) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1564861) (lf 1130500272620437512) (lf 1564861) (lf 1564861)) (node (lf 1925315) (lf 1071953477867782192) (lf 1925315) (lf 1925315)) (lf 3162439)) (node (node (lf 25841275035655) (lf 1135019266753396812) (lf 25841275035655) (lf 25841275035655)) (node (lf 1663171) (lf 792723704772952100) (lf 1663171) (lf 1663171)) (node (lf 130307900154029) (lf 9076590807967389319204) (lf 130307900154029) (lf 130307900154029)) (lf 10470228035)) (node (node (lf 130304007577741) (lf 918839888643194924) (lf 130304007577741) (lf 130304007577741)) (node (lf 114912724082885) (lf 13288824902) (lf 114912724082885) (lf 114912724082885)) (node (lf 69826975031351) (lf 127555160834096) (lf 69826975031351) (lf 69826975031351)) (lf 918841537910636588)))) (node (node (node (node (lf 1335443) (lf 1135006073083625524) (lf 1335443) (lf 1335443)) (node (lf 131404458762415) (lf 7527082325669036064814) (lf 131404458762415) (lf 131404458762415)) (node (lf 22415261770) (lf 16846274670) (lf 22415261770) (lf 22415261770)) (node (lf 17248985321) (lf 127555697705016) (lf 17248985321) (lf 17248985321))) (node (node (lf 112711552966797) (lf 112160656261196) (lf 112711552966797) (lf 112711552966797)) (node (lf 1499191) (lf 963880284305670216) (lf 1499191) (lf 1499191)) (node (lf 1728715) (lf 8707908112678497615880) (lf 1728715) (lf 1728715)) (lf 3277079)) (node (node (lf 84122774184073) (lf 109961632350248) (lf 84122774184073) (lf 84122774184073)) (node (lf 12953559221) (lf 1130512367516958732) (lf 12953559221) (lf 12953559221)) (node (lf 15906676901) (lf 140753461428334) (lf 15906676901) (lf 15906676901)) (lf 3359067)) (node (node (lf 57728185999399) (lf 819754091852234792) (lf 57728185999399) (lf 57728185999399)) (node (lf 127008023060679) (lf 114360350629926) (lf 127008023060679) (lf 127008023060679)) (node (lf 139654017663206) (lf 7231916401692590342182) (lf 139654017663206) (lf 139654017663206)) (lf 94568940011564))) (node (node (node (lf 10000375941) (lf 116561118781524) (lf 10000375941) (lf 10000375941)) (node (lf 3288719401) (lf 9371864819434403758126) (lf 3288719401) (lf 3288719401)) (node (lf 64327135043605) (lf 9530572808) (lf 64327135043605) (lf 64327135043605)) (node (lf 2072701) (lf 1062963874422947908) (lf 2072701) (lf 2072701))) (node (node (lf 401417) (lf 963864888458526764) (lf 401417) (lf 401417)) (node (lf 7010591510958326464662) (lf 139653010686078) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14832803997) (lf 8707754992490189996044) (lf 14832803997) (lf 14832803997)) (lf 3375405)) (node (node (lf 990878240020267148) (lf 105564794486830) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1040447) (lf 101165472792632) (lf 1040447) (lf 1040447)) (node (lf 15638257831) (lf 90170020102166) (lf 15638257831) (lf 15638257831)) (lf 3375473)) (node (node (lf 3154468875) (lf 954873077803057192) (lf 3154468875) (lf 3154468875)) (node (lf 128106595147973) (lf 114361021718576) (lf 128106595147973) (lf 128106595147973)) (node (lf 7852679251) (lf 108862791794726) (lf 7852679251) (lf 7852679251)) (lf 15033720988))) (node (node (node (lf 10134610055) (lf 1144024264971190339) (lf 10134610055) (lf 10134610055)) (node (lf 12282388627) (lf 954868686199095348) (lf 12282388627) (lf 12282388627)) (node (lf 1098999269653250196) (lf 936839991085285384) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 1720444884832075838) (lf 134153707094086) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 117108525670547) (lf 954863186761908278) (lf 117108525670547) (lf 117108525670547)) (node (lf 106115288703129) (lf 1135030265761988694) (lf 106115288703129) (lf 106115288703129)) (node (lf 942181) (lf 11007016996) (lf 942181) (lf 942181)) (lf 3178809)) (node (node (lf 88255274378863047984037892) (lf 116561118724180) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 9445602264933595545776) (lf 138005219229814) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 15906726059) (lf 1153052356557783062) (lf 15906726059) (lf 15906726059)) (lf 3473789)) (node (node (lf 90673421238059478307651596) (lf 864790096044785708) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 15772262603) (lf 1130537659237564472) (lf 15772262603) (lf 15772262603)) (node (lf 16443662517) (lf 9002839867066505691184) (lf 16443662517) (lf 16443662517)) (lf 13087801384))) (node (node (node (lf 109961364447364) (lf 1144031961552699459) (lf 109961364447364) (lf 109961364447364)) (node (lf 134702322573477) (lf 954868686333313078) (lf 134702322573477) (lf 134702322573477)) (node (lf 1108003719927611542) (lf 8560117987306438590472) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 17249050817) (lf 130857453863016) (lf 17249050817) (lf 17249050817))) (node (node (lf 5838659603) (lf 963882480644571212) (lf 5838659603) (lf 5838659603)) (node (lf 2056381) (lf 10402988040) (lf 2056381) (lf 2056381)) (node (lf 8929278100447367282850) (lf 12349194296) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3440973)) (node (node (lf 100617059360903) (lf 1135024764311535702) (lf 100617059360903) (lf 100617059360903)) (node (lf 97926681079912863791333380) (lf 882795697320525860) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 139104127393965) (lf 8707691955289546227748) (lf 139104127393965) (lf 139104127393965)) (lf 12886237336)) (node (node (lf 8707655931444491223180) (lf 1135012670757371948) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 130306155323589) (lf 1130533262130511942) (lf 130306155323589) (lf 130306155323589)) (node (lf 16577880279) (lf 135251742343216) (lf 16577880279) (lf 16577880279)) (lf 1135014320024813612))))) (node (node (node (node (node (lf 1138821) (lf 123156980588590) (lf 1138821) (lf 1138821)) (node (lf 61026184060967) (lf 7822338316140471222316) (lf 61026184060967) (lf 61026184060967)) (node (lf 130305886822541) (lf 1704091) (lf 130305886822541) (lf 130305886822541)) (node (lf 16577781975) (lf 8781713125362212110384) (lf 16577781975) (lf 16577781975))) (node (node (lf 13624270987) (lf 139653010145347) (lf 13624270987) (lf 13624270987)) (node (lf 134702591025301) (lf 9298059833138968330294) (lf 134702591025301) (lf 134702591025301)) (node (lf 680011) (lf 8781532959386884407304) (lf 680011) (lf 680011)) (node (lf 3293443) (lf 135255768875116) (lf 3293443) (lf 3293443))) (node (node (lf 118207768879251) (lf 123159664853078) (lf 118207768879251) (lf 118207768879251)) (node (lf 1466539) (lf 1130533257969762312) (lf 1466539) (lf 1466539)) (node (lf 7047258149) (lf 1704078) (lf 7047258149) (lf 7047258149)) (lf 3408207)) (node (node (lf 1035923583015338118) (lf 810742494416699432) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 112713432342661) (lf 1044925283906158628) (lf 112713432342661) (lf 112713432342661)) (node (lf 1135037413527748780) (lf 13959987236) (lf 1135037413527748780) (lf 1135037413527748780)) (lf 112160387203139))) (node (node (node (lf 2483101701) (lf 123157517459510) (lf 2483101701) (lf 2483101701)) (node (lf 7010555477762724118670) (lf 7379517380278345973806) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 15034097868) (lf 1062977065811017832) (lf 15034097868) (lf 15034097868)) (node (lf 140753999134904) (lf 8707908139066776682552) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 7527046286980775231620) (lf 139648446955646) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 93696104730989123407855654) (lf 963882483328925772) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9224371956932425629850) (lf 1062927586781134860) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3490079)) (node (node (lf 84122707067016) (lf 810742501396086828) (lf 84122707067016) (lf 84122707067016)) (node (lf 12685058205) (lf 1130531059214909452) (lf 12685058205) (lf 12685058205)) (node (lf 7449944167) (lf 8560036929110215540756) (lf 7449944167) (lf 7449944167)) (lf 3539291)) (node (node (lf 31338833158153) (lf 1135006070465789992) (lf 31338833158153) (lf 31338833158153)) (node (lf 963880284776317062) (lf 1062940781927301158) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7449976937) (lf 9002803832771928522790) (lf 7449976937) (lf 7449976937)) (lf 100066027659318))) (node (node (node (lf 13221798021) (lf 15033958467) (lf 13221798021) (lf 13221798021)) (node (lf 401449) (lf 9371909855430677545006) (lf 401449) (lf 401449)) (node (lf 134704470319301) (lf 6125057697579801018376) (lf 134704470319301) (lf 134704470319301)) (node (lf 114852565098911132447113276) (lf 135253084520516) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 10134659219) (lf 954858788715397166) (lf 10134659219) (lf 10134659219)) (node (lf 9076653868811560468630) (lf 9372081006510169096264) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 17114603743) (lf 8707908114877520871436) (lf 17114603743) (lf 17114603743)) (lf 3359023)) (node (node (lf 19193643030) (lf 1135002774078980142) (lf 19193643030) (lf 19193643030)) (node (lf 17114325175) (lf 13959807099) (lf 17114325175) (lf 17114325175)) (node (lf 16577781927) (lf 936845489583030294) (lf 16577781927) (lf 16577781927)) (lf 3277173)) (node (node (lf 11745452171) (lf 123158993141800) (lf 11745452171) (lf 11745452171)) (node (lf 128107132035269) (lf 1130531061630828592) (lf 128107132035269) (lf 128107132035269)) (node (lf 16577880243) (lf 135251071254566) (lf 16577880243) (lf 16577880243)) (lf 138551552606332))) (node (node (node (lf 13356032135) (lf 1135019264605519939) (lf 13356032135) (lf 13356032135)) (node (lf 31339638464533) (lf 7896107282434980642868) (lf 31339638464533) (lf 31339638464533)) (node (lf 1540278906820018198) (lf 6789194527430081380360) (lf 1540278906820018198) (lf 1540278906820018198)) (node (lf 9445881521099734106302) (lf 1153052359779008582) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 117108257235077) (lf 109964048924744) (lf 117108257235077) (lf 117108257235077)) (node (lf 516157) (lf 698134917183275016) (lf 516157) (lf 516157)) (node (lf 1876163) (lf 114360350523430) (lf 1876163) (lf 1876163)) (lf 3473723)) (node (node (lf 810742502000967812) (lf 918844285615964232) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1597507) (lf 114359612375060) (lf 1597507) (lf 1597507)) (node (lf 8389501035) (lf 8707610890496253411364) (lf 8389501035) (lf 8389501035)) (lf 3408255)) (node (node (lf 95119232770189) (lf 9371756731943835041836) (lf 95119232770189) (lf 95119232770189)) (node (lf 59928551710733) (lf 1044942876092203076) (lf 59928551710733) (lf 59928551710733)) (node (lf 16443547861) (lf 108863462883376) (lf 16443547861) (lf 16443547861)) (lf 15033983016)))) (node (node (node (node (lf 1138823) (lf 1144021519413788718) (lf 1138823) (lf 1138823)) (node (lf 11142328850567662002214) (lf 1008923975818592300) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 8707800064226900869260) (lf 130855843618926) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 9372058511608756486326) (lf 1153052358302613552) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 5167751181) (lf 10470228008) (lf 5167751181) (lf 5167751181)) (node (lf 134702322458773) (lf 9298113876334496874550) (lf 134702322458773) (lf 134702322458773)) (node (lf 1810635) (lf 1044949471886901256) (lf 1810635) (lf 1810635)) (node (lf 3482023) (lf 17181884534) (lf 3482023) (lf 3482023))) (node (node (lf 118209782145159) (lf 139653010358398) (lf 118209782145159) (lf 118209782145159)) (node (lf 2056363) (lf 85221681758220) (lf 2056363) (lf 2056363)) (node (lf 6778560549) (lf 15838855276) (lf 6778560549) (lf 6778560549)) (lf 3375445)) (node (node (lf 31338833174565) (lf 1135001672419213352) (lf 31338833174565) (lf 31338833174565)) (node (lf 7822338331541218279556) (lf 1130537657895387172) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 8523735143) (lf 135250937036836) (lf 8523735143) (lf 8523735143)) (lf 15033983128))) (node (node (node (lf 2483200005) (lf 1144014369366499382) (lf 2483200005) (lf 2483200005)) (node (lf 8781505959783715618958) (lf 123158188638254) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 5839167571) (lf 1130537662727225452) (lf 5839167571) (lf 5839167571)) (node (lf 2056315) (lf 1153051259327840312) (lf 2056315) (lf 2056315))) (node (node (lf 95667109314694) (lf 117657945423912) (lf 95667109314694) (lf 95667109314694)) (node (lf 101717107957927) (lf 123159530963028) (lf 101717107957927) (lf 101717107957927)) (node (lf 8389369933) (lf 6789149493632830849036) (lf 8389369933) (lf 8389369933)) (lf 3260709)) (node (node (lf 101165338624136) (lf 918828892453175340) (lf 101165338624136) (lf 101165338624136)) (node (lf 16980091037) (lf 140747891376140) (lf 16980091037) (lf 16980091037)) (node (lf 7449927751) (lf 108861583835156) (lf 7449927751) (lf 7449927751)) (lf 3195235)) (node (node (lf 57728186064937) (lf 963870381587218472) (lf 57728186064937) (lf 57728186064937)) (node (lf 1646665) (lf 140748629696550) (lf 1646665) (lf 1646665)) (node (lf 202317522370664) (lf 7305739406784581795878) (lf 202317522370664) (lf 202317522370664)) (lf 13087801500))) (node (node (node (lf 2617434119) (lf 138551552901244) (lf 2617434119) (lf 2617434119)) (node (lf 12886352046) (lf 864791196093300788) (lf 12886352046) (lf 12886352046)) (node (lf 121510330671253) (lf 90169080578056) (lf 121510330671253) (lf 121510330671253)) (node (lf 9445872513900345131196) (lf 9003074065242245660740) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 14161207443) (lf 105565197107252) (lf 14161207443) (lf 14161207443)) (node (lf 171527639564328) (lf 9298122895628379537484) (lf 171527639564328) (lf 171527639564328)) (node (lf 141302345474257) (lf 114359276781590) (lf 141302345474257) (lf 141302345474257)) (lf 3506479)) (node (node (lf 1368227) (lf 105565331357750) (lf 1368227) (lf 1368227)) (node (lf 141300197744825) (lf 127553751859304) (lf 141300197744825) (lf 141300197744825)) (node (lf 7047028777) (lf 8707745990788493377558) (lf 7047028777) (lf 7047028777)) (lf 3449251)) (node (node (lf 59926403964941) (lf 1135023662652096552) (lf 59926403964941) (lf 59926403964941)) (node (lf 1044949476249747652) (lf 140749300785200) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 68727329415253) (lf 9003074048749571244070) (lf 68727329415253) (lf 68727329415253)) (lf 94568939094056))) (node (node (node (lf 110511187370119) (lf 123159530078275) (lf 110511187370119) (lf 110511187370119)) (node (lf 93089501971846011145191444) (lf 1008922876843819060) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 118211661586583) (lf 8560081958509419560968) (lf 118211661586583) (lf 118211661586583)) (node (lf 17249067261) (lf 16510484598) (lf 17249067261) (lf 17249067261))) (node (node (lf 6641530511650192507012) (lf 138551351246972) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 417835) (lf 747682759421771784) (lf 417835) (lf 417835)) (node (lf 1892547) (lf 114361021612080) (lf 1892547) (lf 1892547)) (lf 3178821)) (node (node (lf 8412526040113556504708) (lf 1144024266984898632) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 680003) (lf 16845553686) (lf 680003) (lf 680003)) (node (lf 68726792233005) (lf 8560081973902582349860) (lf 68726792233005) (lf 68726792233005)) (lf 3539327)) (node (node (lf 130304007577765) (lf 9297978762848117375020) (lf 130304007577765) (lf 130304007577765)) (node (lf 12249124496039062568972) (lf 1130534361507938372) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 9298262528114529304756) (lf 1062963873080770608) (lf 9298262528114529304756) (lf 9298262528114529304756)) (lf 819749701120606252)))) (node (node (node (node (lf 1204363) (lf 123157383241780) (lf 1204363) (lf 1204363)) (node (lf 97318524477583) (lf 9372080991117006307372) (lf 97318524477583) (lf 97318524477583)) (node (lf 7449698375) (lf 15838961772) (lf 7449698375) (lf 7449698375)) (node (lf 17249001705) (lf 13960151096) (lf 17249001705) (lf 17249001705))) (node (node (lf 95118293049477) (lf 100066028355638) (lf 95118293049477) (lf 95118293049477)) (node (lf 9002839869819446395028) (lf 9372080996614564446262) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1827019) (lf 134149546344456) (lf 1827019) (lf 1827019)) (node (lf 3408145) (lf 1153055660864077932) (lf 3408145) (lf 3408145))) (node (node (lf 7896026202252887867526) (lf 98966515908648) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 4094074925) (lf 792718755963994124) (lf 4094074925) (lf 4094074925)) (node (lf 15638241445) (lf 1062977064938602600) (lf 15638241445) (lf 15638241445)) (lf 3408215)) (node (node (lf 26940786663433) (lf 963865983540641832) (lf 26940786663433) (lf 26940786663433)) (node (lf 1630279) (lf 828753601303609382) (lf 1630279) (lf 1630279)) (node (lf 8523735087) (lf 9003074047650059616292) (lf 8523735087) (lf 8523735087)) (lf 139648178307139))) (node (node (node (lf 10000343173) (lf 112163072270412) (lf 10000343173) (lf 10000343173)) (node (lf 3288719405) (lf 1008916279371300910) (lf 3288719405) (lf 3288719405)) (node (lf 16309215443) (lf 738668413341433864) (lf 16309215443) (lf 16309215443)) (node (lf 2089211) (lf 8781541999571487998020) (lf 2089211) (lf 2089211))) (node (node (lf 106505) (lf 819749700382408748) (lf 106505) (lf 106505)) (node (lf 135801968418967) (lf 1135024766727454806) (lf 135801968418967) (lf 135801968418967)) (node (lf 15101304989) (lf 8781478918390379118604) (lf 15101304989) (lf 15101304989)) (lf 3260711)) (node (node (lf 103914386137229) (lf 1135001674567352364) (lf 103914386137229) (lf 103914386137229)) (node (lf 8523341879) (lf 137999850520614) (lf 8523341879) (lf 8523341879)) (node (lf 16040927463) (lf 9076843000750429503508) (lf 16040927463) (lf 16040927463)) (lf 3260777)) (node (node (lf 1400875) (lf 15033958440) (lf 1400875) (lf 1400875)) (node (lf 57729259970569) (lf 1130511270421233712) (lf 57729259970569) (lf 57729259970569)) (node (lf 202317522337840) (lf 8707691956389057855526) (lf 202317522337840) (lf 202317522337840)) (lf 116561320050772))) (node (node (node (lf 10134560903) (lf 918844288233209928) (lf 10134560903) (lf 10134560903)) (node (lf 12282405043) (lf 9371765743541136310324) (lf 12282405043) (lf 12282405043)) (node (lf 1098999269653364884) (lf 6494001586253917896712) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2089087) (lf 127556637229126) (lf 2089087) (lf 2089087))) (node (node (lf 86321931657363) (lf 1144013271600185396) (lf 86321931657363) (lf 86321931657363)) (node (lf 106115288719513) (lf 1135030265627770964) (lf 106115288719513) (lf 106115288719513)) (node (lf 1153045214564942032) (lf 792723703900536868) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3408183)) (node (node (lf 29140078370853) (lf 1135007172125491254) (lf 29140078370853) (lf 29140078370853)) (node (lf 141300197728433) (lf 130852286742638) (lf 141300197728433) (lf 141300197728433)) (node (lf 128108541542600) (lf 129752439291926) (lf 128108541542600) (lf 128108541542600)) (lf 3391869)) (node (node (lf 59926403915789) (lf 7379481350381815316524) (lf 59926403915789) (lf 59926403915789)) (node (lf 1044949476249731208) (lf 1044936279022436408) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 13724936101521842143284) (lf 101166881374256) (lf 13724936101521842143284) (lf 13724936101521842143284)) (lf 98960543219752))) (node (node (node (lf 109960357789828) (lf 123159664312387) (lf 109960357789828) (lf 109960357789828)) (node (lf 93091568025198314593222676) (lf 9372080995515052818484) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1108007568553951430) (lf 7231952413996934955016) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 17249067201) (lf 1071986467645800556) (lf 17249067201) (lf 17249067201))) (node (node (lf 7822230220957683957892) (lf 123158725328968) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1548467) (lf 828747552714588168) (lf 1548467) (lf 1548467)) (node (lf 1925283) (lf 1107982274886811696) (lf 1925283) (lf 1925283)) (lf 3408201)) (node (node (lf 56628003282983) (lf 1144026466008154188) (lf 56628003282983) (lf 56628003282983)) (node (lf 1728707) (lf 1130500274499485732) (lf 1728707) (lf 1728707)) (node (lf 139104127590605) (lf 1153018272636338212) (lf 139104127590605) (lf 139104127590605)) (lf 10939990056)) (node (node (lf 130303739076749) (lf 954868685662224428) (lf 130303739076749) (lf 130303739076749)) (node (lf 112713566560397) (lf 16845946950) (lf 112713566560397) (lf 112713566560397)) (node (lf 13798732086116386390102) (lf 129754184122416) (lf 13798732086116386390102) (lf 13798732086116386390102)) (lf 123156846370860)))) (node (node (node (node (lf 7158066364012550996100) (lf 1144013272338382900) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 131403519221903) (lf 7822230230848925761582) (lf 131403519221903) (lf 131403519221903)) (node (lf 22415261766) (lf 16846323828) (lf 22415261766) (lf 22415261766)) (node (lf 17248985273) (lf 129754720993336) (lf 17248985273) (lf 17248985273))) (node (node (lf 774704907278172292) (lf 116558702772308) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 31339772698647) (lf 123158725656648) (lf 31339772698647) (lf 31339772698647)) (node (lf 2056403) (lf 8781695088973470040072) (lf 2056403) (lf 2056403)) (lf 3359007)) (node (node (lf 101715094462613) (lf 112160655638568) (lf 101715094462613) (lf 101715094462613)) (node (lf 12953559213) (lf 114359612309516) (lf 12953559213) (lf 12953559213)) (node (lf 16443547845) (lf 6493992585651732906004) (lf 16443547845) (lf 16443547845)) (lf 3391835)) (node (node (lf 57727112241161) (lf 900818886352863272) (lf 57727112241161) (lf 57727112241161)) (node (lf 118210990497927) (lf 11141341222) (lf 118210990497927) (lf 118210990497927)) (node (lf 1144045712696983726) (lf 936845490656772134) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 107213927710764))) (node (node (node (lf 11074117765) (lf 116561118134339) (lf 11074117765) (lf 11074117765)) (node (lf 401455) (lf 1008922876441165870) (lf 401455) (lf 401455)) (node (lf 12544308438262509879364) (lf 1044913188003184648) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 14020088513050675347548) (lf 127556503011396) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 149536802701320) (lf 123156846280748) (lf 149536802701320) (lf 149536802701320)) (node (lf 9076653869361651925158) (lf 1144052856703139964) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16980353229) (lf 1062963870664851468) (lf 16980353229) (lf 16980353229)) (lf 3391789)) (node (node (lf 990895282651873428) (lf 900815593455288366) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12953575607) (lf 138001058480184) (lf 12953575607) (lf 12953575607)) (node (lf 16577847527) (lf 1153011674626949142) (lf 16577847527) (lf 16577847527)) (lf 3408241)) (node (node (lf 7181033515) (lf 963880277192015912) (lf 7181033515) (lf 7181033515)) (node (lf 110514274869385) (lf 138002669371440) (lf 110514274869385) (lf 110514274869385)) (node (lf 16577896691) (lf 13960003622) (lf 16577896691) (lf 16577896691)) (lf 15033663555))) (node (node (node (lf 11208351879) (lf 954875276826345539) (lf 11208351879) (lf 11208351879)) (node (lf 16308953267) (lf 963875885453852724) (lf 16308953267) (lf 16308953267)) (node (lf 1761367) (lf 91268592222216) (lf 1761367) (lf 1761367)) (node (lf 14093884496544902529086) (lf 135253218738246) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 86321931657349) (lf 963870386016665654) (lf 86321931657349) (lf 86321931657349)) (node (lf 12953526453) (lf 1144037465016746070) (lf 12953526453) (lf 12953526453)) (node (lf 106994141370981130044981282) (lf 1044925283033743396) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3211577)) (node (node (lf 88255274414891845003001860) (lf 117660630351958) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1153027620231151800) (lf 17181139086) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16040943819) (lf 6494001601647080685604) (lf 16040943819) (lf 16040943819)) (lf 3506557)) (node (node (lf 90673421238059478307602444) (lf 7527082324569524437036) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 13758980235) (lf 1130512371275055172) (lf 13758980235) (lf 13758980235)) (node (lf 139104664576181) (lf 9076626843361478115376) (lf 139104664576181) (lf 139104664576181)) (lf 112163272884264))) (node (node (node (lf 9597722763) (lf 138553498820732) (lf 9597722763) (lf 9597722763)) (node (lf 134702322573461) (lf 123158188703798) (lf 134702322573461) (lf 134702322573461)) (node (lf 1108007568553853078) (lf 8707691939896383438856) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 141304224555201) (lf 135255500439656) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 5838659591) (lf 123158993764428) (lf 5838659591) (lf 5838659591)) (node (lf 1564851) (lf 16845438984) (lf 1564851) (lf 1564851)) (node (lf 1876069) (lf 1062950676659535928) (lf 1876069) (lf 1876069)) (lf 3457357)) (node (node (lf 127005875364007) (lf 1144031963566293078) (lf 127005875364007) (lf 127005875364007)) (node (lf 97926681115941660810297348) (lf 891802896575283236) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1135037413930598604) (lf 1153022670682914852) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 12886147139)) (node (node (lf 8707709976289488486540) (lf 1144019870012129324) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 114912724033677) (lf 1130534361642156102) (lf 114912724033677) (lf 114912724033677)) (node (lf 16577880247) (lf 17181311024) (lf 16577880247) (lf 16577880247)) (lf 1144008874291871788))))) (node (node (node (node (node (lf 1204357) (lf 123158389964846) (lf 1204357) (lf 1204357)) (node (lf 11142112670088899674150) (lf 1008918478260371500) (lf 11142112670088899674150) (lf 11142112670088899674150)) (node (lf 130306960629901) (lf 2056400) (lf 130306960629901) (lf 130306960629901)) (node (lf 16577781943) (lf 9003074054247129382960) (lf 16577781943) (lf 16577781943))) (node (node (lf 7453250302387237781643) (lf 139653010710654) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 103915996881045) (lf 1008918478931460150) (lf 103915996881045) (lf 103915996881045)) (node (lf 1558312547454173258) (lf 108860778528776) (lf 1558312547454173258) (lf 1558312547454173258)) (node (lf 3318163) (lf 17181802604) (lf 3318163) (lf 3318163))) (node (node (lf 100615582834823) (lf 1135024764043100246) (lf 100615582834823) (lf 100615582834823)) (node (lf 1466523) (lf 1071941932593037320) (lf 1466523) (lf 1466523)) (node (lf 7315693605) (lf 130855843512430) (lf 7315693605) (lf 7315693605)) (lf 3457359)) (node (node (lf 1035927981061849222) (lf 105564659351592) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 125908377247941) (lf 1130531060825522212) (lf 125908377247941) (lf 125908377247941)) (node (lf 1957999) (lf 127554355527716) (lf 1957999) (lf 1957999)) (lf 116559172534356))) (node (node (node (lf 4630585349) (lf 123157516673078) (lf 4630585349) (lf 4630585349)) (node (lf 8781505959783715651750) (lf 1008906383766503470) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 15034097864) (lf 1130533264412213352) (lf 15034097864) (lf 15034097864)) (node (lf 135256306679992) (lf 1153049060304551992) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 918828892453707908) (lf 12886147112) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 93696104730989123407855638) (lf 123158994092108) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1810525) (lf 1071934786035892236) (lf 1810525) (lf 1810525)) (lf 3522847)) (node (node (lf 101165338640532) (lf 819749700650844204) (lf 101165338640532) (lf 101165338640532)) (node (lf 16980091061) (lf 1062934733606715404) (lf 16980091061) (lf 16980091061)) (node (lf 7986815079) (lf 8560081965106489327636) (lf 7986815079) (lf 7986815079)) (lf 3318163)) (node (node (lf 57728185999397) (lf 1144013269854748712) (lf 57728185999397) (lf 57728185999397)) (node (lf 1035937878814244998) (lf 1130533259983028262) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7449976881) (lf 9076590809066900946982) (lf 7449976881) (lf 7449976881)) (lf 12886179875))) (node (node (node (lf 1543577607) (lf 15033983168) (lf 1543577607) (lf 1543577607)) (node (lf 106114751783085) (lf 1135030263077634094) (lf 106114751783085) (lf 106114751783085)) (node (lf 117112149942421) (lf 6493992579054663139336) (lf 117112149942421) (lf 117112149942421)) (node (lf 141304224719085) (lf 17181474884) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 12013707411) (lf 963865987970154542) (lf 12013707411) (lf 12013707411)) (node (lf 1515577) (lf 1008922878454431820) (lf 1515577) (lf 1515577)) (node (lf 17114587351) (lf 1153051256375050252) (lf 17114587351) (lf 17114587351)) (lf 3408175)) (node (node (lf 303139) (lf 1144009973333737518) (lf 303139) (lf 303139)) (node (lf 17114325167) (lf 16846028942) (lf 17114325167) (lf 17114325167)) (node (lf 15503777959) (lf 96767089967126) (lf 15503777959) (lf 15503777959)) (lf 3309941)) (node (node (lf 15772016811) (lf 1135019264605519912) (lf 15772016811) (lf 15772016811)) (node (lf 114912455598217) (lf 1062946279485440048) (lf 114912455598217) (lf 114912455598217)) (node (lf 16309182643) (lf 17181229094) (lf 16309182643) (lf 16309182643)) (lf 139648916750462))) (node (node (node (lf 1122313) (lf 1135019269370642508) (lf 1122313) (lf 1122313)) (node (lf 64325255864357) (lf 1008918478797242420) (lf 64325255864357) (lf 64325255864357)) (node (lf 1540295949585891350) (lf 7231916385199915925512) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 9445881521099733975230) (lf 15570960488) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 117110136316053) (lf 112163072180300) (lf 117110136316053) (lf 117110136316053)) (node (lf 499755) (lf 85221681725448) (lf 499755) (lf 499755)) (node (lf 1876131) (lf 1044926382545371174) (lf 1876131) (lf 1876131)) (lf 3522875)) (node (node (lf 1026919682631049378) (lf 963880281889751112) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 565315) (lf 16845537300) (lf 565315) (lf 565315)) (node (lf 8389501005) (lf 1153012775078117412) (lf 8389501005) (lf 8389501005)) (lf 3441023)) (node (node (lf 130303739125901) (lf 864791195556429868) (lf 130303739125901) (lf 130303739125901)) (node (lf 59928551661581) (lf 1130531062973005892) (lf 59928551661581) (lf 59928551661581)) (node (lf 16443547829) (lf 1153030368069730352) (lf 16443547829) (lf 16443547829)) (lf 139648916504616)))) (node (node (node (node (lf 1204359) (lf 819754099167117364) (lf 1204359) (lf 1204359)) (node (lf 97318524510375) (lf 9298122878036193493036) (lf 97318524510375) (lf 97318524510375)) (node (lf 8707854109071898132620) (lf 134154378502260) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 17249001717) (lf 107764488110136) (lf 17249001717) (lf 17249001717))) (node (node (lf 95118293049483) (lf 94568470216748) (lf 95118293049483) (lf 95118293049483)) (node (lf 6936804533563976614036) (lf 9371900852629469298742) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 2056413) (lf 127552476479496) (lf 2056413) (lf 2056413)) (node (lf 3547567) (lf 1153051262549065832) (lf 3547567) (lf 3547567))) (node (node (lf 819738705199775878) (lf 1144052854018785404) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 2056347) (lf 698139315498287116) (lf 2056347) (lf 2056347)) (node (lf 15906709733) (lf 15973073006) (lf 15906709733) (lf 15906709733)) (lf 3391829)) (node (node (lf 22542605918217) (lf 105564793585704) (lf 22542605918217) (lf 22542605918217)) (node (lf 8412634141899923931268) (lf 140748495478820) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1040495) (lf 17181212708) (lf 1040495) (lf 1040495)) (lf 138549405089916))) (node (node (node (lf 4630683653) (lf 109964049014856) (lf 4630683653) (lf 4630683653)) (node (lf 8781505959233624260750) (lf 1135012670891589678) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14430150867) (lf 1130538762373087342) (lf 14430150867) (lf 14430150867)) (node (lf 1024123) (lf 1153052358839484472) (lf 1024123) (lf 1024123))) (node (node (lf 11678113930) (lf 15033630760) (lf 11678113930) (lf 11678113930)) (node (lf 101717107859607) (lf 1135023667215827028) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101305045) (lf 8707610877302113878028) (lf 15101305045) (lf 15101305045)) (lf 3309861)) (node (node (lf 1286299) (lf 954857689472204844) (lf 1286299) (lf 1286299)) (node (lf 1564735) (lf 137998642561044) (lf 1564735) (lf 1564735)) (node (lf 7986798663) (lf 129752305074196) (lf 7986798663) (lf 7986798663)) (lf 3309923)) (node (node (lf 57727649128457) (lf 123157516566568) (lf 57727649128457) (lf 57727649128457)) (node (lf 57729259987013) (lf 828759098861748272) (lf 57729259987013) (lf 57729259987013)) (node (lf 1657385143260479536) (lf 936849888703348774) (lf 1657385143260479536) (lf 1657385143260479536)) (lf 109962102800456))) (node (node (node (lf 4764917767) (lf 139650862964862) (lf 4764917767) (lf 4764917767)) (node (lf 12886352044) (lf 7379517383576880857140) (lf 12886352044) (lf 12886352044)) (node (lf 134704470204565) (lf 8560027915313891016712) (lf 134704470204565) (lf 134704470204565)) (node (lf 9445872513900345000124) (lf 1153051260133146692) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 7748434236364146507923) (lf 900818891721736244) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 106115288719541) (lf 1135030265090900044) (lf 106115288719541) (lf 106115288719541)) (node (lf 1153045214564942032) (lf 10067492886) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3522863)) (node (node (lf 1400995) (lf 900819991501799478) (lf 1400995) (lf 1400995)) (node (lf 141300197744817) (lf 138004279705704) (lf 141300197744817) (lf 141300197744817)) (node (lf 13282128667113555558440) (lf 108861718052886) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3187075)) (node (node (lf 26941055082509) (lf 138553498501160) (lf 26941055082509) (lf 26941055082509)) (node (lf 936859236700815496) (lf 1130512370469748792) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 68727329169461) (lf 1153051258119880742) (lf 68727329169461) (lf 68727329169461)) (lf 107213926793256))) (node (node (node (lf 110511187370117) (lf 123159530987604) (lf 110511187370117) (lf 110511187370117)) (node (lf 93091568025198314593337380) (lf 9371900851529957670964) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 135804116164759) (lf 8707655911099364409352) (lf 135804116164759) (lf 135804116164759)) (node (lf 141304359002337) (lf 2097360) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 7822122132367603810436) (lf 139650862874750) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1007659) (lf 1130494775062216712) (lf 1007659) (lf 1007659)) (node (lf 1892515) (lf 11812323376) (lf 1892515) (lf 1892515)) (lf 3195205)) (node (node (lf 1368103) (lf 963882480913006668) (lf 1368103) (lf 1368103)) (node (lf 1614019) (lf 747687708499165220) (lf 1614019) (lf 1614019)) (node (lf 139104127639757) (lf 8707655926492527198244) (lf 139104127639757) (lf 139104127639757)) (lf 139651063988259)) (node (node (lf 103915728511117) (lf 9371765739143089799212) (lf 103915728511117) (lf 103915728511117)) (node (lf 12249124504285601153036) (lf 1130537660042870852) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 2023543) (lf 1071971072335527984) (lf 2023543) (lf 2023543)) (lf 105564660326444)))) (node (node (node (node (lf 1335435) (lf 123157382455348) (lf 1335435) (lf 1335435)) (node (lf 131403519221927) (lf 6715425586424339398702) (lf 131403519221927) (lf 131403519221927)) (node (lf 183625824419910) (lf 16846258284) (lf 183625824419910) (lf 183625824419910)) (node (lf 17249001657) (lf 1044949475108126776) (lf 17249001657) (lf 17249001657))) (node (node (lf 112710479093893) (lf 12886179992) (lf 112710479093893) (lf 112710479093893)) (node (lf 9002857884217955877012) (lf 918844288031883336) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 2056415) (lf 135249057988616) (lf 2056415) (lf 2056415)) (node (lf 3457297) (lf 1153055660998295662) (lf 3457297) (lf 3457297))) (node (node (lf 963870386017198214) (lf 100066027552808) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 8389107765) (lf 1130500272888872972) (lf 8389107765) (lf 8389107765)) (node (lf 16443613413) (lf 1071984264193359976) (lf 16443613413) (lf 16443613413)) (lf 3424599)) (node (node (lf 57727649128487) (lf 123156979630120) (lf 57727649128487) (lf 57727649128487)) (node (lf 5839069255) (lf 1130504672680280102) (lf 5839069255) (lf 5839069255)) (node (lf 140203773485231) (lf 1153051257985663012) (lf 140203773485231) (lf 140203773485231)) (lf 10940022824))) (node (node (node (lf 11074084997) (lf 112163071557699) (lf 11074084997) (lf 11074084997)) (node (lf 3288719405) (lf 9371846805035894243374) (lf 3288719405) (lf 3288719405)) (node (lf 14430134419) (lf 747675612596191240) (lf 14430134419) (lf 14430134419)) (node (lf 2056435) (lf 9002902928456405270596) (lf 2056435) (lf 2056435))) (node (node (lf 3288440841) (lf 105564660236332) (lf 3288440841) (lf 3288440841)) (node (lf 105015642742935) (lf 1144031965982212182) (lf 105015642742935) (lf 105015642742935)) (node (lf 14832804045) (lf 8707745985290935238668) (lf 14832804045) (lf 14832804045)) (lf 3326247)) (node (node (lf 121506572181645) (lf 1144008873822109740) (lf 121506572181645) (lf 121506572181645)) (node (lf 516143) (lf 96767426281520) (lf 516143) (lf 516143)) (node (lf 16577798375) (lf 9003074038853966594068) (lf 16577798375) (lf 16577798375)) (lf 3309929)) (node (node (lf 3154485291) (lf 138551351017512) (lf 3154485291) (lf 3154485291)) (node (lf 1477220814650114056) (lf 891809493645049904) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 202317388120112) (lf 1153022670817132582) (lf 202317388120112) (lf 202317388120112)) (lf 117658684194902))) (node (node (node (lf 11208302727) (lf 123158725681224) (lf 11208302727) (lf 11208302727)) (node (lf 12148170899) (lf 900825490670551092) (lf 12148170899) (lf 12148170899)) (node (lf 1098995421161226388) (lf 6789149491433807593480) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1720444884832141422) (lf 129755660517446) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 99516071190675) (lf 900819991233364022) (lf 99516071190675) (lf 99516071190675)) (node (lf 12953526455) (lf 1144037464882528340) (lf 12953526455) (lf 12953526455)) (node (lf 140752589668560) (lf 828752500919566372) (lf 140752589668560) (lf 140752589668560)) (lf 3424567)) (node (node (lf 29140078338053) (lf 109964048957512) (lf 29140078338053) (lf 29140078338053)) (node (lf 141300197695665) (lf 130851414171758) (lf 141300197695665) (lf 141300197695665)) (node (lf 16040960235) (lf 135249997512726) (lf 16040960235) (lf 16040960235)) (lf 3416479)) (node (node (lf 90673421238059478307651620) (lf 1008901985585709100) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1663051) (lf 1130533261190987832) (lf 1663051) (lf 1663051)) (node (lf 16980549875) (lf 8560118009296671146032) (lf 16980549875) (lf 16980549875)) (lf 100066497314856))) (node (node (node (lf 900803497552822404) (lf 123159665205334) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 101716973740197) (lf 900825490804768822) (lf 101716973740197) (lf 101716973740197)) (node (lf 999917328870719638) (lf 936849886690082824) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 141304358772929) (lf 140753327751276) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 7822230220957885309060) (lf 1135017067461705800) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1548459) (lf 1130504670667014152) (lf 1548459) (lf 1548459)) (node (lf 1990851) (lf 140749300678704) (lf 1990851) (lf 1990851)) (lf 3375437)) (node (node (lf 88859811084653856798556166) (lf 123159530668116) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1613893) (lf 828752501791981604) (lf 1613893) (lf 1613893)) (node (lf 139104127590573) (lf 101166076067876) (lf 139104127590573) (lf 139104127590573)) (lf 95668451606574)) (node (node (lf 6936768500368374268044) (lf 963875884916981804) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 130305886871693) (lf 1130531063107223622) (lf 130305886871693) (lf 130305886871693)) (node (lf 13798700558169410289718) (lf 130853695766576) (lf 13798700558169410289718) (lf 13798700558169410289718)) (lf 123156845584428)))) (node (node (node (node (lf 1089541) (lf 105565331415094) (lf 1089541) (lf 1089541)) (node (lf 131404458746023) (lf 1008905284254859310) (lf 131404458746023) (lf 131404458746023)) (node (lf 123709085556937) (lf 16846340214) (lf 123709085556937) (lf 123709085556937)) (node (lf 16443580601) (lf 130854232637496) (lf 16443580601) (lf 16443580601))) (node (node (lf 918820095354028164) (lf 117658214400086) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 65424767508519) (lf 1135017070146060360) (lf 65424767508519) (lf 65424767508519)) (node (lf 1728667) (lf 1153049057083326472) (lf 1728667) (lf 1728667)) (lf 3408159)) (node (node (lf 101715094462601) (lf 15033663528) (lf 101715094462601) (lf 101715094462601)) (node (lf 12953559197) (lf 10403020812) (lf 12953559197) (lf 12953559197)) (node (lf 16443547813) (lf 8707601874500905631764) (lf 16443547813) (lf 16443547813)) (lf 3440987)) (node (node (lf 31339370061861) (lf 918833285130780712) (lf 31339370061861) (lf 31339370061861)) (node (lf 127007083520135) (lf 16845684774) (lf 127007083520135) (lf 127007083520135)) (node (lf 131407344877742) (lf 96768163708966) (lf 131407344877742) (lf 131407344877742)) (lf 95668451639342))) (node (node (node (lf 13221601413) (lf 117660630409302) (lf 13221601413) (lf 13221601413)) (node (lf 3288703017) (lf 9371900848231422787630) (lf 3288703017) (lf 3288703017)) (node (lf 12544200348022960848916) (lf 1062927586512699400) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 14020088513050675347516) (lf 129755526299716) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1543675923) (lf 1144008873553674284) (lf 1543675923) (lf 1543675923)) (node (lf 9076653869361651925142) (lf 1008918480139419720) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14832738461) (lf 129751768203276) (lf 14832738461) (lf 14832738461)) (lf 3440941)) (node (node (lf 990895282651873420) (lf 918829991964803118) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12953575599) (lf 107762542559300) (lf 12953575599) (lf 12953575599)) (node (lf 16040911047) (lf 6494001593950499291158) (lf 16040911047) (lf 16040911047)) (lf 3457393)) (node (node (lf 11745468587) (lf 1135017065582231592) (lf 11745468587) (lf 11745468587)) (node (lf 128107132035271) (lf 11812429872) (lf 128107132035271) (lf 128107132035271)) (node (lf 16443662547) (lf 1044949473900167206) (lf 16443662547) (lf 16443662547)) (lf 15033983132))) (node (node (node (lf 13355835527) (lf 963882476215304259) (lf 13355835527) (lf 13355835527)) (node (lf 8929043885775664726162) (lf 123158188687412) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 65426781003799) (lf 8560036922513145774088) (lf 65426781003799) (lf 65426781003799)) (node (lf 141304358953199) (lf 17181491270) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 99516339658901) (lf 123157517369398) (lf 99516339658901) (lf 99516339658901)) (node (lf 12416622745) (lf 9372081014206750490710) (lf 12416622745) (lf 12416622745)) (node (lf 1892581) (lf 1062939681543258148) (lf 1892581) (lf 1892581)) (lf 3277113)) (node (node (lf 88255274414894044026257412) (lf 15033958556) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1153027620231151792) (lf 1130493676355878932) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 16040943787) (lf 6789149506826970382372) (lf 16040943787) (lf 16040943787)) (lf 3539325)) (node (node (lf 97318390292645) (lf 7822230229749414133804) (lf 97318390292645) (lf 97318390292645)) (node (lf 1053954476615417994) (lf 114362363895876) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16980549861) (lf 1153022671488221232) (lf 16980549861) (lf 16980549861)) (lf 117660831105064))) (node (node (node (lf 11476770955) (lf 138553498501187) (lf 11476770955) (lf 11476770955)) (node (lf 103916265447589) (lf 1135012671428460598) (lf 103916265447589) (lf 103916265447589)) (node (lf 9076798001593970114710) (lf 1153022668803866632) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17248821441) (lf 17181769832) (lf 17248821441) (lf 17248821441))) (node (node (lf 5838921751) (lf 1144026465739718732) (lf 5838921751) (lf 5838921751)) (node (lf 1564843) (lf 1044920334828765192) (lf 1564843) (lf 1564843)) (node (lf 7315726437) (lf 140749837549624) (lf 7315726437) (lf 7315726437)) (lf 3490125)) (node (node (lf 127005875298439) (lf 138553498763388) (lf 127005875298439) (lf 127005875298439)) (node (lf 97926681115943859833552900) (lf 1130512369127571492) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1135037413930598572) (lf 107763145932836) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 109962102767688)) (node (node (lf 8707709974640019669132) (lf 7896107278036934131756) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130306960662733) (lf 1130537660177088582) (lf 130306960662733) (lf 130306960662733)) (node (lf 17114783975) (lf 8707908134668730171440) (lf 17114783975) (lf 17114783975)) (lf 819750800632234030))))))
set_option maxRecDepth 524288 in
private def p25034 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xbdc1124f7b853a05e2235c36f007e11aa080c1491ef502fe05f81009e8308547a04fd589da13bc00e446b880a0e3a0f1c46b0949020e10881e3010607227e9c10b02553d862fc84fa8e970eec2aa46e98dd21d2a324c57d0b0219247b046f1829a061a343c6870de13dee2988f7a9fa3155c2c04fcf8562061a7e6c367004e0df27e5c5570b3d3f260e383109f8f04d407a4fc5829214c415181789f87052429981789f8314ec7a44fbf840602ca7dec21d015d07860f781e1062111f624a840888f711ec249847c9e37019478d4fbb885e11e22d1c36f0b451ce615187389f7314bc23083988d273ea4025873700d60b0e393869285830b0417e82c28db7051c36d473982921ce27dbc0070006043a7dac00302211ce6295804d02f10e8e1b883a28d371ce434d429980be0e9a14ac29905ea0a5277cc4af0ea3130c268474980ca3be2396c0e1097611522c2c41f0b0917d626e85f50e5a1d443a44117891e12241a286668227045c00781129e8f180c7a34fb3829600f40b24fb1818a03b22c2c4af09a1160e2c284e10b053ebe20f84b108253eb631784ad011a3d742b681db1f571d6c360c7410d811b0e37586c29f5314a42a74fa78c1e11527d2c1b704153e8e290816c888f111c2524fa18b1e3e7e12186889f3b01f404e4f9b86860aea7ccc0c502213e5e2c98d069f2b082c761c6311d85056e0a3802903aa056a7c9c0c501e53e4607582929f1f01f40544f8d80fa02827c2ced70622171412f4def9bda37bc2d28dea81b7036c7c24f8b8cfe135a1f8c33f07e13e2605681c100fa07fa26cc36f095e12c41c944d789b2122426b476d8eda1b9e17886eb0dcd3e1e3b386d78e9a1b5a7c2c4bb1d3904fe097813e9f070cfc2ce4f81826604bc04f4f7f80fa02aa32fc65f0b353df60a781c100393dee14f81789ef30cfc1ac4f77802213ea7bac36900a20e623a2c6ad0e721d127b9c25506213dc60a6854109f53dbe2d0873097b706fc1124b6997b609945b44eb5887a1d64388c74d0e211d3e3178eb486f70d9c1bd46f38e9e1bca7b6c4910946102a7b5c29f13553da60a3815a8c7f18bc31f4f6780aa01ca658c0b5017632c27b2c2250b3d18f6317863c9ec718bc18b863e9ebf18dc7af4f6183c60c427afc5bf09491b6e1328505005a0572358c2cb0d621d3c36d40a7818a03ba051c0a3000a029a7aec3190ada190a328c6350682131433b86670a7a0c8425986510aae03da7acc4c51eb10fc60df824704550fb61f6848307e13d6e25685671d693d6631a8677068219a21b1c4bd0ca103de319864f0ca216f428b84fa81e303c400380f686c3052c01b851f050605aa03dc36305e60d8203cc07b000601e27abc04307193d5600a800f01553d4e2ae83de8757018c1d54edd848e3b721d5c37108e6150c1d54f51868e19aa7a7c51307153d3628a85549e9714140ad4f49829a0abc0c34f47868a19927a2c445089612927a1c53b030d3d060a6853b03093cfe2f486269e7b095415e4f3b808603ca36ec6ab0db919ae31a866a8dbf1ce436f4f3986de052c022801c9e6f10bc25244038a32100c1c94f3587f6108a3a3cf310a9d1a1e34387469e672d645aa84a49e631aac3994f2f8a4201141c74f2d8e4e1bc2355c7510d553cae1df8f298a723c8a043c133010d3c9e109820f06213c9604280aa874b0dc41d24f2386e20e9a78dc3711e353c8613d851f0b8217b278fc4191d831a3435147079d821c1a78ec5570b353c6e2a383a69e3315140c34189829a062278bc0c5021d3c5620f84d09d3f12d474f4f13865204f2788c0d901ca007209ec4bb02793c3e25b84529e1b150c785c37107553c261b8854707553bde0978ef69e0f05342a381889e0b12c420f840a9e0719cc33a866d15713c06190835e9dff0b844594ef5825e3bd2381c7630e053bf6258840a9df718cc32846ef8ea21bba77cc547030d1c4e3b187128d1b1a3438346bd8eae1af2345c68b0e2d3bbe0978eee9def12fc77ac31f027d3bce37887270d5d3a8625f8ea09ddf130477746658c6a1992778c13301553bbe196813e9ddb155c2bf47618ec216ca775c6d30e9a1d62774c53d0b353b9e0df82269dcb13ac278859a9dc7137c270859a9dc316d43b0c7610ec61cea39fc68d0e7d3b7e75587528caf18c42c786569dbb0c741ac4ea585b63a92162c2c51db70c141174ed9812e04fa76bc14f02a20c4276ac1bf03f91bb6358874f0dd93b4e17b822e9da30f742524ecf8c660cac2bd86529d9b014c03a800501553b2e02d80aa8da31d5c3684ec986e60dd42524eb39d6616da753c56903b51d5612a8691837e0c8c18846898c5e0c642b485b30e761cf434886890e061d547534ec7864a3b1606f8e9c8e5704fc09d832501e51b3e073812c8b4714741c845a18e9e1ac2058c5a109d2168a057c0af001a02c2347c68f0d9d196e318865a8d071a0c39584dc9d873af432d4ec18e821da275fc10702553af63b486cb8e821b2a75dc20b0e761b163b186c49d73031400e4eb7885e115275ac5b30c863ace39e8eb18eae1d52757c05301551a763b1869c9d5b1dac352c7290d493aae3b187609d531d843b486910d1a1d4c3838ea78c86120c20d4ea586360d62751c32303f13a86097809b1d3f0ca409f413d825e038409e4e9d825e04f274dc3db08113a662b0830b0949) (q (ReplayFast.packedGroup 6 0x14840229084a1ab010428f828d02d5434e38a8462a1a300fc1c650a58a0a4292867c521008a0e4a7a9c0811ea54336013806aa19714942a750c9808a0e42863c357049d430e28190c2a18b144c1e28728a05b010c8164729807e1ca2861c37d06f612a421690c187de1bf438d50bf8a2a42f6140816aa16f099c85b50bb80c63ca285cc50d06f542be29c90aea16f142c0ae50b5878a1552859c3db0ac142c612a82be8dbb1b74165418780ca061a857c3bf053142b629c8554a157018484350a98a8e0612853c3250271429601481cf1ed1428e017826502b9428628f816aa11f00c41d7908f02b9427e12a8343057d42762448478a137137c791509989be05a284bc3231da9425608280cea127015403bc11f00ed424628a8168a11f1aac3998fa8a11b124c268508b84ca1b6c844c6dd0599421e29d8515210b1bc40c2816b0eaa05a2841c52102d5420618e835905fe07f283fc039078e01d283ec52102d141ee0f58168a0f3015408f8070a0ef00dc0b247478db614143a3507580b20f0c03a46e980b21ba2839c039079201d2838c2c705820a744d6504381be0c9425f8e9c8dab014c7bf44138daa0a9a206c40d091a104a81dc5a120763e8c00a9042a07714cc02885a11f7e05227adc2211eb534ee81d8d3aa0df175c27d41e785aa0d620e4c1e70ab60722836c33d06b541ae12a828ea0d315140c25067838e13ea832c31b0521418e2f485e7072541862278392a0bf13a42be41c980fe072282ec5e908a1416e29a8fcaa0b312fc81e50578406092282ac1cb0491414e1a28310a0a33b94306504f8966192a7bdc04d1ef5413629f8f0aa09712bc2295049895e1292823c5030a9d41162588408a0870a6c08a50418a02153a81fc50906f940f618f8e9ca07711846c6503980ae01d281bc14d0a821bc400e903584b6033a7d6cfad1af2357c0cb8d68a06712fc09d5031892a1342817c0571eb940b622785a2a05701641d2502980b23aa2813c53b0aa940961ee808696fb2df45bf84a4858b0d0c16250238a1e1552088c055022116f631585bd0c51408628c838ea03f14d42aa86731dc5407602a8074a02f3b8c7f44ff58cfe01ea7f3c5351e393f8e33984d69f7312d409d4fad9f5a35b40c98d629f5b066c0d68d5c9ebb085c7adc54103093d2e30d807a9db3151c1d44ea98a720ea2324c5170c913a9e3178ea89d333b247fa469387661a4a3b1c62f1eb51cae097872a820314ac080475780923f9a3a6c3191f591d0631c8e988e5f0c64753472986de405a393c03300e11c9602980708e470da47dc472180a23f8a38fc1471e951bae3178f5c8ca319447ac4645897e3b621ccc62f0c89057e0a3815e82bb051c0ae437f86ce0dfa0bbc369073105260a481768cbb18c432e46598c621962320c62f0c81190e31786428d4f1bac35346e38e521b8a384c7290e111bfe39486fe80031c9c00046fd8e821bf234bc7410d2d1b4e3a686d28d731d3435c46998eae1a62342c7570d091be63ab86f88dcb1d8c37240c38ec6030a26ec72f09b9121e39284868e3b1c7c243471b8e42121a372c71b090d1b8e39184868d331c7424342f18dca0bc2342c6e305e1030e34c80c280031a14000501b89e215fa7eec12f1fb93f0e29f83a29f4701447e1429986e20a62283c14b1f45056e283815a9ea70dcc7a943638c660d8a36dc1a70db53d5e1b78f569dbb0cfc76e440386de100a7a7c36f1e9d3d260308f48a03314ec7a64e9f825e3a7a067c131019d172631b85c88393053c0e446638c6a198a333c6350ccd19a631a8668830b05340c24183829a060a1efc37307bd04e60978138827704bc09d4141825e05020b6c14b02d905ae0a5816a82cf052c0b34169829605a20c0c14d03010e361b7838c87270dbc1c945618c721582327c6330c9d1936319864c8c9718cc32543a986e20ea212fc15104bd10e61ba843882cb052c0b246538c66194a1c7c36f071d0e2e1b7838a856301841584fef8a863fba7e0c0611f81020e0a780829e8301747a04f0780ca3c1a797c36f1e5d3b3e25e8ecea02f0ff41c75015803a13b40c25013885e11d2808c055006a046c0384f6f8b7a18320bcc52b02923dbc0bc500f84fa0c42100c057029a08540c241fb83f60bdc100500d80b23c2a805c5431e45402600a809ca00f0164802c53f1e45400e2ab857c88d71464235475586861d52800c5410b353f3e02b8fce9ef7066c7bd4fff891611d27fec3dd081d3fee2638f509ff3015c0384717890e1c5c2334101833604047b7cf6f0a9d3fde0388f19800a02b2158c14d05723c62156c14d056215140c14187829a061c0c282ad1e4d3f3e0a68fce8e1f1d5c3874ff59ebe129406684389fe707cc1274f0980ca3c22226c0c90949111e226844686fb0d9c1be4f7b829214ac7bd40838ab6020a3a4c14d0e911c5e38b874d0e3d1d2615787489f9f15147e7465f8aae197a7f8c5590949078e23881e29fdf0dc4031847307513fb625b84549fd714e41d3c37100b20e9a7f4c5350aa9174e284843b0ba53f9e0cc829f0d620402370c7630dc20bc27f2c4f10b3d3f8e14e8fc28dd30dc429c83c3074d1ade0a687488bef17dc37486b69fc318241604f43823601da22dc14d1e85115e22b848b08b53f7e304847a87230dbc1c84fdd897604ea7edc4e10b3d3f6618282249faf) (ReplayFast.packedGroup 6 0x135c478833f080228dc4b385930d122b12375c4130dd6253c15484131f422752512c56912d70cec36c494f9356253c4b549ab864219f4878494f867a2992375c33b0552104c4ea86eb0486253c18f813d096a43dc74e8a830112037c527831513562a1433e89670ac628cc19f8a25036e16448b7820b0d8a1aea4d5c3150ad212ac321875b0d8207740aa89aa8dd7163c3755181867e299618f8a3385c219fc1ae4a03867e26f617091708dd70aa420989d514061baa4b3c3211df5259611889b08dd71bac3b2865a8dd73ac44b384c3137a129c25a84b1096625ac3758964937b19fc26949678da222645198967063e12d474e80d101be2994129867f062a0cfc1ae82c7137a05541364a038552104c4ea81b7046e27fe19d8f9493d3122c23c49d592560c7c25a917f140619fc878910f13d20cfc4ea85911132441c4ff4899867617cc44c517f896a440e33b8d5a9feb0c6c16d835c8eb301740c0444188821d62756c5910cb70cec32d4d5b898a134a47cc3410ce20d7236cc58f0db123de06f813891eb146c0b448f38c1a18a246bc20b2206106a467c67d1df5230625686428b87170c21c48b99f56190a44cc0ff0cba1e0675681448827104c33f88f48dc31b8435d81d68eff0b741ae46bf80c20602209c8990552104c47a4651862a1942209c31f224a235c19984b521ee441c74e8089022623cc06880ff115222e48bf910711e6449446b8241082623dc18c8651119e0b741ae833f0682230447c85910162356a328c2530592055413686bf03b9104e3c0877f0ca2193c47c85cb0bc617cc467825305920c547fa8412a2ff158c2b48efb11ed45f66ba8e0922f7146c0b351798b26082a178c17106660bc43658206a2ef1a943665175895e441a8b9c335228145c618f835c84eb077435f8274a2df06dc11b81daa2db15b42568398a2d70cb477d5169898a19cc2695167895a1baa369c32d02791afe36986be9feb1af43688ff487df0f641f7514f898613527fac1db05da09c27cdc679222d3e1e28b8fd09537131433544418e22110254cc17b1f352a5e2ab85170af9079e19e81e693630b847fa493d862e173c3204833863a44f4753482f8b221d8a154c2a91f0e239454e89571e262a647508329106620bc25a91511d3a034406f8a57127a2a7c54b8a9b021204ac02c89b10b9e3f7c53b82c9229d2a5e2e7862f152d45963a98eab22c52a5e2168a9709520f64372870d0881458e19d9140a2c31254207515f881e102c8aec519072145661299158927b0ca449e515b8ace18fa89dc49b081d3e1e89d82a911ca0b7c52b8a9d22ba172c7c38a9f0b9e456a7c3c32b0cf212cc32742a78be60a9c7c38658a2bb45741948956a2bb2a748ae8a9f127b19e449e515d858e0b7c52b914f22b72a64789895687d30f641f4514f84a6453c2558eeaa2b3173c775515781ce11528a8c4b522a14556262866f09a5454e2b383e8a2a33a7c74e803b011e035400e514f81a2255c1948e9d096a2a72775c3171dd619028a6c145054e452e36b86a0a29314741c751478a82060a89dc2a9227623928a2ceab0cb510ce21980cea287063c6d051418b1e196a89fceb10c8144ee16c8a76a26b44e40fb491b868213141ae86130ccd0aa6154891b226a0c7433f913b0682443a89dc2a9123644d433f896d1d4223c289acac3068219d418e910f85c20d7248dc31d1236443c76e913b226a19ec4b4913d9dde13040f98efaa2773b7403d867b226944e628d816aa26f037c1495135867625a451a8ac11d42164411e9129157d443e17082a89d870c74123910e9cef10bc23b42a582e20a9248dc2a90cfe39dc48d493d89663bec2bd88f092370c74878833b129e0b8403d8edd046224f448d859102e23b0c10651338966441a898c3d9083544be818840ea25b017400e511b8b221d82753c2e100f539de750867f11e3108c26b42a9863a0aa444c88f51d4243dc25a81f30cfe23c477d88f70ace108c73b42a991ea0aa444c46d99d4e196a154c31d096a19fc88d88f906be01ec19f833d1182235c2c8823d058e0cec16e9107119e22a4479825302e203fc2f982a9041a1b2c36c512b868219d41af4f1780c63c5a894c5670ec31d8432d50518a7a4142893c33d05ae0d62892c33d05ae0d72891c5430745117e318859508361c14385868d0d321a9c3b4814508be1972890c3d9223d3c7e07f83971e3e0512775ceeb04e1447e32d8707083544762178450a2370d0433b835ea23303ac74e51178bc6193a88ac6e30ed5444e388843ca2231784327510f867e0d7a886c4b52079442e2f98658a21319fc88251078986134a882c4af09a5440e347870a8ebb150c1d346ff8dfe1d72880c04102c943fe19d81450cb203e42f782bea1fb15b466350fb8d1a106287cc51502cd43de25a8ef4a1eb12d409f50f380c60e92878c33d05aa0d72814c03702d10f0e1e190288dbb42dc13386dc9c9b14442898e4c826f00ec07a812f026e129275cc05b1d7143be2998148a1db031c12f50eb844202ca874c03b0141439e2628666a1cb14d47a6503f887640fa871c41b21c31a3438d47218e420a743584f5b80ba3d6a86fc2c30e6e4376295854ea1b71b8435d81da9fcb13ac7f250d9807a05a286bc51f02cd1d2e289874aa193148486450bf808242fa2e0c5c104bd3f1e01d8fc6a10b))) (q (q (ReplayFast.packedGroup 6 0x2f8460883af17e5074e28c8039078e277a0e7c1d3177e073c0a5814d0ff604bc3cb41cf974a2efc3cc8037039e02e458941cf8f6a0be41858ba50f3200dc0fb8bbf025e2c7c0e789108f6b2e943cc80370f6a2efc0d18b1301722efa3ccc1d3174a2efc098812f02660074272879900e21eb44cd82f906023a940f3816b0de21fea3ccc12f0f311ed60e98ef11699074e3da8ba5177e074c18582f909320c0428783cb0aaa14d429d85371336089c335803716a207dc5e389d91332260c2c78b29039e2e2a4ecc30b0602089c12089d90b1e2e2c0c58ba897a319ec1af47b58f6a2f447ad8b4297a32f445df8c0d0b523022607c53b20452f4618583010f6a14ec6144b65806a049a58ec30b06023efa3dacb9b174a2efc098812f0922127c0998b1d032e062c0c98c091b0a2f440a58f39006e42fc1b0801d17be2d94607845908761ed258ecba5026204bc0998b1d029600dc3cc801c963b2c745df830b05f207dc6c281cf025e24428cec3af055143ae2cd86210ccd42d60c98af4a14b175c32750158a1e0c1c24f855709f6187c30c85c88e9714e43a54fd58b1e3cca7dfc22716a12c66010802716313d960d081ab16ed30a67788c2584560612605c66d0b350a36020828c97f32bec5f8cbe107622fca5f4c3b517c12e9658f8afb016e2efa3f4c7e916912e2629e865e967f068c8524b2d80863ec2595c04b02ed2c9e2ab8f70964714644ef4b0f89d21602581c5030a0a2ecc0228b7293bf0fec1c7499b826204cc7ea47cf87961552102c29f1335074e5df8c15040a0be418581fd094612444ef87cf161e00e42088b2303a62f7c1e591a083a7074c5814b23892200e425184110f9e074c5918b0387ce2c0a591c03908462f7a587c9df15f52c0e097892c8f9f2b9401c8037006a2c9c2d58b230f9e186c59647cf961e2c4c58c82f909220c1c24f8b2b052e11643e749df816e2c7a3f8c621171d1fa609990ea8f9f10ec13589de8f3b0abc7db40bf808e02fa102c2f9061607f459f87cf05f20c2c0fe8131060204cc3f88be9040a089c0a6801d164e04bc3ce4205964e04c409987e9160630a41028ba5029a4052581c7e9026602cc0988133178e053400e836f16052c9e5c4919d164d2fa63f887cf05f20c2c0fe84a302620c04248813308220dbc00e814d044e2d445e387e9161a2e260e781d317112f1e25184990922127c59982051e652d4609980b28fe31f3c17c830b03fa128c0988301092204cc5e38b150fe210441b7801d029a089c0598b368f9f0be418581fd094604c424881330f9e2f1c58a8b5116e607543f8840f08220dbc00e814d172213bc27387cd032242d45e147f196e6075409881330fe20f9c5dd8bb306de00740a684e717220e3c1e38af1031e1f325a8c2f9061607f459fc13102662d423e7c7cf05f20c2c0fe813102662cfc0e881d316a22c4a5f2c30b06023d925a8c1690296139400e4b3f85f20c2c0fe8131025e04cc59f879d00392cfe097879a8fe304c409987f10fe60072581c7f3167e0f9c58647fb8ff6068c0cb8b6e8ff72e140c58ba08fd73bc411247cf85f20c2c0fe87cf026204cc5938ba50fd600740a58b89039e062c3e647eb85f20c2c0fe87cf174a2c9c099836f06e22fa45fc802b0a6601443fd8b89039e14340c58f690fd61aa23fdc4e502d11fae2d081491f7e2d423e7c1310266053400e84e50fd62c9c3e7816917111f3e2728541039e302c3fd8c250f9e06842aa83cb16051f3e0e787ce8ff7068c3e747eb8922128c1b78411233e07443f98be50fd61244251836f082207443f98be505f2159c3fd8b2c97cb07441b782f909220f9c2d58be50ace2fc43fdc7fb0c36194a8cfc4e506de467c0e987f307ce05a45bd51a18b562f928cfc16916251fae2d58b228fd304c409987eb0fd200728cec1d11625466e2a380652109466628c851708a13f76777803b15890a361468fdca32f071411545eb86de0dcc20445dd8bba17ac27d5195836e465238cc68d0e31465611a8a4f8672293a0eec49b092a11e20ecc1dd05ce0762472c4270819104e25d86790bc23812154c413055223928c9c4b509a53816196864e953b1644702478186761e02154c41305522a728b5c4c122d52b162608ac4a323037c14a518f98a236440ce8d64a31b145c2bf84f189e217b27eec51f02d93e562608f9493e30d1c116c601098e199a114c22d05fe08a24abc0e11fb923de19288f68553104c15489f112ad2b0e21686e493e32b0c25a9169154227c48bc8a57062a289454f518b81f205128c4c0e108a5461e084812aa30b13143399183868e19a28bcc4b51d8d3e5606f8ac495872b0c6edc67909ad135625984c50cde1352562c32d1d392b0e33c895711e22afe1968eef08020d8a541c6fd0d4528de6ed90d71ad125a61a086771fe9233e25988ce92370d04519474d8a8a060a344c1b7046a1d32067c437019d104e20982a90d1225a418f891b146e2b02532c337036e293e2c88f94946f0b8433d896d140301ec4eac33f049125b6170894f8cf60d7248dc2e112d20c7c50085690632246c4a78a35067e0d7433a896b1585253e12183190ad20cdc0db916f0d761b148bc491b8112023477b8abe8d131a2433b916909ae12c421146eb8cee0c84259891b0c9d1a26154841313aa1bac4b6831f096a43dc121867f1466) (ReplayFast.packedGroup 6 0x6fc7514be98702115a5f2c4fb17aa05f415e4bdf83f607fc0df824c97ab17f430384fa979b02340ed4bc3864a3a725ddc3331e3d2ede1e59026830f151c0c3450d8a1a423a4b6c32112d92ece2179188975f0c9489b4b9d865644f25cdc33522152c761938b1c8fe301643f84b9180a243ba5c7c50f1c9924f6255893c91f30c8447c4b85805e40fa5c0c31922d92dee25d91188e4712cc8aa404f809e1c8a322c12f0c892ba618f813c84fb146c57440c784fa031a3f5c51d0fd52c4e1b88b1296e7011483e48cf8642233a5a4c4c11c092d0e0328ed88a0f01142834b3b827e3f740504b37898a0d143334b338bd21152594c32922a12c7e5908b1f09492c8e24484930bd2455a58ec5e30c992c66113822b00fa44b2585c57b06c52c0e2ed84fa95eb17fc7b04ae9807a07d40b6499b804a141434940c7818e17023f8c3c116291fae02190608f6b0154062811b02291e6602b854521091bb629f859a8b3f000c791446b87f6160a0bbc3fb0af9012e0258afb0b3e073c3f58c1502ee11ac1d68f81080a04cc097809d03960f8485480b317be03dc6c2459f88d60eb43f58c1500a61ed43768f8102ee10145748cda88d71ed43f58c15215205dc23587f11336016402b805319b62ba43cc85350b3d2ba6099812f013a072c7c083e1016603dc5ef47f18fd61fc403a40f78a1a03da3f8c7eb1f023054099812f013a15cc854805700a61fc23fdc119024d1fc65f2859e8fd7000c01981ce82ef04bc09981f5013903de01887fa814b00c42868f688097305407b804b014a05dc5f887eb18091bb685487b4814b012c1d68c15181205da025c177014a012c1df82a8814b0294025c04b17e502960528ef11685029602f8b428097012c0108b1f009600945c08c1502ee03dc02586ed072a019c097813303ea029420287f08ddb0094013812f02661fac58c8b7b08022ba2025c0f7182a1ed4854804b01ee167c5a1805d026604c40a6801d06de0e5403387f08b3f0c2c1808227015e2d0a025c7b5182a05dc287855715ea15f42bf840103ea361460a84010a6a155c2cf8203009608845a1404b982a10041f0804b01662e6c58590ef0dda42e257acc150f6a03dc0978133013e15ec04e49df80263dda3fdc37b1de63da23f5c3c5164503de001817706160c043f5853b01ee30940018f7f039d1fc61e782a881ef05dc3f5853b0006073c0058c150a1e155c07b8f708fd71fc400181cf0012002c60a81770a1e1fac0018b1d16651fc60018177182a05bc3f88b1d16911fc600181cf0012002c28787eb8aae14d427d80f78fd6155c004800b05f212442cd80f713bd1fae2be80990afd1fa628690a282ef30543da8177075a11ac3f84177982205dc3da8c150fd2000c02f90a916851fa63f4817715ea305418583010fd61fea3f4c1770fd2019457a47e980ca1fa257acef115ea16a459b4af589461264248849f1de23cca571c3d5055105de3da80bb176e012c60a812f02662bd460a8b290a522b8c04480b3025e00fc01e8b0317662dcc59d80a303961c7c35486af0de63cb40bb837b07b2430a59dcc1508022eea594d0a917752c2e200840517bd2bd600f8027004a2ecc5b9840515d307d405249df89320c04183849f0b92191c33349838a060dea3f8cbe9182117761fd8f2e8167305405985dd17aa1fc434387b48fe31fc45e181a916e51fc60d781a11709177679c85dd0d0e2bec3f881cf0cbe017459d81ab166d1fc630c87f11e7217743438afb039e018402d8b37032a2cca3f8c7f11e722bec29d865f0c42277a3f8c5dd0d0e073c001850f02d63ce457d87f10c42260c16989df06160c0402e822b03051fc628785dd0d0e073c001816b00263ce457d814b06160c04183849f057e197c02e81830456155c27d85db0b91197e3f8865f17211fc60ca8199175d1a1e01e91a08bbb3ce42ee8af115d23ce40cf8b0b15e917762ee8b730fe23d922eec1a503422ebc3108bcc816730545c78bd50166177479c8b6f0c421a1a2eecb9d0bba161c05981ed174a000c18583011de22ca25cec0b31e7218645b78611174a01045ce45dd81663ce424c83011832155c29a85dd21d62dba2eec5350aae143c17c830702962e940f680410016059c2bf90150bba0a4a5eacf3915f52eb60208ba4961718845854ba1808a2e925cecf3905f20c1c5b7829303da43e25c7cf3901662bec608819d173902ce0598b4896ef2ddc57f8aed03362bd25b7cb6f15d22bb40c68af48d0f2e3c0c78bac8ba71a1c2e94b958a9a0aa25bbcba117a92dbe5bb81a503322dba5bbcb95031e2dda586c0b516192f565ea819d17292e860d881991741468e0858126a343146c0fa8168a33f04bc3d650ad879a01d2854c4011f0141e629d8fcb85b21bc27dfc12f0f753ce679c8ef116913ce60298b48985300dc5d24c0d86ae134a604c50f21592f1e09788a0977f04c409984f309ea00725d4c53d0b3d2e960f688f49717047c3ce907896a30ed41544b4d87620aa2594c22f04912c560198074962704c4099814d00ca0072059c21501652b961408454816704cc02e80b293bf2f340ca8bac93b30194854499993322e440d78ba0933306540ce8bc28cbf06ac5ca40f78cbe03da4c1c011002614d480a47fb8a7e3f2a3dac1cf0f6a2c5405a8af100a62cda3dac0bb01722b940298b0c8f33)) (q (ReplayFast.packedGroup 6 0x16dc2e5854b0c554a2e7d581d8a50f1d947565251917a242c94382d711be22f4928890aa513090c91642a781fe0a9a943c8a1063e0d7403d833f046245144645237a46e1cf28a2c5910ad2451439d85b2a50b0424941c0530255452e12982c9067217cc07f82a522960512833c32920cd4a067508a66a4ff3dfc9044c8d8322323290bc335242d49f6760913093ab27541ae527b9c5a45ec6be5279a1ae45ec326525d86420cf492e41b986424442045c1b90116076a93bc097027549d60f9824aa32f3bbc7ee8b3b1f1a465a939c1b7062a1a12938c59522610e6618b8398a4df13242524263958a3f7407941d79d6218fc35e868504c6075a936cee3200549ae7af85eca4d3423c567856b1421423e2b3908e96170cac58550a5865642928fec51b0af902a600b801101510946176825123fa081a056c015001e02b2335c6030cd5171e2e3843704bd097612e82bca4cf22645594f6f8c523dbc31545e588a611542f2838ea4cb13bc27a859aa4c7005404f52618b22226292fc3171181497633d82d706b5444625c9110a4b7163c2c98a4888931124078506f84b60afa2b7c4bd0add17862f086248aeb158c4b3456f8aea177c3254363897a0d8c327856f0aea41ba92cc53909f5495e2f0864aa0133aac7564fc7807640247e35255a3da289c19a8a48a4a70d1430186750ccd1cbe0db872ea4a30cd4927c56904864852153c335054d38be28d8e2ea49b05ec112524b8a2a05aa922c69f0bde3ac49228f629c5f00dc0b5420d8b2238ba104c20d05d60822924c60902163f844ec847aa48f17bc31452458b961892921c0452105490619f824706b548fe003800f00e148f62f284faa47707f40fc803d2141445e1e0847688171254205494f864e445a2eac03d00760a3a2e8c32705ba253a26dc5d509b6174291cc33f12d93cce2cb8f32a46f1af40ed52358456089c02e8f7ea467003400180a0a46304cc188522f806640e224dc4b70822126c22c50d9864a037c86c88f6a45b0cd490a439b87360f4a915c1c501224092914c5150a220a52913c54d0b6d489612189f8a44715a48fb4f0f885e0e0478752218dfe2a9a90fc5170afd48760308228a437053c0a682268b5f1cfc2d752198a3615fa90bc5f30cb9176e12a85e70bb62f927e4c6391f9148562c78760a42712dc1c08450a42313a42bf520f9d56196a906d20900c20892905c03b007a0a52904c22b044a481e2a086f09e6f12dc79b5205800a01c28f2d1e51691480e3938033001a0272900c5e30cda2d228ffc437094947f60b782baa1b347e486c828ea35b172c8d651fba2ce3eac2b651f9851e147c14951f78632076c7d5839897032b845c08ad0a3eb0a441888153036a075a8f9c5cb073212ac2f48a3ca3e30a4428d90a2a3df022477b456d811a15b40ec4baf975e0bf47fa4eed8a363bb28a2c3392289472e1a091ca979b0d0433a8ff497030c645c08fab179947b61988339152547ae0d38da0a3d330e467581a519a9479e62b8c45034e317a8f2c285158946e611e83392235450e12289b49adb00cc8dc4c47988e35b48a18c6c988f311c0ce81a91ab9478e0f5828ea3c3014c02b82249533041c54c51df98e636a40c78d74988f311c0c88c54a3bb15042ce51db8646178c58e81ed052147667508aa6a3af06ac0d781951b6531660c98c5884b310d42fd85db04b1475629d8628993f327c0d18c52a3a7095415d40e9864603a404a8138a3a301c439380350271473e3a98eab173547365d88b9303322bca8d9d1b318c53c660298f1900e9472e33a835ca39309e41884ff780a63fda8e3c0d1025147166db8c63034a359a8e1c34106b947068a3874d0cc946fe02b9068a37b015c3785119811e44628ddcdf71be616946fa51b9801a027a8dbc3ad0a9d33fe1a38cfe81d712ec07551b58e9a3c1c0c0806108f546ce6298191193d46c612a916d0eaa18dc8d851a9a3522a428d8c2550eaa0d0c31c8be4a35f14f43064b03a2a22c0c14a507b8b323d4267fc5990b2e41ea3acccff0eb236da8d6c153052146ae17f81fea353273c0b88a46a34f122c23b51a582120e7423d51a18916126c208507d82a241f28b0c48922c145b619181630bce0a428abc05300e945562b481b703ad419e04d9066a2a3058c2f38294a03b04b480e8126a27b10bc39651379d62190a896c13104ae1a42155c20705da0aaa78fc16101c60a5237fd1670dfe3c7a7c7cf8f00063e3288cc0950039442e03081849f230c947c84f1f895a15b478f50ef803202aa830c6f1045d3f6e26f8fda940f23045038f6120c143ae18282f70616409a874c0ab045d430e07f8904a1730c1417b8290a15312ac321425984b217222e9c5d31709428e1488293008205a2847c569140d3fee3008ffaa0fb095c00e507b86461a4476b825909f5419e25f814097d3039c5f45061958e459c504503f9d3a43a409f50279dae419c1885015807a4242806c13f1d3a00ec7c649df93be13ec00c80ac83870c4476b81c309f53dde01f839287ab0f5480683cc9ecb015c0c04df1884a37c213bc27706213d8625585690c8503ae07581409e67166427d4f1f811a0fba5e6c56d17993b660e190b29d67161c2d94e4d8b2e42ca702c1c30ac1309601e907a96f70c945bd4c198ace3acc460440989361022460c56711812fce073845697e3) (ReplayFast.packedGroup 6 0x31b46cc8da103623152636cce518da066c6324ce5833a06646eb4ce380b601748e949d393a608e411a898693a7274c11f898e996b016c02981289963003c00180f4995b03fc0a245d98bb248f225cc4b924ad16be2d7876896072d247c3916a915f145c2c046e18ad21b823accf11025915d62488575016505fe7568edf1181048e76f8642822f22bc08b88eb05be045c45788eb02fe410c8a18df1022e22bc475817f064a3b1424480df11ee211c091824d049e45140f5918302a2165c2cc8b02822f048c08b8347115e450c12687589863164c6794bb38a2e13c6278857c9703094c9394117915e450c0bf8b811d4237c46188cb1115e211c47581230c6a05fc0978b8106523b5c301811717663a7406a8cac99632e040bf8329115e23ac42381230c6a04bc76b824d037e0c4412d8cad8652180c16c81171406446409f4c3182fe2e04194812f024630c40bf8ea1084a34225d9c8af22861d625c0c8af02fe2e0419688eb136a297c4fc8155115e093c8a1817f1aea45f40b290af24d12e06457914302fe31a41278a5f136a27e40aa8d749407041c0bd82c0915f05fc091831f06821dfc091834102fe0c7c1af8a031766048c1a0817f063e04bc6188b81048e3a848e0842519ca0b8445788df02e223225c0c12302fe0c7c1a08bb3140631a4170822d02262e0445788d3117a055469e4c699f66440409c4c318c6a02bc7de82111eaa3e143324bb385ae280a5d7c0e102812e0686188de940f12ec5d94a03824605fc18f91c293bf02a44ef4759815e33da0c4c06103111b2604a80dd027105fe0bf895e8d7332c461880b918d105fe0bf812306820c74503835c8b8b014c90280aa854b001400180aa84eb00dc038421d8aee177c326417f82fe257a105d0d722f6192a0bfc17f02460d044b688a082ff05fc4af41b38b8a097a0bfc8a102460d047fa894b12fe24cc091834111423fd448f856902aa0b84116807b06ba092417a897902fe199410b821d057a254c1648cd722f633f20bfc5ef0c06254c12982c9066603fc8a6412382462aec0bf81b30246082c419890c8417048c55d8123142606cc0bf8243121a3e545398eef01122b14068916b0ac60cb48788a930ca227420d9c1231576048c0bf820b03663b0c52489d1063e43c4549817105c226f475382fd228a29cc1648758841705fc0918ae11426090c2b481b315d22b5c255820b04ea06dc5018a4884170b84105427595c22e048f791f684172ba456b85cb0b9e2ebc53941b3824624320bfc98102470a9410581b322d63bbc5a48ac502fe048c53e808f1086211c7ee827501aa00742b885170982429427d858f24ce042435c434986920c4235cc3a10c0a11ea0bfc2a50366082c777808f0246210c4238fdd158a09d406a801d22d615c45a485170982041c16c90a517aa13ec0bf82c0854b082c0d98eef16922b1414681231fba09d47ca8a5f22d627e4912824f136a055466a8f8d0802361213ac12311d506ce091895e826f05544da412384160c8413a90f119c63b0c92a88331d86250c11e8591064243c44a982e112da01ec17e91db123e252c0b882c904a6048c09b81f3195a02d410486c90d721b5c0d982a50a96491a656ccad228e32d209bce29228e36d2091c2e112da0bf403d91db05fe0c848888ec3161643c4319856312ce19342458489091a04dc6db81811eca01840914137a1aa07fc09b803b24c5338e1058275247209d4170824900f509d6105832119c609d476188a1169245ac5ce8eef23ca07d41af88c9067a08f4888861f04c622bc007818123a2311a13ac275048622f213ac20b19c60b1c4508b4922d62b1477791e50b96158c0688089117a234c457815504e9338e190863100f60d74118832f067a0cfc46488a111be2d248b58b9d1dde158c45e808919c6178c4694ce3836e0c5412990da84eb0c5413a420b84162ae4671820b12be3a84890caa721ff0cec75e4ce38416338a857c4bf01ba49da671d2250676338a75ec58f2241338e4fc820d8ad24852105c20d04160b84485420b841a082c7618a071d420b844648eeb11f9281e17088a08cbb163c3b1420d84163b0c18e807b06ba08c4197833d041a2a4452391a90b2222641048adb0d9a1b2c3528769236a051432e80f90bde0a8423d862919c642bc6d7420d863a0d7419e832f05fa01ec1188ec3140e083475e8ea121fe44a44178a1f228b037c8f188f6a253265c77589c4a1ff289c5438eeb8ace46e275ec91f1286254c417c59102e2196c75e8208841b3b0c03d8231063a0d74197833d140e0c5c87f8ea115d244a4129882f0592083451e8a390956173c2b38eeb1c5a03440f98138905f265c41789c4a253289c4178a86a1ff247c4a18953059208360b8820c940f232445085911d4244a447e420d841a451c6db420ba4a20b8403d820b12fe0c7c4ea420b80f608c492890ff067624cc18f8ae906ba282419f89d70b223ab43b287691d621b2c49e820b13c20b9c8218a06a1ff494487f9145067e3fd41ae831f129545162b4831900f608c4922831f06ba0bf48a28a1f01be23dc5d7828f011247cc0a9928aa1ff43fc2b4807b04c2092419f835d063e247c0aa927b0592254a922d145128543fe928833d21e23fd418f894b24a243c417a833d00f608c42b4928d0cae491487f528d8eca1da4758873f1ec6)))) (q (q (ReplayFast.packedGroup 6 0x4332743c3b305513a0e60983b315f9390e57e8bf507622f8a6efcddf1769388e2d48c1a9c3b2fd41d78be29c1f0f041544df98c7218dc0a5836f0a4213ea5d3c3710c7218dc0a58ba709f6148c29f90471bbf16a45f64c2d8b5230aa5d3c51b0a3e30b429585ab174d30b62d59041185935fe2d48bfc83a7305c0e98c069adb432420f90ce99ff0c848cc49c38a3a3ada077c0ef1fea03d2458c503075e3ea2455c31f027109e613c90ec8d6318d467f41d193860742193c32709663e6a357c055006a3d0a27ec4fd1cbd11c623891228d071ac47d14533875a00c40e8452da38a06640c68c5289fb32641d88e4689b70f6c20744b980a601ca166c1eb2029074629b855482bf14cc7ba415d806214dc3e740318c2a14540af86110c3200c435686df1d16388c6c78267059900c630a86110c321454287851302be391c0ae81d11b1238747418031216d07466c78031014a07446ef90b71bf1057630a85150a2605740af8e47049e072c0528d8e86ff144c30a8e470c2a326430a86190aa6270c711815f0a2a184401383b11b1e3a2c36e829b1de5057e28a86190c2a22c430a86110a1e144c25c8e4706ce35b428a84fd0a6e363c7458e87028e067c0c6803104ce159c2b285691bfa371c0af902f237a1aa43578e890c123cb41e1837f1cbe17342968682897312e44e1815d0a26154c30c84db1156383c7f7812b11d922ae26d85150c2a22aa325c397190d136e25c815d0a26143c30a8d7f09b647bc55c44db8aa6109c0ae864b049e09347f581bf097235b44e184e10a6e136c53082c914fe18243018ab5157a166c1cb858f1cb135fe25c864b1ada270c0ae85130a2a154c30886151552479c126824f085206fc4c684db155e29841bc8d7f04ce390a8f3c6151cdd35b630c86151c45192e122864a9a5309ac69444db8aa601e428785150c32184414a83232322038c08d81ff00ea136c6b64e0f9c26383c1d88c789fd7154c7f5464b8c2a37f225cc9c302ba144c28785150c32184430a8b1d097208742b7864b0966479c4ed89f513e60de47218e0f04ce35fa8f3d1e714b62a8c0aa856b1b2d479e8f3856b154d479e71f837914b247960aa8d88a3a71634341511d8962441a844c4b122d13bce72f8fef0d6e356414e8dc689b718643088515228a154c27185370c2a12c48b4910709b6474c30644db8562136c0954e97831a316a74ac35d224a0d043064e4f898639da6e7c493099d2d968e08b14939327246288c7d031a31824e4c9c9034a06646b249c99af6063c6da49c38aa60aa24cfc057030919367168d97031a373a0aec15d0a2a154c30c86150c9a01e4458ce23115722ac6c7464d82ba185428a86191c46363c0c68dc70c9a22ae0d28c988c9b154c30c82b109b72d9481c415d8c2a14dc308861909c2154c28a850f0a26136c32684fd07c2391c74588ab1c8e173c7118d8f006242240ae48ab9b1e3a2c7118031216e3bcc1bf464d8c9a22c44e2464d91562634154911d0c9a267c4e185cf1d2a15a44c4831d1d8628cc4c98341139216742c88e968c9b263488e864d1342159c7168d9704ce3a524e6c31b228a0d72455c8ab1163159c743464d86f2159c72744db8c22143c30a864d0a2614542a98619137e479c4e384db139a193445849cd931a27341bc8e0f1c8635fc13389a5223b45147fa4e6b895e44724c6c4af23c9136e32689c7137e108426d47458ad6263226dcd851cd239ac71c8e150ad6099c1bc80a50e8a136a8f3c6110a1e18548f3864d139d479e30a84e30a6e12c48f3912522d2441c30651e78c2a143c30891e6a3df12c423e84cea3cf193418f8920a3cb114424984d28c9b0c8432651e38cf22d228ccc67d0c9d3ade2578eb68eb30014001806f0eb13fc68cc857d0c723fc28edc3210cfa0d7a8ebc67b12cd06e633d81b8a3870d1c33251898a720e8a3b6c631036e1db47564441927a173c22050c386760512838c4bb2311266e0d4899a843b0cac10e4cad866632b2726c1c71c990c2e185804b0ac60be40fe503b80b640ea58cd21b1631117e19d845e9be303e48384dd18346062c6df4dab82163f7a6cdc0d71be131d628990c298b331646d5819518e931660d58c5898cf319c6cd81991ba13e660308f988753018c1d451c1801a000c04e51a98a8e13ea69ec4051a79460e1588474a2fb06a40c78dbea1b738f464090db191d3dde7bb8c8f032e31728a6c23513f9451617e82f30521005600a8007014144a60a59128a28713043294f7986363de2075c32501d531b61da8e3898bf317c63650c3807e0e4271ed0c31c7a0ec472a5129829e07e288cd0c31902436e1d78c86a1870ecc1da8e30a12b375463581a51ad5414e9058f8c9f0f158c0254df1886e37c27c2c4c11dde01f459d4f77832a06bc6e04ec58a260e4263dcd4b1c420a8c6d84c5fa3ae317c0cb81ad18ad317e8eb8c5f032631ea714c51b205137c612b90949b430a54149832302d1070e19181c29af3394473383b31915358e28c838a9a7b14647bb4d0980b233f601b807484ff00dc8ab427784fe09da67bc63504aa414a627cc4f19fa33dc0c881a923cd33f662781b10336479a67bcc49033a357a627cc4f19ee06340d291e699ef36cc0c78c7a989f35e46b18199189d33966728cf7032206a462e4cf7989a06746b04ce59b0e323c0c78dc098db) (q (ReplayFast.packedGroup 6 0xdc464a8c870ba613cc1ba85dd192e11d4263859b192616e4297850906ca163c3b7858b0be917761b78371223214cc64745d386de320227fc61b09f9112e1b783711c86112c27f83e709f914a6259857c89ff322c1b8836f1c720ec4728444b86e20dbc5fc4445802643ba210c4b10bd50f9e1b983750996133425243b986360d7a1bdc635098a3b221b0cc5918cd089e6fd84611a8d080626f8b0e82f333bc05d8c3a82c7068c0af81a71ba5057e70b819f1bd504061e485131fd1011e1fd85170716112c22286471fe2132c2104027896633fa011c04500422c4c8cd4021980e009c92180210bd2009c921802105062f4c86a90c9219e0f1c1e283b907fa0fec57e8c1317ea305c01181b109fd00860139243004214843ed848f093a11546b682dd05be23aa010c027008e43241e28c13004e2dcc02390cf07fa0c3417d83fb03fa08c486483c5078e37e401087df0c4e14f41004021804e011c86783fd07f643241dc83c51bf204040d88c1d17ea2c8428080210d2504065eb815f0c4d011e5e98027008e0f141e382fb24860c2414980e71f22304c57e81b11119011e013924305f60c2414980e71bf217740808c1302f23cfc03c8163008e009c6fc853d16e6177418682fb0a421ca47a181fc84031694584417998262f5c79f815f8a7a2f62080c02724860bec184829301ce01e46fc816317a62bf4454853b03322e7a013c027180e0804080815f02f22fda0afcfa315f20f2c0af41018402301c013822717ee04043108c028203009c1b08551004e2f3c28a81010c7218dc31a814b09f60dec1f38bb90b4e166c5fe43e78a2a009c5ee8b35184a1f741f38b1a86f7009c0d5819917722e647a08b4086c3058c7a68bcf06060c2429b853b18020d845cc42279f520806100802717e908061008f751835080660385a50201057e01b915716810406013810117ba2fec7968bb904022fdc6bf8687163600ac1008bf70a063cb45dc816302be0f844c186ef0e662d047ad8b99032e4372100cf2d17721a1c58d851b040202dc57c42019772058c18683030c6a0f2c5db8fe917322ff411389910326300c3108bce82033e8c0808c270d0e3cb45928bc5016e05e60bc8b00820318e431a86ed02023cb460b417987823422080c14b02f208047cd851b1e360f04080420182c608045c9819d1c1e1f7a100c163032e06bc7078aee82f3377c0b1814b02f20804616851b1f362e9a100c50302c6432c5e5417982c61ccc3778e2317921a1c58b802b13060f840af41778c7214d45de4027804e301a0afc6390c6647f2080cb05035e2f22013c1630202174c458817717c62f4c60f80270362066c0d68afd173e2f042a282011695009e5e98c1f0a0214a431690410e661cc439b86ef0b421bcc1618b85004e2d9c57e815f173e015c2a290690c7218d42cd8c1b169608547f5415f80a23dec0bc815f16da0a6c22e87b4808f06c445440278a52009c7e6804716560dec21683d909521c5a458c101183e30743078c228ba7040460f8617184511fe4df89bb0b9e2672080c10108fd05de0bb8c1286c30af40cc8f6a86b7168439888b082030d6c0bb839502c618d46098be318360f4401b810106c230742dc8ee30fb605ac5b382610ba5040628181630c7218d45e9810120022e7a080c0510201270631c8635042e47723efcb051e5a2bca3edc04121790d6e0bb8c130b4a305c7968fea82ef11fc0bb89c106b6145431c86370296154427d800b24962f0424b8395093a17bc23a87df08c22db459c87db05ba2ccc5e94b39832a06ac5cf8fc117a51f7e12287de96670bec181835916650d6e4e0847f02ee145431c86370296154427d82fb0606307c30a861906b62f4c5e08b3383561f6a4e0cb351e5a08c423f85150a9618e431b814b0aa213ec4e08b318b1e2b962da920f0e752706319863510d6222c2b38c16932327042c8899088ff058c154417795fa00dc1e5924b04fe01e403a8055092e0e540b1849d03a2406416f842308fe2cd4598416395ca05dc6fc85370a76490c13083ad2192058c59990bf183e2bf43abcbd30eae2e7a0bbc16302ee390a59ac4a1091e3cb416684109667123c24e8b3295cb2b940b181771d062fda572c17702c62bf4341c3b317e9058e0bb803702c6492c92186831c3a2fda341c17702c6490c01b924b176a014c34183af169d1a0e70e8be682c72ed40b18053168d058e1d68079176a014c0bb8b41176a098402a805702c62b945cf8b6d053a066c3414ae582ee0eb4247849d1c3a2f4c864836115c9058e5da805302c62d3c5da805700a60eb418682fb060614547f4822f084e28cc1264163976a014c24b805500ae05dc24e8163169e14dc23f82df16632ce45988b35167a2d6c0c984611be1058e181830d176a014c02b8225002618e431b814b09f614540b18bc51d4a274a5dac3ad19f905de7d49015176a37e429f8c1b0a4216942d481771742305a5dacf7517da16942d48beb1e5a2ed280acfa9076a0eb46848afc9fd716a45e04fa998263e8e0a585151621011e0238ef29f3718e431b837123512ef631a859a82ef18e43198bc902ee2ef25c2c3af17092c4631c863706e2496227fc4ff0d25008e010802316213d0e7a18b0897b316945ec4f2d8c7218cc7964f758c7218d43764f438c7218cc2d28b051e5b07b490c4ef3876a) (ReplayFast.packedGroup 6 0x123c319849d08a2142c0a3850f181215f42bf8e4307c2072c23f80f717dd142e0d28bd2828f127430d848f08a2008418482fb05222f4c60e8025028e18cc31a82670a1642dc23f89a70faa26944d086a91c8617347ba8c17183615948e9468380421a0c57b819f15d51a0e01081a103562de22a7c02117a62e0c134c2671839068e01081a316f22e341348b5e83472da4133826b16c1013e287857e805b14ec8de401f803e201c609401f803e00b4154804f0d0500b600f802d009f3dd4711402d803e00b457e85ab03a63872016c01f005a308c30e86170a0a307c03b804f15f901de01081a3032e2dc2027c49d092e11d4010854f0e661cc435585a1009e2dfc5cc8b3f0e722c6c5a08b6b0066014c03b404f8de6013c5cf8b4b16da047c81d402d980e00b457e8f1b0e931a0c154446b82fa166a00fc01f178100b6016811f0f3a424a016c02d10320aa2016c05720fd007e6118c070bea20341ab86170e9214ac0c882a9005a007c57e402d832214ac01082fb00920ecc01283b5183e2fd45f18f75183600b40a487391696080c5b6805b04963cd47c4402d8c661acc3558f690b4a072c2358c16803f125c24e8079023e0484126824f08f2080c0e588470d661aac7b4801f005a455c597484797220524026902b16d51d266118c070c2e201c1548497093a2e7c4238e830e922fd2423c05700f2047c83f881990323872406c61d0a0b008428285011719153e86e854f0a4e2eaa3a4c749101920e60d1818b1745206624b849d1f9e203623c8b42900f188461147f98316068457747f380422e4c5ba818f15e51d562c9858f14890c2e0058343037e09543aa912d02660c2c2ea801d19c649323f2c04516e6425c841437f8a6e0dfc2aa47df82aa07623eec0071f691f2e168909e8f8b131433147bf8cf63a9a009c67b1615002e009800a8f1b0cf43c642cf859e3cf23dac33f048e3b9a3d6c67b16391e3616790b08edb46cc0c781a91b9513de7d684f7033e068c0c58db289ef13dc0c691ea8e870b6c8c8471793aa01ea349c3390ed919961a086648c9725b4170867b140118b618f81e68beb00845c1452f9abe35a40ca8c4889ef36640c88dd689e70b5476e43f186360fc2091c1230cb513b63388f0089cb0b94460445f848e14ba1b8c67b22490dbe18f835882db159c7344163868219d44de415f82c6057a005c117108e1efc3c68ae910de13cc272800b09ee19ec33a888106de218c8218ea1103217b43fc816d0afe173c2b4845f1b290dbe44088470f7e1e34574886f09e613941b783e10ace15f41b883ad06f210a471d43718ace211c3c682e110ae0dc476e84ec86e31f9412283e10ff20c641b844ed910e13cc27688070b3a164474045e98bc619ec5a445298bd22fca22cc4b701ce116222fc1550fc9111676f865a87ff0cb40a043f1859e41b21bac31b06e90dee46085670eb61bf41f6437186e20dbc60c854b084a0f321bac255059e0a4a1b2c255059e0cf415d40198932134a009c37b07fe14a41e583650c660dec294841f06ea13cc276800b00321c8c2cd844501423a2400c801301560fc2222c019002602ac27984ed0b3613941f383f10b1e1604467885287cf329c05a8c4086eb004c00583e71f020dd21bdcddb06c90dce1ec845e86cb0d947f1836521120d941b984f309ca15f40058019013e0ffc21183cb06f6111421040bb8bea02d405d8cb28beb31bc05c8c32884330fc05a8ca486f70d941b9862d0f890dd67788b0d15cd0dce09784b506f50d9627984ed0b360ffc2a5836506ea10841b988591116219c1e5858f0c9617d45838b0907cd192e65185f5817616d489887090e850dce27984e5084215f41ba8013003202ac1b9886b0ace305468c8b5307cd0dce00c836507fe13cc276859b06ea1084272857d0c96004c055858f1a36132c1b985f5182a3b22325c00b003212d4266864b0b1e3a4c2b388550796328c04f80b51991192e25a87ca8beb163c60d44218c960dd61ba85f508421f122fac3751116163c27984ed0b3613942be88670bea39d21bac4f309da166c2728693088a10842be837507e2341a1bac3751cd1108627984e508423a842bf43f18b1e164c42983f110191a4e7c587ac8bd7130c23a43ff86ca0aa41ff84f309ca0dc41b783cd083e17ac2be8839109a159c60a869306f612d43d64693982a13cc276859b10a6163c7498c2b07cd17ae39183ff10a6163c279836f06e20f3427687230b3618cc1ff80130032467c1f380ab1a350ffe33f86930bd612cc25a84d707fe1c5a3d9c5ed0c551c5e009801901561f1468c862d8ace1eca2f5c67f09a617ac26284c309da13dc316832106ba0cf4479462d8cfe134c26286930bd601ec1188717111618b43b7c33b24291c5e34984f309ca15f400c867f09a6004c2f580ab098613b427b86291d2a0c741ba8d188d2719fc26b864b883e14a2316c5f510cd0dd62b385690fe50dce00c801301560dcc1ba85f51faa21aa2fac56721fe222a2f5c3710026002c1b7852907a20b8403845dd8346062c6e04227844e37922e9c4c308ed14a61b282a887ff13cc27283ff0a51162e16d8f788a5f0cfc5ed44ff832636f21b2c00b00260eb403a83ad09da13941b8836f06ca155471e444b898e12921b2c37106de0d9488c84ff191d0d961b8864b06ca112c43b436589da))) (q (q (ReplayFast.packedGroup 6 0x2ee0258ed7063e002400b809d063605340a5807308261dc405d8d6f1b4637b43bc87831bfe06443cb4783879623942144779802241fa3b8c4f509ce15fa209c04b1dae0c6c18f80730012005c04e84f509ce15fc05c814d029602ec6558caf197a062c212842707c20eb41e38cb7048603da0e7c0090022005c097809d039d05b60a78151063a44a47c3831080e705b43d084e709f2104c03985ed0f6e002400d80f30ef21e1c3ba878f0b9e1e0c258903d0ee11e0e3c784f509ce05340a5857d0f06159c6e68d95031e32823dbc009002201c23c9c2d7021d01ce3d0867f02da104c257916900e622c43bc878f0f261e0c18b87a38676159c36c407382da0024008807309de139c0a6814b0aaa33943ba47a182da1dea27ec4fd055105b64ee8413029a0024008814b02da1e8c3d0884d0f6e08fc4008835049e22c403a91de90030b8418f87168f6f004400b80ab24ca1ff43d7c58f1a351e8627a84e70afe052c3d0883b0f3605546cb47a382da27743d787a10f520b844d88801063a091c8b4910721e21e7c3e387b722961e8a3d7c16d13ba104c27784e709f212d4750884d1e260ca488388350bda43c430682e10c4905b6339867f02da277420984ef09ce00240088835083e01d42aa883f24ca1f1c3d7858f00d2153464e48359022212442788350b1e0c5c122876282db104c7c5884913c613d427384130afa3e2c0b6883493c73e2c3d4883f9d4220fa440c4b1225d200626b841309de139c27c84891002220409687cf0c5527764ea867f0fb1275600880170156344a4e0c4f509ce3a84194857d225120fe209884910220c5c3f785690f5212d48b4896b109d20ee3e085690f352006004801b095e12d407a45e1895e45a2209c6790966005c2f0832d22d6104c4e0916909ae04fc2008b3b173a3a9c41d832d096619e4883814d0022005c0558b3b24ca2e741148ea7107e213c41a89a5100127062f084130036098a2f0c5e10ee126fe20f84ce8bc317844d587a88bc319e4259910722d2178417087a8872f0e5c15449bb9a76360a4d3c2c9103d178627780090022006c27c81190c1a049c2f080f4934b12a41b949a182163f824cec4a913230f6486049858cf244ca4c1c14d0296313c3cb48f3877a11d2458c41f09ad22be932822e915304bc319832d1dad206e2b4881a85770bcc15d488b811a24da3e6c4f70f99027e0068003013d221e12a82d10525220688485ec90ef18bc255869890df0e5c20e486b81aa10e2433c6731099218e26188598cf2134a42bc2df024d199e26286770682199a228c455165a114242ac4c122d62d2440688ae90a7158c8eb484d896a356a327c4c501610a86150829d1b4d05de6a4829f1a7d040608085350a1e1f3c0bb85350aae302c29a85570b36143c2ab857d009e19d43398ea112bd102e037806d003905de2ab85350b36416c1a381770a1e102c426864f0c22175c333872109323b5a327c64f091212443338ed70ac9102e2be857f03e207cc7b68ed70aca199c244840a909b07c4190824e908f140c024819d21be3bca005c07d0076002a40ccb731c521032406c32b214a087477d857104d1201e3018b368fab017c1d2479d881a141c6c2475d8986404a3acc32117a1156601f8d3d0726147432940818ab202041ef400b80163ae23abc00b0eb1070e00581c28e73002c83e45d9801617621b1c00b06c5176e00585da8e43002c79946b180161ac2379c00b204d1ab600590ea8d53002c8d845cd80162c622b2c00b15e9153e0058b268a4f002c594452580162f92286c00b17a9142e0058f1089f7002c81b447f80163df2220c00b1ee109a600584fa803b002c00e42059e4613a41ef41d5898e180433141d385a63cf20a3c4ab0881014601c838c808f149c2928c2e803f0aa400f8147008e051c00f8f1b0a962fd474181d30b4a16ac60d89c11781011e78d8e1c803f051c00f8c23029201441548c07173e2f4c1028afd00420c34250830f05f6125c2478309093a0ed45c18c1d17c6147481680470e520a3c5b38c1703fe2c7c13281d51309081657e802106120bec2e5829102920ecc5c18bf5004a09a485b82050d523fbc2d08f7b16d9052601081490a162de20a4c021034e066c5b840a58eba11da028c147003e308c02885f5014a1abc2858bd3173e2d9c36d82650d5a1b7c0a4829f0c1e307a0a4c2cb17a502962fa850b0c72128424b848f0c6612745e98b9f16da3dec35986ab0db62d9c8168be3014a072c90f8c1702b62c7c1548e1d00b23dfc5a5405180422e0c00f814708fe142c2a5848f0c6a12745e98b9f04d214ac3138fef17ea01442868be300723d9c08d845516ce457436d8c170d5216840a485a5040602c460d447f803e051c23f80590a96402c313447f803e11fc0a3450b834e06445cb447f97a6069c1348b9f17ea1c845b64147803e308c609861b0a9e051a134c26917a5068e8ab8cda828f304c61181470c2a007c30d81a30612008417d82910bea08161848303057a2f4c5cf8205183d068e010830905f60a4418684a10606123c319853b245e46f4607855503fe0afc28986af0822068c60b847f0ad2159c4ee447f94d215ac4f14147828e2bf2102c18d0409051e6098c23003e00845c1861b06fe051c28985550a762f4c60e8c1f04ce1d5a0a3c02106120bec30d82910c72) (ReplayFast.packedGroup 6 0x5de0048b1082db00242ec415180120d8a0a6c0090bb5052e004872081530024354407780121592039c0090a49013e004850c809b0024285401d8012149a00dc00904d1005e004801c802301347e2400993aa006c310804f001200442ce814b029a005c3bb8071188d006e027859d002e0534004801100361dec0b680710d05006e00b814d0b3a052c27b89d50c3645140398843002e05342ce814b09ee275430d914500e6013c00d87ff1141013e00b814d0b3a052c03b84f713aa05441a685af009e0bcc19483250fde19a440881551ad21de4349404f802e05342ce814b00ee13dc1a685af015221240bb87ef0cd213d40278017029a16740a584f713aa054430d8569052237646b78e0704ce20420bbc34d0b5e01dc0bb876c869b005c3d489b10f7501de16f80770b3a1dd43c3407793aa167400b834d0c4201da3c3c9d50c4220444ea861d0fb2167400b814d0296311c3c3811f0fc609ac30b82d91aba34e46b982a3103d1f8e2ce8017029a052c6b88da5032238021a6c9d5002e0d340b647d993aa167400b814d029604843108c468f4306846314797832a314a3c3c59d002e05340a58d1d1a420644693419f8326067c62247778b3a1dd612087868edb01cc421464d896a1d422d7c0170ffe006a2cec7d90fc6005c4d887748a5f463c2978dc9031e326a297c1a903223182296c52d1b6e35f40c78c7e89f306346e544ef9c4e36dc0c88d7c89cf371c6c7818f19310d4e3b691b31ace06746c9417781be05da1a8c41f1f15005e00b87a9002e210c03991790ef5053e1a385ae802f02a427384f5002e0c742bf831f06aa0d440a6814b107619343cb401786a614bc05484e709ea091c2bf8011002e13bc3d080ab029a053c45744ef825e20ec60a43538a5e13d427784e709f2277c3bb87e706a619dc5ae87a086a713d4277859d100a3b5c097835316a920162c98b588fcf13e427384f509de277c7df87a11dae1674441859116b11dde402867f06ba20d408b452f869e045c27c84e709ea13bc19f89df06820cf4297834b069e1f9c3bb879f8b22346a3bbc151029601cc147879f01be1dda3f3c14d1056202c3f3817119d120d616e8072904b1adc8c1481d8cf60c841b1474da28e1d34331481b8cf2413a15bc51701ea3bbc27842b3856e0acc1884185829600740e2847f2132061240ac3cb1629203e29087da8e8f069c3a34487895a0f6424348098ace2642299c6250a6618aa403c32d228504560038003022913ee08184fa90033b8c220415f82be361209ac1351f8d176e16985da8fff02a44e046838d0647323dbc2370f6d1e6601087988ffb008485547f58042421a3f6c4af229d1f5e16c89a08fa70c7492042cf867a0b3a356c2ff0d590fde339880681030fdc04047d18ae63b623e6c3c1200d1f1e0108b708f83008457542e980422dd2128c2e904a10aae19882aa8a4b0d0c29245db8686176a3dbc31922a91aa616986a88f6b37e48424277804209da356c30d0d591e3e1968ecf0af6026c83390d517bd08b61a0867504591e1e054823d0f0e08c44e087a90f1e1e7a3d0c14f02a218d41a083108f1f05343da878f0c6a49923cdc34706211e1e118801b0fdd14be27a84ef06823e0a153c253054d0ffe297818b0342315a0b6c16d003502a605483ff108502a61ff878711520cfc05484f509de0d042ce8805022e220c1a7823d0b2233ca3c7c33f048e05b23c3c3ff0f751a4e4d388108cd31f6411f87ee8b5f131433443ff864e01ca1a9c79f0b221f1a150c2d92491073e2d7865a82ef05440a58323051d043e4f484ce817719cc116401989220062025c4c107fd006e05d82dd00f6006c02582f3017605440a582dd05220cfc0a6861b09ee1e1c11b87d08037012c19e80bb05e605440a582dd05220a3c00d81cf029a05dc307807a80370b74008801b021e0d4c06f8ea70c36260a0bbc693054205dc6a142a185460a846cc46939bba0a846a443538022006c08d810e839f012c05d833d0fae0bcc0a6815102960b741488f4b09ed02ee03987f50f36012c19f834101761e3c40e40bb80e6012c19f88050f36073c0b88233009605346d4834d0175073e3cd83530fa502ee3cd86930176012c19f8341065e13d4277859d039d1e6e05d804b067e0cf40a6814b0fda203c3ff87d7046605546ba8d71069a186c27b41cf89ea139c31d857f0f36073c40d8a9c839f094c0e7479b8f0e1644706861b1c15073e31781ce86a71a4c1a9804a8d27012c19f833d06821a4c40e87fd10561e3e40587e7029a052c119817102aa35723c4cce119ea0a8c665469380960cfc34988090f7e0cfc3bb4693a50e18c4025833d065e01cc349882517021fd2349c07310290d4e129862f065e073e9399286817702ec039804b067e0cf41a087f511062094402881510fa094c18b8692817701cc2e5867b16921eea025c04b05f60d7c0e780bb00e6012c31080770fc5073e02582fb06b101de0a6814b00ee2f145ba8191172501de0a6814b00ee20e45c340bb80960bec16e83588097053c0a880bb06420c442488853009502ee0e7831b0f1202ec0e783531d4d073e0a78151039e0c423c4c0730f1102ee1ac831f01761e6a3c3c14d02961f3205dc35901760c7c2b487c08f0735840cb8d868ef3185415e47718a5e31940c78d98882734ac69b82671a3d)) (q (ReplayFast.packedGroup 6 0xd7c0b18add05c23b747d08a0c8d930ca4364471985c23b7238acab312f229041af8715141a06dc0b18a4f15b91c56520835f1d422b2c0b18eeb15b9199604b8ef68b173b7c49e4141848e162a000c00102810aae921841083d305c410482ab0b0e17bc33241df83be07a4188471192de0234498470d81be049a26ec0dd012a22aa1afc35f120d05060a084dc8003050400046f78d1224c2329c5930ded0d7e48288e90ca61c3444f835f1d4215a445d470d91f6194c47489050ace227c1afc67f067e0c7c87b910d22e23b0c892835f0112034416e88ad11762374118865111a1194e48288e9118e227c8bf8909047a164437b89ff11f606dc3294707815e02c437ec7551a351bee2b383ee873312ac2e783988def159c11e87630b660b9c1728eba8deb0c647b044e58ace12b41f786f70dfa3aac3ad84e522810f561e6854307a91b968688f571f711a062c98f9e8cdf49c43838eac8ca73a8445d44ed868219d43bf44d5a456005a167c78d1f320b3a232c34109d910fe1cf83d0887b091c1f5c2dd1ef10dd633f912486db18142fd801a86d715dc3294369820e025a1a6c66d03aa45ac29f832d0cda07540a8855706990d9e0848eef012f024404b801682830da4422837502820da41b3855910fd0d9e1b4878b15d221b4318836706da0dac25586810dca410c47b86f710c202241f5414182820da44428369087a08b4422443d86d221d20a0c14106eb0da43de414188ca19bc1ba81410da61bd20a0c36910c205043818776828313041b3836b0dee1c3421e814107d510f61b4836706da0344070843f10d90dd61ba84d482830da4044808d02820ca43fb43758e3a1c6438a836906ce0dac455808910c20fac1b48ae910da0d9c1b686f70df63aac388843d0b96173c0b18817110a0dd45cd88268e3b1c6406f80e10d011c661b4887e8e2b0da425688608deb0da443684a910c11a061b4886d0d02205a337c4650cde0da443f86f510da1a0482188168deb0da457488448d0318bc1b3836d06d612ac2e7871c8cdf13541b485598cf6045a26ac369108911961b4878a87c31a0408b43b7865a13042ac804b00861fac1c98519100d0da61b4877909aa0edc1f0836b08ca216c3e4831f177620b4878879488cb11941db43698cde0edc3bc887b0dd621e47ac85870ee60db41b4836b10ee1f0a232cf590e32199a1dbc77d0e2a19bc420877b10a218c43b983e110620d9c1b6836906d6135c390869908ca1ec437a83b68e431dcc25484ab106e1eac55f884a8e2b1dec428866f108218c43be877306da0dac33c884b095621dc3b684650e421c543b2881301f217bc4108ead0f96200a1dbc0f901fe1c341db8821087e019c16c91c68e33161c2f787188f630db41b586310dc91dce3b9877910a2178441e47738ef21ec43b987c90fdf1314884471986da0da41b584170e32118a390c36d06d21c823b9c77910e61bac438862f0cee131426984b10ee51ec63bc87b122fe21ca3d8c67f15d221343ca44658c6211923bdc723109618bc1b3836d06d645a425384b10f6220da349c67f232519be33784c30d2612d426883e108451a4e261866f0ef60d9c1b6836b0d261fbc41b88510e46212c31787b08fdf1a4c11687c88d27130c33786928fcf12cc33e84d28d271a4c3bdc4a70ef6134a349c58f0c620da41b586930f871c1420b477b8ef619f43d5477b8ef61f0a337c4c30962134c26ac36906d619fc20c868d0ed2458c339885088cb0db41b48464871313543378abe809b013400b838908a51f8e00f84a48fb319e458547bb87460e9426f8003071d1ee61c78e6a8f4b018c7914785871a0e2c3bac00321351db61b3836d127a173c75a47218d26434a38ac63106da0dac88a8b9a88cb1a4c38a846487c31c841f0872310a20f8425987210e4618ec33e88b109a621a426187770e0a1c2c37c86a70ed91c861f086790e411d5e2c7911e8e431d5c1f084b30c760da41b584d7083e106438586a7220e1c823abc63107c212cc1b4836b08321c1438586f90d261a9c25487750cfa441c3ab47758efa20f436987aa8e370cfc5194585896226fa1f0c7a50e36107c7c587a50e361ea426283e106da0dac3be8851067645043b288770b0a20f238dc36d06d61ee441b87850e361ddc3ba88770e091ee6317836706da0dac25687b18dca1bdc8a947a989623c523d2c7a5098a22243bcd1630ef21da23d2c36b06d2106434687690f4a212c33b916311111e9626984b50f851e4633988b08f0f161c7fd4783853a36ea38dcae90e361dee25687b08e3718bc1b6836b0e361de6346877786d20dac20c47758c5e1dce1b6836906d6217425690fb0e3516162c287b115d220da2c2c41f0b0a0e047c5849320e21eaa38ed1130e391db63ab88790f861e44656831f21e220a23abc367119e0c842b183ed011243dc3dc8773195a43c43d2472190ca217c65688230f0a26ac41b46a986363dca2eec5dd0f0502860f280a0889b0fcc2268f3a8d270dac1b686988d070cb426091968cd30fec6b145db865a3e122ecc115212516be2d78c79031e35da2d7c18d033231322cec04124951596194813e8a4f12ac16491588a4b06fc117450d85fa3b6a285c6730f8913d677091408013002440e400b8012002a205c00908150d8e004880c869b002442a430b80120c2a134c0090ead) (ReplayFast.packedGroup 6 0x1f9e26187e690eb10b44c8416182c2005a42cd1cf22cd194e32982e48ce312cc42c465391ce194c87f88ee8ca7219c44b45b38b22048a172c8fd11d60b9418e811705d6242c2b386531192091c21e8675224e234c486887511bd0bae2ac88ea85cb23ac47e88bd0ad6045c04682430ce224342c792150b660bac17292368ce319c437f890a91d3158c4674455895e1152472c6a7090d237617b81c5207d231e46383a291a33acc11740f38cf203ca463c7d5115d1d1e6c58e1f1a621d1c73d48af8a7e3c6c11448ad811a223a454c515052d222633989f0910b1804285488392e615a4496487f9f560b4a43ec31b2249208641087ac90f70c74895430b838a0c2a182c30505ee0a4a3efc32106e10b4e12087de815302a418782d290f345cc4f34875862e1b62439c3791c7d21c612081551add03ce19684c11dde3f74562911101e50c2e1a18f7285a70b4c18546d9866a1b62436c5df002d209e2b3856b13d9208617e91f0903f0ca44134189903e06223dec47f1041076e12181da8bb3047c2ec44878c5e121a143c2870f791c3616d870c86cf04141b346a9867a1aa2276c31b09d921a602987268dbb069c36e430b86460c2a432c1a72115218633681d481e7253c00a80f290bf090c4f9485da29a28c242dc2590bce006a42ac61708f5211e1da88468b8f185c23c444b8b8e112a429c1a91ae921464288d848ef300e41c941af83661de20d0c1af0342364a413d0670136209a05bcc991bfa02dc66148519ba236740c88dea84cf099c694444b8c6a112a23ec48908f913fe6f484ff1c29213e245848908ed212e0e08086909300e401a8452908b015402c8e768bbb17746b58d9f032237ca421cc6b1baa06646cf48419baa37cc0cd8d9e907f04b43f583d0905b36144168c77031e36ba416c1a51d2d16be2d7882d034a06646b045af8b5e36c227cc60500621552277c4ef09f2066c0d38d66907b361441e81a7031a36fa41ece17032236ba27cc4f91b2520ee85d84749073122424a8410906f137c82f4835893e171a419c62709c620c627585548f6737bc3d98e710b5239d23d9c5a70b5639ca2dec5bd0f6520b62d78c5c832731740c98c789057016423b482989161f2c78b8474904f07dc3ed882383fa146c0fb410d82f604347f045c7893a171c1884821802e025404345658382159240fc9d90a76442c7ef41899e0e185429d818908f52076217905c902f29ec53c837914ed204e1e6803907a51026245840890233edc053480d8a8614dc1e9480b88f211d40849004900b32c40944803807240822efc13123fd0dae01c804302490cae19585df06d515de2bb8093002d1e6e31a81bf0f351ffe0848105012a3bba3d5c4c10c0a1eac1b147f79b563c6c3eb45798af2281a3e5c48b213915e68a4913c8ae715e42b9801a8aef15dc00b42aba2720aaa3e4d24b24860f423e1c60f0c2e0a4a142c623050a18a23dec02123911ec62a8855300351eae2fd860f0e2110d621a84788b930814252457788fe40921b6c8070aee15c41b685c900351c4638888068b9310d42e447a1811e1dfe084877e812b023c04a4795821211dc02c81248f1b2aa4551893d14b11e2e00b91a50c2e1dca3c4c05908f51dfe08280168efb023c0fb477b820a0354093476d81d21db23bcc47f06211dde33d88328ee7005c20591868edb037c6cd88f7011e005c0848856869b18041a6847a856f0adc0ff4565811e021c24685648ec71e846b347078e0e0d7c2ff87210f7e2e7417083210e2d1c861af867b0bfd1c1e1af85ff0bd206e413184c123ae3bd43838015080219ec38ec4d7022d1c1e2ff835f064219ec892811309823bd48eb85e904fa2b140dc871b04c62d2476181f3015a01ec30f861323a21c1c0c08c470f1226b2040c08124dd1c6e007800301e5012e260804a8bff25742ff835f15663bbc7ee867923c6219c2ef916b156e08747e88f8d0b1e343a2ffc35f1dde023c7508ab3158a23a4369801d01aa0edc259867906c623c4205843f8aa210fa10ecabf09ad056620f8381079d055e38e8806812b025400b415182ae0564000404b843a0d1c196812f0c6648043368151169245ac2eb85df0402052c3798f47018e097c00a804a82a30cb43368b490ade05442eb85fe843b19b410e8363214a17fe0a585ff238517e62fc814a83b702342b581da8e2b164c7d247118aee15c400d466f8b2644c232ec5450c190d7e337865d04620d7c4d8865d048a26ca337c65d0cde090c5064707847a09144ca466f86be2acc32e823d0e32290232ec65d12f61974383866f141e0d7c388917f063e2b7c532871b148519be1af87070e220c7438d865d12f619741af87070e221c5456f866f14851c5618e891a8e23197455a466f9d4219bc56647078cba2b6a37ec4e320351bde25884cb083e1f8a299c6250c5605741bf41d18c4a14cc0e8862a8cbb1c541af865d0dee1bf4258833f05c219fc51991690fa626f4189897d144a24c237ec7150cba1bdc19f835f05c219fc3e989bd1262028c388858321fa25ba37bc7150cba1bdc258867f22d21c1a37bc71506be197437b80af016219fc37e46f7868245fc4a0896f14660c7437b465d86be1c543908ab70cba25748bc8ea114ba27dc18b8a248cbb25748bc8a5d062e1974552472190ce257238ec5cb08851c564bc8ab30e2a))))) (q (q (q (ReplayFast.packedGroup 6 0x2f4104819d139d1dde8ca8a0882af08d40ab86e39d420e264e9824b0caa02bc0588388865b274c5168a6513f1055e11a8157065a28bc554823d0dc63c4c4ab858304963e3c4fd856b19e11b8e55489a5155d0cb67778ac501aa19e48b581c924ea2d247ee832d0c661954130812f2326175c478864f069202bc16c88d9011e274c1c4c58f19e50d26876834882af18c455c8aa7145a0cec3698ac51d5a08f455680d10eca1dac88d842d09521c3c371856307c6055a11ac77707120c7c7508163120e28545258337046a246c87880c11529246e33f8ae0920f156442ec67d157e3e2a1c4c9070eee0e24750885d1462092c484c0af016230c21c4c3891e06045a3bbc91b1212246c325c7770c95242657480af02c6292c569890915b1246e48386d3015e23fc3918a3115622aac484c0b10b2610b425483d90cde2d5c87048ff815e2a9c5168aad084a0f6421684a911fe19ba483cab910ce2af2482c3d9082d192616482a684cf099c6c242d18652025476a416186460b44185864904aa41ac54c816092070d0433a910e91ff2d1487041e981fe07a2402d20d100923f625d8bae89c718a4315851f00ed04ee7d99101027509e6194812f03d6077c0b5813909c609e2119c315046523ee494894902aa2462472c1032069121624284169123158403b48318b7a20c42f641d58c02202c0ea42e585ca21ba324c2d11121077e01081de889b024c32443f987f21132414c489105113d62c784f491b7164c4a348d988163afc00b48d7a1b60aa2462d1651279230e8578ef701221dca457c0d120b122b612f86f2913f017444a42f185c204aa119c1b704660bc244ec3fd08a5226e87f896285e3094c17840d9820603622f1c1550bc5221e16c8a030686174400b48799542489c4dc47fb90f227f2386d04311ee48cc00a80df05be1c342cc87fa84af095c20547478e8e47d20dcc45d03711c3606f8325025e09541a186c7110d06e616f80df1156410c919801503720464386485b8f62189a2ccc2df04b218047fd85990b2e052c42d92290c4d225635b86f10a760f4a448c25515320c2c05c487580b64872185c1330615214e37882289043093c904428b8516403a2eac6270baa0e4a40fcaab173629e2406c3db0f610cce19d833311c51fbe35b91bd0a8a11ea3cece9b0b35135610a817b09a91d1e01082908e370e4c1e747158baa188a385cc97188611846434705891644ea363cfc902991a9e0df881e83431a9c0d08c9e8d4f380c4298c728cbb1974314468f9aa21184728460d9e1218341144671a37619c42d385a91cf119c674085ab1cf518361128ee51dc614fc35641c5838a409225bc8e5096d175627184df0c1916ce2b483190b650286763848f01be04bc16d831b067a095431681df20d501fe2ea807f014119ae11b87148ca7203430646498382409225bc3370289013625b804c82e73ecc0b945e39b0a45ec3ce45bb833a334a0ebc5bb062e18bc0eb4345868a180c16c85d1820641ba2ddc6c70e29160641284788ae3365c1ab8d7a875f322464e83af1909001e00380030231156e2ad8571034e06346e445719b22066c6b2455b9c4a35ec0c88db4890f121c2ad819b036231822adcdc90332326a2abc5570ab606940d38c9a8ab731f40d48e248aaf35ec6c881b118a1121e7128c7d033a36d2228c043071d10ce7f28fdb0bd90fa626f83a2822b04547d8437180c204aa15dc8af1e45096e17a82ba81b3096c06c843286970b7419085d10bc620820e3c2d91fa506f616c812a837710bc2284175838e3ba20b9c50722f61042060c593195a45dc7d2402b85a206e2000c23b0b260f642b384ad0c5e0cdc89888d70e0a1c2c17381bb037a1be475886990d4e1a3c1f783e922b60514104802b0a1216ec060817302ea0002172cec1195909f61a2866a8373095486c40e3a20241dc09640b981ae038c00b40ad85ca194c0dc889b037202b413e87e71146159c19d92150172139213ec1b9015a08b445242638b2208f457241b9815a03ce2618692815b02b4079835f0372226c18f867f224a07dc46c41b981e623fc8bf889a81e703cc056835f21fe06e43f788a4837343dc18f917f0112243c25685670cfe449447183ef150632b2079c0ad037219fc13188a30ace03cc76191b91121098e05681b921ee0224272867f063e44941af88e103ef163c44c41b9815a0d7c0dc88a5113a228c2629253085a22540fb848706661a9c0a241f781fe22520dcd0f722fe022448789030c5e0606256856710e903ce2c180a3115a331a056c181113606e48868fdd11f619f401383210bc603cc1b882631f262e7476188d9015a230c07f823d199506060dc88cf0ac619f401386eb0642060445285e301e209f4761889d0ce202bc058858f0696476c17f889f120a02240fb8e2f07cd0d2e24c84b30cfa0d8c467857106420dc401385e30c6607cc0f6834b0cfa155c478434b869619242e0923f07cd155e2a883ad0a461d1a13ec32106e2060401385e3119e145c33e82010b02156c2ab867109321c5c93c888d0c3e09f412481830bb909f619f8fc90b82003c7aa90608303233c2b1867d004e1bac19090f7221a3f7438380890bc603cc1b8827d0e362e74761807b0c3e01c40c088fd120a231493088da920b10b42548631132123f64658eff047a311a473c319111d) (q (ReplayFast.packedGroup 6 0x192457040fd80fe1c6403b408b80fe01dc18f84f30c5a43c416a8c6902ae058c0b9808b02aa03f425f8ef7215e024481e888701aa185426a88d90346313a07ec63b211e160c8f2408b862e18b411882d5067e2ba44e589d10fc212ac49e856906761d4c3ad81230d3a3aac360858d0b1219642f785f11406174433289c5011603f4861417389e62ba450988c51411055e03b807f063e13cc878862d18d20b543ef89cf02ae12fc77b90af012240f444380d50c2a199426a88d9189e2b04029854d1a15055e50889cf02aa160c9348d88828f312c8ab8cd880ef055c4fc81470c7601fc1f081170ad205cc53e81db03821d4c49e8f63155a172c070872d08ae124c2188507070e052c7a8861700ee39341fd826683b748844fc4173828e18ec1f0815713f201fc16c83450c06280c37f8aa7012e05cc2e78957155905ce31d83e113f23e7c2c3827d092a124c1a282d90c06280c37f8aa7012e12fc1218569049e26d40b9887102aa178c6b883fb20e246320abc14700fe0c5c31d83e102ae476453e88c103931d4c0e0c69d1959055e194862f05b20d143018a03012a23f455684ab127a1d4c56183d923b1051e55c814702ae27e419d84c10c66195422e812f0486132490a87570ac60f5c56286d3100e12947af886a82af0cec3c78ebd154d051e03f80a19572012c55d4081811a15ac25483ef13221c0417786c303b501fe040807f22f202840e0831f15d245fc50e8a23085a055c5108a33067a285c07f85f32186051c44c41c180fe45e404080a11431055e040807f22f202843698a1d085a3bbc0448867144618c433c916b043a158c4ce8a1a814301fc43380a10cfe02c4057879f00fe02844d88231063e28cc19e90f701122ba40e0886722f202045378a55085a03fc65684b70d3e29ac35e8ea10e5e2792050c0a100fe45e404081c902ae498452641c98142070403f808122f2276c34486e314b1055e16c807f096a45e40408329003a3a7c75086c91e26023c74e800f020e23647ab812b1e32296c52c815714ad070603f886722f202040e0831f14660cf43258a7524c2294a0e0c07f10ce12d48bc808103ee0ca474f81c11d3a298419484b5025e18cc33c90a522d607241a441f7871202820e0c2d9096a45e400e81070256015c160860714c205fe33c8362814301fc43391790102298a03fc08100fe287c5bd8a3d085a28b40b18a490142289c07f85f317361d9c0a2c68b08cd01fe040807f02fe05120c0c765063215a489b417f82c606042f4904311ee02240e0817f1dd6164444c8a8682ff47b45498ad1195a1a7c35186f91d621a5c365873f02fd0706548926115c10606528926114e505468e78640828b020403f8a5f064a410c09e814514fa2a9c55680ff02a105fe11e8567118202f41f685b705ce211c1034151885a12da03fc08100fe1f7c0b1815101430284015415195d229cc5368a7109563bac2d9815080ff020452f807f1d8e129c8218abb06e62a9a03fc32501be0b6412a906b025e33dc47b904300fd054694089e0828b2ae47ca8a5e81ef15a42b38a0480d70eb403540c381c23ee416c80d906d2049a040c0f7018602040a241478d3e1a8443b868b082a11a2040c081049226c2040c08121ee023c750910d01aa02248bf8ae9063e26c433f82e103d643c4478840b02561afc0a3852d09ca264a0a3c62f147e060451d414581ee030c040831710ce28c437187a3145503de0618081028e0c7c57490f7221a45fc04480d113621a4c33f82e10462193c87880af028a0cdc3cf80f71416030454740f78b9e12ac0a889ef0b2632b417280f70d3d051688680d521ee02248bf8ae9066e3a8404788f1081604ac07c81450d3e1a9437c8eb10ed605fa07bc2531d621c3c3688317085a173c25588770732110c138827307c60b2407b417f9d5a24f456484ad0df505460db9222828f030c0408867028e092c4e98908828f3a847898261028e03ee07d8ab0828f18ec7758ead1dbe1e3207dc4ab085a3a7c0448ea10c5e202455540d38ad2159c4f940c381020c5c1308147145a2ba40b18a3d149224f43a98eab1736195c51385ef0c5a05fc124408b8ad20c5c045842d03b615b4176815101f6034c061417f8c5a08c419e82e10ba22ba418f8ea109ba28e44cb8c190a9a152c51a88d90c4e070404790a1056e22aa0a3c081028e2ba4789817e828f020418b814702fe058c1708235127a1d4c34e8eab195a07dc7568a9283ef0cf4316823103ed08d63bb8ad683ef0cdc31787530ebe1a7475586c5028a03e412886e7036e3ab4509417f8d0227e20a3c081062e07dc0b18ea1028e2b5c0bf8ac6828f0cdc216893d0ea61a740a280f9046a03440a3423585c2049a0fbcea111fd055e1bc8d008103055c18f823504c6020442e81f7046a055c131808110ba3a8418f83e521e202bc2ca865501620ce444c89ed1f2e19ac20f86cd150a1c2443743e582ae19fc040c15704c63a8411a8081148e46545084081897e40f406a8ef715d2195422e867b0c6604bc5a4916b010216fc21c426382ae0c7c11a82630c960f940fbc67f21e207dc51443e5846a055c3258ae9063e0f9487886990b2a22644d28a888d33498454643e582ae19fc131c15715d208d43188559159e291c56a84a90b2208f419d842d0cb6098c3b087650ed21a6434b86cb07ca) (ReplayFast.packedGroup 6 0x45e401f807f0e1a0f8203bc03f002a0b7c03f917901be04bc8a888f71d8e03a4244848d091e0f840df83470d6244b42e68f5103e6224201fcf95002b01fc03b9181002a01dc01f8ea100b6219c040ca6313b63e84530405b8cf2087201fc01500ee296443390ff14c5005603b807f230201dc4338081002a464c26b849300b63a8455f803f096a038444e895680b701dc25a808100fe016c46e808b027a255c1799233049e49fa045c0770102005402d808b10ce03f2045c07f1dde45ac58185db24660804127885280b7005403b88f10102219c00e8e9f1e2601b4044805b01f602da02dc4b502fe0edc21f401580ee219c0408679002a3a84091813d0626255c04484b501c205cc2e5861d024e058c07c808b00b617cc5cd81510ece12040a241739fda115c24983fd09a1058e5408abd13fa090c2b48cad0d3e1a8c35e8eb10d2e1a3439f81d90c8602f42db848313361062091c07710ce020433c80151d4200fe01f808b00b62e6c19a87651d6224f492789f480b73e844f3403f95022af455881c9127900560408077096a01fc00a861d00b62374127812301c204f44ab845705e648cc01f8f8d2411048e03b8867010219e407e805b80ee19e404088671d3e3c4c044805b01f7030c07d87531d56139440f405b80ee19e443380b6802b01dc33c808110ce117402d8123002a1b940b1858302e603ec3a98eab1736207c40b88271c7d05ce2c18a9f03822aa44398aae802b03844ab92330029058e03b812300b619e44338162802b3ee409380150231058e5508abd156227f4555831706f202341bd412380ee12d403f805b11ba19e4040886702c603f60ab80fd02463b7c07d4163827a255c13482f324663e3441041238ff61bfc40f40fd94fe070494489fa80b7016c03b8e9f01123c4c33c808110ce02dc045831701f61d4c7558b9b103e205c1bd40fba4be1e32045ca7f0c9226da02dc0770d923c4c00e808110ce1174036812b00c603f409185530e36117403b886701023c4c364801d00da04ac03180fd0246152c03f8679065201843e4805b096a3a7c00781bf025e132c07d832f00fe0ca400e812b011608c427a80b6824717541e840fd8c3620fa07dc22f20a23b947a98ee304be49ac7e4885a818743fc55440b79e2603ec55e408b837e07e49368874810301dc25a82d90102464c26b8493011603840618f1312ae114c096923320fd022e03b80812326125426b82d9096a01fc0458ea1215e2afc458824f0246455c096812b00160744816918d0821022e03b808109ae0b6403f8867096a23c40b188dd01fa04ec1278173049e022c2f78629079602da045c1cf0346022a0b9c2d9068648cc7bf9235044a3b9477185bd0bda205431282b9025503f603f83431606093c341408180fe01dc07e808112ae0b64070812701f2030c25a8f1311ba0d0c12792350b0e1e0432d408180ee19e416c84b500fe117409780811d4242bc0b9824f02463d548ab812d0256041c0058f2522be007c103412385b2219c0bd812303020bdc87a417380ee020475080fd0cf20b643d4841f02e6024487a91610626158c4b580f793f6090c3b7408180ee19e443384b500fe020421180f711ba093c09182a51f1a455c35c412385b20d0c0bd822504563b9477190170bda189c15c81270256037403a40f78102108c03b82d9003a041c09580531a09020607e80770cf20b6403f834310ce12d422e812f02c6237407b8fb921ea037406a82f506260bec46c8a990276093c0918f2501021ae408d82bf0bde068e0e7865703461d920e7c58313f626dc0e08870810319e41a184cb094a10ac2e182bf01f20204861869f03473ac43c6893d22ce27d2040c9fb155e020455441238686021c112822b0aba11aa07bc077096a01fc16c816311ba19e407e834310ce1174097801524663dfc09d824f246a089430685871dca3d4c7718441087217b431c84a50996160c07b81a301ba0e4c1e6854b046a0c5c09181cf095a217a11ac9fb0486073a07bc1c101ee111449e41c193f615ac55441a38826336c13582651c55058e00e8e9f0d92023c00788d881fb01dc33c886701fa030c789815681fb0b6403b8867096a01fc22e812f01fa068c7dc90f501ba035417a82f705f62a6400b816307ba40940e0824f22ae04ac35c820789961bdc74c85c3106610e20e0c41f13fa178c4dc41a380ee03f416c807f02c602440b9824f0302041c941817a830342bc04b807501aa04b20bdc34302f63f6454c4173a15e1ea446c849301aa23920b1c07701fa19e4433815781162af207ec2d9003a3a7c75086c9011e003c08388d90256455c2118d04811727f437f8aaa80ef01dc03f81170116294452f8ae90e32058c33d8a6d13c229cc53884ab03022e6a045c07700fe045c1a182d901160dbc574871902c619ec1188a6d134627845398a71095615a418c86430ea61d6c75586970d82195c2f78a030ba21994533808d0ada30640d480bc8117297c03bc08b00fe01dc18f833f15d203f4634815705c2058c1b782310346070425f8ef7207a0224068817303b607de2b4865083b72a2c49e856910fd05ce18b89af139605cc4e841c1846218ec2c19269038205548fd857105922a1a0e0c9af13a221644e241a3862e27ac5048a1302e7173c255815082af01dc03f808b067e058c4b689cf1522))) (q (q (ReplayFast.packedGroup 6 0x43433241cf807a00ac0e781d10ad225fa0e8c1170cea02cc0298953046248b44c041cf822e00f40158247025e19d402981c512163e8448641c5a0863b1c3a1801524d2160c24584890c36183c1af85810ab5054e53886f514d904de0e48559022e04dc33a89d0826f273c1238fa1131502768c582c080a70cfc18d82550d8e0a42015c02b007b0d5c08b402b848e00ac08b835518d200f402985691265014e08b867b12fd00f608b824700560d54634907721f245ec01e8487123d00f68bd90771f660854210402b83a2073c18d802102a6091c118805301120b3401e8c2509be147c01588a1123e028c8e0809d061624cc4bf86f10ad20c6424381d916ca1b045f4875b215225da015c153005622f48219269084a39a2015c089067e071448580df0056410c182926920a648cc0ec86f10d7a04da0e2cb7b063247ec09c90430ad20764360875b0c8612ac4804139863249a456381d9095622e2029c1d1039e0c6c123833f00a604e447b8ef7015904e65b9815304622284499897f0ad20c648fd8c15084225c481488192342071428f845912ee12ac321875b0d821d1c12b842680a70c6c1238b730042054c19f82310422014c1438311027209ec450893312fe15a418c91fb12e2126c4bb84ab0c861d4c34e8857120603e4861898083a31eb40e7c24706960c6c5d686870272091c47a80030a36158c0108eed123e02cc152833f0dfa06cc356822f0d521bc20e6d28519ad07264a1905513ae232426e801d002a23dc06f8a41011f023c3bf88568383045c33a8a4913ae3e8452341b9802a03cc1af41b389be48420d7cf1d0f390176445897480a7014c24c8491178e303433f824705f21c5a029c2e11de2014c02e800305f20cfc0d98247035e28cc097891e83670be41ac419793322bfc576819715e106be5b7909116ed068e5688a130d122b820cccea11141060e1e5842283030f2401c839082ff131426c84d082f735dc70d81911b6105e655c88ed12c205ce25a8ec700b5058e3b387690d161a34242846282af182c83d415189861ea209ec6ad0455048e31b86390035033e2a8855301861e440918327016e1bac067824f13a6059c05788fb19a9048e09e812307ee15442a980c3030619cc3c884c502a23d648c9822d0b0e0d7c49f927d19590546057824d131e28ac517824519c2159c6768cf10796416c61c866303321864675413d90ce048c1fb85510aa6030c0c18791047a19cc057813d1eb208b42c3835f195a1a8c35086cb0d1a1b5c0f49131123904f611e824d19c205c448c41238ce621342a980c307ee24e43c8854b07ee25442c9823d22621c0c39d85b10ace255207bc911011a2472067c673098a02dc5a48b030c22198a061c6730122028205bc4b302fd02861a390e6812317e48c24081a282284a03fc1c7078236aa02dc0150e0e0074025805b012201fc26188670f521fdc04080a113ea27ec2c587fa8143012c00a8707012201fc26187a90fee219c00e805b010202847d08ab1127a090c2b4875b0e7e21e2050c315157a03dc54f8a7f0c620cec121858f22c6094c27a87650ed21a1434b868d039a10741d980bc8123038489e842f027a255c787812305ea024405b811f019e0134309878880ff0074025805b15722ab425589f9002a1c1c55c831907c2090c2b486810e9e1e1c516405ba15e0054383805b158a3bbc05080d50122045c3c584271a09012e025801d10ce01fc0ab833b018643fc4f9885f0419012e03f801d13f22a9c55c804b244a47ea03fc0150e0e007431d84c102a2218c55d807f06590546430834d0cda0d9c58140a1958a035477780150e0e176c04b8117250a185c050414593c2284449e8a08826f1cf44684123a15e049481980910efd03f64fc8ab9154e1a2451640b7897603842178957109215e43bd81270212025a045c3fd21a101de6458c6d1ccd012e4fc813714bd007600a8707003a03cc08b80150e0e007438c82a105c21dec26e8329025e01dc1a782790096007c0458ef50916122405b810910560bc205bc47f035e0c440ff84750b823024313408b8ef604bc04781e1036602da025c0150e0e007438c82e10ef61374025878a80ef007400a870705c21dec26e8ea106520dbc17f808b085201dc04a92851a09022e170877b09ba1e2c045808f2272420207dca4723722b82045c4dd06521dec1b7877305fe1df203bd1352101012e0578564803b00543838ea10d92007400a8707009618043d583e080970054383808b009601dc1f040e98d920ca474e81390f421f2a05bc77f002e1dcc23d812b07420e9a03bc0e90ffe2b14777847b03ba035404a80a100ed012e00a8707011603a40df86c90652012c26383471ff620d44058479234a1dfc05b856481d31b2419486090216221c3e5808f027d022e00a870701161eac30086c91d420f8400ec4b50ea20074006800f0986134c3c58422811702bc00a87070d920ca42b2877f08f607743e58e9d011601641268178816f06fc19480150e0e04bc1a38ffb1eaa3dfc79285971f7a088416888230fae15f425f844a8143042402f847a8117037406a87bc80ef1304195800f074201941b1808b0a1a01dc1b6408b898206fc1958633065204bc7728f1d0e2222b410d923a80ff448405040778bae191c702801a802b01fc00a803f028206e201fc077002a) (ReplayFast.packedGroup 6 0x45fc19980ad1d4222fc25a831f221a04bc0d18633119e19f40138abf229e031c3838113048603fc0608d45199a232c10c8082834745fc48788b3015a3a848bf88bf21ee03f4044910d01a208fc0d181f711a9068e0568ea1063e19fc16e871681fb45fc07e80db11c503f607e858f063e19fc892833b04863e843b088e911c103f60568ea101b622d207dc21104ae0b6c07d820906dd03ee108825705b6037c5e184a7064a087417e8341067e0a4c2e5926901f618f407e87532012068a12bc21104ab037c5e1821d007d084610889f9043a0844910897e8423087416d893312e20844344897e84a313643a840658a8e01942618f0a819b04b405640c98192033409280ac80ef01dc571423b80423cbc86483f31e6d08e61218245131508d61df8f4c82e30f4c0b8421d843a23ac2f488a0843b3e544af814105b6084447c9195130108460158f791285082682b802a83f344b40b041e7885a438a0e9c48b1b9d043e261810e83831254269416f855e01840b786f0836b0e3c4e1838c82df2e2c0b78fc10736151c0b8cd79055105be7848fc102e20f4c0b782a883230d1c54d4171855e047c089416f9f820abc1d685d91af10526038807900b20f320a0c933020f023c45040fd811e00ac3df81c0816708ec18b862f036e0554370408f811e247c047831d05c2240c76e824501fa023c1708edd12860c74481898106720914059833d1d5a1d943b486d10d961cfc08384f512861644122819b0411041e12289431296041c2a682a90a9616445278209036a0b9c176816f03220524137826d0b9603443138127025a040c15a92310815041e2c882450b6902ce059808f0282045c33a8107048a03f2083c08f123d03f64a18953105e2602059c0b305b6041c1b28057025502ce0478117016619d44c040b3811e05044a18ead011e05043b486cb09da02cc48f89430472247c4a9898102e2164410440b3822e023c27687690d960b6c18e833d03ce08c401589810b2202cc0e9816f041102ce12a916d0c0e17f4307804f0246070c78f8bbe812b02cc154408f89ba007400a80df11ee023c383403f91d60f8401f895f097e1224245805b03f2366c06f8795012a166407e403f9566257c01f88ea841b15ac4414175844a05d4114420782461bca0f0c7c705d206543e0418b83c2477c0c5879684031e048b141ff83fe1d144e341ff8ad2159c4c441f991ee016a0f8c7b91cd6010c75b41e99ffe134a046c08d012107863b18da883b7076c61e8ce7031e33720edc1db186e064461a41db835216ea0e8c55d081d073e6c2917d191a316a0e6c593149507260678fe8838b07c4188417d9cb21ba473d4153891642320a2cdbb1b8a11846a0413985e646aa09bc62506fe18aa09ac4df1e15000649d89190f4e00044ac410d8b1e164c51d40e3891a40c206ec7cb0ea1036e18f837481670ebc05983b30762392a059ce61076a38d2041c0830621024649980910cfe24a2048c929111e24cc048892d01b6131433386eb12d217bc49a89250ace02cc257892f045a494c1cc8931124e1d4c07f842d0e26119a06dc091125a223c49989370676036c49a856713620b84118911b12460cfc4888ff50079036e49b8933119e158c4d8896d04620cfc88d8922816745a449940918166024449b40b3926622c449584b10b1e458c3b4868d220e21bc4984091a11224ca040d1bd06e21bc201ec081048e0cfc33f8a33137a3e2c0718091042e0854059803d096222c488384d301ba043406d854523a9043637e81b32046197206ec49305ee0bd454c817d01b6463420080d9204a013206dc2f7216605b4418851d0a2220e431481350562049a01ec2150b06036c01e8d151c5a069c6cb40db8146160c0c1803d084102ce7c5867f0c4a18ac158815d0255024612380e3067e28cc17b82f51f1619fc4de8081012212c4458910709a614cc24980db045e0a9405991570366408c62740db9dca3b8c80b85ed0c52313c8288849153201d2059c2a51f3a40748168838812319fc123858309de060c01e89c88103091c19f8f590cee439c8bf8217012245a417080310962038c2c1855b007b24d42b3892c8057072412381170ab204dc04e88bd005600f433a8ae9028a1d4c7558a130676020201ec247013a24ca015c5590392091c09b809d117a00f401580b3208624ca059c11724d202cc02981c51265035633a810c813b00f40158247039e027406a80db14e22a440aa82c91aed036e2b48319022e254c33a86d91301035606a890b015a234c46f85691dee022406e40d584622ba400a835f01aa036c5388a9102aa0b24654877b01ba49a40e6866481bb0b240aa82310ca215c40688583080e40f206dcae901aa00541af856901b6054c3ad873f244e0aa43bd88c30271036e0aa81db0ca222bc06d40d58112023477b88ab159e299c5638a8701a2149a04ec1cf022e00f401582470462074404e8ae9002a03541af92690b06078404480b5011a22ac53380dd02aa337c6288d8500fe455a0f0c58324d207845388155195636ac0e387f11b09078606d815502731bfc53340dba3f604e204ec355121602b446985691dee191404482d30cea1aec360890d0d3a3aac3ad833b0cb224f42f78901013a036c26a41d183a2076633a811683a325fc2b48319021b25ac4c040d5802a12fc1af903d01aa)) (q (ReplayFast.packedGroup 6 0x18c402789530056250c0478ea50122252c119891e8057050406a802a828300ac18b81d3087a252a015c20300560cfc3ac897e81ab05042b480d5022d013e2ac804e82ab02440db823712fe15a419b81d6809f013c450409d8ad21aec3a987b7235a18fa027c97f011e024448f804f013a0922027c08f0122247c12082d5067a013c4a5815504c606c4283910121ae173c22b897683b7378c6f38b4d18e5002600481db0416020c13385690396239c4b540098416020c00488a283b7082c04180910cfe076a105c5590416242c45e8569063225ac13341b19ad643e483b90d7146e31c40d88e0083c307843fc87f283b709b40ed81871d8602c405787ae84db1954133426987e6111a133c1db04ce4224056426783b60764475420b833202b20edc8ef121a020c4524187815a033e7508896812b31ac5a68de080f70bcc7eb4009819e0bac004807b0106224a004c0ad05d61f64004824f05d609a41758679019e02b425e87d904160024319807b004e0c842ba8095083e01e438b82d70c3e184c4c2811319ca061c5ca8d87007a055445d40959bb60baa03dc2eb015a00243ec824e80130bac05680cf0cf21f642b7816704ce19e426b8679015a01ec013861f0c26233c136856f019e1f640b3841f07f601e433c80ad0dd6497400484bd0eb22614269833f0226193c05781db0a8e025412e875480f719e403d80ad0cf215bc06787d902ce099a136c8a704d3020c4464267914e22dc4668263848205546b54243848622da12fc68f1cd909766888239999e11846814173848a229c0abc211047205cc0ab41fb845a07ec3f2810c84af3404681919d1a1508fe0988033203908e64b282118422023c11c423d802a1c1a11ac28701e908b61228243130d08460ab805b80b605cc12a41fd872e321a0fcc4c31e6d07de00882a30bed07a66a58e1308c23882066c4c3095e134c2178eb708a6147430e860f019a23cc0f44149829201da0f4c38f205a212406641e7896a0054883870683bf0c6c16d871683ab0d0c0fc41d3863202420e6c5a10e6246da0e4c31d21e105b623d83c101b9053633e88f082630b84000411f8f96441a08ac1330262102a07fc4c309ae134c1e091a68003045408f800112b200fc44d4001822a047c07f85ff00021c8c0b689628003256416f82d9058e05e40a6862f095a1784339800112b6053c1ec858703cd070e261907f077a054c23b41b9898606e20e0c039071a06ee25785e4837311dc2458855220d060619181fc814b130c0a980a501b9050e24681c0823f03fc2588115023e06e488381510c423b340a884b102ae24645ca8cd1028613d40c041b981fe12c408a85ff02da06068b4896282db163c44c82d91299055e1228918829b25244a682a712c504560b980fe821b091411e898e81ff0b8416f805b12bd03c61d6837c80d301a4154403d807a3952077c14112bd03b629c823481bf144c0c040db898e055a067c3270439031e09181c2818312d47dc80350e5500fe0608889110a19cc01f860122ea441c7f181a30f96018c7958623130a10ca060c03f045a0304062c05b11d50306116895e816f3a84056403f816e087411680c112be00fc5e140c1816e08b44af80df11d502ee7dd842f107502de26386010ce60fdc05b8285019e02ec26781d303aa20a205dc6010ce602dc14280cf223a108a05bc673223a18041168673111202ec17e82f3049a0bfc44283270182031431186290bce02dc8018ea313a5031606785350aaa179c45440c181760bfc17982fd1112221419383f70ce6131c0608297051e179c30f90030e9a3a8c6fa85dd03fd030605d82f305fa22143398601016e47e40e48628816f19cc1418623019e4392053c7210bfe259c1af409f8bf610d2027cea5114100f66a984611cf900ee01d9011007a013c029c3d102e2107c3f5404f8cfe03141d580630c520b843c9403d8cfe18ac17082d705ba027c029403b819e0d4401e8611004e013c7c583c50372184433f898d1362009c3088619202200ec18d8ff5139a1c5c19f81ed059a02bc058842107ce04342b381cd0b2a251201dc61905624044062859d01ea00ec15280a70fa602c407f40a78b5e031a027c5530c321844067867f013e029c30482b5009e1f7419e80c501da0c6c1f88291214607b43e981df0162128c70240a7813e19fc0298113102212bc3f683c51039027e07980db022500f601e82e105ae0b7430f805301e602da029c0f1022a12bc0dd403d86a219fc04f833f22e21f4c0518625202215440628053136225b407782a50fa6160c19f8ff522e2031c01e820d0841014e33f8351013e0cfc8b880b702da029c1a8867f013e1f4c19f9171016e05b407883270b060ee431284c321aa000c1528fb7018205340298f5d093e1244251874082db1fb41df875c818315442a9812304ba3cf415e87b101e21124183850d0aba412205bc7dd0181027e2a8867f2022033c06284d700f60efc0588249063a02dc89280af03460d7c08c816d0076030400a809e8347130c0f4416da1ea03fe1f380fd8b1e236a077c67f1362435419f8edd137a25b45198ff50146160c07782f7220a05b424a85611f7a085c063803d041a2722063c58303fe1082060c0c50226036c16780ec8107020c2c780ad1f16107c15480fd22e61da4346886f01e61c1a041c0fd0536) (ReplayFast.packedGroup 6 0x1ba423a416f854e0b3c0d581911766041c098812704e205bc3138fef00f905be0838131024e0b3c0c882a704e206ac1e684730c4e07642784107824a04b40b7810706760a9c1678191219e0c5414d81cf12310cee09683398c421c72083c12d020e1c7208cc043080503260038119071a03240dd43378a2200c4312407d9c7239448ce8e66805701f40154241848200aa050c0a1005508de11b802a803b00740154141828200aa066c0cd005503fe07f802a8387070c01541e783ce00aa0dcc1b900550cd6727802a82db05b4015411f823e00aa199c5d3005506ee0dd802a838307040154331a09600aa0fcc1f9005505360a6802a865b440c015406580ca00aa01dc03b0055014e029802a82a3054401540f381e600aa060c0c100550296052802a86573bf40154329a08a00aa193c4550055050e0a1802a8033006401543198b0a00aa0d1c1a3005506d60da802a862b193401541f183e200aa087c10f0055037606e802a86231784015430fa29e00aa186c7e700550946128802a82a7054c015417f82fe00aa071c0e300550c2e4c2802a8187030c0154309a30a00aa183c79100550c16285802a86073f8c01542f98f5200aa17ac81b0055053e0a7802a85e7220401542ef87ee00aa176c66700550bae3ae802a85d3193c01542e7916200aa013c02700550b966b6802a85b7263401542d5a2f200aa169ca3300550b46467802a859f1d4401542c9a1ea00aa163d0f700550b16883802a858745d401542bfa20a00aa15ec8f100550ade391802a856b26c401542af9f7200aa154d01f00550a9e77c802a854b136401542a19f5e00aa14dcf8b00550a5e375802a85273d6401542919e0a00aa142c4c300550a0e257802a84fb131401542798cfa00aa139c41f005509ae33c802a849719cc015420d89a600aa0e9c4d100550746267802a8397133401541af899600aa0d5c4b300550646258802a82af37845a88c6a827f064401540d380561504258854f03a2006a05dc02b09861fb430a80ba816f163c1334083805612c429a81ae80e719fc015406b8bd600aa024c4df0721011e8b4802a804b00ac24b848f09a61284187849d0dee01240128047201a01ac33f86330b06092c4e980d3179101ae0158303092e123c2698639061a18dc31a90c7044a20041154047808e012605b8024808f00ac024848f004a04fc24b830f0942127426981d30dee18e41868637060618d4184900d246601ac023824f241208ac771807280d718e431b830304920d644e987b117620ba40d38bc4809300ac24b848f09a61284187849d0dee00940d5848f0c6640342c181ff16a5011e041836e804b0834139802b092e0c3c250849d091e134c0e9813105b218e431b82e10f62187430b82df04f2047413e8915004a304c57e8047133617d2023c0210942125c247849d16fa2d8c1358bfe804b18e431a86ed0d6e2bf46098505008e46dc39987370d560b0c0ab85f5004a1c7c03581cb0092093c5c9427d98262bf40d485f484f300ac24b848f09a6185c18784a1093a074c31b86390f620b8409882d90042171c390891904f2304c4dd81a90e1509e60158497061e128424e848f09a6074c31b86390f62008435b8ce484e700ac24b830f0942127424784d303a618dc31c87b10056125c24784d30cfe304c5e98919034e17d2108c9bb034e2462106c02b092e123c26984a1061e127437b80ac83b715fc0ecc50f0a2e189a02fc05f094906ae00e80ac834b0164826419f84be39bc30b883c83330f4446b40b78056007405b415982b200aa0c5c18b0c42045e0cc8d6b022e1dc20ccc3ff0356067a0cac19303b6326472381950419064e3108361012a064c0d58195169a36b208bc18d034a3152062c4f71c5e317a042d2430b3a01da015c117018a00ac042802b015a07644868fa1033222f20ecc1d90189021633d890a805700ac10880c5022e021433a82e106de0cfc05780b124b633ca047cf31236d020e0478083010b021404742098236445a047c209011e02da02fc05f1e49021633f81e680fb021403e8f0484e314643bc425ba1e240e412d426f84da060c2a88081139109b62de855b0aae137c8de421d9cfe462472f40c592be0874062401da2f20072131c3971cbd09561cb8de4843b095447540fb81f645e405640fb843a098c11e876d01f5098e056821da0863a844758209064a12fc09f8089208623ac7508b7b043a242c45e89010ad20c6425586430eb61b048b783eb1191094e27583a2848312c47fe40a18a6a155480b901f0062028211bd02b074e137c12842338ace05e2069c0d302f108366dd8b4d18b907de29881f6841738e46458b4d1ca1025604a8de483af078c89141d3899a1f8a050c7c501423f6a0dbc451088e027626f809d001a3c8a0d8cf1b22463f0c87982c4819b130c0669175085e04742e341559cf2395c7438c908283130c35b88250ba5041e310807681df324406ace3f16a239e2059cc911c7e2d3472b409d89c20e1c1ef4091841a0242027c6090f9500ae4af81170cea260402782310056250c53280ee809f0274027887b0121013e04e846512fe03544a5804f12a6094c0158943066202cc48f40d589da027604e894b0056250c450808f0f7e055204ec0d5130200ac4a1821d12fe0b747568eab020e0bcc17e809103a6027206ac8a11302)))) (q (q (q (ReplayFast.packedGroup 6 0x1260218e490a7242ec6a6918908ba02ec78d8db9000a06440bb8c150092078c74285550a2a2e3c6c085b9031e07da024c285013e0f6c0ee8031003500160218177182a00142118e3a800b1eec1428049036a00140018f23040a137c1c58f4503e105de6138beb0a2605da06ac12b0c32188408f40bb8086320c64d85130a7202ec2cf838e8177144c5828c1523123ca4001839103f20fcc05d40438086324205fc471013a150c89180491e46000c0da409d83220fcc0eb404380860352024c1b71ead010e02187d51a19010e7348c17182a0a1411d8d890352010c141842f094a0fcc04e838f000a000c10240438f0a3c6c6e1828508ba305c60a819107e612940f1846d1d0a355415180110d6a1a6c05f8d2f1a1a010c024829881ab152c06a4175868605d2087cfc10c32188408741a38392068c74985a91c11072674781a3834616942d58e0c83473a442d38e0282af326473f8b511c8d004e72c80131c8104de6f98c6b1d0e379207dc1571be5037607d87bb003e10bc1428283180a129404e838f08a2000c06e40fb9e9e0e2c028838d09be167c0b8408f849e3a8407d407582420e5c7324013969a324a005c5350a6e0c14003854b049e0074118812115ca258a003c00b05360b8403985370346023c29d853503063b34085801303920d7c11c8055000e01d2005c29b05c201cc2998537026e14ec29a84e9025a4354211800b03b21f4c19f896d03b50766039829b05c214cc09690d503ce02bc0ec400b832204b409581e702861044005810b1d86076629689130b26343a09bc29b00e60b840ec813703eb40b409641d9807204c480e902d0a6506ee0c8838a829b06fc862853b0a6a19a476290c9000a000c09c90e88243163c4b1410b84921c5c19f8ed2811f14dc72e808f192e042c5a68e45218a02d4660408f8a6e14ec6e2810b00f204c471081bb011e0b0423d8121135a1c842ff835f031a14cc0a682d10af636341468126811f01e40988e21023634cc80e80371b1a0634132808e837714dc1cb8e5c821714dc73640c780520e54142819105f2025c2178849066a0bac00f80c6812f06ec039805b012e00a41ca81bb021611ec19980a5007e18542f7842312c6163c32b87690e7e07642b18b890b5a467472041d9872a468436a8256812f025c01f8963039b03e4100400d801a3abc12b4097820a015408d8315055e025c21141bb80fe1c72085c131037601440c88285059e0fcc00f85df0072168c1c880df0216031c093800d002e4a1402b803f1dc6073402d8cb0839b432416a9145217208bc12684f71231031e142877f08de031a085c039021506ee02881ad83220a14039820c828f362c70f88651a61042e06f85a30c4d01fe162802f8322108a014c02900fe00bc027c28503a60a6c0d580e3009e0ca418a80ff9cd203a6119895881a309240f5884a80ff00a4098828500aa4a1402c806d0666122c106811904ad00be098802f00de01fc7668cfa80ff04c40178035024e00cc157806f0fee00dc03f86b708e61ba407480d110ca37040c68917053e39f2078c0730c51034607881a71a66034469140f19a6a349414f818d122d03a61578d611b0e36340cd80d1853e245a03fc0371b0600d4696826500de1fdc03f802d011e06346dd408f826200d401982af006e246448a831b051e0bf4169407f806a00dc72a8d2d10ca360a017c07507820f2c03f8e55005238c4098811b1c2601d42818d2d005e03446dd852b0336023c3f48d83236e1ccc39a86ef0dbe03c421d8e5b21420984165829f1cbe183c72e408f8a06023a068c11b00ea042c0988e131a5a140c08a82b1237a3d9429184df01a2360c0d3808f0db5034609880291c262fd4045902902d603a476e8323123206b418586271bca3c84793407f805201d41e583c10262049c03f90d5028e034407f8e1281a3034403a4147828e38cc2848e62828f140c2808e3681ff36ec72a852b0336353c0e68f7a80ff01d41e083cb028e395407f83c10262034403f8e13034e01cc4d487831a9d051e1e08d8281a301fc3f7408b850a0a0c153842f108a2124198820900e900a61428029054e211483f4029807200a429082e504a100a6099803900ce00a40a38029078e3612014c133026200a404583c71c21022e09981310072455c67c402981be04cc01c8e5501a234b408d83331a9e054c1e3907f0116168c02b8cb91cb600a46dd40d1826600e409880d1203a0f1c728414196e6433c0498240826700e402c83bd00e9048663d829d053e355a08cc61508f50036002800d00e9041e8ce8e7e81bb0a0c0dd8c05000a1722063c19102663b42027c2cf054e031c08c815301ba01dc090811b009e041c12c402980520a7436e4107859e031c153811901ba01dc08d804f0356064441b91bd1852048414d810702e62102083c3151231037616781ab03221c742c180c70c2a037408d810703da07d435c41078e3a185406e810b018e046c14d83150e3a18840a981410b5e2462063c71d03b2186c0638153020e04c48d18259862a0a6c0a0816f907a2462063c1d90a2e05bc1678191035612442b1831504f60a6c18182590b0620dc063832f02e648544b141d982de041c0988127059e06441538271050a054c3ca871d052a076401b862708e642b20ecc28503b105be08382850e3a054c0b781d98c2a) (ReplayFast.packedGroup 6 0x1f241398395120a2562027c01d00a6001c09582d90bfe0c444b1812100fa1da4346804f072a1adc0e7841704e60f644ac407da42e2532027c053062200740ac804e80a7007409582d905be04940038cb100fa01fc043808902e20664029827306d60e4c26f85191f960bd4074852e8113001c2ff895b085a32c41ca86b71e1a41341828963024218c40e7827312b20f6425490e1082d021e3ed8041026a1f2203fc0070bfe0074092812b0c3242fc2a88fcb1e1626ec0a2818f0e1501f616f8cb1000e17fc0338619217e3aa44dd870b031e41e40a24067972a01a4647403ba17e435438a87da803b019c037802f000e00741e590750c2a05b401d401d805e092c0338131024e0454036800700fa183c00e80c705f209cc2ff823d09263c341ea9213016e2464733807f033e490c05c8141174213fa03fd1bf0a8a1ed46c2815f034e085c70c401d800e007448c804b85aa012a00ec07d005e092c098801d0a8a0204304804e803b00bc125807f003a013e003823d00b9007603e85ef005e092c033806d038600a40458395009e0ccc0e5842b010e0b5400e813a810f001c4ac896312b618c41ec86570952445203fc02f049609ac098800709ee08c4127801d12c603a43b7407d80ce05b40988127000e189c86a85ff047a01f41e08f0902dd01f60f482110079019e0338395005240aa033c0670846031c00385ff005e092c03e854b016e0e5c154817c80fb019c21180c7047a001c2ff807d02aa00f203ec02f00ce108c06385ef049608f400385ff016e258c1cb81630cad019e01780670c2a014403e4067800e029401dc25f0bfd00be003802f0e3a00ec13983cb0262019c13e82b7057e05e40f38007123225642b3814f0b2e18ac06182ef09c62a5c2f3826c80cf1c7401d8273000e079c02ec96321fe256201dc007007640ac026c2630bfd00d680b8074805f001c0f3891900ba06440d5848d049a000401d85ff0e3a049c01a8067005e01b41e083cb015e01340d191bf018a160c27b80d7017211fc343808680cf001c00081270e3a017414181ab0922123c01d85ff0f9a01340ae80b11fb62ea4330855f0c560a2c2de405d808e001c01d820d016e02bc1748007049a0434679404d800e09340868226807700a41628395109d001e003829a806306440e9400780ce00ec11e8131012e001c13c832106ba0cfc0184007812e019c11e800704e60134189831d012201fc046896b00b901fe051858300fd0136039803b00ce025c15a823d02621c5c1238031815e03f40588d0e800f001c211809700623b8c033803b205608f4766804d011203f403980ff1cc9022601d800702621474039862a809b025c7718067007640ac003823d0262095c01c83872192147483f80ef207232c4286906480630134033803b000e108c815800d007600e41c8872907e6022401d82b5007240e4003809702623b3405e8247006214f4039810a817b00ec7668067047a04c405880730c56113c05e80fd028d02f605880fd1a2d01360038423032200ec033809702623b340398f6f041a21f405e84930b7a212406c825b00aa046c02683310e52409205ec2ff05ee0b4a018c03b026203c2003c2b5007604c403383c30062001c3e74097856a019c01d823d02620a4c1768297065a2f348e5902f0f9a05740c8831d0846028c2c183c7049241dc10180910ab603dc6628cbb196e32bc1ad8b9080ff024465f403b85c201cc03f803b00ce041a044c1912192039c155407f85c2072201dc07f00e60b8415a8337025a04ac01d800b0aa901fe03f83bf053501fe29c806707520bc2033c06700e601fc14d406782a2019c17081d680cf0c340d680c700520e5409881db00e60a6c0798dab012e019c2c181df20ee0224048826e8113028c2c181ff01ee32fa033c1ad012e01bc0988029072a01cc162848b066604143b9830d0236042431582b51b5603c430291bd094e172c118814301e6019c18e8edd08fe0b4c057808705fa0344044828f09de245449080bd062e44fc34a4097835a025c0edc029072a0a14141842f0586404c19a811b1f4d025e04b81ad85c206b4095812d053600ec21141d9891e009416741d78536108c0c181c9825a00ec09540e781ce0a0c16f8b230a521b3c1e381d281cf14a407382df01dd00c6288803100e61892046c08d12e5009617d802481bb01dc06e8170838307f42ff41b782e606da0ddc1910419027e27587a5013d06de07d8c09012906a6050803f035201cc310824f1d4206dc0908012836f3c6c07685ae836b00fc0c88231058a01cc1278ea112c62e5459841a9818e01e20bbc0e30651054e28e82a521422e84612840f20c5041e314862b224607d40cc40ff820e391a077c12d00724072070c47d03a5037e18a823c80a31c740a9807304d6037c05680510382200c07080fe81bf1c740a9803903220b3c11b872101de479c06f861b064e1abc12f40ef8e3a01cc0c882cf0e4200e411b80ef047a0e5c7298155972a2462077c4b91a0902de090823d016d02ee7cf88b6816b2bec6088b5117c1005e1ed83dd00360e8400b40b380e60b9a024c24f0a4a0932002c00502aa012400280b28093431464880b5197d010e15f81bb04190016021800506ee03ba021c53905323432002c0431cf20124002804302ee30548c48f2900063b140fc83f3054d)) (q (ReplayFast.packedGroup 6 0xa608680248027000c0098023a486039c86440138006000400980290046066428a90190aaa002c11440298002000c0508199004700dc09880352039004e003824d021a009404a4003800e00040018013018e17fc11e80230a76267c01480a106120e5c00381211cb100a60098003004600b402b90730a7600d4003827300de00ac014824f0ae615dc20488e48053004c0018023005a015c839802b00de09cc29d899f068600d4012805f037e15cc22685770456102427d40238026000c0038023004a043402f81bf005209cc08a83c9005608a403d822501060bf43cd402b80563aba014c0a11d9a08a2011c0130006000401182730052002c811402984e63b3413980a1000e093c01a8049047e04e2011c03b000e093c0bb81f3002b038c195401380261c7400180010026012c2898615002a0e140ac83070aa21ec4310802300520104356803d1fce034c110821f00c6017c02c406381be2fc40498887100a225202fc007045901660098003002a1ec401180290002154430a8041007a188411091e88083001c0c4810d2216089c2ff403d8052000402585130d5a42cc20286b88053001c126824f042e1f42011c00300261884416401580060004009804b0a26155429d871d0c4216ba009c003000e000413980230052004c2ff87f70212116c13984fd036a064a009c00304e60dfc0008023002a02840098305000e0482014c2730142008c009837f060a001c23d80b6804709cc28985550a7616bc13985130aaa14ec31084e680070004001802302e20ff40cc40238006001c0198131006a007402a823f04e6045417c84970daa008c012824d049e07bc2bb80cb1e4e20f2011c23102bd00360bd80410045000e000800302620034014803c8083069c0cd8d60807b09cc41e4029801a000413980030262057c006800104e60f341c18003022a01b44098007018e17fc098824d049e083c10982150aee006c66d8545007a069c0f48bd3005100f600380c70bfe00f4609802981960714179400d8002000c01a813101de0032011cd87031a3702001c00702e209cc0cc83fb000633941268215172a01a461e40038332001c0fd81368003000c0208133004600a4000827300b10106001802304e6038c1484029877620341484023800609cc02080010046017c014805980b2073a014c24f04e60e541de8033029204c40148f0909ed017e05980028083000c139829b0006008c000824f0082016603282f880831ba41398339022d008e0018023008214e42b980748083008c000800304e60e5402080590e4e04c40148f0909ee07cc23e82f88083008c0208002804704cc000800307760644139809901260e0c1fa80231e123392011c28507360e74091886c8003017c5b9800300460004921880f05ba018a00dc191003615cc26d405f8006008c000827300be0e7c03b813104e901d6139817680bf000c13980170322006c28d80e0802f064400b402384e6064429c83bb0a2a006c00bc3db1d361a1c195400180a2000c1398395004601641de803704ea00a478481a51e16137c0b4801700020434114802b0155008e001827300ee008c1c1838518be30945d282f2802f07b40f582a080070144001400f80361f440b4400380ea005c0078f1b1a12317c12781eb036a0e9489183a321e6000c31384df02d6435409590a7112d003e03a8d090042005c0078f1b00fa02040428087036a01f405a81910d4e225c02f8018810f059c3ba8164810b0b7c1408085049e3ddc07d4085a0ce225a040c3a50746231c00184df049e05ac3ed8063a0ce0b7c44b405f850a018c236805f057501fe014807880fb093408680fa80eb005c78d80752056339203ac1b5002e3c6c2ee4017801e3c6c8c486e90a72155428a801703160a140c881a90419005e0078c0902ed003e3a581331e36339400782e52486005c028c0070011005e1fe80eb01ce225a007c00f002e01442908053984a0bca028c1331e363392027c191059d005e0998f1b1742073a007c1331e36003c1fd804e801f19c400784e11f8614fc01f859a801f4014001800f1f860a1478d813303c20e4400b81971e6d013e7bb8de880970f3c105404184e601da012c1310082001c027811500da01bc6f4801d004a01446f9804b047a014c08189191082069c15c8d6b030a189c15982892141014e025823d008204c4003805310822462029c04b003a013c036800705623d94903813f016e37da025c04f1bd209cc003804b026200d48d18041009e01b40038919108246d4040920701b604846fb405182623752027c04f018e40ac00382550bfd013e2118de88083001c02085ff018e060c6f44041808211741e1825480830f2c6f4403b87920142000c077079a001c1ca802900023c2442040358236007200cc01d006a04ac09282850372071c16f86b70032171c21b842f01ea0104672401983b2007438e8019023e02fc0ab4035972a00d400e812b024a014c188804f0c2e184c01d404f800e17fc00e8125025600f45a18ce507d21f6a01dc01f000e17fc16c871d003200ec31182bd06a606840ab82ad013a085c03a4035803a04ac00386210c3e03542ff8053009e0c4416d874b0069013e029801d0256013c310861f0e3a0f1416d404f800e007409582d90bfe014c1888963024201f43b4868d024a039416f804f010a) (ReplayFast.packedGroup 5 0x490a00dc24f045a2dcc84a40158aa209cc30c810f1f8217fc44b8015002f026c00d4015849e08b41134013860e003e0348009001600040e080690016004c1bf8001002a091400780010016004c1bf82eb0012005c289855518d609340a6824e802f002c00081b501290056004800b03220b3c1fd81b5036d003e007804a8027002c033400f85d601ac63a87048013000c004400d83220b12005c00300160004006923f1fee01e400b83cd07060e04409819103a605fc174800f1d4203041248020801f03f4687400d8006003c00b80150006005c006800110d21c7430a923f0e42044412e400d850a000c009400b80061714001800b00f2005c006800f00460094206802b049d00960c88ff301c1008e001800f0046002c03c8017048e0cfc0718291065200cc901850f1e7204047fc831f22e21434103827903650036000800b0046000c00b8079079a204c7fc8383001a30a402940238006002c00b8023049e000c0058017019e008e1ab871c804310143d9400b8016008401c80010006005c03c8ff900e21c941c1822900aa052c02782290bfe097c0ba91ae8017008401c80030016005c03c8ff90e4a0e0c22f816910a1008600080030016005c1e6800300f1002e00b800f0015005e1398078801f0f2403c400b801e002c00b8229005a14ec1a1813c802f21a4195849500270be403c400f8322143c23e840d10d21c9c02b82290aa60aa40e8400b8296020a001c0010006002c139800f079a005c3d8400f801609cc00180010a4201149218b730646008c226800f003600940b88131006a01b408a87391b4200a400987990a7a1f0c1148153092a0c62009cb7324860c8c01480210d22001c009821b1e4e1522014c007049a00a2012c0030a422dcc005800f04e6154400d400f80160c1c01d800b04e600040018521184a001c086802502e20114058800e8077000c5b981e50a42309401192430322002c1398021000e00040ea803b24124784906822b02e2052c0b980368077000c2908c25001609cc00380010076004c0b8403b868e0c04001802124862dcc0ea80450322002c139800700020f240b980370ffa0b7c4214037806e17fc3298226806f0464187402380160e040018b73248601142908273004200047aa80af02c206fc0118171113e00dc0a080ab1d9600ec166803d0446003e2a8800e807b037c16f8129046a197c57690b515e100ee0df8191081e06042518219050e09dc65a4037801609cc0018b73004600040b8802b8aa215ca011c191001609cc001800700da1b54792840f1742004e0b980248017000c000801304fe008c0cc8515203215540ca800b0331))) (q (q (ReplayFast.packedGroup 4 0x3403c88a7168600541298000802b3cbc672400d80220054003823d0746108c275800c802b00443ea8d04802723b42b488b680230044009801700e6005402d8918802f00440098073114e0056142809f0002108a009c2850062000c1ca807f01b900461ca807f050a000c0dd842301b9003600089188007187c00680030c42152c1cb821c801b188473784230c420032002c113000a00bc03c80059cde007c6ac801302ae308464c8e7f1d0e397c00a8e8d08460fcc1fd83fd1e3600146618dc7033a004435986ab02b6363c68982e503f21f5200acc991d0e397c610801f017d004e00a839509fa006c00b801306fe3a3200dc513050a010a00bc0510bfd005672f91891ab214e400a85110aa9005622e801509f23a3200ace8b0b723c6c6e381f701da139a009c4611ab1003e09783fd05920abc192826907f1002e609874915f900260988078800717fc013835e8003002c000800f04e605c402585130012000c2a88013002e05c4025824f16e6062a009c00100060024007800b04e605c40258513002a1ec41c2801300c22efc3fa801b049e08b484a401b801e09cc005800102e2154400180090096144c00bc017112d004e00080030012003c005827302e2012c28980150f62004c0c8801b0fa202c410b824502e2012c84a80370152) (ReplayFast.packedGroup 3 0x2600e812a800b22644a6820101f200740de4003850a02b400182e7009a00041428471231218a2001c26b04fa0a1405b8187017623b2000c003000a000400481708003002c003805b0012002c001800505be066492182d9000e246400c8ce5023a3d2403084eb09be00041c580cd0191002e0058897000a000c00480730332108c0c883fb058a098c053400b800a000c0048199001601cc16383fd0579002e00280030012002c0cc8423001e0a140d7804c800b0034008800300f2001400a807d002e0b8c463808f112d005e3ea81b0802b0014006800300f201cc0ab4005801a004400a807305ae001200ac0030022)) (q (ReplayFast.packedGroup 2 0x11c188803f0322129c4ad85ff12b210b41ec81790c5e438400240018006003402880070caa017417c8001039a0022006c00b00a2099c0c3824300261dba005c003035609ac1064007800e016a002c3d90cde106c49d85870611000e0288285000608f42ff827d00160484002400b850a000c11e827d12c5) (ReplayFast.packedGroup 0 0x5100160034003800112c6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25034 : (runProg 6 (evenMask 217) (s25034,get4 s25034 0) p25034).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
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
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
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
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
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
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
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
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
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
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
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
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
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
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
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
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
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
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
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
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [60] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 54] [60] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h15 h16 h39 h44 h56 h64 h72 h79 h80 h84 h103 h108 h120 h124
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u7 := (R u39 (R u15 (R u8 Z309 8) 15) 39)
  have u14 := (R u16 (R u15 (R u8 Z779 8) 15) 16)
  have u12 := (R u16 (R u15 (R u8 Z782 8) 15) 16)
  have u32 := (R u16 (R u15 (R u8 Z785 8) 15) 16)
  have u48 := (R u16 (R u15 (R u8 Z786 8) 15) 16)
  have u29 := Z1466
  have u93 := Z1467
  have u40 := (R u56 (R u39 (R u8 Z2040 8) 39) 56)
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u45 (R u39 (R u15 Z2397 15) 39) 45)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have good : Claims4 f s25034 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4378 u32 32),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1147,(R Z5468 u48 48),Z1147,Z1147⟩,⟨Z1966,Z6596,Z1966,Z1966⟩,⟨(R u124 Z3031 124),Z7675,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4704 u48 48),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1347,(R Z5662 u32 32),Z1347,Z1347⟩,⟨(R u45 Z2298 45),(R (R Z6841 u44 44) u108 108),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R Z3314 u120 120),(R (R Z7823 u44 44) u108 108),(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩,⟨⟨(R Z536 u12 12),(R (R Z5037 u12 12) u48 48),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u93 Z1491 93),Z6008,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2524 49),(R (R (R Z7130 u7 7) u44 44) u108 108),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3679⟩,⟨⟨(R Z983 u84 84),(R (R Z5186 u14 14) u48 48),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1749,(R (R Z6374 u44 44) u108 108),Z1749,Z1749⟩,⟨(R Z2783 u120 120),Z7526,(R Z2783 u120 120),(R Z2783 u120 120)⟩,(R Z4084 u12 12)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4471 u32 32),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1193,Z5519,Z1193,Z1193⟩,⟨(R (R Z2077 u103 103) u120 120),(R (R (R Z6650 u44 44) u64 64) u108 108),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R u124 Z3096 124),(R (R Z7716 u44 44) u108 108),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨(R Z296 u72 72),(R (R (R Z4916 u12 12) u14 14) u48 48),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1370,(R Z5716 u32 32),Z1370,Z1370⟩,⟨(R u109 Z2325 109),Z6875,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3463⟩,⟨⟨Z605,(R (R Z5086 u14 14) u84 84),Z605,Z605⟩,⟨(R u93 Z1530 93),(R (R Z6076 u44 44) u108 108),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2558 113),Z7215,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3738⟩,⟨⟨Z1001,(R Z5345 u84 84),Z1001,Z1001⟩,⟨Z1811,Z6426,Z1811,Z1811⟩,⟨(R (R Z2837 u103 103) u120 120),Z7572,(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩,(R Z4138 u14 14)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4531 u32 32),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u56 Z1214 56),(R Z5572 u48 48),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨(R Z2159 u44 44),(R Z6744 u7 7),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R Z3181 u64 64),(R (R Z7750 u44 44) u108 108),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u1 Z421 1),(R Z4969 u12 12),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1410,(R Z5781 u48 48),Z1410,Z1410⟩,⟨(R u109 Z2365 109),(R (R Z7020 u44 44) u108 108),(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3531⟩,⟨⟨Z722,(R Z5109 u14 14),Z722,Z722⟩,⟨(R u93 Z1583 93),(R Z6136 u7 7),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2614 113),(R (R Z7325 u44 44) u108 108),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3830⟩,⟨⟨(R u93 Z1076 93),(R Z5381 u84 84),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1851,(R (R Z6468 u44 44) u108 108),Z1851,Z1851⟩,⟨(R u113 Z2928 113),(R (R Z7612 u44 44) u108 108),(R u113 Z2928 113),(R u113 Z2928 113)⟩,(R Z4182 u14 14)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4603 u48 48),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1307,(R Z5606 u32 32),Z1307,Z1307⟩,⟨Z2209,Z6813,Z2209,Z2209⟩,⟨Z3255,Z7783,Z3255,Z3255⟩⟩,⟨⟨Z498,(R Z5000 u12 12),Z498,Z498⟩,⟨(R u124 Z1458 124),(R Z5868 u48 48),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u113 Z2507 113),(R Z7095 u7 7),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3589⟩,⟨⟨Z926,(R (R Z5146 u14 14) u32 32),Z926,Z926⟩,⟨(R Z1657 u80 80),Z6192,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2731,(R (R Z7494 u44 44) u108 108),Z2731,Z2731⟩,Z3880⟩,⟨⟨Z1124,(R Z5438 u48 48),Z1124,Z1124⟩,⟨Z1924,(R (R Z6542 u44 44) u108 108),Z1924,Z1924⟩,⟨(R u124 Z2984 124),(R (R Z7645 u44 44) u108 108),(R u124 Z2984 124),(R u124 Z2984 124)⟩,(R (R Z4293 u48 48) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4414,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1171 u7 7),(R Z5489 u48 48),(R Z1171 u7 7),(R Z1171 u7 7)⟩,⟨Z1971,(R Z6606 u40 40),Z1971,Z1971⟩,⟨(R u124 Z3035 124),(R Z7681 u64 64),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z247,Z4731,Z247,Z247⟩,⟨Z1351,Z5678,Z1351,Z1351⟩,⟨(R u109 Z2313 109),Z6852,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3331,(R (R (R Z7829 u44 44) u64 64) u108 108),Z3331,Z3331⟩⟩,⟨⟨Z547,(R Z5046 u12 12),Z547,Z547⟩,⟨(R u93 Z1495 93),Z6016,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2530 49),(R (R (R Z7151 u7 7) u40 40) u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3686⟩,⟨⟨Z988,(R Z5318 u84 84),Z988,Z988⟩,⟨Z1756,Z6382,Z1756,Z1756⟩,⟨(R u56 Z2789 56),(R (R Z7547 u44 44) u108 108),(R u56 Z2789 56),(R u56 Z2789 56)⟩,(R (R Z4102 u12 12) u48 48)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4507,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1197,Z5530,Z1197,Z1197⟩,⟨(R (R Z2082 u72 72) u120 120),Z6674,(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,⟨(R u124 (R Z3103 u108 108) 124),Z7723,(R u124 (R Z3103 u108 108) 124),(R u124 (R Z3103 u108 108) 124)⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),(R (R Z4942 u12 12) u84 84),(R (R Z347 u72 72) u79 79),(R (R Z347 u72 72) u79 79)⟩,⟨Z1384,(R Z5723 u32 32),Z1384,Z1384⟩,⟨(R u45 Z2334 45),Z6948,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3488⟩,⟨⟨(R Z615 u108 108),(R (R Z5091 u14 14) u32 32),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u93 Z1534 93),Z6086,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2578 49),(R Z7240 u40 40),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3763⟩,⟨⟨Z1005,(R (R Z5352 u32 32) u84 84),Z1005,Z1005⟩,⟨Z1815,Z6434,Z1815,Z1815⟩,⟨(R u56 Z2847 56),(R Z7577 u64 64),(R u56 Z2847 56),(R u56 Z2847 56)⟩,(R (R Z4146 u14 14) u32 32)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4546 u32 32),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R (R Z1250 u72 72) u84 84) u120 120),(R Z5580 u48 48),(R (R (R Z1250 u72 72) u84 84) u120 120),(R (R (R Z1250 u72 72) u84 84) u120 120)⟩,⟨Z2172,Z6795,Z2172,Z2172⟩,⟨Z3202,Z7754,Z3202,Z3202⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4974 u12 12) u48 48),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1415,Z5801,Z1415,Z1415⟩,⟨(R (R Z2433 u79 79) u103 103),(R Z7033 u64 64),(R (R Z2433 u79 79) u103 103),(R (R Z2433 u79 79) u103 103)⟩,Z3539⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5116 u14 14) u32 32),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1604 u79 79),(R (R (R Z6142 u7 7) u44 44) u108 108),(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨Z2626,Z7341,Z2626,Z2626⟩,Z3852⟩,⟨⟨Z1091,(R Z5389 u84 84),Z1091,Z1091⟩,⟨Z1860,Z6476,Z1860,Z1860⟩,⟨Z2942,Z7618,Z2942,Z2942⟩,(R Z4187 u14 14)⟩⟩,⟨⟨⟨(R u8 Z160 8),Z4619,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1323,Z5623,Z1323,Z1323⟩,⟨(R Z2215 u47 47),(R Z6821 u40 40),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨Z3261,(R (R (R Z7798 u40 40) u44 44) u108 108),Z3261,Z3261⟩⟩,⟨⟨Z502,(R (R Z5006 u12 12) u32 32),Z502,Z502⟩,⟨(R u29 Z1473 29),Z5974,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u113 Z2511 113),(R (R Z7106 u7 7) u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3613⟩,⟨⟨(R Z932 u84 84),(R (R Z5152 u14 14) u48 48),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6224,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u56 Z2749 56),Z7501,(R u56 Z2749 56),(R u56 Z2749 56)⟩,Z3884⟩,⟨⟨Z1132,Z5444,Z1132,Z1132⟩,⟨(R Z1945 u40 40),Z6550,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u124 Z2988 124),(R (R (R Z7660 u40 40) u44 44) u108 108),(R u124 Z2988 124),(R u124 Z2988 124)⟩,Z4314⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4426 u32 32),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1177,(R Z5501 u48 48),Z1177,Z1177⟩,⟨Z1975,(R (R Z6630 u44 44) u108 108),Z1975,Z1975⟩,⟨(R u124 Z3080 124),(R Z7697 u40 40),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z282,(R (R Z4907 u12 12) u14 14),Z282,Z282⟩,⟨Z1355,(R Z5700 u48 48),Z1355,Z1355⟩,⟨(R u109 Z2317 109),(R (R Z6864 u44 44) u108 108),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3341,(R Z7839 u64 64),Z3341,Z3341⟩⟩,⟨⟨(R Z560 u79 79),(R (R Z5073 u14 14) u84 84),(R Z560 u79 79),(R Z560 u79 79)⟩,⟨(R u93 Z1499 93),Z6036,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2550 113),(R (R (R Z7156 u7 7) u44 44) u108 108),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3710⟩,⟨⟨Z993,(R Z5330 u84 84),Z993,Z993⟩,⟨Z1762,Z6402,Z1762,Z1762⟩,⟨(R u56 Z2796 56),Z7552,(R u56 Z2796 56),(R u56 Z2796 56)⟩,(R Z4115 u12 12)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4515 u32 32),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1201,(R Z5541 u32 32),Z1201,Z1201⟩,⟨(R u109 Z2115 109),(R Z6723 u40 40),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z7734 u44 44) u108 108),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u103 103),(R (R Z4950 u12 12) u84 84),(R (R (R Z351 u72 72) u79 79) u103 103),(R (R (R Z351 u72 72) u79 79) u103 103)⟩,⟨Z1395,(R Z5737 u32 32),Z1395,Z1395⟩,⟨(R u109 Z2357 109),(R Z6974 u40 40),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3498⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z5096 u14 14),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1564 29),(R Z6108 u7 7),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2590 49),(R (R Z7274 u44 44) u108 108),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3793⟩,⟨⟨Z1009,(R (R Z5363 u32 32) u84 84),Z1009,Z1009⟩,⟨Z1822,Z6452,Z1822,Z1822⟩,⟨(R u56 (R Z2863 u40 40) 56),(R (R Z7581 u44 44) u108 108),(R u56 (R Z2863 u40 40) 56),(R u56 (R Z2863 u40 40) 56)⟩,(R Z4155 u14 14)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4551 u32 32),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1254,(R Z5593 u48 48),Z1254,Z1254⟩,⟨(R Z2183 u108 108),Z6801,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3208,(R (R (R Z7769 u40 40) u44 44) u108 108),Z3208,Z3208⟩⟩,⟨⟨Z459,(R Z4985 u12 12),Z459,Z459⟩,⟨Z1442,(R Z5810 u48 48),Z1442,Z1442⟩,⟨(R (R Z2483 u80 80) u108 108),(R Z7062 u7 7),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,Z3564⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5129 u14 14),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1643,(R Z6150 u7 7),Z1643,Z1643⟩,⟨(R u124 Z2662 124),(R (R (R Z7370 u40 40) u44 44) u108 108),(R u124 Z2662 124),(R u124 Z2662 124)⟩,Z3868⟩,⟨⟨Z1108,(R (R Z5411 u48 48) u84 84),Z1108,Z1108⟩,⟨(R Z1868 u108 108),(R Z6502 u40 40),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R Z2969 u60 60),Z7633,(R Z2969 u60 60),(R Z2969 u60 60)⟩,(R Z4258 u84 84)⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u84 84),Z4667,(R (R Z188 u72 72) u84 84),(R (R Z188 u72 72) u84 84)⟩,⟨Z1330,(R Z5645 u48 48),Z1330,Z1330⟩,⟨Z2232,Z6826,Z2232,Z2232⟩,⟨Z3294,(R Z7803 u40 40),Z3294,Z3294⟩⟩,⟨⟨Z508,(R Z5012 u12 12),Z508,Z508⟩,⟨(R u29 (R Z1483 u13 13) 29),Z5982,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u113 Z2515 113),(R Z7113 u7 7),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3639⟩,⟨⟨Z941,(R (R Z5160 u14 14) u48 48),Z941,Z941⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6352,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2769,Z7509,Z2769,Z2769⟩,(R (R Z4050 u12 12) u14 14)⟩,⟨⟨Z1136,(R Z5454 u32 32),Z1136,Z1136⟩,⟨(R Z1950 u40 40),(R Z6566 u64 64),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨Z3011,(R (R Z7666 u40 40) u64 64),Z3011,Z3011⟩,Z4334⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4452 u48 48),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1182,(R Z5510 u32 32),Z1182,Z1182⟩,⟨(R (R (R u39 (R Z1999 u7 7) 39) u40 40) u47 47),(R (R Z6638 u44 44) u108 108),(R (R (R u39 (R Z1999 u7 7) 39) u40 40) u47 47),(R (R (R u39 (R Z1999 u7 7) 39) u40 40) u47 47)⟩,⟨(R u124 Z3087 124),(R Z7708 u40 40),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z292,(R (R Z4911 u12 12) u14 14),Z292,Z292⟩,⟨Z1359,(R Z5710 u32 32),Z1359,Z1359⟩,⟨(R u109 Z2321 109),(R (R (R Z6868 u44 44) u64 64) u108 108),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3401⟩,⟨⟨(R Z564 u79 79),(R (R (R Z5077 u14 14) u32 32) u84 84),(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u29 Z1509 29),Z6062,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2554 113),(R (R Z7166 u7 7) u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3721⟩,⟨⟨Z997,(R Z5339 u84 84),Z997,Z997⟩,⟨Z1789,Z6416,Z1789,Z1789⟩,⟨Z2831,Z7567,Z2831,Z2831⟩,(R (R Z4128 u14 14) u84 84)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4520 u32 32),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u8 Z1207 8),(R Z5554 u48 48),(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨Z2133,(R Z6736 u7 7),Z2133,Z2133⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R (R Z7741 u40 40) u44 44) u108 108),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u16 (R u8 Z367 8) 16),(R Z4956 u12 12),(R u16 (R u8 Z367 8) 16),(R u16 (R u8 Z367 8) 16)⟩,⟨Z1406,(R (R Z5745 u32 32) u48 48),Z1406,Z1406⟩,⟨(R u109 Z2361 109),(R (R Z7002 u44 44) u108 108),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3510⟩,⟨⟨(R Z718 u80 80),(R Z5103 u14 14),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1568 29),(R Z6124 u7 7),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2604 113),Z7308,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3823⟩,⟨⟨(R u29 Z1050 29),(R (R Z5372 u32 32) u84 84),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1845,Z6460,Z1845,Z1845⟩,⟨(R u49 Z2895 49),Z7592,(R u49 Z2895 49),(R u49 Z2895 49)⟩,(R Z4167 u14 14)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4584,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u93 Z1287 93),(R Z5599 u32 32),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2187,Z6808,Z2187,Z2187⟩,⟨(R (R Z3234 u47 47) u64 64),(R (R Z7778 u44 44) u108 108),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨Z489,(R Z4993 u12 12),Z489,Z489⟩,⟨(R u124 Z1449 124),Z5852,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R (R Z2487 u80 80) u108 108),(R Z7086 u7 7),(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,Z3577⟩,⟨⟨Z901,(R (R Z5139 u14 14) u32 32),Z901,Z901⟩,⟨(R Z1653 u80 80),(R Z6156 u7 7),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u113 Z2713 113),(R (R (R Z7382 u44 44) u64 64) u108 108),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3876⟩,⟨⟨Z1118,Z5430,Z1118,Z1118⟩,⟨(R u45 (R u39 Z1873 39) 45),Z6520,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u124 Z2975 124),Z7638,(R u124 Z2975 124),(R u124 Z2975 124)⟩,(R (R Z4270 u32 32) u84 84)⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u84 84),Z4687,(R (R Z192 u72 72) u84 84),(R (R Z192 u72 72) u84 84)⟩,⟨Z1341,(R Z5654 u32 32),Z1341,Z1341⟩,⟨(R Z2238 u108 108),(R (R Z6832 u44 44) u108 108),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u124 Z3302 124),(R (R Z7818 u44 44) u108 108),(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩,⟨⟨Z512,(R Z5020 u12 12),Z512,Z512⟩,⟨(R u93 Z1487 93),Z5996,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2519 113),(R Z7119 u7 7),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3672⟩,⟨⟨Z960,(R (R Z5178 u14 14) u48 48),Z960,Z960⟩,⟨Z1723,Z6360,Z1723,Z1723⟩,⟨Z2779,Z7516,Z2779,Z2779⟩,(R Z4070 u12 12)⟩,⟨⟨Z1143,(R (R Z5459 u32 32) u48 48),Z1143,Z1143⟩,⟨Z1961,Z6582,Z1961,Z1961⟩,⟨(R u124 Z3026 124),(R (R Z7670 u44 44) u108 108),(R u124 Z3026 124),(R u124 Z3026 124)⟩,(R Z4352 u48 48)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4379 u32 32),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1148,Z5472,Z1148,Z1148⟩,⟨Z1967,(R Z6600 u64 64),Z1967,Z1967⟩,⟨(R u124 Z3032 124),(R Z7677 u64 64),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4706 u48 48),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1348,Z5665,Z1348,Z1348⟩,⟨(R u45 Z2299 45),Z6843,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3318,(R (R Z7824 u44 44) u108 108),Z3318,Z3318⟩⟩,⟨⟨Z541,(R Z5041 u12 12),Z541,Z541⟩,⟨(R u93 Z1492 93),Z6010,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2525 49),(R (R (R Z7138 u7 7) u44 44) u108 108),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3680⟩,⟨⟨(R Z984 u84 84),(R Z5313 u84 84),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1750,(R (R Z6376 u44 44) u108 108),Z1750,Z1750⟩,⟨(R Z2784 u120 120),(R (R Z7532 u44 44) u108 108),(R Z2784 u120 120),(R Z2784 u120 120)⟩,(R Z4086 u12 12)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4479,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1194,Z5520,Z1194,Z1194⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z6652 u44 44) u64 64) u108 108),(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,⟨(R u124 (R Z3099 u108 108) 124),(R (R (R Z7717 u44 44) u64 64) u108 108),(R u124 (R Z3099 u108 108) 124),(R u124 (R Z3099 u108 108) 124)⟩⟩,⟨⟨(R Z297 u72 72),(R (R Z4919 u12 12) u14 14),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1380,(R Z5718 u32 32),Z1380,Z1380⟩,⟨(R u109 Z2326 109),(R Z6880 u64 64),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3464⟩,⟨⟨(R Z612 u80 80),(R Z5088 u14 14),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1531 93),Z6078,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2575,(R (R Z7220 u44 44) u108 108),Z2575,Z2575⟩,Z3739⟩,⟨⟨Z1002,(R (R Z5347 u48 48) u84 84),Z1002,Z1002⟩,⟨(R Z1812 u103 103),Z6428,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R (R Z2838 u103 103) u120 120),Z7573,(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩,(R Z4142 u14 14)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4534 u32 32) u48 48),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u56 (R u8 Z1217 8) 56),Z5575,(R u56 (R u8 Z1217 8) 56),(R u56 (R u8 Z1217 8) 56)⟩,⟨Z2161,(R (R Z6772 u44 44) u108 108),Z2161,Z2161⟩,⟨(R Z3182 u64 64),(R (R Z7751 u44 44) u108 108),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R Z429 u13 13),(R Z4970 u12 12),(R Z429 u13 13),(R Z429 u13 13)⟩,⟨Z1411,(R Z5782 u48 48),Z1411,Z1411⟩,⟨(R u109 Z2409 109),(R (R (R Z7021 u44 44) u64 64) u108 108),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3534⟩,⟨⟨(R u16 (R u15 Z730 15) 16),(R (R Z5110 u14 14) u48 48),(R u16 (R u15 Z730 15) 16),(R u16 (R u15 Z730 15) 16)⟩,⟨(R u93 Z1590 93),(R (R Z6138 u7 7) u40 40),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2615 113),Z7332,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3831⟩,⟨⟨(R u93 Z1077 93),(R Z5383 u84 84),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1854,Z6470,Z1854,Z1854⟩,⟨(R u113 Z2933 113),(R (R Z7613 u44 44) u108 108),(R u113 Z2933 113),(R u113 Z2933 113)⟩,(R Z4183 u14 14)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4604 u48 48),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1316,(R Z5607 u32 32),Z1316,Z1316⟩,⟨(R (R Z2210 u44 44) u47 47),(R Z6817 u64 64),(R (R Z2210 u44 44) u47 47),(R (R Z2210 u44 44) u47 47)⟩,⟨Z3258,Z7784,Z3258,Z3258⟩⟩,⟨⟨Z499,(R Z5001 u12 12),Z499,Z499⟩,⟨(R Z1460 u84 84),Z5907,(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u113 Z2508 113),(R Z7096 u7 7),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3591⟩,⟨⟨Z927,(R (R Z5147 u14 14) u32 32),Z927,Z927⟩,⟨(R Z1658 u80 80),Z6200,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨Z2734,Z7495,Z2734,Z2734⟩,Z3881⟩,⟨⟨Z1125,Z5441,Z1125,Z1125⟩,⟨Z1930,(R (R Z6544 u44 44) u108 108),Z1930,Z1930⟩,⟨(R u124 Z2985 124),(R Z7651 u64 64),(R u124 Z2985 124),(R u124 Z2985 124)⟩,(R (R Z4294 u48 48) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4418,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1172 u7 7),Z5493,(R Z1172 u7 7),(R Z1172 u7 7)⟩,⟨Z1972,(R Z6610 u40 40),Z1972,Z1972⟩,⟨Z3042,Z7682,Z3042,Z3042⟩⟩,⟨⟨(R u8 Z250 8),Z4732,(R u8 Z250 8),(R u8 Z250 8)⟩,⟨Z1352,(R Z5688 u48 48),Z1352,Z1352⟩,⟨(R u109 Z2314 109),(R (R (R Z6856 u40 40) u44 44) u108 108),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3333,(R (R (R Z7831 u44 44) u64 64) u108 108),Z3333,Z3333⟩⟩,⟨⟨Z548,(R (R Z5049 u12 12) u48 48),Z548,Z548⟩,⟨(R u93 Z1496 93),(R Z6026 u64 64),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2531 49),(R (R (R Z7152 u7 7) u44 44) u108 108),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3688⟩,⟨⟨Z990,(R (R Z5322 u48 48) u84 84),Z990,Z990⟩,⟨Z1759,Z6386,Z1759,Z1759⟩,⟨(R u56 (R u39 Z2790 39) 56),(R (R Z7548 u44 44) u108 108),(R u56 (R u39 Z2790 39) 56),(R u56 (R u39 Z2790 39) 56)⟩,(R (R Z4103 u12 12) u48 48)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4510,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1198,(R Z5533 u32 32),Z1198,Z1198⟩,⟨Z2083,Z6676,Z2083,Z2083⟩,⟨(R u124 (R Z3104 u108 108) 124),Z7724,(R u124 (R Z3104 u108 108) 124),(R u124 (R Z3104 u108 108) 124)⟩⟩,⟨⟨(R (R (R Z348 u72 72) u79 79) u103 103),(R (R Z4943 u12 12) u84 84),(R (R (R Z348 u72 72) u79 79) u103 103),(R (R (R Z348 u72 72) u79 79) u103 103)⟩,⟨Z1386,(R Z5724 u32 32),Z1386,Z1386⟩,⟨(R u45 Z2335 45),Z6954,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3489⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R Z5092 u14 14),(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u93 Z1535 93),Z6090,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2579 49),Z7243,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3765⟩,⟨⟨Z1006,(R Z5353 u84 84),Z1006,Z1006⟩,⟨(R Z1817 u103 103),Z6444,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u56 Z2853 56),Z7578,(R u56 Z2853 56),(R u56 Z2853 56)⟩,(R (R Z4147 u14 14) u32 32)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4547 u32 32),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z1251 u72 72) u120 120),Z5586,(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨Z2179,Z6797,Z2179,Z2179⟩,⟨Z3205,Z7755,Z3205,Z3205⟩⟩,⟨⟨(R u65 Z446 65),(R Z4978 u12 12),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1437 u12 12) u60 60),(R Z5802 u48 48),(R (R Z1437 u12 12) u60 60),(R (R Z1437 u12 12) u60 60)⟩,⟨Z2469,(R Z7056 u7 7),Z2469,Z2469⟩,Z3540⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5122 u14 14) u48 48),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1637,(R (R (R Z6144 u7 7) u44 44) u108 108),Z1637,Z1637⟩,⟨Z2628,(R (R Z7346 u44 44) u108 108),Z2628,Z2628⟩,Z3857⟩,⟨⟨Z1095,(R (R Z5398 u48 48) u84 84),Z1095,Z1095⟩,⟨Z1863,Z6480,Z1863,Z1863⟩,⟨Z2946,(R Z7622 u64 64),Z2946,Z2946⟩,(R Z4188 u14 14)⟩⟩,⟨⟨⟨(R Z165 u12 12),Z4620,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1327,Z5624,Z1327,Z1327⟩,⟨Z2229,(R (R Z6822 u44 44) u108 108),Z2229,Z2229⟩,⟨Z3263,(R (R (R Z7800 u40 40) u44 44) u108 108),Z3263,Z3263⟩⟩,⟨⟨Z504,(R (R (R Z5007 u12 12) u32 32) u48 48),Z504,Z504⟩,⟨(R u29 Z1474 29),Z5976,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u113 Z2512 113),(R Z7107 u7 7),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3620⟩,⟨⟨(R Z933 u84 84),(R Z5155 u14 14),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6260,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u56 Z2750 56),(R (R Z7505 u44 44) u108 108),(R u56 Z2750 56),(R u56 Z2750 56)⟩,Z3885⟩,⟨⟨Z1133,(R Z5449 u48 48),Z1133,Z1133⟩,⟨(R Z1946 u40 40),Z6552,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨Z2990,(R Z7661 u40 40),Z2990,Z2990⟩,Z4316⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4427 u32 32),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1179,(R Z5502 u48 48),Z1179,Z1179⟩,⟨Z1976,(R (R Z6632 u44 44) u108 108),Z1976,Z1976⟩,⟨(R u124 Z3082 124),(R (R Z7698 u44 44) u108 108),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨Z283,(R (R Z4908 u12 12) u14 14),Z283,Z283⟩,⟨Z1356,(R Z5701 u48 48),Z1356,Z1356⟩,⟨(R u109 Z2318 109),(R (R Z6865 u44 44) u108 108),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3357,(R Z7845 u64 64),Z3357,Z3357⟩⟩,⟨⟨(R Z561 u79 79),(R (R Z5074 u14 14) u84 84),(R Z561 u79 79),(R Z561 u79 79)⟩,⟨Z1500,Z6046,Z1500,Z1500⟩,⟨(R u113 Z2551 113),(R (R (R (R Z7157 u7 7) u44 44) u64 64) u108 108),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3716⟩,⟨⟨Z994,(R Z5331 u84 84),Z994,Z994⟩,⟨Z1763,Z6404,Z1763,Z1763⟩,⟨(R u56 (R u39 Z2797 39) 56),(R Z7556 u64 64),(R u56 (R u39 Z2797 39) 56),(R u56 (R u39 Z2797 39) 56)⟩,(R Z4118 u12 12)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4516 u32 32),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1202,Z5545,Z1202,Z1202⟩,⟨(R u109 Z2116 109),Z6726,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7735,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R (R Z4951 u12 12) u84 84),(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨Z1400,(R (R Z5738 u32 32) u48 48),Z1400,Z1400⟩,⟨(R u109 Z2358 109),Z6977,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3500⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5097 u14 14) u48 48),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 (R u15 Z1565 15) 29),(R Z6118 u7 7),(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨(R u49 Z2591 49),(R (R Z7276 u44 44) u108 108),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3794⟩,⟨⟨Z1014,(R (R Z5367 u32 32) u84 84),Z1014,Z1014⟩,⟨Z1828,Z6454,Z1828,Z1828⟩,⟨(R (R u56 (R Z2864 u40 40) 56) u64 64),Z7582,(R (R u56 (R Z2864 u40 40) 56) u64 64),(R (R u56 (R Z2864 u40 40) 56) u64 64)⟩,(R Z4156 u14 14)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4552 u32 32),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u29 Z1255 29),Z5596,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2184 u108 108),(R Z6805 u64 64),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3209,(R Z7770 u40 40),Z3209,Z3209⟩⟩,⟨⟨Z469,(R (R Z4986 u12 12) u48 48),Z469,Z469⟩,⟨(R u124 Z1443 124),Z5816,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R (R Z2484 u80 80) u108 108),(R Z7082 u7 7),(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,Z3566⟩,⟨⟨Z883,(R (R Z5133 u14 14) u48 48),Z883,Z883⟩,⟨Z1645,(R Z6152 u7 7),Z1645,Z1645⟩,⟨(R u124 Z2668 124),(R (R Z7377 u44 44) u108 108),(R u124 Z2668 124),(R u124 Z2668 124)⟩,Z3873⟩,⟨⟨Z1111,(R Z5420 u32 32),Z1111,Z1111⟩,⟨(R Z1869 u108 108),(R (R Z6508 u44 44) u108 108),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R Z2970 u60 60),(R Z7635 u40 40),(R Z2970 u60 60),(R Z2970 u60 60)⟩,(R Z4262 u84 84)⟩⟩,⟨⟨⟨(R Z189 u72 72),Z4671,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1332,(R Z5646 u48 48),Z1332,Z1332⟩,⟨Z2235,(R Z6828 u64 64),Z2235,Z2235⟩,⟨(R u124 Z3296 124),(R Z7804 u40 40),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨Z509,(R Z5015 u12 12),Z509,Z509⟩,⟨(R u93 Z1484 93),Z5984,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2516 113),(R Z7114 u7 7),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3642⟩,⟨⟨Z942,(R Z5163 u14 14),Z942,Z942⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6354,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2770,Z7510,Z2770,Z2770⟩,(R (R Z4051 u12 12) u14 14)⟩,⟨⟨Z1137,(R Z5455 u32 32),Z1137,Z1137⟩,⟨Z1951,(R (R Z6574 u44 44) u108 108),Z1951,Z1951⟩,⟨Z3018,(R (R Z7667 u44 44) u108 108),Z3018,Z3018⟩,Z4336⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4462,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1183,Z5512,Z1183,Z1183⟩,⟨(R (R (R u39 (R Z2001 u7 7) 39) u40 40) u47 47),(R (R Z6640 u44 44) u108 108),(R (R (R u39 (R Z2001 u7 7) 39) u40 40) u47 47),(R (R (R u39 (R Z2001 u7 7) 39) u40 40) u47 47)⟩,⟨(R u124 Z3089 124),(R (R Z7712 u44 44) u108 108),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z293,(R (R Z4912 u12 12) u14 14),Z293,Z293⟩,⟨Z1360,(R Z5711 u32 32),Z1360,Z1360⟩,⟨(R u109 Z2322 109),Z6869,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3427⟩,⟨⟨Z593,(R (R Z5078 u14 14) u84 84),Z593,Z593⟩,⟨(R u93 Z1527 93),Z6068,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2555 113),(R (R Z7169 u7 7) u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3733⟩,⟨⟨Z998,(R Z5340 u84 84),Z998,Z998⟩,⟨Z1799,(R Z6418 u40 40),Z1799,Z1799⟩,⟨(R (R Z2834 u103 103) u120 120),Z7568,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩,(R Z4130 u14 14)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4526 u32 32),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u56 Z1208 56),Z5558,(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨Z2156,(R (R (R Z6741 u7 7) u44 44) u108 108),Z2156,Z2156⟩,⟨Z3158,(R Z7743 u40 40),Z3158,Z3158⟩⟩,⟨⟨(R u16 (R u8 Z370 8) 16),(R Z4960 u12 12),(R u16 (R u8 Z370 8) 16),(R u16 (R u8 Z370 8) 16)⟩,⟨Z1407,(R (R Z5746 u32 32) u48 48),Z1407,Z1407⟩,⟨(R u109 Z2362 109),Z7004,(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3527⟩,⟨⟨(R Z719 u80 80),(R (R Z5104 u14 14) u32 32),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 (R u15 Z1569 15) 29),(R Z6126 u7 7),(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨(R u113 Z2605 113),(R (R Z7313 u44 44) u108 108),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3826⟩,⟨⟨(R u29 Z1056 29),(R Z5375 u84 84),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1847,(R Z6462 u40 40),Z1847,Z1847⟩,⟨(R u49 Z2901 49),(R (R Z7598 u44 44) u108 108),(R u49 Z2901 49),(R u49 Z2901 49)⟩,(R (R Z4170 u14 14) u48 48)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4587,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u93 Z1292 93),(R Z5601 u32 32),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2188 u108 108),(R Z6810 u40 40),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R (R Z3235 u47 47) u64 64),(R (R Z7779 u44 44) u108 108),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨Z492,(R Z4995 u12 12),Z492,Z492⟩,⟨Z1451,(R Z5855 u48 48),Z1451,Z1451⟩,⟨(R u49 Z2492 49),(R (R (R Z7088 u7 7) u44 44) u108 108),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3581⟩,⟨⟨Z906,(R (R Z5141 u14 14) u32 32),Z906,Z906⟩,⟨Z1654,(R Z6164 u7 7),Z1654,Z1654⟩,⟨(R u113 Z2714 113),(R Z7394 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3877⟩,⟨⟨Z1119,(R Z5432 u32 32),Z1119,Z1119⟩,⟨(R u109 Z1905 109),Z6524,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u124 Z2976 124),Z7640,(R u124 Z2976 124),(R u124 Z2976 124)⟩,(R (R Z4272 u32 32) u84 84)⟩⟩,⟨⟨⟨(R (R Z193 u72 72) u84 84),Z4691,(R (R Z193 u72 72) u84 84),(R (R Z193 u72 72) u84 84)⟩,⟨Z1342,(R Z5656 u32 32),Z1342,Z1342⟩,⟨(R Z2239 u108 108),Z6833,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u124 Z3303 124),(R (R Z7819 u44 44) u108 108),(R u124 Z3303 124),(R u124 Z3303 124)⟩⟩,⟨⟨(R u15 Z525 15),(R Z5023 u12 12),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u93 Z1488 93),(R (R Z6002 u44 44) u108 108),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2521 113),(R (R (R Z7121 u7 7) u44 44) u108 108),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3674⟩,⟨⟨Z979,(R Z5181 u14 14),Z979,Z979⟩,⟨Z1735,Z6362,Z1735,Z1735⟩,⟨Z2780,Z7517,Z2780,Z2780⟩,(R (R Z4078 u12 12) u32 32)⟩,⟨⟨Z1144,(R Z5462 u32 32),Z1144,Z1144⟩,⟨Z1962,Z6584,Z1962,Z1962⟩,⟨(R u124 Z3028 124),(R (R Z7671 u44 44) u108 108),(R u124 Z3028 124),(R u124 Z3028 124)⟩,Z4364⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z4402 u48 48),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1155,Z5474,Z1155,Z1155⟩,⟨Z1969,(R (R (R Z6602 u40 40) u44 44) u108 108),Z1969,Z1969⟩,⟨(R u124 Z3033 124),Z7678,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4707 u48 48),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1349,Z5670,Z1349,Z1349⟩,⟨(R u45 Z2306 45),Z6844,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3325,(R (R Z7825 u44 44) u108 108),Z3325,Z3325⟩⟩,⟨⟨Z542,(R (R Z5042 u12 12) u48 48),Z542,Z542⟩,⟨(R u93 Z1493 93),Z6012,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2526 49),(R (R (R (R Z7145 u7 7) u40 40) u44 44) u108 108),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3682⟩,⟨⟨(R Z985 u84 84),(R Z5314 u84 84),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1751,Z6378,Z1751,Z1751⟩,⟨(R Z2786 u120 120),(R (R (R Z7539 u40 40) u44 44) u108 108),(R Z2786 u120 120),(R Z2786 u120 120)⟩,(R Z4087 u12 12)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4494 u48 48),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1195,Z5522,Z1195,Z1195⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),Z6654,(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,⟨(R u124 (R Z3101 u108 108) 124),Z7718,(R u124 (R Z3101 u108 108) 124),(R u124 (R Z3101 u108 108) 124)⟩⟩,⟨⟨Z298,(R (R Z4920 u12 12) u14 14),Z298,Z298⟩,⟨Z1382,(R Z5719 u32 32),Z1382,Z1382⟩,⟨(R u109 Z2328 109),(R Z6896 u7 7),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3465⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R Z5089 u14 14),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u93 Z1532 93),Z6080,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2576 49),Z7221,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3741⟩,⟨⟨Z1003,(R Z5350 u84 84),Z1003,Z1003⟩,⟨(R Z1813 u103 103),Z6430,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u56 Z2841 56),Z7575,(R u56 Z2841 56),(R u56 Z2841 56)⟩,(R Z4143 u14 14)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4535 u32 32) u48 48),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u56 (R u8 Z1220 8) 56),Z5576,(R u56 (R u8 Z1220 8) 56),(R u56 (R u8 Z1220 8) 56)⟩,⟨Z2170,Z6793,Z2170,Z2170⟩,⟨Z3183,(R (R Z7752 u44 44) u108 108),Z3183,Z3183⟩⟩,⟨⟨(R u65 Z434 65),(R Z4972 u12 12),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1412,Z5788,Z1412,Z1412⟩,⟨(R u109 Z2411 109),Z7022,(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3536⟩,⟨⟨(R (R u15 (R (R Z750 u7 7) u13 13) 15) u47 47),(R Z5113 u14 14),(R (R u15 (R (R Z750 u7 7) u13 13) 15) u47 47),(R (R u15 (R (R Z750 u7 7) u13 13) 15) u47 47)⟩,⟨(R u93 Z1592 93),(R (R Z6139 u7 7) u40 40),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2616 113),(R Z7335 u40 40),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3847⟩,⟨⟨(R u93 Z1082 93),(R (R Z5385 u48 48) u84 84),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1856,Z6472,Z1856,Z1856⟩,⟨(R u113 Z2934 113),(R (R Z7616 u44 44) u108 108),(R u113 Z2934 113),(R u113 Z2934 113)⟩,(R Z4184 u14 14)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4615,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1321,Z5611,Z1321,Z1321⟩,⟨(R (R Z2211 u44 44) u47 47),Z6818,(R (R Z2211 u44 44) u47 47),(R (R Z2211 u44 44) u47 47)⟩,⟨Z3259,(R Z7793 u64 64),Z3259,Z3259⟩⟩,⟨⟨Z500,(R (R Z5002 u12 12) u32 32),Z500,Z500⟩,⟨(R u29 Z1468 29),Z5954,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u113 Z2509 113),(R (R Z7099 u7 7) u40 40),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3594⟩,⟨⟨(R Z930 u84 84),(R Z5148 u14 14),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1659,(R Z6202 u40 40),Z1659,Z1659⟩,⟨(R u56 Z2736 56),Z7496,(R u56 Z2736 56),(R u56 Z2736 56)⟩,Z3882⟩,⟨⟨Z1127,Z5442,Z1127,Z1127⟩,⟨Z1934,Z6546,Z1934,Z1934⟩,⟨(R u124 Z2986 124),(R (R Z7653 u44 44) u108 108),(R u124 Z2986 124),(R u124 Z2986 124)⟩,(R (R Z4296 u48 48) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4420,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1173 u7 7),(R Z5494 u48 48),(R Z1173 u7 7),(R Z1173 u7 7)⟩,⟨Z1973,(R Z6614 u40 40),Z1973,Z1973⟩,⟨Z3051,(R Z7684 u64 64),Z3051,Z3051⟩⟩,⟨⟨(R u8 Z263 8),(R (R (R Z4905 u12 12) u14 14) u84 84),(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1353,Z5691,Z1353,Z1353⟩,⟨(R u109 Z2315 109),(R Z6857 u40 40),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3335,(R (R (R Z7832 u44 44) u64 64) u108 108),Z3335,Z3335⟩⟩,⟨⟨Z558,(R (R Z5050 u12 12) u48 48),Z558,Z558⟩,⟨(R u93 Z1497 93),(R Z6030 u7 7),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2532 49),(R (R (R Z7153 u7 7) u44 44) u108 108),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3707⟩,⟨⟨Z991,(R Z5325 u84 84),Z991,Z991⟩,⟨Z1760,Z6392,Z1760,Z1760⟩,⟨(R u56 Z2792 56),(R (R Z7550 u44 44) u108 108),(R u56 Z2792 56),(R u56 Z2792 56)⟩,(R (R Z4104 u12 12) u48 48)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4511,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1199,(R (R Z5537 u32 32) u48 48),Z1199,Z1199⟩,⟨(R u45 Z2084 45),Z6680,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z3105,(R Z7726 u64 64),Z3105,Z3105⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z4946 u12 12) u84 84),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1388,(R (R Z5733 u32 32) u48 48),Z1388,Z1388⟩,⟨(R u45 Z2337 45),Z6960,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3493⟩,⟨⟨(R (R Z617 u80 80) u108 108),(R Z5093 u14 14),(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u93 Z1536 93),(R Z6098 u64 64),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 Z2587 49),(R (R Z7258 u44 44) u108 108),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3767⟩,⟨⟨Z1007,(R Z5357 u84 84),Z1007,Z1007⟩,⟨Z1818,(R Z6446 u64 64),Z1818,Z1818⟩,⟨(R (R u56 (R Z2861 u40 40) 56) u64 64),Z7579,(R (R u56 (R Z2861 u40 40) 56) u64 64),(R (R u56 (R Z2861 u40 40) 56) u64 64)⟩,(R (R Z4148 u14 14) u32 32)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4548 u32 32),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R (R (R Z1252 u72 72) u84 84) u120 120),(R Z5587 u32 32),(R (R (R Z1252 u72 72) u84 84) u120 120),(R (R (R Z1252 u72 72) u84 84) u120 120)⟩,⟨Z2180,(R (R Z6799 u44 44) u108 108),Z2180,Z2180⟩,⟨Z3206,Z7760,Z3206,Z3206⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4980 u12 12) u32 32),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R (R Z1439 u12 12) u32 32) u60 60),Z5805,(R (R (R Z1439 u12 12) u32 32) u60 60),(R (R (R Z1439 u12 12) u32 32) u60 60)⟩,⟨Z2475,(R (R Z7060 u7 7) u40 40),Z2475,Z2475⟩,Z3542⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5127 u14 14) u32 32),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1639,(R Z6146 u7 7),Z1639,Z1639⟩,⟨(R u56 Z2647 56),Z7357,(R u56 Z2647 56),(R u56 Z2647 56)⟩,Z3861⟩,⟨⟨Z1105,(R Z5401 u84 84),Z1105,Z1105⟩,⟨(R Z1865 u108 108),(R Z6490 u64 64),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2952,Z7624,Z2952,Z2952⟩,(R Z4254 u84 84)⟩⟩,⟨⟨⟨Z176,(R Z4655 u48 48),Z176,Z176⟩,⟨Z1328,(R Z5633 u48 48),Z1328,Z1328⟩,⟨Z2230,Z6823,Z2230,Z2230⟩,⟨(R u124 Z3291 124),(R (R (R Z7801 u40 40) u44 44) u108 108),(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨Z506,(R (R Z5010 u12 12) u32 32),Z506,Z506⟩,⟨(R u29 Z1477 29),Z5978,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u113 Z2513 113),(R (R Z7110 u7 7) u40 40),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3632⟩,⟨⟨Z934,(R Z5156 u14 14),Z934,Z934⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6268 u44 44) u108 108),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2754,Z7506,Z2754,Z2754⟩,Z3886⟩,⟨⟨Z1134,Z5452,Z1134,Z1134⟩,⟨(R Z1947 u40 40),Z6556,(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨Z2997,(R Z7662 u40 40),Z2997,Z2997⟩,Z4322⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4450 u48 48),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1180,Z5508,Z1180,Z1180⟩,⟨(R u39 Z1989 39),(R (R Z6634 u44 44) u108 108),(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R u124 Z3083 124),(R (R (R Z7705 u40 40) u44 44) u108 108),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z290,(R (R Z4909 u12 12) u14 14),Z290,Z290⟩,⟨Z1357,Z5707,Z1357,Z1357⟩,⟨(R u109 Z2319 109),(R (R Z6866 u44 44) u108 108),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3393,(R Z7847 u64 64),Z3393,Z3393⟩⟩,⟨⟨Z562,(R (R Z5075 u14 14) u84 84),Z562,Z562⟩,⟨(R u29 Z1505 29),Z6054,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2552 113),(R Z7158 u7 7),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3718⟩,⟨⟨Z995,(R Z5334 u84 84),Z995,Z995⟩,⟨Z1765,Z6406,Z1765,Z1765⟩,⟨(R u39 Z2807 39),Z7558,(R u39 Z2807 39),(R u39 Z2807 39)⟩,(R Z4119 u12 12)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4518 u32 32),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u8 Z1204 8),(R Z5546 u48 48),(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u109 Z2121 109),(R Z6734 u7 7),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7737,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u16 (R u8 Z364 8) 16),(R Z4954 u12 12),(R u16 (R u8 Z364 8) 16),(R u16 (R u8 Z364 8) 16)⟩,⟨Z1402,(R Z5741 u32 32),Z1402,Z1402⟩,⟨(R u109 Z2359 109),Z6988,(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3503⟩,⟨⟨Z714,(R Z5100 u14 14),Z714,Z714⟩,⟨(R u29 Z1566 29),(R Z6120 u7 7),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2602 113),Z7281,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3797⟩,⟨⟨Z1042,(R (R (R Z5368 u32 32) u48 48) u84 84),Z1042,Z1042⟩,⟨Z1834,Z6456,Z1834,Z1834⟩,⟨(R (R u56 (R Z2865 u40 40) 56) u64 64),Z7583,(R (R u56 (R Z2865 u40 40) 56) u64 64),(R (R u56 (R Z2865 u40 40) 56) u64 64)⟩,(R Z4164 u14 14)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4556,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u93 Z1281 93),Z5597,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z2185 u108 108),Z6806,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3211,(R (R Z7776 u44 44) u108 108),Z3211,Z3211⟩⟩,⟨⟨Z486,(R Z4990 u12 12),Z486,Z486⟩,⟨Z1445,(R Z5845 u48 48),Z1445,Z1445⟩,⟨(R Z2485 u80 80),(R Z7083 u7 7),(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3574⟩,⟨⟨Z894,(R Z5136 u14 14),Z894,Z894⟩,⟨Z1647,(R Z6154 u7 7),Z1647,Z1647⟩,⟨(R (R Z2677 u84 84) u120 120),(R (R Z7378 u44 44) u108 108),(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩,Z3874⟩,⟨⟨Z1114,Z5421,Z1114,Z1114⟩,⟨(R Z1870 u108 108),Z6510,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R Z2972 u60 60),(R (R Z7636 u44 44) u108 108),(R Z2972 u60 60),(R Z2972 u60 60)⟩,(R Z4263 u84 84)⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),(R Z4675 u48 48),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1333,Z5652,Z1333,Z1333⟩,⟨(R Z2236 u108 108),Z6829,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u124 Z3297 124),(R Z7808 u40 40),(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩,⟨⟨Z510,(R (R Z5016 u12 12) u48 48),Z510,Z510⟩,⟨(R u93 Z1485 93),Z5986,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2517 113),(R Z7116 u7 7),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3653⟩,⟨⟨Z943,(R Z5164 u14 14),Z943,Z943⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6356,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2777,(R Z7511 u64 64),Z2777,Z2777⟩,(R (R Z4058 u12 12) u84 84)⟩,⟨⟨Z1140,(R Z5457 u32 32),Z1140,Z1140⟩,⟨Z1957,(R (R Z6576 u44 44) u108 108),Z1957,Z1957⟩,⟨(R Z3020 u60 60),(R (R Z7668 u44 44) u108 108),(R Z3020 u60 60),(R Z3020 u60 60)⟩,(R Z4350 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z4466,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1184,Z5514,Z1184,Z1184⟩,⟨(R (R (R u39 (R Z2002 u7 7) 39) u40 40) u47 47),(R (R Z6644 u44 44) u108 108),(R (R (R u39 (R Z2002 u7 7) 39) u40 40) u47 47),(R (R (R u39 (R Z2002 u7 7) 39) u40 40) u47 47)⟩,⟨(R u124 Z3091 124),(R (R Z7713 u44 44) u108 108),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨(R Z294 u72 72),(R (R Z4914 u12 12) u14 14),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1368,(R (R Z5712 u32 32) u48 48),Z1368,Z1368⟩,⟨(R u109 Z2323 109),Z6870,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3460⟩,⟨⟨Z594,(R (R Z5079 u14 14) u84 84),Z594,Z594⟩,⟨(R u93 Z1528 93),(R Z6070 u40 40),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2556 113),Z7203,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3735⟩,⟨⟨Z999,(R Z5342 u84 84),Z999,Z999⟩,⟨Z1800,(R (R Z6422 u44 44) u108 108),Z1800,Z1800⟩,⟨(R Z2835 u120 120),(R Z7570 u40 40),(R Z2835 u120 120),(R Z2835 u120 120)⟩,(R Z4132 u14 14)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4527 u32 32),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u56 (R u8 Z1211 8) 56),(R Z5567 u48 48),(R u56 (R u8 Z1211 8) 56),(R u56 (R u8 Z1211 8) 56)⟩,⟨(R Z2157 u44 44),(R Z6742 u7 7),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R Z3179 u64 64),(R (R Z7748 u44 44) u108 108),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R (R u8 (R Z376 u7 7) 8) u40 40),(R (R Z4961 u12 12) u48 48),(R (R u8 (R Z376 u7 7) 8) u40 40),(R (R u8 (R Z376 u7 7) 8) u40 40)⟩,⟨Z1408,(R Z5752 u32 32),Z1408,Z1408⟩,⟨(R u109 Z2363 109),(R Z7011 u40 40),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3528⟩,⟨⟨(R Z720 u80 80),(R Z5105 u14 14),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1580 93),(R Z6128 u7 7),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2612 113),(R Z7319 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3827⟩,⟨⟨(R u29 Z1057 29),(R Z5376 u84 84),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1848,(R Z6464 u40 40),Z1848,Z1848⟩,⟨(R u113 Z2921 113),(R (R (R Z7605 u40 40) u44 44) u108 108),(R u113 Z2921 113),(R u113 Z2921 113)⟩,(R (R Z4171 u14 14) u48 48)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4595,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u93 Z1293 93),(R Z5602 u32 32),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2189,(R (R Z6811 u44 44) u108 108),Z2189,Z2189⟩,⟨(R Z3237 u47 47),(R (R Z7780 u44 44) u108 108),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨Z496,(R Z4996 u12 12),Z496,Z496⟩,⟨(R u124 Z1452 124),(R Z5856 u48 48),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u49 Z2505 49),(R Z7089 u7 7),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3582⟩,⟨⟨Z907,(R (R Z5142 u14 14) u32 32),Z907,Z907⟩,⟨(R Z1655 u80 80),(R (R Z6166 u7 7) u64 64),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2719 113),Z7489,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3878⟩,⟨⟨Z1121,Z5434,Z1121,Z1121⟩,⟨(R u109 Z1906 109),Z6536,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2979,Z7641,Z2979,Z2979⟩,(R Z4280 u84 84)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4702 u48 48),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1343,(R (R Z5658 u32 32) u48 48),Z1343,Z1343⟩,⟨(R Z2240 u108 108),Z6834,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3306,(R (R Z7821 u44 44) u108 108),Z3306,Z3306⟩⟩,⟨⟨(R u15 Z530 15),(R (R Z5024 u12 12) u48 48),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R u93 Z1489 93),(R (R Z6004 u44 44) u108 108),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2522,(R Z7123 u7 7),Z2522,Z2522⟩,Z3675⟩,⟨⟨Z980,(R Z5182 u14 14),Z980,Z980⟩,⟨Z1736,Z6366,Z1736,Z1736⟩,⟨(R Z2781 u120 120),(R Z7521 u64 64),(R Z2781 u120 120),(R Z2781 u120 120)⟩,(R (R Z4079 u12 12) u32 32)⟩,⟨⟨Z1145,(R Z5463 u32 32),Z1145,Z1145⟩,⟨Z1963,Z6588,Z1963,Z1963⟩,⟨(R u124 Z3029 124),(R (R (R Z7672 u44 44) u64 64) u108 108),(R u124 Z3029 124),(R u124 Z3029 124)⟩,Z4366⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z4404 u48 48),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1169 u7 7),(R Z5476 u48 48),(R Z1169 u7 7),(R Z1169 u7 7)⟩,⟨Z1970,(R (R (R Z6604 u40 40) u44 44) u108 108),Z1970,Z1970⟩,⟨(R u124 Z3034 124),Z7679,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z244,(R Z4708 u48 48),Z244,Z244⟩,⟨Z1350,(R Z5675 u48 48),Z1350,Z1350⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u47 47),(R (R Z6849 u44 44) u108 108),(R (R u45 (R Z2312 u13 13) 45) u47 47),(R (R u45 (R Z2312 u13 13) 45) u47 47)⟩,⟨Z3326,(R (R (R Z7826 u44 44) u64 64) u108 108),Z3326,Z3326⟩⟩,⟨⟨Z546,(R Z5045 u12 12),Z546,Z546⟩,⟨(R u93 Z1494 93),Z6014,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2529 49),(R (R Z7148 u7 7) u40 40),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3684⟩,⟨⟨(R Z986 u84 84),(R (R Z5316 u32 32) u84 84),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1755,Z6380,Z1755,Z1755⟩,⟨Z2787,(R (R Z7546 u44 44) u108 108),Z2787,Z2787⟩,(R Z4094 u12 12)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4495 u48 48),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1196,(R Z5527 u48 48),Z1196,Z1196⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),Z6656,(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,⟨(R u124 (R Z3102 u108 108) 124),(R Z7722 u64 64),(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩,⟨⟨(R Z299 u72 72),(R (R (R Z4941 u12 12) u32 32) u84 84),(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1383,(R (R Z5720 u32 32) u48 48),Z1383,Z1383⟩,⟨Z2329,(R Z6897 u7 7),Z2329,Z2329⟩,Z3467⟩,⟨⟨(R (R Z614 u80 80) u108 108),(R Z5090 u14 14),(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u93 Z1533 93),Z6082,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2577 49),Z7232,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3756⟩,⟨⟨Z1004,(R Z5351 u84 84),Z1004,Z1004⟩,⟨(R Z1814 u103 103),Z6432,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u56 Z2844 56),Z7576,(R u56 Z2844 56),(R u56 Z2844 56)⟩,(R (R Z4145 u14 14) u32 32)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4536 u32 32) u48 48),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1229,(R Z5579 u48 48),Z1229,Z1229⟩,⟨Z2171,Z6794,Z2171,Z2171⟩,⟨Z3195,(R (R (R Z7753 u44 44) u64 64) u108 108),Z3195,Z3195⟩⟩,⟨⟨(R u65 Z440 65),(R Z4973 u12 12),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1413,(R Z5797 u48 48),Z1413,Z1413⟩,⟨(R u109 Z2420 109),(R Z7030 u64 64),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3538⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5114 u14 14),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1594 93),(R (R Z6140 u7 7) u40 40),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2617 113),(R (R Z7336 u44 44) u108 108),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3848⟩,⟨⟨(R u93 Z1083 93),(R Z5388 u84 84),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1857,Z6474,Z1857,Z1857⟩,⟨(R u113 Z2939 113),(R (R (R Z7617 u44 44) u64 64) u108 108),(R u113 Z2939 113),(R u113 Z2939 113)⟩,(R Z4186 u14 14)⟩⟩,⟨⟨⟨Z141,Z4616,Z141,Z141⟩,⟨Z1322,(R Z5620 u48 48),Z1322,Z1322⟩,⟨(R (R Z2212 u44 44) u47 47),Z6819,(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,⟨Z3260,(R (R (R Z7797 u40 40) u44 44) u108 108),Z3260,Z3260⟩⟩,⟨⟨Z501,(R (R Z5003 u12 12) u32 32),Z501,Z501⟩,⟨(R u29 Z1470 29),(R Z5958 u7 7),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u113 Z2510 113),(R Z7101 u7 7),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3596⟩,⟨⟨(R Z931 u84 84),(R Z5151 u14 14),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6208 u44 44) u108 108),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u56 Z2748 56),(R Z7500 u64 64),(R u56 Z2748 56),(R u56 Z2748 56)⟩,Z3883⟩,⟨⟨Z1131,(R Z5443 u32 32),Z1131,Z1131⟩,⟨Z1943,Z6548,Z1943,Z1943⟩,⟨(R u124 Z2987 124),(R Z7659 u64 64),(R u124 Z2987 124),(R u124 Z2987 124)⟩,(R Z4310 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4422,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1175,Z5497,Z1175,Z1175⟩,⟨Z1974,(R Z6618 u40 40),Z1974,Z1974⟩,⟨(R u124 Z3079 124),(R (R Z7690 u44 44) u108 108),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z281,(R (R Z4906 u12 12) u14 14),Z281,Z281⟩,⟨Z1354,Z5692,Z1354,Z1354⟩,⟨(R u109 Z2316 109),(R (R Z6863 u44 44) u108 108),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3339,(R Z7836 u64 64),Z3339,Z3339⟩⟩,⟨⟨(R Z559 u79 79),(R Z5056 u12 12),(R Z559 u79 79),(R Z559 u79 79)⟩,⟨(R u93 Z1498 93),Z6034,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2549 113),(R (R (R Z7154 u7 7) u44 44) u108 108),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3708⟩,⟨⟨Z992,(R (R Z5329 u32 32) u84 84),Z992,Z992⟩,⟨Z1761,(R Z6398 u64 64),Z1761,Z1761⟩,⟨(R u56 (R u39 Z2795 39) 56),(R (R (R Z7551 u44 44) u64 64) u108 108),(R u56 (R u39 Z2795 39) 56),(R u56 (R u39 Z2795 39) 56)⟩,(R Z4114 u12 12)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4514 u32 32),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1200,(R Z5540 u32 32),Z1200,Z1200⟩,⟨(R u109 Z2110 109),Z6696,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7729 u64 64),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u103 103),(R (R (R Z4947 u12 12) u48 48) u84 84),(R (R (R Z350 u72 72) u79 79) u103 103),(R (R (R Z350 u72 72) u79 79) u103 103)⟩,⟨Z1394,(R Z5736 u32 32),Z1394,Z1394⟩,⟨(R u109 Z2356 109),Z6966,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3495⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z5095 u14 14),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1553,(R Z6104 u7 7),Z1553,Z1553⟩,⟨(R u49 Z2589 49),(R (R Z7273 u44 44) u108 108),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3773⟩,⟨⟨Z1008,(R (R Z5358 u48 48) u84 84),Z1008,Z1008⟩,⟨Z1821,Z6450,Z1821,Z1821⟩,⟨(R (R u56 Z2862 56) u64 64),(R Z7580 u40 40),(R (R u56 Z2862 56) u64 64),(R (R u56 Z2862 56) u64 64)⟩,(R Z4150 u14 14)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4550 u32 32),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R (R (R Z1253 u72 72) u84 84) u120 120),Z5588,(R (R (R Z1253 u72 72) u84 84) u120 120),(R (R (R Z1253 u72 72) u84 84) u120 120)⟩,⟨Z2182,Z6800,Z2182,Z2182⟩,⟨Z3207,(R Z7762 u64 64),Z3207,Z3207⟩⟩,⟨⟨Z455,(R Z4981 u12 12),Z455,Z455⟩,⟨Z1440,(R Z5809 u48 48),Z1440,Z1440⟩,⟨(R Z2482 u108 108),(R (R (R Z7061 u7 7) u44 44) u108 108),(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3543⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5128 u14 14),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1641,(R Z6148 u7 7),Z1641,Z1641⟩,⟨(R Z2652 u60 60),(R (R Z7363 u44 44) u108 108),(R Z2652 u60 60),(R Z2652 u60 60)⟩,Z3866⟩,⟨⟨Z1107,(R (R Z5410 u48 48) u84 84),Z1107,Z1107⟩,⟨(R Z1866 u108 108),Z6500,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2965,(R Z7626 u64 64),Z2965,Z2965⟩,(R Z4256 u84 84)⟩⟩,⟨⟨⟨Z182,(R Z4656 u48 48),Z182,Z182⟩,⟨Z1329,Z5637,Z1329,Z1329⟩,⟨Z2231,Z6824,Z2231,Z2231⟩,⟨Z3293,(R (R (R (R Z7802 u40 40) u44 44) u64 64) u108 108),Z3293,Z3293⟩⟩,⟨⟨Z507,(R (R Z5011 u12 12) u32 32),Z507,Z507⟩,⟨(R u29 Z1481 29),Z5980,(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨(R u113 Z2514 113),(R (R (R Z7111 u7 7) u44 44) u108 108),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3633⟩,⟨⟨Z936,(R Z5159 u14 14),Z936,Z936⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6350,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2768,Z7507,Z2768,Z2768⟩,Z3970⟩,⟨⟨Z1135,Z5453,Z1135,Z1135⟩,⟨(R Z1948 u40 40),Z6560,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2999,(R Z7663 u40 40),Z2999,Z2999⟩,(R Z4326 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4451 u48 48),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1181,Z5509,Z1181,Z1181⟩,⟨(R (R (R u39 Z1998 39) u40 40) u47 47),(R (R Z6636 u44 44) u108 108),(R (R (R u39 Z1998 39) u40 40) u47 47),(R (R (R u39 Z1998 39) u40 40) u47 47)⟩,⟨(R u124 Z3085 124),(R Z7706 u40 40),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨Z291,(R (R (R Z4910 u12 12) u14 14) u32 32),Z291,Z291⟩,⟨Z1358,(R Z5708 u32 32),Z1358,Z1358⟩,⟨(R u109 Z2320 109),(R (R Z6867 u44 44) u108 108),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3395,(R Z7850 u64 64),Z3395,Z3395⟩⟩,⟨⟨(R Z563 u79 79),(R (R Z5076 u14 14) u84 84),(R Z563 u79 79),(R Z563 u79 79)⟩,⟨(R u29 Z1507 29),Z6056,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2553 113),(R Z7159 u7 7),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3719⟩,⟨⟨Z996,(R (R Z5335 u48 48) u84 84),Z996,Z996⟩,⟨(R u39 Z1770 39),Z6408,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨Z2828,(R Z7560 u64 64),Z2828,Z2828⟩,(R (R Z4126 u14 14) u84 84)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4519 u32 32),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u56 Z1205 56),Z5550,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R u109 Z2122 109),(R Z6735 u7 7),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7738,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u8 Z365 8),(R (R Z4955 u12 12) u32 32),(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1403,(R Z5742 u32 32),Z1403,Z1403⟩,⟨(R u109 Z2360 109),Z6996,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3506⟩,⟨⟨Z715,(R Z5101 u14 14),Z715,Z715⟩,⟨(R u29 (R u15 Z1567 15) 29),(R Z6122 u7 7),(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨(R u113 Z2603 113),Z7284,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3799⟩,⟨⟨(R u29 Z1044 29),(R (R Z5371 u32 32) u84 84),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R (R Z1840 u40 40) u44 44),Z6458,(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,⟨(R (R u56 (R Z2866 u40 40) 56) u64 64),(R Z7587 u64 64),(R (R u56 (R Z2866 u40 40) 56) u64 64),(R (R u56 (R Z2866 u40 40) 56) u64 64)⟩,(R Z4166 u14 14)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4572 u48 48),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u93 Z1286 93),(R Z5598 u32 32),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2186 u108 108),Z6807,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R (R Z3232 u47 47) u64 64),(R (R Z7777 u44 44) u108 108),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨Z488,(R Z4992 u12 12),Z488,Z488⟩,⟨(R u124 Z1446 124),(R Z5846 u48 48),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R (R Z2486 u80 80) u108 108),(R Z7084 u7 7),(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,Z3575⟩,⟨⟨Z900,(R (R Z5138 u14 14) u32 32),Z900,Z900⟩,⟨Z1650,(R Z6155 u7 7),Z1650,Z1650⟩,⟨(R u113 Z2708 113),(R (R Z7381 u44 44) u108 108),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3875⟩,⟨⟨Z1117,(R Z5426 u48 48),Z1117,Z1117⟩,⟨Z1871,Z6516,Z1871,Z1871⟩,⟨(R u124 Z2973 124),Z7637,(R u124 Z2973 124),(R u124 Z2973 124)⟩,(R Z4266 u84 84)⟩⟩,⟨⟨⟨(R Z191 u84 84),(R Z4676 u48 48),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1335,(R Z5653 u32 32),Z1335,Z1335⟩,⟨(R Z2237 u108 108),(R Z6831 u40 40),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3300,(R (R Z7811 u40 40) u64 64),Z3300,Z3300⟩⟩,⟨⟨Z511,(R Z5019 u12 12),Z511,Z511⟩,⟨(R u93 Z1486 93),Z5988,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2518 113),(R (R Z7117 u7 7) u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3671⟩,⟨⟨Z959,(R (R Z5173 u14 14) u48 48),Z959,Z959⟩,⟨Z1712,Z6358,Z1712,Z1712⟩,⟨Z2778,(R (R Z7515 u44 44) u108 108),Z2778,Z2778⟩,(R Z4066 u12 12)⟩,⟨⟨Z1142,(R Z5458 u32 32),Z1142,Z1142⟩,⟨Z1960,Z6580,Z1960,Z1960⟩,⟨(R Z3023 u60 60),(R (R Z7669 u44 44) u108 108),(R Z3023 u60 60),(R Z3023 u60 60)⟩,(R Z4351 u48 48)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4470 u32 32),Z35,Z35⟩,⟨Z1192,(R Z5516 u48 48),Z1192,Z1192⟩,⟨Z2067,(R (R Z6648 u44 44) u108 108),Z2067,Z2067⟩,⟨(R u124 Z3093 124),(R (R Z7714 u44 44) u108 108),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R Z295 u72 72),(R (R Z4915 u12 12) u14 14),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1369,(R Z5715 u32 32),Z1369,Z1369⟩,⟨(R u109 Z2324 109),(R Z6873 u64 64),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3462⟩,⟨⟨Z599,(R (R (R Z5083 u14 14) u48 48) u84 84),Z599,Z599⟩,⟨(R u93 Z1529 93),(R (R Z6074 u44 44) u108 108),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2557 113),Z7210,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3737⟩,⟨⟨Z1000,(R Z5343 u84 84),Z1000,Z1000⟩,⟨Z1801,(R (R Z6424 u44 44) u108 108),Z1801,Z1801⟩,⟨(R (R Z2836 u103 103) u120 120),(R (R Z7571 u44 44) u108 108),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩,(R Z4134 u14 14)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4530 u32 32),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u8 Z1213 8),Z5571,(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨(R Z2158 u44 44),(R Z6743 u7 7),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R Z3180 u64 64),(R (R Z7749 u44 44) u108 108),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4965 u12 12),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1409,(R Z5756 u48 48),Z1409,Z1409⟩,⟨(R u109 Z2364 109),(R (R Z7017 u44 44) u108 108),(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3530⟩,⟨⟨(R Z721 u80 80),(R Z5106 u14 14),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1581 93),(R Z6130 u7 7),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2613 113),Z7320,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3829⟩,⟨⟨(R u93 Z1070 93),(R Z5380 u84 84),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1850,(R (R Z6466 u44 44) u108 108),Z1850,Z1850⟩,⟨(R u113 Z2927 113),(R Z7606 u40 40),(R u113 Z2927 113),(R u113 Z2927 113)⟩,(R (R Z4172 u14 14) u48 48)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4599,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1304,(R (R Z5603 u32 32) u48 48),Z1304,Z1304⟩,⟨Z2205,Z6812,Z2205,Z2205⟩,⟨Z3242,(R (R (R Z7781 u44 44) u64 64) u108 108),Z3242,Z3242⟩⟩,⟨⟨Z497,(R (R Z4997 u12 12) u48 48),Z497,Z497⟩,⟨(R u124 Z1455 124),Z5862,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u113 Z2506 113),(R Z7090 u7 7),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3585⟩,⟨⟨Z908,(R (R (R Z5143 u14 14) u32 32) u48 48),Z908,Z908⟩,⟨(R Z1656 u80 80),Z6180,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u113 Z2720 113),Z7490,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3879⟩,⟨⟨Z1122,Z5436,Z1122,Z1122⟩,⟨(R Z1920 u103 103),(R Z6538 u40 40),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u124 Z2983 124),(R Z7642 u64 64),(R u124 Z2983 124),(R u124 Z2983 124)⟩,(R Z4292 u84 84)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4703 u48 48),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1344,(R Z5661 u32 32),Z1344,Z1344⟩,⟨Z2241,(R Z6838 u64 64),Z2241,Z2241⟩,⟨(R u124 Z3309 124),(R (R (R Z7822 u44 44) u64 64) u108 108),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩,⟨⟨(R u15 Z531 15),(R Z5028 u12 12),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u93 Z1490 93),Z6006,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2523 49),(R (R Z7127 u7 7) u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3677⟩,⟨⟨Z982,(R (R Z5185 u14 14) u48 48),Z982,Z982⟩,⟨Z1737,Z6368,Z1737,Z1737⟩,⟨(R Z2782 u120 120),(R (R Z7524 u44 44) u108 108),(R Z2782 u120 120),(R Z2782 u120 120)⟩,(R Z4082 u12 12)⟩,⟨⟨Z1146,Z5467,Z1146,Z1146⟩,⟨Z1964,Z6592,Z1964,Z1964⟩,⟨(R u124 Z3030 124),Z7673,(R u124 Z3030 124),(R u124 Z3030 124)⟩,Z4374⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25034 ok25034)
